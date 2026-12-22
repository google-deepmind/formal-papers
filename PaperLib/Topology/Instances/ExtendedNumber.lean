module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Topology.Instances.ENNReal.ENatENNReal
import Mathlib.Order.Filter.ENNReal

/-!
# Extended Number Systems: Compactification, Birational Order Homeomorphism, and Regularization

This module develops topological, order-theoretic, and variational regularity properties of the
extended natural numbers `ℕ∞`, the extended real line `EReal`, and the extended nonnegative real
half-line `ℝ≥0∞` in their canonical order topologies:

1. **Alexandroff compactification, Cantor–Bendixson derived set, and clopen algebra of `ℕ∞`**:
   the explicit homeomorphism `ENat.homeomorphOnePointNat : ℕ∞ ≃ₜ OnePoint ℕ` sending
   `(n : ℕ) ↦ (n : OnePoint ℕ)` and `⊤ ↦ ∞`, `TotallySeparatedSpace` and `PolishSpace` instances
   on `ℕ∞` (complementing Mathlib's `CompactSpace` and `T2Space` instances), characterization of
   open singletons (`ENat.isOpen_singleton_iff`), accumulation points (`ENat.accPt_principal_iff`),
   the Cantor–Bendixson derived-set dichotomy (`ENat.derivedSet_eq_singleton_top_iff`,
   `ENat.derivedSet_eq_empty_iff`, `ENat.derivedSet_dichotomy`, `ENat.derivedSet_univ`,
   `ENat.derivedSet_derivedSet_univ`), and the finite–cofinite characterization of the clopen
   algebra (`ENat.isClopen_iff`).
2. **Odd birational order homeomorphism `EReal ≃ₜ Set.Icc (-1 : ℝ) 1`**:
   explicit forward and inverse maps `EReal.birationalToIcc` (`x ↦ x / (1 + |x|)` on `ℝ`,
   `⊥ ↦ -1`, `⊤ ↦ 1`) and `EReal.birationalOfIcc` (`y ↦ y / (1 - |y|)` on `(-1, 1)`, `-1 ↦ ⊥`,
   `1 ↦ ⊤`), bundled as `EReal.birationalOrderIsoIcc` and `EReal.birationalHomeomorphIcc`, with
   `PolishSpace EReal`, oddness (`EReal.birationalHomeomorphIcc_neg`), and exact image of
   `[0, ∞]` (`EReal.image_coe_birationalHomeomorphIcc_Ici_zero`,
   `EReal.image_coe_birationalHomeomorphIcc_range_ennreal`).
3. **Filter-free extended limit inequalities and Hausdorff–Baier infimal Lipschitz envelopes**:
   finite-sum `limsup` subadditivity `ENNReal.limsup_finset_sum_le` along arbitrary filters
   (without `CountableInterFilter`, extending `ENNReal.limsup_add_le`) with strict-inequality
   witness `ENNReal.limsup_add_lt_add_limsup_even_odd`; finite-sum `liminf` superadditivity and
   guarded finite-sum `limsup` subadditivity on `EReal` (`EReal.sum_liminf_le_liminf_sum`,
   `EReal.limsup_finset_sum_le`); and the infimal `k`-Lipschitz envelope
   `ENNReal.infLipschitzEnvelope` on any `[PseudoEMetricSpace X]`, establishing monotonicity,
   Lipschitz subadditivity (`ENNReal.infLipschitzEnvelope_le_add_edist`), lower semicontinuity
   (`ENNReal.lowerSemicontinuous_infLipschitzEnvelope`), the Hausdorff–Baier characterization
   `ENNReal.lowerSemicontinuous_iff_iSup_infLipschitzEnvelope`, and contrasting open vs. closed
   half-line indicator witnesses on `ℝ` (`ENNReal.lowerSemicontinuous_indicator_Ioi_zero`,
   `ENNReal.not_lowerSemicontinuous_indicator_Ici_zero`).

## Main declarations

- `ENat.equivOnePointNat`, `ENat.homeomorphOnePointNat`: explicit equivalence and homeomorphism
  `ℕ∞ ≃ₜ OnePoint ℕ` with the Alexandroff one-point compactification of discrete `ℕ`.
- `ENat.instTotallySeparatedSpace`, `ENat.instPolishSpace`: `TotallySeparatedSpace ℕ∞` (hence
  `TotallyDisconnectedSpace ℕ∞`) and `PolishSpace ℕ∞`.
- `ENat.isOpen_singleton_iff`, `ENat.accPt_principal_iff`,
  `ENat.derivedSet_eq_singleton_top_iff`, `ENat.derivedSet_eq_empty_iff`,
  `ENat.derivedSet_dichotomy`, `ENat.derivedSet_univ`, `ENat.derivedSet_singleton_top`,
  `ENat.derivedSet_derivedSet_univ`: isolated points and Cantor–Bendixson derived sets in `ℕ∞`.
- `ENat.isClopen_iff`: finite–cofinite classification of clopen subsets of `ℕ∞`.
- `EReal.birationalToIcc`, `EReal.birationalOfIcc`, `EReal.birationalOrderIsoIcc`,
  `EReal.birationalHomeomorphIcc`, `EReal.polishSpace_ereal`: odd birational order isomorphism and
  homeomorphism `EReal ≃ₜ Set.Icc (-1 : ℝ) 1` and `PolishSpace EReal`.
- `EReal.birationalHomeomorphIcc_neg`, `EReal.image_coe_birationalHomeomorphIcc_Ici_zero`,
  `EReal.image_coe_birationalHomeomorphIcc_range_ennreal`: oddness and `[0, ∞] ↦ [0, 1]` image.
- `ENNReal.limsup_finset_sum_le`, `ENNReal.limsup_add_lt_add_limsup_even_odd`: filter-free
  finite-sum `limsup` subadditivity on `ℝ≥0∞` and alternating strict-inequality witness.
- `EReal.sum_liminf_le_liminf_sum`, `EReal.limsup_finset_sum_le`: finite-sum `liminf`
  superadditivity and guarded finite-sum `limsup` subadditivity on `EReal`.
- `ENNReal.infLipschitzEnvelope`, `ENNReal.infLipschitzEnvelope_le_add_edist`,
  `ENNReal.lowerSemicontinuous_infLipschitzEnvelope`,
  `ENNReal.lowerSemicontinuous_iff_iSup_infLipschitzEnvelope`: infimal `k`-Lipschitz envelope and
  Hausdorff–Baier characterization of lower semicontinuity on extended pseudometric spaces.
- `ENNReal.lowerSemicontinuous_indicator_Ioi_zero`,
  `ENNReal.infLipschitzEnvelope_indicator_Ici_zero`,
  `ENNReal.not_lowerSemicontinuous_indicator_Ici_zero`: half-line indicator witnesses on `ℝ`.
-/

public section

open Filter Set Topology

/-! ### Extended Natural Numbers: Alexandroff Compactification, Derived Set, and Clopen Algebra -/

namespace ENat

section OnePoint

open scoped OnePoint

/-- Explicit bijection between `ℕ∞` and the Alexandroff one-point compactification `OnePoint ℕ`
sending `(n : ℕ) ↦ (n : OnePoint ℕ)` and `⊤ ↦ ∞`. -/
def equivOnePointNat : ℕ∞ ≃ OnePoint ℕ where
  toFun
    | ⊤ => ∞
    | (n : ℕ) => (n : OnePoint ℕ)
  invFun := OnePoint.rec ⊤ fun n : ℕ ↦ (n : ℕ∞)
  left_inv x := by cases x <;> rfl
  right_inv z := by induction z using OnePoint.rec <;> rfl

/-- Definitional unfolding of `ENat.equivOnePointNat` on `x : ℕ∞`. -/
theorem equivOnePointNat_def (x : ℕ∞) :
    equivOnePointNat x = match x with | ⊤ => ∞ | (n : ℕ) => (n : OnePoint ℕ) := by rfl

/-- Evaluation of `ENat.equivOnePointNat` at `(n : ℕ∞)`. -/
@[simp, grind =]
theorem equivOnePointNat_natCast (n : ℕ) :
    equivOnePointNat (n : ℕ∞) = (n : OnePoint ℕ) := by rfl

/-- Evaluation of `ENat.equivOnePointNat` at `⊤`. -/
@[simp, grind =]
theorem equivOnePointNat_top :
    equivOnePointNat ⊤ = (∞ : OnePoint ℕ) := by rfl

/-- Evaluation of `ENat.equivOnePointNat.symm` at `(n : OnePoint ℕ)`. -/
@[simp, grind =]
theorem equivOnePointNat_symm_coe (n : ℕ) :
    equivOnePointNat.symm (n : OnePoint ℕ) = (n : ℕ∞) := by rfl

/-- Evaluation of `ENat.equivOnePointNat.symm` at `∞`. -/
@[simp, grind =]
theorem equivOnePointNat_symm_infty :
    equivOnePointNat.symm (∞ : OnePoint ℕ) = ⊤ := by rfl

/-- Explicit homeomorphism between `ℕ∞` in its order topology and the Alexandroff one-point
compactification `OnePoint ℕ` of the discrete natural numbers, sending `(n : ℕ) ↦ (n : OnePoint ℕ)`
and `⊤ ↦ ∞` with inverse `OnePoint.rec ⊤ (fun n : ℕ ↦ (n : ℕ∞))`. -/
def homeomorphOnePointNat : ℕ∞ ≃ₜ OnePoint ℕ :=
  (((OnePoint.continuous_iff_from_nat equivOnePointNat.symm).mpr
    ENat.tendsto_natCast_nhds_top).homeoOfEquivCompactToT2 (f := equivOnePointNat.symm)).symm

/-- The underlying equivalence of `ENat.homeomorphOnePointNat` is `ENat.equivOnePointNat`. -/
theorem homeomorphOnePointNat_def :
    homeomorphOnePointNat.toEquiv = equivOnePointNat := by rfl

/-- Evaluation of `ENat.homeomorphOnePointNat` at `(n : ℕ∞)`. -/
@[simp, grind =]
theorem homeomorphOnePointNat_natCast (n : ℕ) :
    homeomorphOnePointNat (n : ℕ∞) = (n : OnePoint ℕ) := by rfl

/-- Evaluation of `ENat.homeomorphOnePointNat` at `⊤`. -/
@[simp, grind =]
theorem homeomorphOnePointNat_top :
    homeomorphOnePointNat ⊤ = (∞ : OnePoint ℕ) := by rfl

/-- Evaluation of `ENat.homeomorphOnePointNat.symm` at `(n : OnePoint ℕ)`. -/
@[simp, grind =]
theorem homeomorphOnePointNat_symm_coe (n : ℕ) :
    homeomorphOnePointNat.symm (n : OnePoint ℕ) = (n : ℕ∞) := by rfl

/-- Evaluation of `ENat.homeomorphOnePointNat.symm` at `∞`. -/
@[simp, grind =]
theorem homeomorphOnePointNat_symm_infty :
    homeomorphOnePointNat.symm (∞ : OnePoint ℕ) = ⊤ := by rfl

end OnePoint

/-- `ℕ∞` is totally separated (and hence a `TotallyDisconnectedSpace`), since any finite natural
singleton `{x}` (`x ≠ ⊤`) is clopen. -/
instance instTotallySeparatedSpace : TotallySeparatedSpace ℕ∞ := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  by_cases hx : x = ⊤
  · subst hx
    have hy : y ≠ ⊤ := hxy.symm
    exact ⟨{y}ᶜ, ⟨isClosed_compl_iff.mpr (ENat.isOpen_singleton hy), isOpen_compl_singleton⟩,
      hy.symm, by simp⟩
  · exact ⟨{x}, ⟨isClosed_singleton, ENat.isOpen_singleton hx⟩, rfl, hxy.symm⟩

/-- `ℕ∞` in its order topology is a Polish space via the closed embedding `ENat.toENNReal`. -/
instance instPolishSpace : PolishSpace ℕ∞ :=
  ENat.isClosedEmbedding_toENNReal.polishSpace

/-- A singleton `{x}` in `ℕ∞` is open if and only if `x ≠ ⊤`. -/
@[simp, grind =]
theorem isOpen_singleton_iff {x : ℕ∞} : IsOpen ({x} : Set ℕ∞) ↔ x ≠ ⊤ := by
  refine ⟨fun h hx ↦ ?_, ENat.isOpen_singleton⟩
  subst hx
  obtain ⟨n, hn⟩ := (ENat.tendsto_natCast_nhds_top.eventually (h.mem_nhds rfl)).exists
  exact ENat.natCast_ne_top n hn

/-- A point `x : ℕ∞` is an accumulation point of `S ⊆ ℕ∞` if and only if `x = ⊤` and `S` contains
infinitely many finite natural numbers. -/
theorem accPt_principal_iff {x : ℕ∞} {S : Set ℕ∞} :
    AccPt x (𝓟 S) ↔ x = ⊤ ∧ ((Nat.cast : ℕ → ℕ∞) ⁻¹' S).Infinite := by
  by_cases hx : x = ⊤
  · subst hx
    simp only [true_and]
    rw [accPt_iff_frequently_nhdsNE]
    constructor
    · intro h hfin
      obtain ⟨M, hM⟩ := hfin.bddAbove
      have hev : ∀ᶠ y : ℕ∞ in 𝓝[≠] (⊤ : ℕ∞), (M : ℕ∞) < y ∧ y ≠ ⊤ :=
        (eventually_nhdsWithin_of_eventually_nhds
          (eventually_gt_nhds (ENat.natCast_lt_top M))).and self_mem_nhdsWithin
      obtain ⟨y, hyS, hMy, hytop⟩ := (h.and_eventually hev).exists
      lift y to ℕ using hytop
      exact (Nat.cast_lt.mp hMy).not_ge (hM hyS)
    · intro hinf hev
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ENat.tendsto_natCast_nhds_top.eventually hev)
      obtain ⟨n, hnS, hnN⟩ := hinf.exists_notMem_finset (Finset.range N)
      rw [Finset.mem_range, not_lt] at hnN
      exact hN n hnN (ENat.natCast_ne_top n) hnS
  · simp only [hx, false_and, iff_false]
    intro hacc
    rw [accPt_iff_frequently_nhdsNE] at hacc
    refine hacc ?_
    rw [eventually_nhdsWithin_iff, ENat.nhds_eq_pure hx, eventually_pure]
    intro hne
    exact (hne rfl).elim

/-- The Cantor–Bendixson derived set of `S ⊆ ℕ∞` equals `{⊤}` if and only if `S ∩ ℕ` is infinite. -/
theorem derivedSet_eq_singleton_top_iff {S : Set ℕ∞} :
    derivedSet S = {⊤} ↔ ((Nat.cast : ℕ → ℕ∞) ⁻¹' S).Infinite := by
  constructor
  · intro h
    have htop : (⊤ : ℕ∞) ∈ derivedSet S := by rw [h]; exact mem_singleton ⊤
    exact (accPt_principal_iff.mp htop).2
  · intro hinf
    ext x
    simp [mem_derivedSet, accPt_principal_iff, hinf]

/-- The Cantor–Bendixson derived set of `S ⊆ ℕ∞` is empty if and only if `S ∩ ℕ` is finite. -/
theorem derivedSet_eq_empty_iff {S : Set ℕ∞} :
    derivedSet S = ∅ ↔ ((Nat.cast : ℕ → ℕ∞) ⁻¹' S).Finite := by
  rw [eq_empty_iff_forall_notMem]
  simp only [mem_derivedSet, accPt_principal_iff, not_and]
  refine ⟨fun h ↦ not_infinite.mp (h ⊤ rfl), fun hfin x hx ↦ ?_⟩
  rw [Set.Infinite]
  exact not_not.mpr hfin

/-- Dichotomy for the Cantor–Bendixson derived set of any `S ⊆ ℕ∞`: either `S ∩ ℕ` is infinite and
`derivedSet S = {⊤}`, or `S ∩ ℕ` is finite and `derivedSet S = ∅`. -/
theorem derivedSet_dichotomy (S : Set ℕ∞) :
    (((Nat.cast : ℕ → ℕ∞) ⁻¹' S).Infinite ∧ derivedSet S = {⊤}) ∨
      (((Nat.cast : ℕ → ℕ∞) ⁻¹' S).Finite ∧ derivedSet S = ∅) := by
  by_cases h : ((Nat.cast : ℕ → ℕ∞) ⁻¹' S).Infinite
  · exact .inl ⟨h, derivedSet_eq_singleton_top_iff.mpr h⟩
  · have hfin : ((Nat.cast : ℕ → ℕ∞) ⁻¹' S).Finite := not_infinite.mp h
    exact .inr ⟨hfin, derivedSet_eq_empty_iff.mpr hfin⟩

/-- The derived set of `Set.univ : Set ℕ∞` is `{⊤}`. -/
@[simp, grind =]
theorem derivedSet_univ : derivedSet (Set.univ : Set ℕ∞) = {⊤} := by
  rw [derivedSet_eq_singleton_top_iff, preimage_univ]
  exact infinite_univ

/-- The derived set of `{⊤} : Set ℕ∞` is empty. -/
@[simp, grind =]
theorem derivedSet_singleton_top : derivedSet ({⊤} : Set ℕ∞) = ∅ := by
  rw [derivedSet_eq_empty_iff]
  have hpre : (Nat.cast : ℕ → ℕ∞) ⁻¹' ({⊤} : Set ℕ∞) = ∅ := by
    ext n
    simp
  rw [hpre]
  exact finite_empty

/-- The second Cantor–Bendixson derived set of `ℕ∞` is empty. -/
theorem derivedSet_derivedSet_univ : derivedSet (derivedSet (Set.univ : Set ℕ∞)) = ∅ := by
  rw [derivedSet_univ, derivedSet_singleton_top]

/-- Finite–cofinite characterization of the clopen algebra of `ℕ∞`: a subset `S ⊆ ℕ∞` is clopen if
and only if either `⊤ ∈ S` and `Sᶜ` is finite, or `⊤ ∉ S` and `S` is finite. -/
theorem isClopen_iff {S : Set ℕ∞} :
    IsClopen S ↔ (⊤ ∈ S ∧ Sᶜ.Finite) ∨ (⊤ ∉ S ∧ S.Finite) := by
  have hnotTop : ∀ {T : Set ℕ∞}, ⊤ ∉ T → (IsClopen T ↔ T.Finite) := by
    intro T hT
    refine ⟨fun hcl ↦ ?_, fun hfin ↦ ⟨hfin.isClosed, ?_⟩⟩
    · have hmem : Tᶜ ∈ 𝓝 (⊤ : ℕ∞) := hcl.isClosed.isOpen_compl.mem_nhds hT
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ENat.tendsto_natCast_nhds_top.eventually hmem)
      have hsub : T ⊆ (Nat.cast : ℕ → ℕ∞) '' Set.Iio N := by
        intro x hx
        have hxtop : x ≠ ⊤ := fun h ↦ hT (h ▸ hx)
        lift x to ℕ using hxtop
        refine ⟨x, ?_, rfl⟩
        by_contra hge
        exact hN x (not_lt.mp hge) hx
      exact ((Set.finite_Iio N).image _).subset hsub
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      have hxtop : x ≠ ⊤ := fun h ↦ hT (h ▸ hx)
      exact ⟨{x}, singleton_subset_iff.mpr hx, ENat.isOpen_singleton hxtop, rfl⟩
  by_cases hS : ⊤ ∈ S
  · simp only [hS, true_and, not_true_eq_false, false_and, or_false]
    rw [← isClopen_compl_iff, hnotTop (notMem_compl_iff.mpr hS)]
  · simp only [hS, false_and, not_false_eq_true, true_and, false_or]
    exact hnotTop hS

end ENat

/-! ### Odd Birational Order Homeomorphism on `EReal` and Guarded `liminf` Superadditivity -/

namespace EReal

open scoped ENNReal

private lemma abs_div_one_add_abs_lt_one (x : ℝ) : |x / (1 + |x|)| < 1 := by
  have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  linarith

/-- Explicit forward birational map `EReal → Set.Icc (-1 : ℝ) 1` sending `⊥ ↦ -1`, `⊤ ↦ 1`, and
`(x : ℝ) ↦ x / (1 + |x|)`. -/
noncomputable def birationalToIcc : EReal → Icc (-1 : ℝ) 1 :=
  EReal.rec ⟨-1, by norm_num⟩
    (fun x : ℝ ↦ ⟨x / (1 + |x|), abs_le.mp (abs_div_one_add_abs_lt_one x).le⟩) ⟨1, by norm_num⟩

/-- Explicit formula for the real value of `EReal.birationalToIcc`. -/
theorem birationalToIcc_def (z : EReal) :
    (birationalToIcc z : ℝ) = EReal.rec (-1) (fun x : ℝ ↦ x / (1 + |x|)) 1 z := by
  induction z using EReal.rec <;> rfl

/-- Value of `EReal.birationalToIcc` at `⊥`. -/
@[simp, grind =]
theorem coe_birationalToIcc_bot : (birationalToIcc ⊥ : ℝ) = -1 := by rfl

/-- Value of `EReal.birationalToIcc` at `⊤`. -/
@[simp, grind =]
theorem coe_birationalToIcc_top : (birationalToIcc ⊤ : ℝ) = 1 := by rfl

/-- Value of `EReal.birationalToIcc` at `(x : EReal)`. -/
@[simp, grind =]
theorem coe_birationalToIcc_coe (x : ℝ) : (birationalToIcc (x : EReal) : ℝ) = x / (1 + |x|) := by
  rfl

/-- Value of `EReal.birationalToIcc` at `0`. -/
@[simp, grind =]
theorem coe_birationalToIcc_zero : (birationalToIcc 0 : ℝ) = 0 := by
  rw [← EReal.coe_zero, coe_birationalToIcc_coe]
  simp

/-- Explicit inverse birational map `Set.Icc (-1 : ℝ) 1 → EReal` sending `-1 ↦ ⊥`, `1 ↦ ⊤`, and
`y ∈ (-1, 1)` to `((y / (1 - |y|) : ℝ) : EReal)`. -/
noncomputable def birationalOfIcc (y : Icc (-1 : ℝ) 1) : EReal :=
  if (y : ℝ) = -1 then ⊥
  else if (y : ℝ) = 1 then ⊤
  else (((y : ℝ) / (1 - |(y : ℝ)|) : ℝ) : EReal)

/-- Definitional unfolding of `EReal.birationalOfIcc`. -/
theorem birationalOfIcc_def (y : Icc (-1 : ℝ) 1) :
    birationalOfIcc y =
      if (y : ℝ) = -1 then ⊥
      else if (y : ℝ) = 1 then ⊤
      else (((y : ℝ) / (1 - |(y : ℝ)|) : ℝ) : EReal) := by rfl

/-- Value of `EReal.birationalOfIcc` at `-1`. -/
@[simp, grind =]
theorem birationalOfIcc_neg_one (h : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    birationalOfIcc ⟨-1, h⟩ = ⊥ := by
  simp [birationalOfIcc_def]

/-- Value of `EReal.birationalOfIcc` at `1`. -/
@[simp, grind =]
theorem birationalOfIcc_one (h : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    birationalOfIcc ⟨1, h⟩ = ⊤ := by
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  simp [birationalOfIcc_def, hne]

/-- Value of `EReal.birationalOfIcc` on the open interval `(-1, 1)`. -/
theorem birationalOfIcc_of_mem_Ioo {y : Icc (-1 : ℝ) 1} (hy : (y : ℝ) ∈ Ioo (-1 : ℝ) 1) :
    birationalOfIcc y = (((y : ℝ) / (1 - |(y : ℝ)|) : ℝ) : EReal) := by
  rw [birationalOfIcc_def, ite_eq_right_iff.mpr fun h ↦ (hy.1.ne' h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hy.2.ne h).elim]

private lemma birationalOfIcc_birationalToIcc (z : EReal) :
    birationalOfIcc (birationalToIcc z) = z := by
  induction z using EReal.rec with
  | bot => exact birationalOfIcc_neg_one _
  | top => exact birationalOfIcc_one _
  | coe x =>
    have hlt := abs_lt.mp (abs_div_one_add_abs_lt_one x)
    rw [birationalOfIcc_of_mem_Ioo ⟨hlt.1, hlt.2⟩, coe_birationalToIcc_coe, EReal.coe_eq_coe_iff]
    have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
    have habs : 1 - |x / (1 + |x|)| = 1 / (1 + |x|) := by
      rw [abs_div, abs_of_pos hpos]
      field_simp
      ring
    rw [habs]
    field_simp

private lemma birationalToIcc_birationalOfIcc (y : Icc (-1 : ℝ) 1) :
    birationalToIcc (birationalOfIcc y) = y := by
  by_cases h1 : (y : ℝ) = -1
  · have hy : y = ⟨-1, by norm_num⟩ := Subtype.ext h1
    rw [hy, birationalOfIcc_neg_one]
    ext
    rfl
  by_cases h2 : (y : ℝ) = 1
  · have hy : y = ⟨1, by norm_num⟩ := Subtype.ext h2
    rw [hy, birationalOfIcc_one]
    ext
    rfl
  have hlt1 : -1 < (y : ℝ) := lt_of_le_of_ne y.property.1 (Ne.symm h1)
  have hlt2 : (y : ℝ) < 1 := lt_of_le_of_ne y.property.2 h2
  have habs_lt : |(y : ℝ)| < 1 := abs_lt.mpr ⟨hlt1, hlt2⟩
  have hden : (0 : ℝ) < 1 - |(y : ℝ)| := by linarith
  ext
  rw [birationalOfIcc_of_mem_Ioo ⟨hlt1, hlt2⟩, coe_birationalToIcc_coe]
  have hsum : 1 + |(y : ℝ) / (1 - |(y : ℝ)|)| = 1 / (1 - |(y : ℝ)|) := by
    rw [abs_div, abs_of_pos hden]
    field_simp
    ring
  rw [hsum]
  field_simp

private lemma strictMono_birationalToIcc : StrictMono birationalToIcc := by
  have hreal : StrictMono (fun x : ℝ ↦ x / (1 + |x|)) := by
    have hnonneg : ∀ {a b : ℝ}, 0 ≤ a → a < b → a / (1 + |a|) < b / (1 + |b|) := by
      intro a b ha hab
      have hb : 0 ≤ b := ha.trans hab.le
      rw [abs_of_nonneg ha, abs_of_nonneg hb, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    intro a b hab
    rcases lt_or_ge a 0 with ha | ha
    · rcases le_or_gt 0 b with hb | hb
      · have hpa : 0 < 1 + |a| := by linarith [abs_nonneg a]
        have hpb : 0 < 1 + |b| := by linarith [abs_nonneg b]
        have h1 : a / (1 + |a|) < 0 := div_neg_of_neg_of_pos ha hpa
        have h2 : (0 : ℝ) ≤ b / (1 + |b|) := _root_.div_nonneg hb hpb.le
        exact h1.trans_le h2
      · have hneg : 0 ≤ -b := by linarith
        have hlt : -b < -a := by linarith
        simpa [abs_neg, neg_div] using neg_lt_neg (hnonneg hneg hlt)
    · exact hnonneg ha hab
  intro z₁ z₂ hz
  rw [← Subtype.coe_lt_coe]
  induction z₁ using EReal.rec <;> induction z₂ using EReal.rec
  · exact (lt_irrefl _ hz).elim
  · rw [coe_birationalToIcc_bot, coe_birationalToIcc_coe]
    exact (abs_lt.mp (abs_div_one_add_abs_lt_one _)).1
  · rw [coe_birationalToIcc_bot, coe_birationalToIcc_top]
    norm_num
  · exact (not_lt_bot hz).elim
  · rw [coe_birationalToIcc_coe, coe_birationalToIcc_coe]
    exact hreal (EReal.coe_lt_coe_iff.mp hz)
  · rw [coe_birationalToIcc_coe, coe_birationalToIcc_top]
    exact (abs_lt.mp (abs_div_one_add_abs_lt_one _)).2
  · exact (not_top_lt hz).elim
  · exact (not_top_lt hz).elim
  · exact (lt_irrefl _ hz).elim

/-- Odd birational order isomorphism `EReal ≃o Set.Icc (-1 : ℝ) 1` given by `x ↦ x / (1 + |x|)` on
`ℝ`, `⊥ ↦ -1`, and `⊤ ↦ 1`, with inverse `y ↦ y / (1 - |y|)` on `(-1, 1)`. -/
noncomputable def birationalOrderIsoIcc : EReal ≃o Icc (-1 : ℝ) 1 where
  toFun := birationalToIcc
  invFun := birationalOfIcc
  left_inv := birationalOfIcc_birationalToIcc
  right_inv := birationalToIcc_birationalOfIcc
  map_rel_iff' := strictMono_birationalToIcc.le_iff_le

/-- Definitional relation between `EReal.birationalOrderIsoIcc` and `EReal.birationalToIcc`. -/
theorem birationalOrderIsoIcc_def (z : EReal) :
    birationalOrderIsoIcc z = birationalToIcc z := by rfl

/-- Value of `EReal.birationalOrderIsoIcc` at `⊥`. -/
@[simp, grind =]
theorem coe_birationalOrderIsoIcc_bot : (birationalOrderIsoIcc ⊥ : ℝ) = -1 := by rfl

/-- Value of `EReal.birationalOrderIsoIcc` at `⊤`. -/
@[simp, grind =]
theorem coe_birationalOrderIsoIcc_top : (birationalOrderIsoIcc ⊤ : ℝ) = 1 := by rfl

/-- Value of `EReal.birationalOrderIsoIcc` at `(x : EReal)`. -/
@[simp, grind =]
theorem coe_birationalOrderIsoIcc_coe (x : ℝ) :
    (birationalOrderIsoIcc (x : EReal) : ℝ) = x / (1 + |x|) := by rfl

/-- Value of `EReal.birationalOrderIsoIcc` at `0`. -/
@[simp, grind =]
theorem coe_birationalOrderIsoIcc_zero : (birationalOrderIsoIcc 0 : ℝ) = 0 :=
  coe_birationalToIcc_zero

/-- Value of `EReal.birationalOrderIsoIcc.symm` at `-1`. -/
@[simp, grind =]
theorem birationalOrderIsoIcc_symm_neg_one (h : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    birationalOrderIsoIcc.symm ⟨-1, h⟩ = ⊥ :=
  birationalOfIcc_neg_one h

/-- Value of `EReal.birationalOrderIsoIcc.symm` at `1`. -/
@[simp, grind =]
theorem birationalOrderIsoIcc_symm_one (h : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    birationalOrderIsoIcc.symm ⟨1, h⟩ = ⊤ :=
  birationalOfIcc_one h

/-- Explicit formula for `EReal.birationalOrderIsoIcc.symm` on `(-1, 1)`. -/
theorem birationalOrderIsoIcc_symm_of_mem_Ioo {y : Icc (-1 : ℝ) 1}
    (hy : (y : ℝ) ∈ Ioo (-1 : ℝ) 1) :
    birationalOrderIsoIcc.symm y = (((y : ℝ) / (1 - |(y : ℝ)|) : ℝ) : EReal) :=
  birationalOfIcc_of_mem_Ioo hy

/-- Odd birational homeomorphism `EReal ≃ₜ Set.Icc (-1 : ℝ) 1` induced by
`EReal.birationalOrderIsoIcc` between order topologies. -/
noncomputable def birationalHomeomorphIcc : EReal ≃ₜ Icc (-1 : ℝ) 1 :=
  birationalOrderIsoIcc.toHomeomorph

/-- Definitional relation between `EReal.birationalHomeomorphIcc` and
`EReal.birationalOrderIsoIcc`. -/
theorem birationalHomeomorphIcc_def :
    birationalHomeomorphIcc = birationalOrderIsoIcc.toHomeomorph := by rfl

/-- Value of `EReal.birationalHomeomorphIcc` at `⊥`. -/
@[simp, grind =]
theorem coe_birationalHomeomorphIcc_bot : (birationalHomeomorphIcc ⊥ : ℝ) = -1 := by rfl

/-- Value of `EReal.birationalHomeomorphIcc` at `⊤`. -/
@[simp, grind =]
theorem coe_birationalHomeomorphIcc_top : (birationalHomeomorphIcc ⊤ : ℝ) = 1 := by rfl

/-- Value of `EReal.birationalHomeomorphIcc` at `(x : EReal)`. -/
@[simp, grind =]
theorem coe_birationalHomeomorphIcc_coe (x : ℝ) :
    (birationalHomeomorphIcc (x : EReal) : ℝ) = x / (1 + |x|) := by rfl

/-- Value of `EReal.birationalHomeomorphIcc` at `0`. -/
@[simp, grind =]
theorem coe_birationalHomeomorphIcc_zero : (birationalHomeomorphIcc 0 : ℝ) = 0 :=
  coe_birationalToIcc_zero

/-- Value of `EReal.birationalHomeomorphIcc.symm` at `-1`. -/
@[simp, grind =]
theorem birationalHomeomorphIcc_symm_neg_one (h : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    birationalHomeomorphIcc.symm ⟨-1, h⟩ = ⊥ :=
  birationalOfIcc_neg_one h

/-- Value of `EReal.birationalHomeomorphIcc.symm` at `1`. -/
@[simp, grind =]
theorem birationalHomeomorphIcc_symm_one (h : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    birationalHomeomorphIcc.symm ⟨1, h⟩ = ⊤ :=
  birationalOfIcc_one h

/-- Explicit formula for `EReal.birationalHomeomorphIcc.symm` on `(-1, 1)`. -/
theorem birationalHomeomorphIcc_symm_of_mem_Ioo {y : Icc (-1 : ℝ) 1}
    (hy : (y : ℝ) ∈ Ioo (-1 : ℝ) 1) :
    birationalHomeomorphIcc.symm y = (((y : ℝ) / (1 - |(y : ℝ)|) : ℝ) : EReal) :=
  birationalOfIcc_of_mem_Ioo hy

/-- Oddness of `EReal.birationalHomeomorphIcc`: `β(-z) = -β(z)` for every `z : EReal`. -/
@[simp, grind =]
theorem birationalHomeomorphIcc_neg (z : EReal) :
    (birationalHomeomorphIcc (-z) : ℝ) = -(birationalHomeomorphIcc z : ℝ) := by
  induction z using EReal.rec with
  | bot => simp
  | top => simp
  | coe x =>
    rw [← EReal.coe_neg, coe_birationalHomeomorphIcc_coe, coe_birationalHomeomorphIcc_coe,
      abs_neg, neg_div]

/-- The birational homeomorphism maps `Set.Ici (0 : EReal) = [0, ∞]` onto `Set.Icc (0 : ℝ) 1`. -/
theorem image_coe_birationalHomeomorphIcc_Ici_zero :
    (Subtype.val ∘ birationalHomeomorphIcc) '' Ici (0 : EReal) = Icc (0 : ℝ) 1 := by
  ext r
  simp only [mem_image, Function.comp_apply, mem_Ici, mem_Icc]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h0 : (0 : ℝ) ≤ (birationalHomeomorphIcc z : ℝ) := by
      rw [← coe_birationalHomeomorphIcc_zero]
      exact Subtype.coe_le_coe.mpr (birationalOrderIsoIcc.monotone hz)
    exact ⟨h0, (birationalHomeomorphIcc z).property.2⟩
  · rintro ⟨hr0, hr1⟩
    let y : Icc (-1 : ℝ) 1 := ⟨r, by linarith, hr1⟩
    refine ⟨birationalHomeomorphIcc.symm y, ?_, ?_⟩
    · have hy0 : birationalOrderIsoIcc 0 ≤ y := by
        rw [← Subtype.coe_le_coe]
        simpa using hr0
      simpa [birationalHomeomorphIcc_def] using birationalOrderIsoIcc.symm.monotone hy0
    · rw [birationalHomeomorphIcc.apply_symm_apply]

/-- The birational homeomorphism maps the embedded copy `Set.range ((↑) : ℝ≥0∞ → EReal)` onto
`Set.Icc (0 : ℝ) 1`. -/
theorem image_coe_birationalHomeomorphIcc_range_ennreal :
    (Subtype.val ∘ birationalHomeomorphIcc) '' range ((↑) : ℝ≥0∞ → EReal) = Icc (0 : ℝ) 1 := by
  rw [EReal.range_coe_ennreal, image_coe_birationalHomeomorphIcc_Ici_zero]

/-- `EReal` in its order topology is a Polish space via `EReal.birationalHomeomorphIcc`. -/
theorem polishSpace_ereal : PolishSpace EReal :=
  have : PolishSpace (Icc (-1 : ℝ) 1) := isClosed_Icc.polishSpace
  birationalHomeomorphIcc.isClosedEmbedding.polishSpace

/-- Finite-sum `liminf` superadditivity on `EReal` along an arbitrary filter `l` (under Mathlib's
convention `⊥ + ⊤ = ⊤ + ⊥ = ⊥`). -/
theorem sum_liminf_le_liminf_sum {ι κ : Type*} {l : Filter ι} (S : Finset κ)
    (u : κ → ι → EReal) :
    ∑ s ∈ S, Filter.liminf (u s) l ≤ Filter.liminf (fun i ↦ ∑ s ∈ S, u s i) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s₀ S hs₀ ih =>
    simp only [Finset.sum_insert hs₀]
    exact (add_le_add le_rfl ih).trans EReal.le_liminf_add

/-- Guarded finite-sum `limsup` subadditivity on `EReal` along an arbitrary filter `l`: whenever
either `Filter.limsup (u s) l ≠ ⊥` for all `s ∈ S` or `Filter.limsup (u s) l ≠ ⊤` for all `s ∈ S`
(excluding indeterminate `⊥ + ⊤` summand pairs), the upper limit of the finite sum is at most the
finite sum of the upper limits. -/
theorem limsup_finset_sum_le {ι κ : Type*} {l : Filter ι} (S : Finset κ) (u : κ → ι → EReal)
    (h : (∀ s ∈ S, Filter.limsup (u s) l ≠ ⊥) ∨ (∀ s ∈ S, Filter.limsup (u s) l ≠ ⊤)) :
    Filter.limsup (fun i ↦ ∑ s ∈ S, u s i) l ≤ ∑ s ∈ S, Filter.limsup (u s) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  classical
  rcases h with hbot | htop
  · induction S using Finset.induction_on with
    | empty => simp
    | insert s₀ S hs₀ ih =>
      have hs₀_bot : Filter.limsup (u s₀) l ≠ ⊥ := hbot s₀ (Finset.mem_insert_self s₀ S)
      have hS_bot : ∀ s ∈ S, Filter.limsup (u s) l ≠ ⊥ :=
        fun s hs ↦ hbot s (Finset.mem_insert_of_mem hs)
      have hsum_bot : ∑ s ∈ S, Filter.limsup (u s) l ≠ ⊥ :=
        Finset.sum_induction _ (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩)
          EReal.zero_ne_bot hS_bot
      have ih' := ih hS_bot
      simp only [Finset.sum_insert hs₀]
      rcases eq_or_ne (Filter.limsup (u s₀) l) ⊤ with hs₀_top | hs₀_top
      · rw [hs₀_top, EReal.top_add_of_ne_bot hsum_bot]
        exact le_top
      rcases eq_or_ne (∑ s ∈ S, Filter.limsup (u s) l) ⊤ with hsum_top | hsum_top
      · rw [hsum_top, EReal.add_top_of_ne_bot hs₀_bot]
        exact le_top
      have hsub_top : Filter.limsup (fun i ↦ ∑ s ∈ S, u s i) l ≠ ⊤ :=
        (ih'.trans_lt hsum_top.lt_top).ne
      exact (EReal.limsup_add_le (.inl hs₀_bot) (.inl hs₀_top)).trans (add_le_add le_rfl ih')
  · induction S using Finset.induction_on with
    | empty => simp
    | insert s₀ S hs₀ ih =>
      have hs₀_top : Filter.limsup (u s₀) l ≠ ⊤ := htop s₀ (Finset.mem_insert_self s₀ S)
      have hS_top : ∀ s ∈ S, Filter.limsup (u s) l ≠ ⊤ :=
        fun s hs ↦ htop s (Finset.mem_insert_of_mem hs)
      have hsum_top : ∑ s ∈ S, Filter.limsup (u s) l ≠ ⊤ :=
        Finset.sum_induction _ (· ≠ ⊤) (fun _ _ ↦ EReal.add_ne_top) EReal.zero_ne_top hS_top
      have ih' := ih hS_top
      have hsub_top : Filter.limsup (fun i ↦ ∑ s ∈ S, u s i) l ≠ ⊤ :=
        (ih'.trans_lt hsum_top.lt_top).ne
      simp only [Finset.sum_insert hs₀]
      exact (EReal.limsup_add_le (.inr hsub_top) (.inl hs₀_top)).trans (add_le_add le_rfl ih')

end EReal

/-! ### Extended Nonnegative Reals: Filter-Free `limsup` Subadditivity & Lipschitz Regularization -/

namespace ENNReal

open scoped ENNReal NNReal

/-- Filter-free finite-sum `limsup` subadditivity on `ℝ≥0∞`: for any filter `l` (with no
`CountableInterFilter` hypothesis) and finite family `u : κ → ι → ℝ≥0∞`, the upper limit of the
finite sum is at most the finite sum of the upper limits. -/
theorem limsup_finset_sum_le {ι κ : Type*} {l : Filter ι} (S : Finset κ) (u : κ → ι → ℝ≥0∞) :
    Filter.limsup (fun i ↦ ∑ s ∈ S, u s i) l ≤ ∑ s ∈ S, Filter.limsup (u s) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s₀ S hs₀ ih =>
    simp only [Finset.sum_insert hs₀]
    exact (ENNReal.limsup_add_le (u s₀) (fun i ↦ ∑ s ∈ S, u s i)).trans (add_le_add le_rfl ih)

/-- Concrete strict-inequality witness for `limsup` subadditivity along `Filter.atTop` on `ℕ`: the
two alternating `0`/`1`-valued sequences sum to the constant `1`, so `limsup (u + v) = 1 < 2 =
limsup u + limsup v`. -/
theorem limsup_add_lt_add_limsup_even_odd :
    Filter.limsup (fun n : ℕ ↦ (if Even n then (1 : ℝ≥0∞) else 0) +
      (if Even n then (0 : ℝ≥0∞) else 1)) atTop <
      Filter.limsup (fun n : ℕ ↦ if Even n then (1 : ℝ≥0∞) else 0) atTop +
        Filter.limsup (fun n : ℕ ↦ if Even n then (0 : ℝ≥0∞) else 1) atTop := by
  have hsum : (fun n : ℕ ↦ (if Even n then (1 : ℝ≥0∞) else 0) +
      (if Even n then (0 : ℝ≥0∞) else 1)) = fun _ ↦ 1 := by
    ext n
    by_cases hn : Even n <;> simp [hn]
  have h1 : Filter.limsup (fun n : ℕ ↦ if Even n then (1 : ℝ≥0∞) else 0) atTop = 1 := by
    refine le_antisymm ?_ ?_
    · refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      by_cases hn : Even n <;> simp [hn]
    · refine le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ⟨2 * N, by omega, by simp⟩)
  have h2 : Filter.limsup (fun n : ℕ ↦ if Even n then (0 : ℝ≥0∞) else 1) atTop = 1 := by
    refine le_antisymm ?_ ?_
    · refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      by_cases hn : Even n <;> simp [hn]
    · refine le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ⟨2 * N + 1, by omega, ?_⟩)
      have hodd : ¬Even (2 * N + 1) := by simp
      simp [hodd]
  rw [hsum, limsup_const, h1, h2]
  norm_num

section LipschitzEnvelope

variable {X : Type*} [PseudoEMetricSpace X]

/-- The infimal `k`-Lipschitz envelope (Pasch–Hausdorff regularization) of `f : X → ℝ≥0∞` on an
extended pseudometric space `(X, edist)` at slope `k : ℝ≥0`:
`M_k f(x) := ⨅ y : X, (f y + k * edist x y)`. -/
noncomputable def infLipschitzEnvelope (k : ℝ≥0) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨅ y : X, (f y + (k : ℝ≥0∞) * edist x y)

/-- Definitional unfolding of `ENNReal.infLipschitzEnvelope`. -/
theorem infLipschitzEnvelope_def (k : ℝ≥0) (f : X → ℝ≥0∞) (x : X) :
    infLipschitzEnvelope k f x = ⨅ y : X, (f y + (k : ℝ≥0∞) * edist x y) := by rfl

/-- Competitor upper bound `M_k f(x) ≤ f(y) + k * edist x y` for every `y : X`. -/
theorem infLipschitzEnvelope_le_add_mul_edist (k : ℝ≥0) (f : X → ℝ≥0∞) (x y : X) :
    infLipschitzEnvelope k f x ≤ f y + (k : ℝ≥0∞) * edist x y :=
  iInf_le (fun z ↦ f z + (k : ℝ≥0∞) * edist x z) y

/-- Universal lower-bound characterization of `ENNReal.infLipschitzEnvelope`. -/
theorem le_infLipschitzEnvelope_iff {k : ℝ≥0} {f : X → ℝ≥0∞} {x : X} {c : ℝ≥0∞} :
    c ≤ infLipschitzEnvelope k f x ↔ ∀ y : X, c ≤ f y + (k : ℝ≥0∞) * edist x y :=
  le_iInf_iff

/-- Taking `y = x` shows `M_k f(x) ≤ f(x)` at every point `x : X`. -/
theorem infLipschitzEnvelope_le_self (k : ℝ≥0) (f : X → ℝ≥0∞) (x : X) :
    infLipschitzEnvelope k f x ≤ f x := by
  simpa using infLipschitzEnvelope_le_add_mul_edist k f x x

/-- At slope `k = 0`, `M_0 f(x)` equals the global infimum `⨅ y, f y`. -/
@[simp, grind =]
theorem infLipschitzEnvelope_zero (f : X → ℝ≥0∞) (x : X) :
    infLipschitzEnvelope 0 f x = ⨅ y : X, f y := by
  simp [infLipschitzEnvelope_def]

/-- The `k`-Lipschitz envelope of a constant function `fun _ ↦ c` equals `c`. -/
@[simp]
theorem infLipschitzEnvelope_const (k : ℝ≥0) (c : ℝ≥0∞) (x : X) :
    infLipschitzEnvelope k (fun _ : X ↦ c) x = c := by
  refine le_antisymm (infLipschitzEnvelope_le_self k _ x) ?_
  rw [le_infLipschitzEnvelope_iff]
  exact fun _ ↦ le_self_add

/-- Monotonicity of `M_k f(x)` with respect to the slope `k ≤ k'`. -/
theorem infLipschitzEnvelope_mono_slope {k k' : ℝ≥0} (hk : k ≤ k') (f : X → ℝ≥0∞) (x : X) :
    infLipschitzEnvelope k f x ≤ infLipschitzEnvelope k' f x :=
  iInf_mono fun _ ↦
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr hk) zero_le)

/-- Monotonicity of `M_k f(x)` with respect to the function `f ≤ g`. -/
theorem infLipschitzEnvelope_mono_fun {f g : X → ℝ≥0∞} (hfg : f ≤ g) (k : ℝ≥0) (x : X) :
    infLipschitzEnvelope k f x ≤ infLipschitzEnvelope k g x :=
  iInf_mono fun y ↦ add_le_add (hfg y) le_rfl

/-- `k`-Lipschitz subadditivity of `ENNReal.infLipschitzEnvelope`:
`M_k f(x) ≤ M_k f(z) + k * edist x z` for all `x, z : X`. -/
theorem infLipschitzEnvelope_le_add_edist (k : ℝ≥0) (f : X → ℝ≥0∞) (x z : X) :
    infLipschitzEnvelope k f x ≤ infLipschitzEnvelope k f z + (k : ℝ≥0∞) * edist x z := by
  rw [infLipschitzEnvelope_def k f z, ENNReal.iInf_add]
  refine le_iInf fun y ↦ ?_
  calc
    infLipschitzEnvelope k f x ≤ f y + (k : ℝ≥0∞) * edist x y :=
      infLipschitzEnvelope_le_add_mul_edist k f x y
    _ ≤ f y + (k : ℝ≥0∞) * (edist x z + edist z y) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (edist_triangle x z y) zero_le)
    _ = f y + (k : ℝ≥0∞) * edist z y + (k : ℝ≥0∞) * edist x z := by
      rw [mul_add, add_assoc]
      ac_rfl

/-- Lower semicontinuity of the infimal `k`-Lipschitz envelope `M_k f` on any extended pseudometric
space `X`. -/
theorem lowerSemicontinuous_infLipschitzEnvelope (k : ℝ≥0) (f : X → ℝ≥0∞) :
    LowerSemicontinuous (infLipschitzEnvelope k f) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hconst : infLipschitzEnvelope 0 f = fun _ : X ↦ ⨅ y : X, f y := by
      ext x
      exact infLipschitzEnvelope_zero f x
    rw [hconst]
    exact continuous_const.lowerSemicontinuous
  · intro x₀ a ha
    obtain ⟨b, hab, hbx₀⟩ := exists_between ha
    have ha_top : a ≠ ∞ := (hab.trans_le le_top).ne
    have hba_pos : 0 < b - a := tsub_pos_of_lt hab
    have hk_pos : (0 : ℝ≥0∞) < (k : ℝ≥0∞) := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk0)
    have hk_top : (k : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    set δ : ℝ≥0∞ := (b - a) / (k : ℝ≥0∞)
    have hδ_pos : 0 < δ := ENNReal.div_pos hba_pos.ne' hk_top
    filter_upwards [EMetric.mem_nhds_iff.mpr ⟨δ, hδ_pos, Subset.rfl⟩] with x hx
    rw [Metric.mem_eball] at hx
    have hmul_lt : (k : ℝ≥0∞) * edist x₀ x < b - a := by
      rw [edist_comm, mul_comm]
      calc
        edist x x₀ * (k : ℝ≥0∞) < δ * (k : ℝ≥0∞) :=
          ENNReal.mul_lt_mul_left hk_pos.ne' hk_top hx
        _ = (k : ℝ≥0∞) * δ := mul_comm _ _
        _ = b - a := ENNReal.mul_div_cancel hk_pos.ne' hk_top
    by_contra hnot
    rw [not_lt] at hnot
    have hle : b ≤ a + (k : ℝ≥0∞) * edist x₀ x :=
      calc
        b ≤ infLipschitzEnvelope k f x₀ := hbx₀.le
        _ ≤ infLipschitzEnvelope k f x + (k : ℝ≥0∞) * edist x₀ x :=
          infLipschitzEnvelope_le_add_edist k f x₀ x
        _ ≤ a + (k : ℝ≥0∞) * edist x₀ x := add_le_add hnot le_rfl
    have hlt : a + (k : ℝ≥0∞) * edist x₀ x < b :=
      calc
        a + (k : ℝ≥0∞) * edist x₀ x < a + (b - a) :=
          ENNReal.add_lt_add_left ha_top hmul_lt
        _ = b := add_tsub_cancel_of_le hab.le
    exact hlt.not_ge hle

/-- **Hausdorff–Baier Lipschitz regularization theorem**: on any extended pseudometric space `X`,
a function `f : X → ℝ≥0∞` is lower semicontinuous if and only if
`⨆ n : ℕ, infLipschitzEnvelope (n : ℝ≥0) f x = f x` for every `x : X`. -/
theorem lowerSemicontinuous_iff_iSup_infLipschitzEnvelope {f : X → ℝ≥0∞} :
    LowerSemicontinuous f ↔ ∀ x : X, (⨆ n : ℕ, infLipschitzEnvelope (n : ℝ≥0) f x) = f x := by
  constructor
  · intro hf x
    refine le_antisymm (iSup_le fun n ↦ infLipschitzEnvelope_le_self (n : ℝ≥0) f x) ?_
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    have ha_top : a ≠ ∞ := (ha.trans_le le_top).ne
    obtain ⟨ε, hε_pos, hball⟩ := EMetric.mem_nhds_iff.mp (hf x a ha)
    set δ : ℝ≥0∞ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε_pos zero_lt_one
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hδ_pos.ne' ha_top
    refine le_iSup_of_le n ?_
    rw [le_infLipschitzEnvelope_iff]
    intro y
    rcases lt_or_ge (edist x y) δ with hlt | hge
    · have hy_eball : y ∈ Metric.eball x ε := by
        rw [Metric.mem_eball, edist_comm]
        exact hlt.trans_le (min_le_left ε 1)
      exact (hball hy_eball).le.trans le_self_add
    · calc
        a ≤ (n : ℝ≥0∞) * δ := hn.le
        _ ≤ (n : ℝ≥0∞) * edist x y := mul_le_mul_of_nonneg_left hge zero_le
        _ = ((n : ℝ≥0) : ℝ≥0∞) * edist x y := by simp
        _ ≤ f y + ((n : ℝ≥0) : ℝ≥0∞) * edist x y := le_add_self
  · intro h
    have hfun : f = fun x ↦ ⨆ n : ℕ, infLipschitzEnvelope (n : ℝ≥0) f x :=
      funext fun x ↦ (h x).symm
    rw [hfun]
    exact lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_infLipschitzEnvelope (n : ℝ≥0) f

end LipschitzEnvelope

/-- Positive witness for `ENNReal.lowerSemicontinuous_iff_iSup_infLipschitzEnvelope` on `ℝ`: the
`{0, 1}`-indicator of the open half-line `(0, ∞)` is lower semicontinuous and equals the pointwise
supremum of its integer-slope Lipschitz envelopes everywhere on `ℝ`. -/
theorem lowerSemicontinuous_indicator_Ioi_zero :
    LowerSemicontinuous ((Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℝ≥0∞)) ∧
      ∀ x : ℝ, (⨆ n : ℕ, infLipschitzEnvelope (n : ℝ≥0)
        ((Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℝ≥0∞)) x) =
          (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
  have hlsc : LowerSemicontinuous ((Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    isOpen_Ioi.lowerSemicontinuous_indicator zero_le_one
  exact ⟨hlsc, lowerSemicontinuous_iff_iSup_infLipschitzEnvelope.mp hlsc⟩

/-- At the boundary point `0 : ℝ`, every `k`-Lipschitz envelope of the `{0, 1}`-indicator of the
closed half-line `[0, ∞)` vanishes (`M_k 1_{[0, ∞)}(0) = 0`), because competitors `y = -1/m < 0`
lie arbitrarily close to `0` with value `0`. -/
theorem infLipschitzEnvelope_indicator_Ici_zero (k : ℝ≥0) :
    infLipschitzEnvelope k ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ≥0∞)) (0 : ℝ) = 0 := by
  by_contra hne
  obtain ⟨m, hm_pos, hm⟩ := ENNReal.exists_nat_pos_inv_mul_lt (a := (k : ℝ≥0∞))
    ENNReal.coe_ne_top hne
  set y : ℝ := -((m : ℝ)⁻¹)
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hy_notMem : y ∉ Ici (0 : ℝ) :=
    not_le.mpr (neg_neg_of_pos (inv_pos.mpr hm_cast_pos))
  have hed : edist (0 : ℝ) y = ((m : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [edist_dist, Real.dist_eq, zero_sub, neg_neg, abs_of_pos (inv_pos.mpr hm_cast_pos),
      ENNReal.ofReal_inv_of_pos hm_cast_pos, ENNReal.ofReal_natCast]
  have hbound : infLipschitzEnvelope k ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ≥0∞)) 0 ≤
      ((m : ℕ) : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞) :=
    calc
      infLipschitzEnvelope k ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ≥0∞)) 0 ≤
          (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y + (k : ℝ≥0∞) * edist (0 : ℝ) y :=
        infLipschitzEnvelope_le_add_mul_edist k _ 0 y
      _ = (k : ℝ≥0∞) * ((m : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [indicator_of_notMem hy_notMem, zero_add, hed]
      _ = ((m : ℕ) : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞) := mul_comm _ _
  exact hm.not_ge hbound

/-- Negative witness for `ENNReal.lowerSemicontinuous_iff_iSup_infLipschitzEnvelope` on `ℝ`: the
`{0, 1}`-indicator of the closed half-line `[0, ∞)` is not lower semicontinuous, and at `x = 0`
the supremum of its integer-slope Lipschitz envelopes is `0 ≠ 1`. -/
theorem not_lowerSemicontinuous_indicator_Ici_zero :
    ¬LowerSemicontinuous ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ≥0∞)) ∧
      (⨆ n : ℕ, infLipschitzEnvelope (n : ℝ≥0)
        ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ≥0∞)) (0 : ℝ)) = 0 ∧
      (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (0 : ℝ) = 1 := by
  have hiSup : (⨆ n : ℕ, infLipschitzEnvelope (n : ℝ≥0)
      ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ≥0∞)) (0 : ℝ)) = 0 := by
    simp [infLipschitzEnvelope_indicator_Ici_zero]
  have hval : (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (0 : ℝ) = 1 := by simp
  refine ⟨fun hlsc ↦ ?_, hiSup, hval⟩
  have heq := (lowerSemicontinuous_iff_iSup_infLipschitzEnvelope.mp hlsc) 0
  rw [hiSup, hval] at heq
  exact zero_ne_one heq

end ENNReal
