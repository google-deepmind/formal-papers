module

public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Berge's Marginal Semicontinuity, Continuity, and Maximum Theorems

This module develops the topological and variational theory of parametric marginal value functions
and extremizer correspondences after Berge (*Topological Spaces*, 1963) and Aliprantis--Border
(*Infinite Dimensional Analysis*, 3rd ed., 2006) on arbitrary topological spaces without separation
or metrizability hypotheses:

1. **Marginal value functions and extremizer correspondences**: `correspondenceSup`,
   `correspondenceInf`, `correspondenceArgmax`, and `correspondenceArgmin`, singleton evaluations,
   negation dualities, feasible-set monotonicity, Hausdorff-free fiberwise Weierstrass attainment
   and compactness, and the pseudometric Lipschitz diameter oscillation bound.
2. **Closed-graph and sublevel upper hemicontinuity into compact sets**: Wallace's generalized tube
   lemma on `s × K` yields `UpperHemicontinuousOn T s` whenever `T` maps `s` into a compact set `K`
   with closed restricted graph in `s × K`, and hence upper hemicontinuity of parametric sublevel
   correspondences `x ↦ {y ∈ K | g x y ≤ h x}`.
3. **Berge's marginal semicontinuity, continuity, and extremizer theorems**: directional marginal
   semicontinuity for `correspondenceSup` and `correspondenceInf`, two-sided marginal continuity
   (including constant compact-domain specializations), and upper hemicontinuity of
   `correspondenceArgmax` and `correspondenceArgmin`.
4. **Sharpness witnesses on `Set.Icc (0 : ℝ) 1`**: explicit nonempty compact convex-valued
   correspondences `bergeUpperWitness` and `bergeLowerWitness` showing that neither
   `LowerHemicontinuousAt` nor `UpperHemicontinuousAt` can be omitted.

## Main declarations

- `correspondenceSup`, `correspondenceInf`, `correspondenceArgmax`, `correspondenceArgmin`,
  `correspondenceInf_eq_neg_correspondenceSup`, `correspondenceSup_eq_neg_correspondenceInf`,
  `correspondenceArgmin_eq_correspondenceArgmax_neg`, `correspondenceSup_mono`,
  `correspondenceInf_anti`.
- `isCompact_correspondenceArgmax_of_upperSemicontinuousOn`,
  `nonempty_correspondenceArgmax_of_upperSemicontinuousOn`,
  `mem_correspondenceArgmax_iff_eq_correspondenceSup`,
  `isCompact_correspondenceArgmin_of_lowerSemicontinuousOn`,
  `nonempty_correspondenceArgmin_of_lowerSemicontinuousOn`,
  `mem_correspondenceArgmin_iff_eq_correspondenceInf`,
  `correspondenceSup_sub_correspondenceInf_le_mul_diam`.
- `upperHemicontinuousOn_of_isCompact_of_isClosed_graph`,
  `upperHemicontinuous_of_isCompact_of_isClosed_graph`,
  `upperHemicontinuousOn_sublevel_of_isCompact`,
  `upperHemicontinuousOn_sublevel_of_isCompact_of_continuousOn`.
- `upperSemicontinuousWithinAt_correspondenceSup`, `upperSemicontinuousOn_correspondenceSup`,
  `lowerSemicontinuousWithinAt_correspondenceSup`, `lowerSemicontinuousOn_correspondenceSup`,
  `lowerSemicontinuousOn_correspondenceSup_of_isCompact`,
  `lowerSemicontinuousWithinAt_correspondenceInf`, `lowerSemicontinuousOn_correspondenceInf`,
  `upperSemicontinuousWithinAt_correspondenceInf`, `upperSemicontinuousOn_correspondenceInf`,
  `upperSemicontinuousOn_correspondenceInf_of_isCompact`.
- `continuousWithinAt_correspondenceSup`, `continuousWithinAt_correspondenceInf`,
  `continuousOn_correspondenceSup`, `continuousOn_correspondenceInf`,
  `continuousOn_correspondenceSup_const`, `continuousOn_correspondenceInf_const`,
  `upperHemicontinuousWithinAt_correspondenceArgmax`, `upperHemicontinuousOn_correspondenceArgmax`,
  `upperHemicontinuousWithinAt_correspondenceArgmin`, `upperHemicontinuousOn_correspondenceArgmin`.
- `bergeUpperWitness`, `upperHemicontinuous_bergeUpperWitness`,
  `not_lowerSemicontinuousAt_correspondenceSup_bergeUpperWitness`,
  `bergeLowerWitness`, `lowerHemicontinuous_bergeLowerWitness`,
  `not_upperSemicontinuousAt_correspondenceSup_bergeLowerWitness`.

## References

* Jiguang Yu, *A Diagnostic Framework for Implementation Risk in Bilevel Decision Problems: The
  Ambiguity Premium and the Robustness--Efficiency Frontier*, arXiv:2605.16780 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped Pointwise

/-! ### 1. Parametric marginal value functions and extremizer correspondences -/

section MarginalDefs
variable {X Y : Type*}

/-- The **marginal supremum** (upper value function) `x ↦ sSup (f x '' T x)` of `f : X → Y → ℝ`
over a correspondence `T : X → Set Y`. -/
noncomputable def correspondenceSup (T : X → Set Y) (f : X → Y → ℝ) (x : X) : ℝ :=
  sSup (f x '' T x)

/-- The **marginal infimum** (lower value function) `x ↦ sInf (f x '' T x)` of `f : X → Y → ℝ`
over a correspondence `T : X → Set Y`. -/
noncomputable def correspondenceInf (T : X → Set Y) (f : X → Y → ℝ) (x : X) : ℝ :=
  sInf (f x '' T x)

/-- The **parametric maximizer correspondence** `x ↦ {y ∈ T x | IsMaxOn (f x) (T x) y}`. -/
def correspondenceArgmax (T : X → Set Y) (f : X → Y → ℝ) (x : X) : Set Y :=
  {y ∈ T x | IsMaxOn (f x) (T x) y}

/-- The **parametric minimizer correspondence** `x ↦ {y ∈ T x | IsMinOn (f x) (T x) y}`. -/
def correspondenceArgmin (T : X → Set Y) (f : X → Y → ℝ) (x : X) : Set Y :=
  {y ∈ T x | IsMinOn (f x) (T x) y}

/-- Definitional unfolding of `correspondenceSup`. -/
theorem correspondenceSup_def (T : X → Set Y) (f : X → Y → ℝ) (x : X) :
    correspondenceSup T f x = sSup (f x '' T x) := rfl

/-- Definitional unfolding of `correspondenceInf`. -/
theorem correspondenceInf_def (T : X → Set Y) (f : X → Y → ℝ) (x : X) :
    correspondenceInf T f x = sInf (f x '' T x) := rfl

/-- Definitional unfolding of `correspondenceArgmax`. -/
theorem correspondenceArgmax_def (T : X → Set Y) (f : X → Y → ℝ) (x : X) :
    correspondenceArgmax T f x = {y ∈ T x | IsMaxOn (f x) (T x) y} := rfl

/-- Definitional unfolding of `correspondenceArgmin`. -/
theorem correspondenceArgmin_def (T : X → Set Y) (f : X → Y → ℝ) (x : X) :
    correspondenceArgmin T f x = {y ∈ T x | IsMinOn (f x) (T x) y} := rfl

/-- Membership characterization for `correspondenceArgmax`. -/
@[simp, grind =]
theorem mem_correspondenceArgmax_iff {T : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y} :
    y ∈ correspondenceArgmax T f x ↔ y ∈ T x ∧ IsMaxOn (f x) (T x) y := Iff.rfl

/-- Membership characterization for `correspondenceArgmin`. -/
@[simp, grind =]
theorem mem_correspondenceArgmin_iff {T : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y} :
    y ∈ correspondenceArgmin T f x ↔ y ∈ T x ∧ IsMinOn (f x) (T x) y := Iff.rfl

/-- Every parametric maximizer at `x` belongs to the feasible fiber `T x`. -/
@[simp]
theorem correspondenceArgmax_subset (T : X → Set Y) (f : X → Y → ℝ) (x : X) :
    correspondenceArgmax T f x ⊆ T x := fun _ hy ↦ hy.1

/-- Every parametric minimizer at `x` belongs to the feasible fiber `T x`. -/
@[simp]
theorem correspondenceArgmin_subset (T : X → Set Y) (f : X → Y → ℝ) (x : X) :
    correspondenceArgmin T f x ⊆ T x := fun _ hy ↦ hy.1

/-- Evaluation of `correspondenceSup` along a singleton correspondence `x' ↦ {g x'}`. -/
@[simp]
theorem correspondenceSup_singleton (g : X → Y) (f : X → Y → ℝ) (x : X) :
    correspondenceSup (fun x' ↦ {g x'}) f x = f x (g x) := by
  simp only [correspondenceSup_def, image_singleton, csSup_singleton]

/-- Evaluation of `correspondenceInf` along a singleton correspondence `x' ↦ {g x'}`. -/
@[simp]
theorem correspondenceInf_singleton (g : X → Y) (f : X → Y → ℝ) (x : X) :
    correspondenceInf (fun x' ↦ {g x'}) f x = f x (g x) := by
  simp only [correspondenceInf_def, image_singleton, csInf_singleton]

/-- If `T x = {y}`, then `correspondenceSup T f x = f x y`. -/
theorem correspondenceSup_of_eq_singleton {T : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y}
    (hT : T x = {y}) : correspondenceSup T f x = f x y := by
  rw [correspondenceSup_def, hT, image_singleton, csSup_singleton]

/-- If `T x = {y}`, then `correspondenceInf T f x = f x y`. -/
theorem correspondenceInf_of_eq_singleton {T : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y}
    (hT : T x = {y}) : correspondenceInf T f x = f x y := by
  rw [correspondenceInf_def, hT, image_singleton, csInf_singleton]

/-- Evaluation of `correspondenceArgmax` along a singleton correspondence `x' ↦ {g x'}`. -/
@[simp]
theorem correspondenceArgmax_singleton (g : X → Y) (f : X → Y → ℝ) (x : X) :
    correspondenceArgmax (fun x' ↦ {g x'}) f x = {g x} := by
  ext y
  simp only [mem_correspondenceArgmax_iff, mem_singleton_iff, isMaxOn_iff]
  exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun _ hw ↦ by rw [hy, hw]⟩⟩

/-- Evaluation of `correspondenceArgmin` along a singleton correspondence `x' ↦ {g x'}`. -/
@[simp]
theorem correspondenceArgmin_singleton (g : X → Y) (f : X → Y → ℝ) (x : X) :
    correspondenceArgmin (fun x' ↦ {g x'}) f x = {g x} := by
  ext y
  simp only [mem_correspondenceArgmin_iff, mem_singleton_iff, isMinOn_iff]
  exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun _ hw ↦ by rw [hy, hw]⟩⟩

/-- Negation duality expressing `correspondenceInf` via `correspondenceSup` of `-f`. -/
theorem correspondenceInf_eq_neg_correspondenceSup (T : X → Set Y) (f : X → Y → ℝ) (x : X) :
    correspondenceInf T f x = -correspondenceSup T (fun x y ↦ -f x y) x := by
  rw [correspondenceInf_def, correspondenceSup_def, Real.sInf_def]
  have himg : (fun y ↦ -f x y) '' T x = -(f x '' T x) := by
    ext r
    simp only [mem_image, Set.mem_neg, neg_eq_iff_eq_neg]
  rw [himg]

/-- Negation duality expressing `correspondenceSup` via `correspondenceInf` of `-f`. -/
theorem correspondenceSup_eq_neg_correspondenceInf (T : X → Set Y) (f : X → Y → ℝ) (x : X) :
    correspondenceSup T f x = -correspondenceInf T (fun x y ↦ -f x y) x := by
  rw [correspondenceInf_eq_neg_correspondenceSup]
  simp only [neg_neg]

/-- Negation duality identifying `correspondenceArgmin T f` with `correspondenceArgmax T (-f)`. -/
theorem correspondenceArgmin_eq_correspondenceArgmax_neg (T : X → Set Y) (f : X → Y → ℝ) :
    correspondenceArgmin T f = correspondenceArgmax T (fun x y ↦ -f x y) := by
  ext x y
  simp only [mem_correspondenceArgmin_iff, mem_correspondenceArgmax_iff, isMaxOn_iff, isMinOn_iff,
    neg_le_neg_iff]

/-- Pointwise negation duality between `correspondenceArgmin` and `correspondenceArgmax`. -/
theorem correspondenceArgmin_apply_eq_correspondenceArgmax_neg
    (T : X → Set Y) (f : X → Y → ℝ) (x : X) :
    correspondenceArgmin T f x = correspondenceArgmax T (fun x y ↦ -f x y) x :=
  congr_fun (correspondenceArgmin_eq_correspondenceArgmax_neg T f) x

/-- Negation duality identifying `correspondenceArgmax T f` with `correspondenceArgmin T (-f)`. -/
theorem correspondenceArgmax_eq_correspondenceArgmin_neg (T : X → Set Y) (f : X → Y → ℝ) :
    correspondenceArgmax T f = correspondenceArgmin T (fun x y ↦ -f x y) := by
  rw [correspondenceArgmin_eq_correspondenceArgmax_neg]
  simp only [neg_neg]

/-- Monotonicity of `correspondenceSup` under `T₁ x ⊆ T₂ x` when `T₁ x` is nonempty and
`f x '' T₂ x` is bounded above. -/
theorem correspondenceSup_mono {T₁ T₂ : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hsub : T₁ x ⊆ T₂ x) (hne : (T₁ x).Nonempty) (hbdd : BddAbove (f x '' T₂ x)) :
    correspondenceSup T₁ f x ≤ correspondenceSup T₂ f x :=
  csSup_le_csSup hbdd (hne.image (f x)) (image_mono hsub)

/-- Antitonicity of `correspondenceInf` under `T₁ x ⊆ T₂ x` when `T₁ x` is nonempty and
`f x '' T₂ x` is bounded below. -/
theorem correspondenceInf_anti {T₁ T₂ : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hsub : T₁ x ⊆ T₂ x) (hne : (T₁ x).Nonempty) (hbdd : BddBelow (f x '' T₂ x)) :
    correspondenceInf T₂ f x ≤ correspondenceInf T₁ f x :=
  csInf_le_csInf hbdd (hne.image (f x)) (image_mono hsub)

/-- On any nonempty fiber `T x` with `f x '' T x` bounded below and above,
`correspondenceInf T f x ≤ correspondenceSup T f x`. -/
theorem correspondenceInf_le_correspondenceSup_of_bdd {T : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hne : (T x).Nonempty) (hbddB : BddBelow (f x '' T x)) (hbddA : BddAbove (f x '' T x)) :
    correspondenceInf T f x ≤ correspondenceSup T f x := by
  obtain ⟨y, hy⟩ := hne
  exact (csInf_le hbddB (mem_image_of_mem (f x) hy)).trans
    (le_csSup hbddA (mem_image_of_mem (f x) hy))

private lemma bddAbove_neg_image_iff {T : X → Set Y} {f : X → Y → ℝ} {x : X} :
    BddAbove ((fun y ↦ -f x y) '' T x) ↔ BddBelow (f x '' T x) := by
  constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨-M, ?_⟩ <;> rintro _ ⟨y, hy, rfl⟩
  · exact neg_le.mp (hM (mem_image_of_mem _ hy))
  · exact neg_le_neg (hM (mem_image_of_mem _ hy))

end MarginalDefs

section FiberwiseAttainment
variable {X Y : Type*} [TopologicalSpace Y] {T : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y}

/-- Without separation axioms on `Y`, if `T x` is compact and `f x` is upper semicontinuous on
`T x`, then `correspondenceArgmax T f x` is compact in `Y`. -/
theorem isCompact_correspondenceArgmax_of_upperSemicontinuousOn
    (hK : IsCompact (T x)) (hf : UpperSemicontinuousOn (f x) (T x)) :
    IsCompact (correspondenceArgmax T f x) := by
  have hKc : CompactSpace (T x) := isCompact_iff_compactSpace.mp hK
  have hg : UpperSemicontinuous ((T x).domRestrict (f x)) :=
    upperSemicontinuous_restrict_iff.mpr hf
  have hclosed : IsClosed {q : T x | ∀ w : T x, (T x).domRestrict (f x) w ≤
      (T x).domRestrict (f x) q} := by
    have hEq : {q : T x | ∀ w : T x, (T x).domRestrict (f x) w ≤ (T x).domRestrict (f x) q} =
        ⋂ w : T x, (T x).domRestrict (f x) ⁻¹' Ici ((T x).domRestrict (f x) w) := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ici]
    rw [hEq]
    exact isClosed_iInter fun w ↦ hg.isClosed_preimage ((T x).domRestrict (f x) w)
  have himg : Subtype.val '' {q : T x | ∀ w : T x, (T x).domRestrict (f x) w ≤
      (T x).domRestrict (f x) q} = correspondenceArgmax T f x := by
    ext z
    constructor
    · rintro ⟨⟨y', hy'T⟩, hy'max, rfl⟩
      exact ⟨hy'T, isMaxOn_iff.mpr fun w hwT ↦ hy'max ⟨w, hwT⟩⟩
    · rintro ⟨hyT, hymax⟩
      exact ⟨⟨z, hyT⟩, fun w ↦ isMaxOn_iff.mp hymax w.val w.property, rfl⟩
  rw [← himg]
  exact hclosed.isCompact.image continuous_subtypeVal

/-- Specialization of `isCompact_correspondenceArgmax_of_upperSemicontinuousOn` for `ContinuousOn`.
-/
theorem isCompact_correspondenceArgmax_of_continuousOn
    (hK : IsCompact (T x)) (hf : ContinuousOn (f x) (T x)) :
    IsCompact (correspondenceArgmax T f x) :=
  isCompact_correspondenceArgmax_of_upperSemicontinuousOn hK hf.upperSemicontinuousOn

/-- If `T x` is compact and `f x` is upper semicontinuous on `T x`, every `y ∈ T x` satisfies
`f x y ≤ correspondenceSup T f x`. -/
theorem le_correspondenceSup_of_upperSemicontinuousOn
    (hK : IsCompact (T x)) (hf : UpperSemicontinuousOn (f x) (T x)) (hy : y ∈ T x) :
    f x y ≤ correspondenceSup T f x :=
  le_csSup (hf.bddAbove_of_isCompact hK) (mem_image_of_mem (f x) hy)

/-- Specialization of `le_correspondenceSup_of_upperSemicontinuousOn` for `ContinuousOn`. -/
theorem le_correspondenceSup_of_continuousOn
    (hK : IsCompact (T x)) (hf : ContinuousOn (f x) (T x)) (hy : y ∈ T x) :
    f x y ≤ correspondenceSup T f x :=
  le_correspondenceSup_of_upperSemicontinuousOn hK hf.upperSemicontinuousOn hy

/-- If `T x` is compact and nonempty and `f x` is upper semicontinuous on `T x`, then
`correspondenceArgmax T f x` is nonempty. -/
theorem nonempty_correspondenceArgmax_of_upperSemicontinuousOn
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : UpperSemicontinuousOn (f x) (T x)) :
    (correspondenceArgmax T f x).Nonempty :=
  hf.exists_isMaxOn hne hK

/-- Specialization of `nonempty_correspondenceArgmax_of_upperSemicontinuousOn` for `ContinuousOn`.
-/
theorem nonempty_correspondenceArgmax_of_continuousOn
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : ContinuousOn (f x) (T x)) :
    (correspondenceArgmax T f x).Nonempty :=
  nonempty_correspondenceArgmax_of_upperSemicontinuousOn hK hne hf.upperSemicontinuousOn

/-- On a compact nonempty fiber `T x` where `f x` is upper semicontinuous,
`y ∈ correspondenceArgmax T f x ↔ y ∈ T x ∧ f x y = correspondenceSup T f x`. -/
theorem mem_correspondenceArgmax_iff_eq_correspondenceSup
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : UpperSemicontinuousOn (f x) (T x)) :
    y ∈ correspondenceArgmax T f x ↔ y ∈ T x ∧ f x y = correspondenceSup T f x := by
  refine ⟨fun ⟨hy, hmax⟩ ↦ ⟨hy, le_antisymm
    (le_correspondenceSup_of_upperSemicontinuousOn hK hf hy) ?_⟩, fun ⟨hy, heq⟩ ↦ ⟨hy, ?_⟩⟩
  · rw [correspondenceSup_def]
    refine csSup_le (hne.image (f x)) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact isMaxOn_iff.mp hmax w hw
  · refine isMaxOn_iff.mpr fun w hw ↦ ?_
    rw [heq]
    exact le_correspondenceSup_of_upperSemicontinuousOn hK hf hw

/-- Specialization of `mem_correspondenceArgmax_iff_eq_correspondenceSup` for `ContinuousOn`. -/
theorem mem_correspondenceArgmax_iff_eq_correspondenceSup_of_continuousOn
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : ContinuousOn (f x) (T x)) :
    y ∈ correspondenceArgmax T f x ↔ y ∈ T x ∧ f x y = correspondenceSup T f x :=
  mem_correspondenceArgmax_iff_eq_correspondenceSup hK hne hf.upperSemicontinuousOn

/-- Every `y ∈ correspondenceArgmax T f x` on a compact fiber where `f x` is upper semicontinuous
attains `correspondenceSup T f x`. -/
theorem eq_correspondenceSup_of_mem_correspondenceArgmax
    (hK : IsCompact (T x)) (hf : UpperSemicontinuousOn (f x) (T x))
    (hy : y ∈ correspondenceArgmax T f x) :
    f x y = correspondenceSup T f x :=
  ((mem_correspondenceArgmax_iff_eq_correspondenceSup hK ⟨y, hy.1⟩ hf).mp hy).2

/-- Without separation axioms on `Y`, if `T x` is compact and `f x` is lower semicontinuous on
`T x`, then `correspondenceArgmin T f x` is compact in `Y`. -/
theorem isCompact_correspondenceArgmin_of_lowerSemicontinuousOn
    (hK : IsCompact (T x)) (hf : LowerSemicontinuousOn (f x) (T x)) :
    IsCompact (correspondenceArgmin T f x) := by
  rw [correspondenceArgmin_apply_eq_correspondenceArgmax_neg]
  exact isCompact_correspondenceArgmax_of_upperSemicontinuousOn (f := fun x y ↦ -f x y) hK
    (upperSemicontinuousOn_neg_iff.mpr hf)

/-- Specialization of `isCompact_correspondenceArgmin_of_lowerSemicontinuousOn` for `ContinuousOn`.
-/
theorem isCompact_correspondenceArgmin_of_continuousOn
    (hK : IsCompact (T x)) (hf : ContinuousOn (f x) (T x)) :
    IsCompact (correspondenceArgmin T f x) :=
  isCompact_correspondenceArgmin_of_lowerSemicontinuousOn hK hf.lowerSemicontinuousOn

/-- If `T x` is compact and `f x` is lower semicontinuous on `T x`, every `y ∈ T x` satisfies
`correspondenceInf T f x ≤ f x y`. -/
theorem correspondenceInf_le_of_lowerSemicontinuousOn
    (hK : IsCompact (T x)) (hf : LowerSemicontinuousOn (f x) (T x)) (hy : y ∈ T x) :
    correspondenceInf T f x ≤ f x y := by
  rw [correspondenceInf_eq_neg_correspondenceSup]
  exact neg_le.mp (le_correspondenceSup_of_upperSemicontinuousOn (f := fun x y ↦ -f x y) hK
    (upperSemicontinuousOn_neg_iff.mpr hf) hy)

/-- Specialization of `correspondenceInf_le_of_lowerSemicontinuousOn` for `ContinuousOn`. -/
theorem correspondenceInf_le_of_continuousOn
    (hK : IsCompact (T x)) (hf : ContinuousOn (f x) (T x)) (hy : y ∈ T x) :
    correspondenceInf T f x ≤ f x y :=
  correspondenceInf_le_of_lowerSemicontinuousOn hK hf.lowerSemicontinuousOn hy

/-- If `T x` is compact and nonempty and `f x` is lower semicontinuous on `T x`, then
`correspondenceArgmin T f x` is nonempty. -/
theorem nonempty_correspondenceArgmin_of_lowerSemicontinuousOn
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : LowerSemicontinuousOn (f x) (T x)) :
    (correspondenceArgmin T f x).Nonempty :=
  hf.exists_isMinOn hne hK

/-- Specialization of `nonempty_correspondenceArgmin_of_lowerSemicontinuousOn` for `ContinuousOn`.
-/
theorem nonempty_correspondenceArgmin_of_continuousOn
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : ContinuousOn (f x) (T x)) :
    (correspondenceArgmin T f x).Nonempty :=
  nonempty_correspondenceArgmin_of_lowerSemicontinuousOn hK hne hf.lowerSemicontinuousOn

/-- On a compact nonempty fiber `T x` where `f x` is lower semicontinuous,
`y ∈ correspondenceArgmin T f x ↔ y ∈ T x ∧ f x y = correspondenceInf T f x`. -/
theorem mem_correspondenceArgmin_iff_eq_correspondenceInf
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : LowerSemicontinuousOn (f x) (T x)) :
    y ∈ correspondenceArgmin T f x ↔ y ∈ T x ∧ f x y = correspondenceInf T f x := by
  rw [correspondenceArgmin_apply_eq_correspondenceArgmax_neg,
    correspondenceInf_eq_neg_correspondenceSup,
    mem_correspondenceArgmax_iff_eq_correspondenceSup (f := fun x y ↦ -f x y) hK hne
      (upperSemicontinuousOn_neg_iff.mpr hf),
    neg_eq_iff_eq_neg]

/-- Specialization of `mem_correspondenceArgmin_iff_eq_correspondenceInf` for `ContinuousOn`. -/
theorem mem_correspondenceArgmin_iff_eq_correspondenceInf_of_continuousOn
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : ContinuousOn (f x) (T x)) :
    y ∈ correspondenceArgmin T f x ↔ y ∈ T x ∧ f x y = correspondenceInf T f x :=
  mem_correspondenceArgmin_iff_eq_correspondenceInf hK hne hf.lowerSemicontinuousOn

/-- Every `y ∈ correspondenceArgmin T f x` on a compact fiber where `f x` is lower semicontinuous
attains `correspondenceInf T f x`. -/
theorem eq_correspondenceInf_of_mem_correspondenceArgmin
    (hK : IsCompact (T x)) (hf : LowerSemicontinuousOn (f x) (T x))
    (hy : y ∈ correspondenceArgmin T f x) :
    f x y = correspondenceInf T f x :=
  ((mem_correspondenceArgmin_iff_eq_correspondenceInf hK ⟨y, hy.1⟩ hf).mp hy).2

/-- On a compact nonempty fiber `T x` where `f x` is both lower and upper semicontinuous,
`correspondenceInf T f x ≤ correspondenceSup T f x`. -/
theorem correspondenceInf_le_correspondenceSup_of_semicontinuousOn
    (hK : IsCompact (T x)) (hne : (T x).Nonempty)
    (hfl : LowerSemicontinuousOn (f x) (T x)) (hfu : UpperSemicontinuousOn (f x) (T x)) :
    correspondenceInf T f x ≤ correspondenceSup T f x :=
  correspondenceInf_le_correspondenceSup_of_bdd hne
    (hfl.bddBelow_of_isCompact hK) (hfu.bddAbove_of_isCompact hK)

/-- On a compact nonempty fiber `T x` where `f x` is continuous,
`correspondenceInf T f x ≤ correspondenceSup T f x`. -/
theorem correspondenceInf_le_correspondenceSup_of_continuousOn
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : ContinuousOn (f x) (T x)) :
    correspondenceInf T f x ≤ correspondenceSup T f x :=
  correspondenceInf_le_correspondenceSup_of_semicontinuousOn hK hne
    hf.lowerSemicontinuousOn hf.upperSemicontinuousOn

end FiberwiseAttainment

section LipschitzDiameterBound
variable {X Y : Type*} [PseudoMetricSpace Y]

/-- **Pseudometric Lipschitz Diameter Oscillation Bound**: if `T x` is compact and nonempty in a
pseudometric space `Y`, `f x` is continuous on `T x`, and `|f x y - f x y'| ≤ L * dist y y'` for
all `y, y' ∈ T x`, then `correspondenceSup T f x - correspondenceInf T f x ≤ L * Metric.diam (T x)`.
-/
theorem correspondenceSup_sub_correspondenceInf_le_mul_diam
    {T : X → Set Y} {f : X → Y → ℝ} {x : X} {L : ℝ}
    (hK : IsCompact (T x)) (hne : (T x).Nonempty) (hf : ContinuousOn (f x) (T x))
    (hLip : ∀ y ∈ T x, ∀ y' ∈ T x, |f x y - f x y'| ≤ L * dist y y') :
    correspondenceSup T f x - correspondenceInf T f x ≤ L * Metric.diam (T x) := by
  obtain ⟨ymax, hymax⟩ := nonempty_correspondenceArgmax_of_continuousOn hK hne hf
  obtain ⟨ymin, hymin⟩ := nonempty_correspondenceArgmin_of_continuousOn hK hne hf
  have hsup := eq_correspondenceSup_of_mem_correspondenceArgmax hK hf.upperSemicontinuousOn hymax
  have hinf := eq_correspondenceInf_of_mem_correspondenceArgmin hK hf.lowerSemicontinuousOn hymin
  have hdiff : correspondenceSup T f x - correspondenceInf T f x ≤ L * dist ymax ymin := by
    calc
      correspondenceSup T f x - correspondenceInf T f x
        = f x ymax - f x ymin := by rw [← hsup, ← hinf]
      _ ≤ |f x ymax - f x ymin| := le_abs_self _
      _ ≤ L * dist ymax ymin := hLip ymax hymax.1 ymin hymin.1
  by_cases hpos : ∃ y₁ ∈ T x, ∃ y₂ ∈ T x, 0 < dist y₁ y₂
  · obtain ⟨y₁, hy₁, y₂, hy₂, hd⟩ := hpos
    have hL0 : 0 ≤ L * dist y₁ y₂ := (abs_nonneg _).trans (hLip y₁ hy₁ y₂ hy₂)
    have hL : 0 ≤ L := nonneg_of_mul_nonneg_left hL0 hd
    exact hdiff.trans
      (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hK.isBounded hymax.1 hymin.1) hL)
  · push Not at hpos
    have hdiam0 : Metric.diam (T x) = 0 :=
      le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl hpos) Metric.diam_nonneg
    have hd0 : dist ymax ymin = 0 := le_antisymm (hpos ymax hymax.1 ymin hymin.1) dist_nonneg
    rw [hd0, mul_zero] at hdiff
    rw [hdiam0, mul_zero]
    exact hdiff

end LipschitzDiameterBound

/-! ### 2. Closed-graph and sublevel upper hemicontinuity into compact sets -/

section ClosedGraphAndSublevel
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Closed-Graph Upper Hemicontinuity into Compact Sets**: without metric or Hausdorff
assumptions on `X` or `Y`, if `K ⊆ Y` is compact, `T x ⊆ K` for every `x ∈ s`, and
`{p : s × K | (p.2 : Y) ∈ T (p.1 : X)}` is closed in `s × K`, then `UpperHemicontinuousOn T s`. -/
theorem upperHemicontinuousOn_of_isCompact_of_isClosed_graph
    {T : X → Set Y} {s : Set X} {K : Set Y} (hK : IsCompact K) (hTK : ∀ x ∈ s, T x ⊆ K)
    (hclosed : IsClosed {p : s × K | (p.2 : Y) ∈ T (p.1 : X)}) :
    UpperHemicontinuousOn T s := by
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine UpperHemicontinuousOn.of_forall_isOpen fun x₀ hx₀ U hUo hTx₀ ↦ ?_
  let p₀ : s := ⟨x₀, hx₀⟩
  let F : Set K := {q : K | (q : Y) ∉ U}
  have hFc : IsCompact F := (hUo.isClosed_compl.preimage continuous_subtypeVal).isCompact
  let W : Set (s × K) := {p : s × K | (p.2 : Y) ∈ T (p.1 : X)}ᶜ
  have hsub : ({p₀} : Set s) ×ˢ F ⊆ W := by
    rintro ⟨p, q⟩ ⟨rfl : p = p₀, hqF⟩ hqT
    exact hqF (hTx₀ hqT)
  obtain ⟨A, B, hAo, _, hp₀A, hFB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton hFc hclosed.isOpen_compl hsub
  have hAp₀ : A ∈ 𝓝 p₀ := hAo.mem_nhds (singleton_subset_iff.mp hp₀A)
  rw [nhdsWithin_eq_map_subtypeVal hx₀, eventually_map]
  filter_upwards [hAp₀] with p' hp'A y hyT
  by_contra hyU
  have hqB : (⟨y, hTK p'.val p'.property hyT⟩ : K) ∈ B := hFB hyU
  have hWmem : ((p', (⟨y, hTK p'.val p'.property hyT⟩ : K)) : s × K) ∈ W := hAB ⟨hp'A, hqB⟩
  exact hWmem hyT

/-- Global specialization of `upperHemicontinuousOn_of_isCompact_of_isClosed_graph`: if `K ⊆ Y` is
compact, `T x ⊆ K` for all `x : X`, and `{p : X × Y | p.2 ∈ T p.1}` is closed in `X × Y`, then
`UpperHemicontinuous T`. -/
theorem upperHemicontinuous_of_isCompact_of_isClosed_graph {T : X → Set Y} {K : Set Y}
    (hK : IsCompact K) (hTK : ∀ x, T x ⊆ K) (hclosed : IsClosed {p : X × Y | p.2 ∈ T p.1}) :
    UpperHemicontinuous T := by
  rw [← upperHemicontinuousOn_univ_iff]
  refine upperHemicontinuousOn_of_isCompact_of_isClosed_graph hK (fun x _ ↦ hTK x) ?_
  exact hclosed.preimage (continuous_subtypeVal.prodMap continuous_subtypeVal)

/-- **Upper Hemicontinuity of Parametric Sublevel Correspondences**: without metric or Hausdorff
assumptions on `X` or `Y`, if `K ⊆ Y` is compact, `Function.uncurry g` is lower semicontinuous on
`s ×ˢ K`, and `h` is upper semicontinuous on `s`, then `x ↦ {y ∈ K | g x y ≤ h x}` is upper
hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_sublevel_of_isCompact {g : X → Y → ℝ} {h : X → ℝ} {s : Set X}
    {K : Set Y} (hK : IsCompact K) (hg : LowerSemicontinuousOn (Function.uncurry g) (s ×ˢ K))
    (hh : UpperSemicontinuousOn h s) :
    UpperHemicontinuousOn (fun x ↦ {y ∈ K | g x y ≤ h x}) s := by
  refine upperHemicontinuousOn_of_isCompact_of_isClosed_graph hK (fun _ _ _ hy ↦ hy.1) ?_
  have hg' : LowerSemicontinuous (fun p : s × K ↦ g p.1.val p.2.val) := by
    rw [← lowerSemicontinuousOn_univ_iff]
    exact hg.comp (continuous_subtypeVal.prodMap continuous_subtypeVal).continuousOn
      fun p _ ↦ ⟨p.1.property, p.2.property⟩
  have hh' : LowerSemicontinuous (fun p : s × K ↦ -h p.1.val) := by
    rw [← lowerSemicontinuousOn_univ_iff]
    exact (lowerSemicontinuousOn_neg_iff.mpr hh).comp
      (continuous_subtypeVal.comp continuous_fst).continuousOn fun p _ ↦ p.1.property
  have hdiff : LowerSemicontinuous (fun p : s × K ↦ g p.1.val p.2.val + -h p.1.val) := hg'.add hh'
  have hEq : {p : s × K | (p.2 : Y) ∈ {y ∈ K | g (p.1 : X) y ≤ h (p.1 : X)}} =
      (fun p : s × K ↦ g p.1.val p.2.val + -h p.1.val) ⁻¹' Iic 0 := by
    ext p
    simp only [mem_ofPred_eq, p.2.property, true_and, mem_preimage, mem_Iic, ← sub_eq_add_neg,
      sub_nonpos]
  rw [hEq]
  exact hdiff.isClosed_preimage 0

/-- Specialization of `upperHemicontinuousOn_sublevel_of_isCompact` for `ContinuousOn`. -/
theorem upperHemicontinuousOn_sublevel_of_isCompact_of_continuousOn {g : X → Y → ℝ} {h : X → ℝ}
    {s : Set X} {K : Set Y} (hK : IsCompact K) (hg : ContinuousOn (Function.uncurry g) (s ×ˢ K))
    (hh : ContinuousOn h s) :
    UpperHemicontinuousOn (fun x ↦ {y ∈ K | g x y ≤ h x}) s :=
  upperHemicontinuousOn_sublevel_of_isCompact hK hg.lowerSemicontinuousOn hh.upperSemicontinuousOn

/-- Global specialization of `upperHemicontinuousOn_sublevel_of_isCompact` on `X`. -/
theorem upperHemicontinuous_sublevel_of_isCompact {g : X → Y → ℝ} {h : X → ℝ} {K : Set Y}
    (hK : IsCompact K) (hg : LowerSemicontinuous (Function.uncurry g))
    (hh : UpperSemicontinuous h) :
    UpperHemicontinuous (fun x ↦ {y ∈ K | g x y ≤ h x}) := by
  rw [← upperHemicontinuousOn_univ_iff]
  exact upperHemicontinuousOn_sublevel_of_isCompact hK
    (hg.lowerSemicontinuousOn (univ ×ˢ K)) (hh.upperSemicontinuousOn univ)

/-- Global continuous specialization of `upperHemicontinuous_sublevel_of_isCompact` on `X`. -/
theorem upperHemicontinuous_sublevel_of_isCompact_of_continuous {g : X → Y → ℝ} {h : X → ℝ}
    {K : Set Y} (hK : IsCompact K) (hg : Continuous (Function.uncurry g)) (hh : Continuous h) :
    UpperHemicontinuous (fun x ↦ {y ∈ K | g x y ≤ h x}) :=
  upperHemicontinuous_sublevel_of_isCompact hK hg.lowerSemicontinuous hh.upperSemicontinuous

end ClosedGraphAndSublevel

/-! ### 3. Berge's marginal semicontinuity, continuity, and extremizer theorems -/

section BergeMarginalAndMaximum
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {T : X → Set Y} {f : X → Y → ℝ} {s : Set X} {U : Set Y} {x₀ : X}

/-- **Berge's Marginal Upper Semicontinuity Theorem (Pointwise Within `s`)**: without metric or
Hausdorff assumptions, if `x₀ ∈ s`, `T` is upper hemicontinuous within `s` at `x₀`, `T x₀` is
compact, `T x` is nonempty eventually along `𝓝[s] x₀`, `T x ⊆ U` on `s`, and `Function.uncurry f`
is upper semicontinuous on `s ×ˢ U`, then `correspondenceSup T f` is upper semicontinuous within
`s` at `x₀`. -/
theorem upperSemicontinuousWithinAt_correspondenceSup (hx₀ : x₀ ∈ s)
    (hTu : UpperHemicontinuousWithinAt T s x₀) (hK₀ : IsCompact (T x₀))
    (hne : ∀ᶠ x in 𝓝[s] x₀, (T x).Nonempty) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : UpperSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperSemicontinuousWithinAt (correspondenceSup T f) s x₀ := by
  classical
  intro c hc
  obtain ⟨c', hvc', hc'c⟩ := exists_between hc
  have hfx₀ : UpperSemicontinuousOn (f x₀) (T x₀) :=
    hf.comp (Continuous.prodMk_right x₀).continuousOn fun y hy ↦ ⟨hx₀, hTU x₀ hx₀ hy⟩
  have hlt_x₀ : ∀ y ∈ T x₀, f x₀ y < c' := fun y hy ↦
    (le_correspondenceSup_of_upperSemicontinuousOn hK₀ hfx₀ hy).trans_lt hvc'
  have hpoint : ∀ q : T x₀, ∃ A : Set X, ∃ V : Set Y,
      A ∈ 𝓝[s] x₀ ∧ IsOpen V ∧ q.val ∈ V ∧ ∀ x ∈ A, ∀ z ∈ V ∩ U, f x z < c' := by
    rintro ⟨y, hy⟩
    have hev : ∀ᶠ p in 𝓝[s ×ˢ U] (x₀, y), f p.1 p.2 < c' :=
      upperSemicontinuousWithinAt_iff.mp (hf (x₀, y) ⟨hx₀, hTU x₀ hx₀ hy⟩) c' (hlt_x₀ y hy)
    rw [nhdsWithin_prod_eq] at hev
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hev
    obtain ⟨V, hVo, hyV, hVU⟩ := mem_nhdsWithin.mp hB
    exact ⟨A, V, hA, hVo, hyV, fun x hx z hz ↦ hAB (mk_mem_prod hx (hVU hz))⟩
  choose A V hAmem hVo hqV hAVlt using hpoint
  have hcov : T x₀ ⊆ ⋃ q : T x₀, V q := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hqV ⟨y, hy⟩⟩
  obtain ⟨F, hFcov⟩ := hK₀.elim_finite_subcover V hVo hcov
  have hWo : IsOpen (⋃ q ∈ F, V q) := isOpen_biUnion fun q _ ↦ hVo q
  have hTuW : ∀ᶠ x in 𝓝[s] x₀, T x ⊆ ⋃ q ∈ F, V q := hTu.forall_isOpen _ hWo hFcov
  have hAfin : (⋂ q ∈ F, A q) ∈ 𝓝[s] x₀ := (Finset.iInter_mem_sets F).mpr fun q _ ↦ hAmem q
  filter_upwards [self_mem_nhdsWithin, hne, hTuW, hAfin] with x hxs hTxne hTxW hxA
  have hle : correspondenceSup T f x ≤ c' := by
    rw [correspondenceSup_def]
    refine csSup_le (hTxne.image (f x)) ?_
    rintro _ ⟨z, hzT, rfl⟩
    obtain ⟨q, hqF, hzVq⟩ := mem_iUnion₂.mp (hTxW hzT)
    exact (hAVlt q x (mem_iInter₂.mp hxA q hqF) z ⟨hzVq, hTU x hxs hzT⟩).le
  exact hle.trans_lt hc'c

/-- **Berge's Marginal Upper Semicontinuity Theorem on `s`**. -/
theorem upperSemicontinuousOn_correspondenceSup (hTu : UpperHemicontinuousOn T s)
    (hK : ∀ x ∈ s, IsCompact (T x)) (hne : ∀ x ∈ s, (T x).Nonempty) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : UpperSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperSemicontinuousOn (correspondenceSup T f) s :=
  fun x₀ hx₀ ↦ upperSemicontinuousWithinAt_correspondenceSup hx₀ (hTu x₀ hx₀) (hK x₀ hx₀)
    (eventually_nhdsWithin_of_forall hne) hTU hf

/-- Pointwise specialization of `upperSemicontinuousWithinAt_correspondenceSup` at `x₀ : X`. -/
theorem upperSemicontinuousAt_correspondenceSup (hTu : UpperHemicontinuousAt T x₀)
    (hK₀ : IsCompact (T x₀)) (hne : ∀ᶠ x in 𝓝 x₀, (T x).Nonempty)
    (hf : UpperSemicontinuous (Function.uncurry f)) :
    UpperSemicontinuousAt (correspondenceSup T f) x₀ := by
  rw [← upperSemicontinuousWithinAt_univ_iff]
  rw [← upperHemicontinuousWithinAt_univ_iff] at hTu
  rw [← nhdsWithin_univ] at hne
  exact upperSemicontinuousWithinAt_correspondenceSup (mem_univ x₀) hTu hK₀ hne
    (fun _ _ ↦ subset_univ _) (hf.upperSemicontinuousOn _)

/-- Global **Berge Marginal Upper Semicontinuity Theorem** on `X`. -/
theorem upperSemicontinuous_correspondenceSup (hTu : UpperHemicontinuous T)
    (hK : ∀ x, IsCompact (T x)) (hne : ∀ x, (T x).Nonempty)
    (hf : UpperSemicontinuous (Function.uncurry f)) :
    UpperSemicontinuous (correspondenceSup T f) :=
  fun x₀ ↦ upperSemicontinuousAt_correspondenceSup (hTu x₀) (hK x₀) (Eventually.of_forall hne) hf

/-- **Berge's Marginal Lower Semicontinuity Theorem (Pointwise Within `s`)**: without metric or
Hausdorff assumptions, if `x₀ ∈ s`, `T` is lower hemicontinuous within `s` at `x₀`, `T x₀` is
nonempty, `f x '' T x` is bounded above eventually along `𝓝[s] x₀`, `T x ⊆ U` on `s`, and
`Function.uncurry f` is lower semicontinuous on `s ×ˢ U`, then `correspondenceSup T f` is lower
semicontinuous within `s` at `x₀`. -/
theorem lowerSemicontinuousWithinAt_correspondenceSup (hx₀ : x₀ ∈ s)
    (hTl : LowerHemicontinuousWithinAt T s x₀) (hne₀ : (T x₀).Nonempty)
    (hbdd : ∀ᶠ x in 𝓝[s] x₀, BddAbove (f x '' T x)) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : LowerSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    LowerSemicontinuousWithinAt (correspondenceSup T f) s x₀ := by
  intro a ha
  rw [correspondenceSup_def] at ha
  obtain ⟨_, ⟨y₀, hy₀T, rfl⟩, hay₀⟩ := exists_lt_of_lt_csSup (hne₀.image (f x₀)) ha
  have hev : ∀ᶠ p in 𝓝[s ×ˢ U] (x₀, y₀), a < f p.1 p.2 :=
    lowerSemicontinuousWithinAt_iff.mp (hf (x₀, y₀) ⟨hx₀, hTU x₀ hx₀ hy₀T⟩) a hay₀
  rw [nhdsWithin_prod_eq] at hev
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hev
  obtain ⟨V, hVo, hy₀V, hVU⟩ := mem_nhdsWithin.mp hB
  have hTlV : ∀ᶠ x in 𝓝[s] x₀, (T x ∩ V).Nonempty :=
    lowerHemicontinuousWithinAt_iff.mp hTl V hVo ⟨y₀, hy₀T, hy₀V⟩
  filter_upwards [self_mem_nhdsWithin, hA, hTlV, hbdd] with x hxs hxA ⟨y, hyT, hyV⟩ hbddx
  have hay : a < f x y := hAB (mk_mem_prod hxA (hVU ⟨hyV, hTU x hxs hyT⟩))
  exact hay.trans_le (le_csSup hbddx (mem_image_of_mem (f x) hyT))

/-- **Berge's Marginal Lower Semicontinuity Theorem on `s`**. -/
theorem lowerSemicontinuousOn_correspondenceSup (hTl : LowerHemicontinuousOn T s)
    (hne : ∀ x ∈ s, (T x).Nonempty) (hbdd : ∀ x ∈ s, BddAbove (f x '' T x))
    (hTU : ∀ x ∈ s, T x ⊆ U) (hf : LowerSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    LowerSemicontinuousOn (correspondenceSup T f) s :=
  fun x₀ hx₀ ↦ lowerSemicontinuousWithinAt_correspondenceSup hx₀ (hTl x₀ hx₀) (hne x₀ hx₀)
    (eventually_nhdsWithin_of_forall hbdd) hTU hf

/-- Pointwise specialization of `lowerSemicontinuousWithinAt_correspondenceSup` at `x₀ : X`. -/
theorem lowerSemicontinuousAt_correspondenceSup (hTl : LowerHemicontinuousAt T x₀)
    (hne₀ : (T x₀).Nonempty) (hbdd : ∀ᶠ x in 𝓝 x₀, BddAbove (f x '' T x))
    (hf : LowerSemicontinuous (Function.uncurry f)) :
    LowerSemicontinuousAt (correspondenceSup T f) x₀ := by
  rw [← lowerSemicontinuousWithinAt_univ_iff]
  rw [← lowerHemicontinuousWithinAt_univ_iff] at hTl
  rw [← nhdsWithin_univ] at hbdd
  exact lowerSemicontinuousWithinAt_correspondenceSup (mem_univ x₀) hTl hne₀ hbdd
    (fun _ _ ↦ subset_univ _) (hf.lowerSemicontinuousOn _)

/-- Global **Berge Marginal Lower Semicontinuity Theorem** on `X`. -/
theorem lowerSemicontinuous_correspondenceSup (hTl : LowerHemicontinuous T)
    (hne : ∀ x, (T x).Nonempty) (hbdd : ∀ x, BddAbove (f x '' T x))
    (hf : LowerSemicontinuous (Function.uncurry f)) :
    LowerSemicontinuous (correspondenceSup T f) :=
  fun x₀ ↦ lowerSemicontinuousAt_correspondenceSup (hTl x₀) (hne x₀)
    (Eventually.of_forall hbdd) hf

/-- Compact-valued specialization of `lowerSemicontinuousWithinAt_correspondenceSup` deriving
eventual `BddAbove` from eventual compactness of `T x` and fiberwise upper semicontinuity. -/
theorem lowerSemicontinuousWithinAt_correspondenceSup_of_isCompact (hx₀ : x₀ ∈ s)
    (hTl : LowerHemicontinuousWithinAt T s x₀) (hne₀ : (T x₀).Nonempty)
    (hK : ∀ᶠ x in 𝓝[s] x₀, IsCompact (T x))
    (hfu : ∀ᶠ x in 𝓝[s] x₀, UpperSemicontinuousOn (f x) (T x))
    (hTU : ∀ x ∈ s, T x ⊆ U) (hf : LowerSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    LowerSemicontinuousWithinAt (correspondenceSup T f) s x₀ :=
  lowerSemicontinuousWithinAt_correspondenceSup hx₀ hTl hne₀
    ((hK.and hfu).mono fun _ ⟨hKx, hfux⟩ ↦ hfux.bddAbove_of_isCompact hKx) hTU hf

/-- Compact-valued specialization of `lowerSemicontinuousOn_correspondenceSup` deriving `BddAbove`
from compactness of `T x` and fiberwise upper semicontinuity. -/
theorem lowerSemicontinuousOn_correspondenceSup_of_isCompact (hTl : LowerHemicontinuousOn T s)
    (hK : ∀ x ∈ s, IsCompact (T x)) (hne : ∀ x ∈ s, (T x).Nonempty)
    (hfu : ∀ x ∈ s, UpperSemicontinuousOn (f x) (T x)) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : LowerSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    LowerSemicontinuousOn (correspondenceSup T f) s :=
  lowerSemicontinuousOn_correspondenceSup hTl hne
    (fun x hx ↦ (hfu x hx).bddAbove_of_isCompact (hK x hx)) hTU hf

/-- **Berge's Marginal Lower Semicontinuity Theorem for `correspondenceInf` (Pointwise Within
`s`)**: dual to `upperSemicontinuousWithinAt_correspondenceSup` via negation. -/
theorem lowerSemicontinuousWithinAt_correspondenceInf (hx₀ : x₀ ∈ s)
    (hTu : UpperHemicontinuousWithinAt T s x₀) (hK₀ : IsCompact (T x₀))
    (hne : ∀ᶠ x in 𝓝[s] x₀, (T x).Nonempty) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : LowerSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    LowerSemicontinuousWithinAt (correspondenceInf T f) s x₀ := by
  have hEq : correspondenceInf T f = -correspondenceSup T (fun x y ↦ -f x y) :=
    funext (correspondenceInf_eq_neg_correspondenceSup T f)
  rw [hEq, lowerSemicontinuousWithinAt_neg_iff]
  exact upperSemicontinuousWithinAt_correspondenceSup hx₀ hTu hK₀ hne hTU
    (upperSemicontinuousOn_neg_iff.mpr hf)

/-- **Berge's Marginal Lower Semicontinuity Theorem for `correspondenceInf` on `s`**. -/
theorem lowerSemicontinuousOn_correspondenceInf (hTu : UpperHemicontinuousOn T s)
    (hK : ∀ x ∈ s, IsCompact (T x)) (hne : ∀ x ∈ s, (T x).Nonempty) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : LowerSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    LowerSemicontinuousOn (correspondenceInf T f) s :=
  fun x₀ hx₀ ↦ lowerSemicontinuousWithinAt_correspondenceInf hx₀ (hTu x₀ hx₀) (hK x₀ hx₀)
    (eventually_nhdsWithin_of_forall hne) hTU hf

/-- Pointwise specialization of `lowerSemicontinuousWithinAt_correspondenceInf` at `x₀ : X`. -/
theorem lowerSemicontinuousAt_correspondenceInf (hTu : UpperHemicontinuousAt T x₀)
    (hK₀ : IsCompact (T x₀)) (hne : ∀ᶠ x in 𝓝 x₀, (T x).Nonempty)
    (hf : LowerSemicontinuous (Function.uncurry f)) :
    LowerSemicontinuousAt (correspondenceInf T f) x₀ := by
  rw [← lowerSemicontinuousWithinAt_univ_iff]
  rw [← upperHemicontinuousWithinAt_univ_iff] at hTu
  rw [← nhdsWithin_univ] at hne
  exact lowerSemicontinuousWithinAt_correspondenceInf (mem_univ x₀) hTu hK₀ hne
    (fun _ _ ↦ subset_univ _) (hf.lowerSemicontinuousOn _)

/-- Global **Berge Marginal Lower Semicontinuity Theorem for `correspondenceInf`** on `X`. -/
theorem lowerSemicontinuous_correspondenceInf (hTu : UpperHemicontinuous T)
    (hK : ∀ x, IsCompact (T x)) (hne : ∀ x, (T x).Nonempty)
    (hf : LowerSemicontinuous (Function.uncurry f)) :
    LowerSemicontinuous (correspondenceInf T f) :=
  fun x₀ ↦ lowerSemicontinuousAt_correspondenceInf (hTu x₀) (hK x₀) (Eventually.of_forall hne) hf

/-- **Berge's Marginal Upper Semicontinuity Theorem for `correspondenceInf` (Pointwise Within
`s`)**: dual to `lowerSemicontinuousWithinAt_correspondenceSup` via negation. -/
theorem upperSemicontinuousWithinAt_correspondenceInf (hx₀ : x₀ ∈ s)
    (hTl : LowerHemicontinuousWithinAt T s x₀) (hne₀ : (T x₀).Nonempty)
    (hbdd : ∀ᶠ x in 𝓝[s] x₀, BddBelow (f x '' T x)) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : UpperSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperSemicontinuousWithinAt (correspondenceInf T f) s x₀ := by
  have hEq : correspondenceInf T f = -correspondenceSup T (fun x y ↦ -f x y) :=
    funext (correspondenceInf_eq_neg_correspondenceSup T f)
  rw [hEq, upperSemicontinuousWithinAt_neg_iff]
  exact lowerSemicontinuousWithinAt_correspondenceSup hx₀ hTl hne₀
    (hbdd.mono fun _ ↦ bddAbove_neg_image_iff.mpr) hTU (lowerSemicontinuousOn_neg_iff.mpr hf)

/-- **Berge's Marginal Upper Semicontinuity Theorem for `correspondenceInf` on `s`**. -/
theorem upperSemicontinuousOn_correspondenceInf (hTl : LowerHemicontinuousOn T s)
    (hne : ∀ x ∈ s, (T x).Nonempty) (hbdd : ∀ x ∈ s, BddBelow (f x '' T x))
    (hTU : ∀ x ∈ s, T x ⊆ U) (hf : UpperSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperSemicontinuousOn (correspondenceInf T f) s :=
  fun x₀ hx₀ ↦ upperSemicontinuousWithinAt_correspondenceInf hx₀ (hTl x₀ hx₀) (hne x₀ hx₀)
    (eventually_nhdsWithin_of_forall hbdd) hTU hf

/-- Pointwise specialization of `upperSemicontinuousWithinAt_correspondenceInf` at `x₀ : X`. -/
theorem upperSemicontinuousAt_correspondenceInf (hTl : LowerHemicontinuousAt T x₀)
    (hne₀ : (T x₀).Nonempty) (hbdd : ∀ᶠ x in 𝓝 x₀, BddBelow (f x '' T x))
    (hf : UpperSemicontinuous (Function.uncurry f)) :
    UpperSemicontinuousAt (correspondenceInf T f) x₀ := by
  rw [← upperSemicontinuousWithinAt_univ_iff]
  rw [← lowerHemicontinuousWithinAt_univ_iff] at hTl
  rw [← nhdsWithin_univ] at hbdd
  exact upperSemicontinuousWithinAt_correspondenceInf (mem_univ x₀) hTl hne₀ hbdd
    (fun _ _ ↦ subset_univ _) (hf.upperSemicontinuousOn _)

/-- Global **Berge Marginal Upper Semicontinuity Theorem for `correspondenceInf`** on `X`. -/
theorem upperSemicontinuous_correspondenceInf (hTl : LowerHemicontinuous T)
    (hne : ∀ x, (T x).Nonempty) (hbdd : ∀ x, BddBelow (f x '' T x))
    (hf : UpperSemicontinuous (Function.uncurry f)) :
    UpperSemicontinuous (correspondenceInf T f) :=
  fun x₀ ↦ upperSemicontinuousAt_correspondenceInf (hTl x₀) (hne x₀)
    (Eventually.of_forall hbdd) hf

/-- Compact-valued specialization of `upperSemicontinuousWithinAt_correspondenceInf` deriving
eventual `BddBelow` from eventual compactness of `T x` and fiberwise lower semicontinuity. -/
theorem upperSemicontinuousWithinAt_correspondenceInf_of_isCompact (hx₀ : x₀ ∈ s)
    (hTl : LowerHemicontinuousWithinAt T s x₀) (hne₀ : (T x₀).Nonempty)
    (hK : ∀ᶠ x in 𝓝[s] x₀, IsCompact (T x))
    (hfl : ∀ᶠ x in 𝓝[s] x₀, LowerSemicontinuousOn (f x) (T x))
    (hTU : ∀ x ∈ s, T x ⊆ U) (hf : UpperSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperSemicontinuousWithinAt (correspondenceInf T f) s x₀ :=
  upperSemicontinuousWithinAt_correspondenceInf hx₀ hTl hne₀
    ((hK.and hfl).mono fun _ ⟨hKx, hflx⟩ ↦ hflx.bddBelow_of_isCompact hKx) hTU hf

/-- Compact-valued specialization of `upperSemicontinuousOn_correspondenceInf` deriving `BddBelow`
from compactness of `T x` and fiberwise lower semicontinuity. -/
theorem upperSemicontinuousOn_correspondenceInf_of_isCompact (hTl : LowerHemicontinuousOn T s)
    (hK : ∀ x ∈ s, IsCompact (T x)) (hne : ∀ x ∈ s, (T x).Nonempty)
    (hfl : ∀ x ∈ s, LowerSemicontinuousOn (f x) (T x)) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : UpperSemicontinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperSemicontinuousOn (correspondenceInf T f) s :=
  upperSemicontinuousOn_correspondenceInf hTl hne
    (fun x hx ↦ (hfl x hx).bddBelow_of_isCompact (hK x hx)) hTU hf

/-- **Berge's Marginal Continuity Theorem for `correspondenceSup` (Pointwise Within `s`)**: without
separation axioms on `X` or `Y`, if `x₀ ∈ s`, `T` is both upper and lower hemicontinuous within `s`
at `x₀` with eventually compact and nonempty fibers along `𝓝[s] x₀`, `T x ⊆ U` on `s`, and
`Function.uncurry f` is continuous on `s ×ˢ U`, then `correspondenceSup T f` is continuous within
`s` at `x₀`. -/
theorem continuousWithinAt_correspondenceSup (hx₀ : x₀ ∈ s)
    (hTu : UpperHemicontinuousWithinAt T s x₀) (hTl : LowerHemicontinuousWithinAt T s x₀)
    (hK : ∀ᶠ x in 𝓝[s] x₀, IsCompact (T x)) (hne : ∀ᶠ x in 𝓝[s] x₀, (T x).Nonempty)
    (hTU : ∀ x ∈ s, T x ⊆ U) (hf : ContinuousOn (Function.uncurry f) (s ×ˢ U)) :
    ContinuousWithinAt (correspondenceSup T f) s x₀ := by
  have hfu : ∀ᶠ x in 𝓝[s] x₀, UpperSemicontinuousOn (f x) (T x) :=
    eventually_mem_nhdsWithin.mono fun x hxs ↦
      hf.upperSemicontinuousOn.comp (Continuous.prodMk_right x).continuousOn
        fun y hy ↦ ⟨hxs, hTU x hxs hy⟩
  exact continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr
    ⟨lowerSemicontinuousWithinAt_correspondenceSup_of_isCompact hx₀ hTl
      (hne.self_of_nhdsWithin hx₀) hK hfu hTU hf.lowerSemicontinuousOn,
     upperSemicontinuousWithinAt_correspondenceSup hx₀ hTu
      (hK.self_of_nhdsWithin hx₀) hne hTU hf.upperSemicontinuousOn⟩

/-- **Berge's Marginal Continuity Theorem for `correspondenceInf` (Pointwise Within `s`)**. -/
theorem continuousWithinAt_correspondenceInf (hx₀ : x₀ ∈ s)
    (hTu : UpperHemicontinuousWithinAt T s x₀) (hTl : LowerHemicontinuousWithinAt T s x₀)
    (hK : ∀ᶠ x in 𝓝[s] x₀, IsCompact (T x)) (hne : ∀ᶠ x in 𝓝[s] x₀, (T x).Nonempty)
    (hTU : ∀ x ∈ s, T x ⊆ U) (hf : ContinuousOn (Function.uncurry f) (s ×ˢ U)) :
    ContinuousWithinAt (correspondenceInf T f) s x₀ := by
  have hEq : correspondenceInf T f = -correspondenceSup T (fun x y ↦ -f x y) :=
    funext (correspondenceInf_eq_neg_correspondenceSup T f)
  have hf' : ContinuousOn (Function.uncurry (fun x y ↦ -f x y)) (s ×ˢ U) := hf.neg
  rw [hEq]
  exact (continuousWithinAt_correspondenceSup hx₀ hTu hTl hK hne hTU hf').neg

/-- **Berge's Marginal Continuity Theorem for `correspondenceSup` on `s`**. -/
theorem continuousOn_correspondenceSup (hTu : UpperHemicontinuousOn T s)
    (hTl : LowerHemicontinuousOn T s) (hK : ∀ x ∈ s, IsCompact (T x))
    (hne : ∀ x ∈ s, (T x).Nonempty) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ U)) :
    ContinuousOn (correspondenceSup T f) s :=
  fun x₀ hx₀ ↦ continuousWithinAt_correspondenceSup hx₀ (hTu x₀ hx₀) (hTl x₀ hx₀)
    (eventually_nhdsWithin_of_forall hK) (eventually_nhdsWithin_of_forall hne) hTU hf

/-- **Berge's Marginal Continuity Theorem for `correspondenceInf` on `s`**. -/
theorem continuousOn_correspondenceInf (hTu : UpperHemicontinuousOn T s)
    (hTl : LowerHemicontinuousOn T s) (hK : ∀ x ∈ s, IsCompact (T x))
    (hne : ∀ x ∈ s, (T x).Nonempty) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ U)) :
    ContinuousOn (correspondenceInf T f) s :=
  fun x₀ hx₀ ↦ continuousWithinAt_correspondenceInf hx₀ (hTu x₀ hx₀) (hTl x₀ hx₀)
    (eventually_nhdsWithin_of_forall hK) (eventually_nhdsWithin_of_forall hne) hTU hf

/-- Pointwise specialization of `continuousWithinAt_correspondenceSup` at `x₀ : X`. -/
theorem continuousAt_correspondenceSup (hTu : UpperHemicontinuousAt T x₀)
    (hTl : LowerHemicontinuousAt T x₀) (hK : ∀ᶠ x in 𝓝 x₀, IsCompact (T x))
    (hne : ∀ᶠ x in 𝓝 x₀, (T x).Nonempty) (hf : Continuous (Function.uncurry f)) :
    ContinuousAt (correspondenceSup T f) x₀ := by
  rw [← continuousWithinAt_univ]
  rw [← upperHemicontinuousWithinAt_univ_iff] at hTu
  rw [← lowerHemicontinuousWithinAt_univ_iff] at hTl
  rw [← nhdsWithin_univ] at hK hne
  exact continuousWithinAt_correspondenceSup (mem_univ x₀) hTu hTl hK hne
    (fun _ _ ↦ subset_univ _) hf.continuousOn

/-- Pointwise specialization of `continuousWithinAt_correspondenceInf` at `x₀ : X`. -/
theorem continuousAt_correspondenceInf (hTu : UpperHemicontinuousAt T x₀)
    (hTl : LowerHemicontinuousAt T x₀) (hK : ∀ᶠ x in 𝓝 x₀, IsCompact (T x))
    (hne : ∀ᶠ x in 𝓝 x₀, (T x).Nonempty) (hf : Continuous (Function.uncurry f)) :
    ContinuousAt (correspondenceInf T f) x₀ := by
  have hEq : correspondenceInf T f = -correspondenceSup T (fun x y ↦ -f x y) :=
    funext (correspondenceInf_eq_neg_correspondenceSup T f)
  have hf' : Continuous (Function.uncurry (fun x y ↦ -f x y)) := hf.neg
  rw [hEq]
  exact (continuousAt_correspondenceSup hTu hTl hK hne hf').neg

/-- Global **Berge Marginal Continuity Theorem** for `correspondenceSup` on `X`. -/
theorem continuous_correspondenceSup (hTu : UpperHemicontinuous T) (hTl : LowerHemicontinuous T)
    (hK : ∀ x, IsCompact (T x)) (hne : ∀ x, (T x).Nonempty)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (correspondenceSup T f) :=
  continuous_iff_continuousAt.mpr fun x₀ ↦
    continuousAt_correspondenceSup (hTu x₀) (hTl x₀)
      (Eventually.of_forall hK) (Eventually.of_forall hne) hf

/-- Global **Berge Marginal Continuity Theorem** for `correspondenceInf` on `X`. -/
theorem continuous_correspondenceInf (hTu : UpperHemicontinuous T) (hTl : LowerHemicontinuous T)
    (hK : ∀ x, IsCompact (T x)) (hne : ∀ x, (T x).Nonempty)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (correspondenceInf T f) :=
  continuous_iff_continuousAt.mpr fun x₀ ↦
    continuousAt_correspondenceInf (hTu x₀) (hTl x₀)
      (Eventually.of_forall hK) (Eventually.of_forall hne) hf

/-- Constant-correspondence specialization of `continuousOn_correspondenceSup`: for nonempty
compact `K ⊆ Y` and `Function.uncurry f` continuous on `s ×ˢ K`, `correspondenceSup (fun _ ↦ K) f`
is continuous on `s`. -/
theorem continuousOn_correspondenceSup_const {K : Set Y} (hK : IsCompact K) (hne : K.Nonempty)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ K)) :
    ContinuousOn (correspondenceSup (fun _ ↦ K) f) s :=
  continuousOn_correspondenceSup UpperHemicontinuousOn.const LowerHemicontinuousOn.const
    (fun _ _ ↦ hK) (fun _ _ ↦ hne) (fun _ _ ↦ Subset.rfl) hf

/-- Constant-correspondence specialization of `continuousOn_correspondenceInf`: for nonempty
compact `K ⊆ Y` and `Function.uncurry f` continuous on `s ×ˢ K`, `correspondenceInf (fun _ ↦ K) f`
is continuous on `s`. -/
theorem continuousOn_correspondenceInf_const {K : Set Y} (hK : IsCompact K) (hne : K.Nonempty)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ K)) :
    ContinuousOn (correspondenceInf (fun _ ↦ K) f) s :=
  continuousOn_correspondenceInf UpperHemicontinuousOn.const LowerHemicontinuousOn.const
    (fun _ _ ↦ hK) (fun _ _ ↦ hne) (fun _ _ ↦ Subset.rfl) hf

/-- **Berge's Maximum Theorem (Extremizer Upper Hemicontinuity Within `s` at `x₀`)**: without
metric or Hausdorff assumptions on `X` or `Y`, if `x₀ ∈ s`, `T` is both upper and lower
hemicontinuous within `s` at `x₀`, `T x₀` is compact, `T x ⊆ U` on `s`, and `Function.uncurry f` is
continuous on `s ×ˢ U`, then `correspondenceArgmax T f` is upper hemicontinuous within `s` at
`x₀`. -/
theorem upperHemicontinuousWithinAt_correspondenceArgmax (hx₀ : x₀ ∈ s)
    (hTu : UpperHemicontinuousWithinAt T s x₀) (hTl : LowerHemicontinuousWithinAt T s x₀)
    (hK₀ : IsCompact (T x₀)) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperHemicontinuousWithinAt (correspondenceArgmax T f) s x₀ := by
  classical
  refine UpperHemicontinuousWithinAt.of_forall_isOpen fun G hGo hMG ↦ ?_
  let K₀ : Set Y := T x₀ ∩ Gᶜ
  have hK₀c : IsCompact K₀ := hK₀.inter_right hGo.isClosed_compl
  have hpoint : ∀ q : K₀, ∃ V : Set Y, ∃ N : Set X,
      IsOpen V ∧ q.val ∈ V ∧ N ∈ 𝓝[s] x₀ ∧
        ∀ x' ∈ N, ∀ y' ∈ T x' ∩ V, y' ∉ correspondenceArgmax T f x' := by
    rintro ⟨y, hyT, hyG⟩
    have hynotM : y ∉ correspondenceArgmax T f x₀ := fun hyM ↦ hyG (hMG hyM)
    rw [mem_correspondenceArgmax_iff, isMaxOn_iff] at hynotM
    push Not at hynotM
    obtain ⟨z, hzT, hlt⟩ := hynotM hyT
    obtain ⟨c, hyc, hcz⟩ := exists_between hlt
    have hev₁ : ∀ᶠ p in 𝓝[s ×ˢ U] (x₀, y), f p.1 p.2 < c :=
      upperSemicontinuousWithinAt_iff.mp (hf.upperSemicontinuousOn (x₀, y) ⟨hx₀, hTU x₀ hx₀ hyT⟩)
        c hyc
    have hev₂ : ∀ᶠ p in 𝓝[s ×ˢ U] (x₀, z), c < f p.1 p.2 :=
      lowerSemicontinuousWithinAt_iff.mp (hf.lowerSemicontinuousOn (x₀, z) ⟨hx₀, hTU x₀ hx₀ hzT⟩)
        c hcz
    rw [nhdsWithin_prod_eq] at hev₁ hev₂
    obtain ⟨A₁, hA₁, V₁, hV₁, hAV₁⟩ := Filter.mem_prod_iff.mp hev₁
    obtain ⟨A₂, hA₂, W₁, hW₁, hAW₁⟩ := Filter.mem_prod_iff.mp hev₂
    obtain ⟨V, hVo, hyV, hVU⟩ := mem_nhdsWithin.mp hV₁
    obtain ⟨W, hWo, hzW, hWU⟩ := mem_nhdsWithin.mp hW₁
    have hTlW : ∀ᶠ x' in 𝓝[s] x₀, (T x' ∩ W).Nonempty :=
      lowerHemicontinuousWithinAt_iff.mp hTl W hWo ⟨z, hzT, hzW⟩
    refine ⟨V, A₁ ∩ A₂ ∩ s ∩ {x' | (T x' ∩ W).Nonempty}, hVo, hyV,
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hA₁ hA₂) self_mem_nhdsWithin) hTlW, ?_⟩
    rintro x' ⟨⟨⟨hx'A₁, hx'A₂⟩, hx's⟩, z', hz'T, hz'W⟩ y' ⟨hy'T, hy'V⟩ hy'M
    have h1 : f x' y' < c := hAV₁ (mk_mem_prod hx'A₁ (hVU ⟨hy'V, hTU x' hx's hy'T⟩))
    have h2 : c < f x' z' := hAW₁ (mk_mem_prod hx'A₂ (hWU ⟨hz'W, hTU x' hx's hz'T⟩))
    exact (h1.trans h2).not_ge (isMaxOn_iff.mp hy'M.2 z' hz'T)
  choose V N hVo hqV hNmem hNdisj using hpoint
  have hKcov : K₀ ⊆ ⋃ q : K₀, V q := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hqV ⟨y, hy⟩⟩
  obtain ⟨F, hFcov⟩ := hK₀c.elim_finite_subcover V hVo hKcov
  have hGo' : IsOpen (G ∪ ⋃ q ∈ F, V q) := hGo.union (isOpen_biUnion fun q _ ↦ hVo q)
  have hTsub : T x₀ ⊆ G ∪ ⋃ q ∈ F, V q := fun y hyT ↦
    if hyG : y ∈ G then Or.inl hyG else Or.inr (hFcov ⟨hyT, hyG⟩)
  have hTuG : ∀ᶠ x' in 𝓝[s] x₀, T x' ⊆ G ∪ ⋃ q ∈ F, V q := hTu.forall_isOpen _ hGo' hTsub
  have hNfin : (⋂ q ∈ F, N q) ∈ 𝓝[s] x₀ := (Finset.iInter_mem_sets F).mpr fun q _ ↦ hNmem q
  filter_upwards [hTuG, hNfin] with x' hx'T hx'N y' hy'M
  rcases hx'T hy'M.1 with hy'G | hy'V
  · exact hy'G
  · obtain ⟨q, hqF, hy'Vq⟩ := mem_iUnion₂.mp hy'V
    exact (hNdisj q x' (mem_iInter₂.mp hx'N q hqF) y' ⟨hy'M.1, hy'Vq⟩ hy'M).elim

/-- **Berge's Maximum Theorem on `s`**. -/
theorem upperHemicontinuousOn_correspondenceArgmax (hTu : UpperHemicontinuousOn T s)
    (hTl : LowerHemicontinuousOn T s) (hK : ∀ x ∈ s, IsCompact (T x)) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperHemicontinuousOn (correspondenceArgmax T f) s :=
  fun x₀ hx₀ ↦ upperHemicontinuousWithinAt_correspondenceArgmax hx₀ (hTu x₀ hx₀) (hTl x₀ hx₀)
    (hK x₀ hx₀) hTU hf

/-- Pointwise specialization of `upperHemicontinuousWithinAt_correspondenceArgmax` at `x₀ : X`. -/
theorem upperHemicontinuousAt_correspondenceArgmax (hTu : UpperHemicontinuousAt T x₀)
    (hTl : LowerHemicontinuousAt T x₀) (hK₀ : IsCompact (T x₀))
    (hf : Continuous (Function.uncurry f)) :
    UpperHemicontinuousAt (correspondenceArgmax T f) x₀ := by
  rw [← upperHemicontinuousWithinAt_univ_iff] at hTu ⊢
  rw [← lowerHemicontinuousWithinAt_univ_iff] at hTl
  exact upperHemicontinuousWithinAt_correspondenceArgmax (mem_univ x₀) hTu hTl hK₀
    (fun _ _ ↦ subset_univ _) hf.continuousOn

/-- Global **Berge Maximum Theorem** (`UpperHemicontinuous (correspondenceArgmax T f)`) on `X`. -/
theorem upperHemicontinuous_correspondenceArgmax (hTu : UpperHemicontinuous T)
    (hTl : LowerHemicontinuous T) (hK : ∀ x, IsCompact (T x))
    (hf : Continuous (Function.uncurry f)) :
    UpperHemicontinuous (correspondenceArgmax T f) :=
  fun x₀ ↦ upperHemicontinuousAt_correspondenceArgmax (hTu x₀) (hTl x₀) (hK x₀) hf

/-- **Berge's Minimum Theorem (Extremizer Upper Hemicontinuity Within `s` at `x₀`)**. -/
theorem upperHemicontinuousWithinAt_correspondenceArgmin (hx₀ : x₀ ∈ s)
    (hTu : UpperHemicontinuousWithinAt T s x₀) (hTl : LowerHemicontinuousWithinAt T s x₀)
    (hK₀ : IsCompact (T x₀)) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperHemicontinuousWithinAt (correspondenceArgmin T f) s x₀ := by
  rw [correspondenceArgmin_eq_correspondenceArgmax_neg]
  exact upperHemicontinuousWithinAt_correspondenceArgmax hx₀ hTu hTl hK₀ hTU hf.neg

/-- **Berge's Minimum Theorem on `s`**. -/
theorem upperHemicontinuousOn_correspondenceArgmin (hTu : UpperHemicontinuousOn T s)
    (hTl : LowerHemicontinuousOn T s) (hK : ∀ x ∈ s, IsCompact (T x)) (hTU : ∀ x ∈ s, T x ⊆ U)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ U)) :
    UpperHemicontinuousOn (correspondenceArgmin T f) s := by
  rw [correspondenceArgmin_eq_correspondenceArgmax_neg]
  exact upperHemicontinuousOn_correspondenceArgmax hTu hTl hK hTU hf.neg

/-- Pointwise specialization of `upperHemicontinuousWithinAt_correspondenceArgmin` at `x₀ : X`. -/
theorem upperHemicontinuousAt_correspondenceArgmin (hTu : UpperHemicontinuousAt T x₀)
    (hTl : LowerHemicontinuousAt T x₀) (hK₀ : IsCompact (T x₀))
    (hf : Continuous (Function.uncurry f)) :
    UpperHemicontinuousAt (correspondenceArgmin T f) x₀ := by
  rw [correspondenceArgmin_eq_correspondenceArgmax_neg]
  exact upperHemicontinuousAt_correspondenceArgmax hTu hTl hK₀ hf.neg

/-- Global **Berge Minimum Theorem** (`UpperHemicontinuous (correspondenceArgmin T f)`) on `X`. -/
theorem upperHemicontinuous_correspondenceArgmin (hTu : UpperHemicontinuous T)
    (hTl : LowerHemicontinuous T) (hK : ∀ x, IsCompact (T x))
    (hf : Continuous (Function.uncurry f)) :
    UpperHemicontinuous (correspondenceArgmin T f) := by
  rw [correspondenceArgmin_eq_correspondenceArgmax_neg]
  exact upperHemicontinuous_correspondenceArgmax hTu hTl hK hf.neg

end BergeMarginalAndMaximum

/-! ### 4. Sharpness and hemicontinuity separation witnesses on `Set.Icc (0 : ℝ) 1` -/

section SharpnessWitnesses

/-- Explicit upper hemicontinuous correspondence on `Set.Icc (0 : ℝ) 1` taking value `Set.Icc 0 1`
at `0` and `{0}` at `x ≠ 0`, witnessing sharpness of `LowerHemicontinuousAt`. -/
noncomputable def bergeUpperWitness (x : Set.Icc (0 : ℝ) 1) : Set ℝ :=
  if x = 0 then Set.Icc 0 1 else {0}

/-- Definitional unfolding of `bergeUpperWitness`. -/
theorem bergeUpperWitness_def (x : Set.Icc (0 : ℝ) 1) :
    bergeUpperWitness x = if x = 0 then Set.Icc 0 1 else {0} := rfl

/-- Evaluation of `bergeUpperWitness` at `0 : Set.Icc (0 : ℝ) 1`. -/
@[simp, grind =]
theorem bergeUpperWitness_zero :
    bergeUpperWitness 0 = Set.Icc (0 : ℝ) 1 := ite_eq_left rfl

/-- Evaluation of `bergeUpperWitness` away from `0 : Set.Icc (0 : ℝ) 1`. -/
theorem bergeUpperWitness_of_ne_zero {x : Set.Icc (0 : ℝ) 1} (hx : x ≠ 0) :
    bergeUpperWitness x = {0} := ite_eq_right hx

/-- Every fiber of `bergeUpperWitness` is nonempty. -/
theorem nonempty_bergeUpperWitness (x : Set.Icc (0 : ℝ) 1) :
    (bergeUpperWitness x).Nonempty := by
  by_cases hx : x = 0
  · rw [hx, bergeUpperWitness_zero]
    exact nonempty_Icc.mpr zero_le_one
  · rw [bergeUpperWitness_of_ne_zero hx]
    exact singleton_nonempty 0

/-- Every fiber of `bergeUpperWitness` is compact in `ℝ`. -/
theorem isCompact_bergeUpperWitness (x : Set.Icc (0 : ℝ) 1) :
    IsCompact (bergeUpperWitness x) := by
  by_cases hx : x = 0
  · rw [hx, bergeUpperWitness_zero]
    exact isCompact_Icc
  · rw [bergeUpperWitness_of_ne_zero hx]
    exact isCompact_singleton

/-- Every fiber of `bergeUpperWitness` is `ℝ`-convex. -/
theorem convex_bergeUpperWitness (x : Set.Icc (0 : ℝ) 1) :
    Convex ℝ (bergeUpperWitness x) := by
  by_cases hx : x = 0
  · rw [hx, bergeUpperWitness_zero]
    exact convex_Icc 0 1
  · rw [bergeUpperWitness_of_ne_zero hx]
    exact convex_singleton 0

/-- `bergeUpperWitness` is globally upper hemicontinuous on `Set.Icc (0 : ℝ) 1`. -/
theorem upperHemicontinuous_bergeUpperWitness :
    UpperHemicontinuous bergeUpperWitness := by
  refine UpperHemicontinuous.of_forall_isOpen fun x U _ hxU ↦ ?_
  by_cases hx : x = 0
  · rw [hx, bergeUpperWitness_zero] at hxU
    refine Eventually.of_forall fun x' ↦ ?_
    by_cases hx' : x' = 0
    · rwa [hx', bergeUpperWitness_zero]
    · rw [bergeUpperWitness_of_ne_zero hx', singleton_subset_iff]
      exact hxU (left_mem_Icc.mpr zero_le_one)
  · rw [bergeUpperWitness_of_ne_zero hx] at hxU
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with x' hx'
    rwa [bergeUpperWitness_of_ne_zero hx']

private lemma exists_pos_icc_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Set.Icc (0 : ℝ) 1, x ≠ 0 ∧ dist x 0 < ε := by
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, (min_le_right _ _).trans (by norm_num)⟩
  refine ⟨⟨t, ht_mem⟩, fun h ↦ ht_pos.ne' (congr_arg Subtype.val h), ?_⟩
  change dist t (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

private lemma correspondenceSup_id_icc :
    sSup ((fun y : ℝ ↦ y) '' Set.Icc (0 : ℝ) 1) = 1 := by
  rw [image_id']
  exact csSup_Icc zero_le_one

/-- By Berge's marginal upper semicontinuity theorem, `correspondenceSup bergeUpperWitness` for
`f x y = y` is globally upper semicontinuous on `Set.Icc (0 : ℝ) 1`. -/
theorem upperSemicontinuous_correspondenceSup_bergeUpperWitness :
    UpperSemicontinuous (correspondenceSup bergeUpperWitness (fun _ y ↦ y)) :=
  upperSemicontinuous_correspondenceSup upperHemicontinuous_bergeUpperWitness
    isCompact_bergeUpperWitness nonempty_bergeUpperWitness continuous_snd.upperSemicontinuous

/-- **Sharpness of `LowerHemicontinuousAt` in Berge's Marginal Semicontinuity Theorem**:
`correspondenceSup bergeUpperWitness (fun _ y ↦ y)` is NOT lower semicontinuous at `0`. -/
theorem not_lowerSemicontinuousAt_correspondenceSup_bergeUpperWitness :
    ¬ LowerSemicontinuousAt (correspondenceSup bergeUpperWitness (fun _ y ↦ y)) 0 := by
  intro h
  have hval0 : correspondenceSup bergeUpperWitness (fun _ y ↦ y) 0 = 1 := by
    rw [correspondenceSup_def, bergeUpperWitness_zero, correspondenceSup_id_icc]
  have hev : ∀ᶠ x' in 𝓝 (0 : Set.Icc (0 : ℝ) 1),
      1 / 2 < correspondenceSup bergeUpperWitness (fun _ y ↦ y) x' :=
    lowerSemicontinuousAt_iff.mp h (1 / 2) (by rw [hval0]; norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨x, hxne, hxdist⟩ := exists_pos_icc_dist_lt hε
  have hvalx : 1 / 2 < correspondenceSup bergeUpperWitness (fun _ y ↦ y) x := hball hxdist
  rw [correspondenceSup_of_eq_singleton (bergeUpperWitness_of_ne_zero hxne)] at hvalx
  linarith

/-- **Sharpness of `LowerHemicontinuousAt` in Berge's Maximum Theorem**:
`correspondenceArgmax bergeUpperWitness (fun _ y ↦ y)` is NOT upper hemicontinuous at `0`. -/
theorem not_upperHemicontinuousAt_correspondenceArgmax_bergeUpperWitness :
    ¬ UpperHemicontinuousAt (correspondenceArgmax bergeUpperWitness (fun _ y ↦ y)) 0 := by
  intro h
  have hsub0 : correspondenceArgmax bergeUpperWitness (fun _ y ↦ y) 0 ⊆ Set.Ioi (1 / 2 : ℝ) := by
    intro y hy
    rw [mem_correspondenceArgmax_iff, bergeUpperWitness_zero, isMaxOn_iff] at hy
    have h1 : (1 : ℝ) ≤ y := hy.2 1 (right_mem_Icc.mpr zero_le_one)
    exact mem_Ioi.mpr (by linarith)
  have hev := h.forall_isOpen (Set.Ioi (1 / 2)) isOpen_Ioi hsub0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨x, hxne, hxdist⟩ := exists_pos_icc_dist_lt hε
  have hmem0 : (0 : ℝ) ∈ correspondenceArgmax bergeUpperWitness (fun _ y ↦ y) x := by
    rw [mem_correspondenceArgmax_iff, bergeUpperWitness_of_ne_zero hxne]
    exact ⟨mem_singleton 0, isMaxOn_iff.mpr fun _ hw ↦ by rw [mem_singleton_iff.mp hw]⟩
  have hbad := mem_Ioi.mp (hball hxdist hmem0)
  linarith

/-- Explicit lower hemicontinuous correspondence on `Set.Icc (0 : ℝ) 1` taking value `{0}` at `0`
and `Set.Icc 0 1` at `x ≠ 0`, witnessing sharpness of `UpperHemicontinuousAt`. -/
noncomputable def bergeLowerWitness (x : Set.Icc (0 : ℝ) 1) : Set ℝ :=
  if x = 0 then {0} else Set.Icc 0 1

/-- Definitional unfolding of `bergeLowerWitness`. -/
theorem bergeLowerWitness_def (x : Set.Icc (0 : ℝ) 1) :
    bergeLowerWitness x = if x = 0 then {0} else Set.Icc 0 1 := rfl

/-- Evaluation of `bergeLowerWitness` at `0 : Set.Icc (0 : ℝ) 1`. -/
@[simp, grind =]
theorem bergeLowerWitness_zero :
    bergeLowerWitness 0 = {(0 : ℝ)} := ite_eq_left rfl

/-- Evaluation of `bergeLowerWitness` away from `0 : Set.Icc (0 : ℝ) 1`. -/
theorem bergeLowerWitness_of_ne_zero {x : Set.Icc (0 : ℝ) 1} (hx : x ≠ 0) :
    bergeLowerWitness x = Set.Icc 0 1 := ite_eq_right hx

/-- Every fiber of `bergeLowerWitness` is nonempty. -/
theorem nonempty_bergeLowerWitness (x : Set.Icc (0 : ℝ) 1) :
    (bergeLowerWitness x).Nonempty := by
  by_cases hx : x = 0
  · rw [hx, bergeLowerWitness_zero]
    exact singleton_nonempty 0
  · rw [bergeLowerWitness_of_ne_zero hx]
    exact nonempty_Icc.mpr zero_le_one

/-- Every fiber of `bergeLowerWitness` is compact in `ℝ`. -/
theorem isCompact_bergeLowerWitness (x : Set.Icc (0 : ℝ) 1) :
    IsCompact (bergeLowerWitness x) := by
  by_cases hx : x = 0
  · rw [hx, bergeLowerWitness_zero]
    exact isCompact_singleton
  · rw [bergeLowerWitness_of_ne_zero hx]
    exact isCompact_Icc

/-- Every fiber of `bergeLowerWitness` is `ℝ`-convex. -/
theorem convex_bergeLowerWitness (x : Set.Icc (0 : ℝ) 1) :
    Convex ℝ (bergeLowerWitness x) := by
  by_cases hx : x = 0
  · rw [hx, bergeLowerWitness_zero]
    exact convex_singleton 0
  · rw [bergeLowerWitness_of_ne_zero hx]
    exact convex_Icc 0 1

/-- `bergeLowerWitness` is globally lower hemicontinuous on `Set.Icc (0 : ℝ) 1`. -/
theorem lowerHemicontinuous_bergeLowerWitness :
    LowerHemicontinuous bergeLowerWitness := by
  refine lowerHemicontinuous_iff.mpr fun x ↦ lowerHemicontinuousAt_iff.mpr fun U _ hneU ↦ ?_
  by_cases hx : x = 0
  · rw [hx, bergeLowerWitness_zero, singleton_inter_nonempty] at hneU
    refine Eventually.of_forall fun x' ↦ ⟨0, ?_, hneU⟩
    by_cases hx' : x' = 0
    · rw [hx', bergeLowerWitness_zero]
      exact mem_singleton 0
    · rw [bergeLowerWitness_of_ne_zero hx']
      exact left_mem_Icc.mpr zero_le_one
  · rw [bergeLowerWitness_of_ne_zero hx] at hneU
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with x' hx'
    rwa [bergeLowerWitness_of_ne_zero hx']

/-- By Berge's marginal lower semicontinuity theorem, `correspondenceSup bergeLowerWitness` for
`f x y = y` is globally lower semicontinuous on `Set.Icc (0 : ℝ) 1`. -/
theorem lowerSemicontinuous_correspondenceSup_bergeLowerWitness :
    LowerSemicontinuous (correspondenceSup bergeLowerWitness (fun _ y ↦ y)) :=
  lowerSemicontinuous_correspondenceSup lowerHemicontinuous_bergeLowerWitness
    nonempty_bergeLowerWitness
    (fun x ↦ (isCompact_bergeLowerWitness x).bddAbove_image continuousOn_id)
    continuous_snd.lowerSemicontinuous

/-- **Sharpness of `UpperHemicontinuousAt` in Berge's Marginal Semicontinuity Theorem**:
`correspondenceSup bergeLowerWitness (fun _ y ↦ y)` is NOT upper semicontinuous at `0`. -/
theorem not_upperSemicontinuousAt_correspondenceSup_bergeLowerWitness :
    ¬ UpperSemicontinuousAt (correspondenceSup bergeLowerWitness (fun _ y ↦ y)) 0 := by
  intro h
  have hval0 : correspondenceSup bergeLowerWitness (fun _ y ↦ y) 0 = 0 :=
    correspondenceSup_of_eq_singleton bergeLowerWitness_zero
  have hev : ∀ᶠ x' in 𝓝 (0 : Set.Icc (0 : ℝ) 1),
      correspondenceSup bergeLowerWitness (fun _ y ↦ y) x' < 1 / 2 :=
    upperSemicontinuousAt_iff.mp h (1 / 2) (by rw [hval0]; norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨x, hxne, hxdist⟩ := exists_pos_icc_dist_lt hε
  have hvalx : correspondenceSup bergeLowerWitness (fun _ y ↦ y) x < 1 / 2 := hball hxdist
  rw [correspondenceSup_def, bergeLowerWitness_of_ne_zero hxne, correspondenceSup_id_icc] at hvalx
  linarith

/-- **Sharpness of `UpperHemicontinuousAt` in Berge's Maximum Theorem**:
`correspondenceArgmax bergeLowerWitness (fun _ y ↦ y)` is NOT upper hemicontinuous at `0`. -/
theorem not_upperHemicontinuousAt_correspondenceArgmax_bergeLowerWitness :
    ¬ UpperHemicontinuousAt (correspondenceArgmax bergeLowerWitness (fun _ y ↦ y)) 0 := by
  intro h
  have hsub0 : correspondenceArgmax bergeLowerWitness (fun _ y ↦ y) 0 ⊆ Set.Iio (1 / 2 : ℝ) := by
    intro y hy
    rw [mem_correspondenceArgmax_iff, bergeLowerWitness_zero, mem_singleton_iff] at hy
    rw [hy.1]
    exact mem_Iio.mpr (by norm_num)
  have hev := h.forall_isOpen (Set.Iio (1 / 2)) isOpen_Iio hsub0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨x, hxne, hxdist⟩ := exists_pos_icc_dist_lt hε
  have hmem1 : (1 : ℝ) ∈ correspondenceArgmax bergeLowerWitness (fun _ y ↦ y) x := by
    rw [mem_correspondenceArgmax_iff, bergeLowerWitness_of_ne_zero hxne]
    exact ⟨right_mem_Icc.mpr zero_le_one, isMaxOn_iff.mpr fun _ hw ↦ hw.2⟩
  have hbad := mem_Iio.mp (hball hxdist hmem1)
  linarith

end SharpnessWitnesses
