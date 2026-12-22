module

public import PaperLib.Optimization.FirstOrder.BoundedRegularity

/-!
# Index Strings, String Projections, and Feasibility Dissipation

This module formalizes Censor and Zaslavski's string-averaging projection operators and their
feasibility dissipation calculus on real Hilbert spaces:

- **Index strings, fit sets, and string-averaging operator classes** (`namespace Optimization`):
  sequential string projections `Optimization.stringProj` via left-to-right composition of
  `Metric.nearestPointProj`, fit finite string families `Optimization.IsFitStringSet`, admissible
  positive convex string weights `Optimization.IsAdmissibleStringWeights` and
  `Optimization.admissibleStringPairs`, convex string-averaging operators
  `Optimization.stringAvgProj`, and uniform string-weight bounds
  `Optimization.IsBoundedStringWeights` and `Optimization.boundedStringPairs`.
- **Fixed-point characterization, nonexpansiveness, and uniform feasibility dissipation**
  (`namespace Optimization`): intersection fixed-point preservation and exact fixed-point
  characterization `Function.fixedPoints (stringAvgProj Cfam Ω w) = ⋂ i, Cfam i`, $1$-Lipschitz
  nonexpansiveness of `stringProj` and `stringAvgProj`, cumulative step dissipation
  `Optimization.stringDissipation`, telescoping Pythagoras and single-string infimum-distance
  dissipation bounds, and uniform feasibility dissipation across `boundedStringPairs`.

## Main declarations

- `Optimization.stringProj`, `Optimization.stringProj_def`, `Optimization.stringProj_nil`,
  `Optimization.stringProj_cons`, `Optimization.stringProj_append`,
  `Optimization.stringProj_singleton`.
- `Optimization.IsFitStringSet`, `Optimization.isFitStringSet_def`,
  `Optimization.isFitStringSet_iff`, `Optimization.IsFitStringSet.ne_nil`,
  `Optimization.IsFitStringSet.length_pos`, `Optimization.IsFitStringSet.exists_mem`,
  `Optimization.IsFitStringSet.nonempty`.
- `Optimization.IsAdmissibleStringWeights`, `Optimization.isAdmissibleStringWeights_def`,
  `Optimization.isAdmissibleStringWeights_iff`,
  `Optimization.IsAdmissibleStringWeights.isFitStringSet`,
  `Optimization.IsAdmissibleStringWeights.pos`, `Optimization.IsAdmissibleStringWeights.nonneg`,
  `Optimization.IsAdmissibleStringWeights.sum_eq_one`,
  `Optimization.IsAdmissibleStringWeights.nonempty_index`, `Optimization.admissibleStringPairs`,
  `Optimization.admissibleStringPairs_def`, `Optimization.mem_admissibleStringPairs_iff`.
- `Optimization.stringAvgProj`, `Optimization.stringAvgProj_def`,
  `Optimization.stringAvgProj_singleton`.
- `Optimization.IsBoundedStringWeights`, `Optimization.isBoundedStringWeights_def`,
  `Optimization.isBoundedStringWeights_iff`,
  `Optimization.IsBoundedStringWeights.isAdmissibleStringWeights`,
  `Optimization.IsBoundedStringWeights.length_le`, `Optimization.IsBoundedStringWeights.le_weight`,
  `Optimization.IsBoundedStringWeights.one_le_qBar`, `Optimization.boundedStringPairs`,
  `Optimization.boundedStringPairs_def`, `Optimization.mem_boundedStringPairs_iff`,
  `Optimization.boundedStringPairs_subset_admissibleStringPairs`.
- `Optimization.stringProj_eq_self_of_mem_iInter`,
  `Optimization.stringAvgProj_eq_self_of_mem_iInter`,
  `Optimization.IsAdmissibleStringWeights.stringAvgProj_eq_self_of_mem_iInter`,
  `Optimization.fixedPoints_stringAvgProj_eq_iInter`.
- `Optimization.stringDissipation`, `Optimization.stringDissipation_def`,
  `Optimization.stringDissipation_nil`, `Optimization.stringDissipation_cons`,
  `Optimization.stringDissipation_nonneg`, `Optimization.norm_stringProj_sub_le`,
  `Optimization.lipschitzWith_one_stringProj`, `Optimization.norm_stringAvgProj_sub_le`,
  `Optimization.lipschitzWith_one_stringAvgProj`,
  `Optimization.IsAdmissibleStringWeights.lipschitzWith_one_stringAvgProj`,
  `Optimization.IsAdmissibleStringWeights.norm_stringAvgProj_sub_le`,
  `Optimization.norm_stringProj_sub_sq_le_sub_stringDissipation`,
  `Optimization.infDist_sq_le_length_mul_stringDissipation`,
  `Optimization.norm_stringProj_sub_sq_le_sub_infDist_sq_div`,
  `Optimization.norm_sub_stringProj_sq_le_length_mul_stringDissipation`,
  `Optimization.norm_sub_stringProj_sq_le`,
  `Optimization.norm_sub_stringAvgProj_sq_le`,
  `Optimization.norm_stringAvgProj_sub_sq_le_sub_div_mul_infDist_sq`,
  `Optimization.norm_sub_nearestPointProj_sq_le_mul_sub_stringAvgProj_sq`.

## References

* Kay Barshad, Yair Censor, Walaa Moursi, Tyler Weames, Henry Wolkowicz, *A necessary condition
  for the guarantee of the superiorization method*, arXiv:2502.03867 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped NNReal Topology

namespace Optimization

/-! ### String Projections, Fit String Sets, and String-Averaging Classes -/

section StringOperators

section StringProjDefs

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*} (Cfam : ι → Set X)

/-- The sequential *string projection* along an index list `t : List ι` with respect to a family of
subsets `Cfam : ι → Set X`, applying `Metric.nearestPointProj (Cfam i)` from left to right starting
at `x`. -/
noncomputable def stringProj (t : List ι) (x : X) : X :=
  t.foldl (fun z i ↦ Metric.nearestPointProj (Cfam i) z) x

/-- Definitional equality for `Optimization.stringProj`. -/
theorem stringProj_def (t : List ι) (x : X) :
    stringProj Cfam t x = t.foldl (fun z i ↦ Metric.nearestPointProj (Cfam i) z) x :=
  rfl

@[simp, grind =]
theorem stringProj_nil (x : X) : stringProj Cfam ([] : List ι) x = x := rfl

@[simp, grind =]
theorem stringProj_cons (i : ι) (t : List ι) (x : X) :
    stringProj Cfam (i :: t) x = stringProj Cfam t (Metric.nearestPointProj (Cfam i) x) :=
  rfl

/-- Concatenation law for `stringProj`: projecting along `t₁ ++ t₂` applies `t₁` then `t₂`. -/
@[grind =]
theorem stringProj_append (t₁ t₂ : List ι) (x : X) :
    stringProj Cfam (t₁ ++ t₂) x = stringProj Cfam t₂ (stringProj Cfam t₁ x) := by
  simp [stringProj_def]

@[grind =]
theorem stringProj_singleton (i : ι) (x : X) :
    stringProj Cfam [i] x = Metric.nearestPointProj (Cfam i) x :=
  rfl

end StringProjDefs

section StringWeightPredicates

variable {ι : Type*}

/-- A finite set of index strings `Ω : Finset (List ι)` is *fit* if every string in `Ω` is nonempty
and every index `i : ι` appears in at least one string `t ∈ Ω`. -/
def IsFitStringSet (Ω : Finset (List ι)) : Prop :=
  (∀ t ∈ Ω, t ≠ []) ∧ ∀ i : ι, ∃ t ∈ Ω, i ∈ t

/-- Definitional equality for `Optimization.IsFitStringSet`. -/
theorem isFitStringSet_def (Ω : Finset (List ι)) :
    IsFitStringSet Ω = ((∀ t ∈ Ω, t ≠ []) ∧ ∀ i : ι, ∃ t ∈ Ω, i ∈ t) :=
  rfl

@[simp, grind =]
theorem isFitStringSet_iff {Ω : Finset (List ι)} :
    IsFitStringSet Ω ↔ (∀ t ∈ Ω, t ≠ []) ∧ ∀ i : ι, ∃ t ∈ Ω, i ∈ t :=
  Iff.rfl

/-- Every string in a fit string set is nonempty. -/
theorem IsFitStringSet.ne_nil {Ω : Finset (List ι)} (hΩ : IsFitStringSet Ω) {t : List ι}
    (ht : t ∈ Ω) : t ≠ [] :=
  hΩ.1 t ht

/-- Every string in a fit string set has positive length. -/
theorem IsFitStringSet.length_pos {Ω : Finset (List ι)} (hΩ : IsFitStringSet Ω) {t : List ι}
    (ht : t ∈ Ω) : 0 < t.length :=
  List.length_pos_iff.mpr (hΩ.ne_nil ht)

/-- Every index `i : ι` belongs to at least one string in a fit string set `Ω`. -/
theorem IsFitStringSet.exists_mem {Ω : Finset (List ι)} (hΩ : IsFitStringSet Ω) (i : ι) :
    ∃ t ∈ Ω, i ∈ t :=
  hΩ.2 i

/-- Over a nonempty index type `ι`, every fit string set `Ω` is nonempty. -/
theorem IsFitStringSet.nonempty [Nonempty ι] {Ω : Finset (List ι)} (hΩ : IsFitStringSet Ω) :
    Ω.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨t, ht, _⟩ := hΩ.exists_mem i₀
  exact ⟨t, ht⟩

/-- A finite string set `Ω : Finset (List ι)` and weight map `w : List ι → ℝ` form *admissible
string weights* if `Ω` is fit, `0 < w t` for all `t ∈ Ω`, and `∑ t ∈ Ω, w t = 1`. -/
def IsAdmissibleStringWeights (Ω : Finset (List ι)) (w : List ι → ℝ) : Prop :=
  IsFitStringSet Ω ∧ (∀ t ∈ Ω, 0 < w t) ∧ ∑ t ∈ Ω, w t = 1

/-- Definitional equality for `Optimization.IsAdmissibleStringWeights`. -/
theorem isAdmissibleStringWeights_def (Ω : Finset (List ι)) (w : List ι → ℝ) :
    IsAdmissibleStringWeights Ω w =
      (IsFitStringSet Ω ∧ (∀ t ∈ Ω, 0 < w t) ∧ ∑ t ∈ Ω, w t = 1) :=
  rfl

@[simp, grind =]
theorem isAdmissibleStringWeights_iff {Ω : Finset (List ι)} {w : List ι → ℝ} :
    IsAdmissibleStringWeights Ω w ↔
      IsFitStringSet Ω ∧ (∀ t ∈ Ω, 0 < w t) ∧ ∑ t ∈ Ω, w t = 1 :=
  Iff.rfl

/-- Fitness of the underlying string set in `IsAdmissibleStringWeights`. -/
theorem IsAdmissibleStringWeights.isFitStringSet {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw : IsAdmissibleStringWeights Ω w) : IsFitStringSet Ω :=
  hw.1

/-- Strict positivity of weights on `Ω` in `IsAdmissibleStringWeights`. -/
theorem IsAdmissibleStringWeights.pos {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw : IsAdmissibleStringWeights Ω w) {t : List ι} (ht : t ∈ Ω) : 0 < w t :=
  hw.2.1 t ht

/-- Nonnegativity of weights on `Ω` in `IsAdmissibleStringWeights`. -/
theorem IsAdmissibleStringWeights.nonneg {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw : IsAdmissibleStringWeights Ω w) {t : List ι} (ht : t ∈ Ω) : 0 ≤ w t :=
  (hw.pos ht).le

/-- Unit-sum normalization of weights on `Ω` in `IsAdmissibleStringWeights`. -/
theorem IsAdmissibleStringWeights.sum_eq_one {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw : IsAdmissibleStringWeights Ω w) : ∑ t ∈ Ω, w t = 1 :=
  hw.2.2

/-- Every `IsAdmissibleStringWeights Ω w` witness forces the underlying index type `ι` to be
nonempty (since `∑ t ∈ Ω, w t = 1` selects a string `t ∈ Ω` and fitness gives `t ≠ []`). -/
theorem IsAdmissibleStringWeights.nonempty_index {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw : IsAdmissibleStringWeights Ω w) : Nonempty ι := by
  have hΩ_ne : Ω.Nonempty := Finset.nonempty_of_ne_empty fun h0 ↦ by
    have hsum := hw.sum_eq_one
    rw [h0, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨t, ht⟩ := hΩ_ne
  cases t with
  | nil => exact False.elim (hw.isFitStringSet.ne_nil ht rfl)
  | cons i _ => exact ⟨i⟩

/-- A string-weight pair `(Ω, w)` belongs to the uniform string-weight class with lower weight
bound `Δ : ℝ` and upper string-length bound `qBar : ℕ` if `(Ω, w)` is admissible and every `t ∈ Ω`
satisfies `t.length ≤ qBar` and `Δ ≤ w t`. -/
def IsBoundedStringWeights (Δ : ℝ) (qBar : ℕ) (Ω : Finset (List ι)) (w : List ι → ℝ) : Prop :=
  IsAdmissibleStringWeights Ω w ∧ ∀ t ∈ Ω, t.length ≤ qBar ∧ Δ ≤ w t

/-- Definitional equality for `Optimization.IsBoundedStringWeights`. -/
theorem isBoundedStringWeights_def (Δ : ℝ) (qBar : ℕ) (Ω : Finset (List ι)) (w : List ι → ℝ) :
    IsBoundedStringWeights Δ qBar Ω w =
      (IsAdmissibleStringWeights Ω w ∧ ∀ t ∈ Ω, t.length ≤ qBar ∧ Δ ≤ w t) :=
  rfl

@[simp, grind =]
theorem isBoundedStringWeights_iff {Δ : ℝ} {qBar : ℕ} {Ω : Finset (List ι)} {w : List ι → ℝ} :
    IsBoundedStringWeights Δ qBar Ω w ↔
      IsAdmissibleStringWeights Ω w ∧ ∀ t ∈ Ω, t.length ≤ qBar ∧ Δ ≤ w t :=
  Iff.rfl

/-- Underlying admissibility of weights in `IsBoundedStringWeights`. -/
theorem IsBoundedStringWeights.isAdmissibleStringWeights {Δ : ℝ} {qBar : ℕ}
    {Ω : Finset (List ι)} {w : List ι → ℝ} (hw : IsBoundedStringWeights Δ qBar Ω w) :
    IsAdmissibleStringWeights Ω w :=
  hw.1

/-- Upper string-length bound `t.length ≤ qBar` for `t ∈ Ω` in `IsBoundedStringWeights`. -/
theorem IsBoundedStringWeights.length_le {Δ : ℝ} {qBar : ℕ} {Ω : Finset (List ι)}
    {w : List ι → ℝ} (hw : IsBoundedStringWeights Δ qBar Ω w) {t : List ι} (ht : t ∈ Ω) :
    t.length ≤ qBar :=
  (hw.2 t ht).1

/-- Lower weight bound `Δ ≤ w t` for `t ∈ Ω` in `IsBoundedStringWeights`. -/
theorem IsBoundedStringWeights.le_weight {Δ : ℝ} {qBar : ℕ} {Ω : Finset (List ι)}
    {w : List ι → ℝ} (hw : IsBoundedStringWeights Δ qBar Ω w) {t : List ι} (ht : t ∈ Ω) :
    Δ ≤ w t :=
  (hw.2 t ht).2

/-- Over a nonempty index type `ι`, any `IsBoundedStringWeights Δ qBar Ω w` witness forces
`1 ≤ qBar`. -/
theorem IsBoundedStringWeights.one_le_qBar [Nonempty ι] {Δ : ℝ} {qBar : ℕ}
    {Ω : Finset (List ι)} {w : List ι → ℝ} (hw : IsBoundedStringWeights Δ qBar Ω w) :
    1 ≤ qBar := by
  obtain ⟨t, ht⟩ := hw.isAdmissibleStringWeights.isFitStringSet.nonempty
  exact (Nat.succ_le_of_lt (hw.isAdmissibleStringWeights.isFitStringSet.length_pos ht)).trans
    (hw.length_le ht)

end StringWeightPredicates

/-- The class `𝓜` of all admissible `(Ω, w)` string-weight pairs over an index type `ι`. -/
def admissibleStringPairs (ι : Type*) : Set (Finset (List ι) × (List ι → ℝ)) :=
  {p | IsAdmissibleStringWeights p.1 p.2}

/-- Definitional equality for `Optimization.admissibleStringPairs`. -/
theorem admissibleStringPairs_def (ι : Type*) :
    admissibleStringPairs ι = {p | IsAdmissibleStringWeights p.1 p.2} :=
  rfl

@[simp, grind =]
theorem mem_admissibleStringPairs_iff {ι : Type*} {p : Finset (List ι) × (List ι → ℝ)} :
    p ∈ admissibleStringPairs ι ↔ IsAdmissibleStringWeights p.1 p.2 :=
  Iff.rfl

/-- The convex *string-averaging projection operator* `P_{Ω, w}` associated with a family
`Cfam : ι → Set X`, finite string set `Ω : Finset (List ι)`, and weights `w : List ι → ℝ`, defined
by `∑ t ∈ Ω, w t • stringProj Cfam t x`. -/
noncomputable def stringAvgProj {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    {ι : Type*} (Cfam : ι → Set X) (Ω : Finset (List ι)) (w : List ι → ℝ) (x : X) : X :=
  ∑ t ∈ Ω, w t • stringProj Cfam t x

/-- Definitional equality for `Optimization.stringAvgProj`. -/
theorem stringAvgProj_def {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    {ι : Type*} (Cfam : ι → Set X) (Ω : Finset (List ι)) (w : List ι → ℝ) (x : X) :
    stringAvgProj Cfam Ω w x = ∑ t ∈ Ω, w t • stringProj Cfam t x :=
  rfl

@[simp, grind =]
theorem stringAvgProj_singleton {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    {ι : Type*} (Cfam : ι → Set X) (t : List ι) (w : List ι → ℝ) (x : X) :
    stringAvgProj Cfam {t} w x = w t • stringProj Cfam t x := by
  simp [stringAvgProj_def]

/-- The uniform string-weight class `𝓜_*(Δ, qBar)` of pairs `(Ω, w)` satisfying
`IsBoundedStringWeights Δ qBar Ω w`. -/
def boundedStringPairs (ι : Type*) (Δ : ℝ) (qBar : ℕ) : Set (Finset (List ι) × (List ι → ℝ)) :=
  {p | IsBoundedStringWeights Δ qBar p.1 p.2}

/-- Definitional equality for `Optimization.boundedStringPairs`. -/
theorem boundedStringPairs_def (ι : Type*) (Δ : ℝ) (qBar : ℕ) :
    boundedStringPairs ι Δ qBar = {p | IsBoundedStringWeights Δ qBar p.1 p.2} :=
  rfl

@[simp, grind =]
theorem mem_boundedStringPairs_iff {ι : Type*} {Δ : ℝ} {qBar : ℕ}
    {p : Finset (List ι) × (List ι → ℝ)} :
    p ∈ boundedStringPairs ι Δ qBar ↔ IsBoundedStringWeights Δ qBar p.1 p.2 :=
  Iff.rfl

/-- Every uniform string-weight class `boundedStringPairs ι Δ qBar` is contained in
`admissibleStringPairs ι`. -/
theorem boundedStringPairs_subset_admissibleStringPairs (ι : Type*) (Δ : ℝ) (qBar : ℕ) :
    boundedStringPairs ι Δ qBar ⊆ admissibleStringPairs ι :=
  fun _ hp ↦ hp.1

end StringOperators

/-! ### String Fixed Points, Nonexpansiveness, and Feasibility Dissipation -/

section StringFixedPoints

/-- Every point `z ∈ ⋂ i, Cfam i` is fixed by `stringProj Cfam t` for any index list `t` in a
metric space (requiring neither closedness nor convexity). -/
theorem stringProj_eq_self_of_mem_iInter {X : Type*} [MetricSpace X] {ι : Type*}
    {Cfam : ι → Set X} (t : List ι) {z : X} (hz : z ∈ ⋂ i, Cfam i) :
    stringProj Cfam t z = z := by
  induction t with
  | nil => rfl
  | cons j rest ih =>
    rw [stringProj_cons, Metric.nearestPointProj_of_mem (Set.mem_iInter.mp hz j), ih]

/-- Whenever `∑ t ∈ Ω, w t = 1`, every point `z ∈ ⋂ i, Cfam i` is fixed by
`stringAvgProj Cfam Ω w`. -/
theorem stringAvgProj_eq_self_of_mem_iInter {X : Type*} [MetricSpace X] [AddCommMonoid X]
    [Module ℝ X] {ι : Type*} {Cfam : ι → Set X} {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw_sum : ∑ t ∈ Ω, w t = 1) {z : X} (hz : z ∈ ⋂ i, Cfam i) :
    stringAvgProj Cfam Ω w z = z := by
  rw [stringAvgProj_def]
  calc ∑ t ∈ Ω, w t • stringProj Cfam t z
      = ∑ t ∈ Ω, w t • z :=
        Finset.sum_congr rfl fun t _ ↦ by rw [stringProj_eq_self_of_mem_iInter t hz]
    _ = (∑ t ∈ Ω, w t) • z := Finset.sum_smul.symm
    _ = z := by rw [hw_sum, one_smul]

/-- For admissible string weights `(Ω, w)`, every `z ∈ ⋂ i, Cfam i` is fixed by
`stringAvgProj Cfam Ω w`. -/
theorem IsAdmissibleStringWeights.stringAvgProj_eq_self_of_mem_iInter {X : Type*} [MetricSpace X]
    [AddCommMonoid X] [Module ℝ X] {ι : Type*} {Cfam : ι → Set X} {Ω : Finset (List ι)}
    {w : List ι → ℝ} (hw : IsAdmissibleStringWeights Ω w) {z : X} (hz : z ∈ ⋂ i, Cfam i) :
    stringAvgProj Cfam Ω w z = z :=
  Optimization.stringAvgProj_eq_self_of_mem_iInter hw.sum_eq_one hz

end StringFixedPoints

section StringCalculus

/-- Cumulative squared-step dissipation `∑_{s=1}^{q} ‖u^{(s)} - u^{(s-1)}‖ ^ 2` along the
sequential string projection `stringProj Cfam t u`. -/
noncomputable def stringDissipation {X : Type*} [SeminormedAddCommGroup X] {ι : Type*}
    (Cfam : ι → Set X) : List ι → X → ℝ
  | [], _ => 0
  | j :: rest, u =>
    ‖u - Metric.nearestPointProj (Cfam j) u‖ ^ 2 +
      stringDissipation Cfam rest (Metric.nearestPointProj (Cfam j) u)

/-- Stepwise definitional equation for `Optimization.stringDissipation`. -/
theorem stringDissipation_def {X : Type*} [SeminormedAddCommGroup X] {ι : Type*}
    (Cfam : ι → Set X) :
    ∀ (t : List ι) (u : X),
      stringDissipation Cfam t u =
        match t with
        | [] => 0
        | j :: rest =>
          ‖u - Metric.nearestPointProj (Cfam j) u‖ ^ 2 +
            stringDissipation Cfam rest (Metric.nearestPointProj (Cfam j) u)
  | [], _ => rfl
  | _ :: _, _ => rfl

/-- Along the empty string `[]`, `stringDissipation` vanishes. -/
@[simp, grind =]
theorem stringDissipation_nil {X : Type*} [SeminormedAddCommGroup X] {ι : Type*}
    (Cfam : ι → Set X) (u : X) :
    stringDissipation Cfam ([] : List ι) u = 0 :=
  rfl

/-- Recursive step of `stringDissipation` on `j :: rest`. -/
@[simp, grind =]
theorem stringDissipation_cons {X : Type*} [SeminormedAddCommGroup X] {ι : Type*}
    (Cfam : ι → Set X) (j : ι) (rest : List ι) (u : X) :
    stringDissipation Cfam (j :: rest) u =
      ‖u - Metric.nearestPointProj (Cfam j) u‖ ^ 2 +
        stringDissipation Cfam rest (Metric.nearestPointProj (Cfam j) u) :=
  rfl

/-- Nonnegativity of `stringDissipation Cfam t u`. -/
theorem stringDissipation_nonneg {X : Type*} [SeminormedAddCommGroup X] {ι : Type*}
    (Cfam : ι → Set X) (t : List ι) (u : X) :
    0 ≤ stringDissipation Cfam t u := by
  induction t generalizing u with
  | nil => simp
  | cons j rest ih =>
    rw [stringDissipation_cons]
    exact add_nonneg (sq_nonneg _) (ih _)

private lemma norm_sum_smul_sq_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {α : Type*} {s : Finset α} {w : α → ℝ} (hw_nn : ∀ a ∈ s, 0 ≤ w a)
    (hw_sum : ∑ a ∈ s, w a = 1) (g : α → X) :
    ‖∑ a ∈ s, w a • g a‖ ^ 2 ≤ ∑ a ∈ s, w a * ‖g a‖ ^ 2 := by
  set m : ℝ := ∑ a ∈ s, w a * ‖g a‖
  have hnorm_le : ‖∑ a ∈ s, w a • g a‖ ≤ m := by
    calc ‖∑ a ∈ s, w a • g a‖
        ≤ ∑ a ∈ s, ‖w a • g a‖ := norm_sum_le s _
      _ = m := Finset.sum_congr rfl fun a ha ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn a ha)]
  have hsq_le : ‖∑ a ∈ s, w a • g a‖ ^ 2 ≤ m ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hvar_nn : 0 ≤ ∑ a ∈ s, w a * (‖g a‖ - m) ^ 2 :=
    Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw_nn a ha) (sq_nonneg _)
  have hvar_eq :
      ∑ a ∈ s, w a * (‖g a‖ - m) ^ 2 = (∑ a ∈ s, w a * ‖g a‖ ^ 2) - m ^ 2 := by
    have hexp : ∀ a ∈ s,
        w a * (‖g a‖ - m) ^ 2 =
          w a * ‖g a‖ ^ 2 - 2 * m * (w a * ‖g a‖) + m ^ 2 * w a := fun a _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hw_sum]
    change (∑ a ∈ s, w a * ‖g a‖ ^ 2) - 2 * m * m + m ^ 2 * 1 = _
    ring
  linarith

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {ι : Type*}

/-- Norm nonexpansiveness of `stringProj` across nonempty closed convex subsets of a complete real
inner product space: `‖stringProj Cfam t x - stringProj Cfam t y‖ ≤ ‖x - y‖`. -/
theorem norm_stringProj_sub_le {Cfam : ι → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i)) (t : List ι)
    (x y : X) :
    ‖stringProj Cfam t x - stringProj Cfam t y‖ ≤ ‖x - y‖ := by
  induction t generalizing x y with
  | nil => rfl
  | cons j rest ih =>
    rw [stringProj_cons, stringProj_cons]
    exact (ih _ _).trans
      (Metric.norm_nearestPointProj_sub_le (hC_ne j) (hC_closed j) (hC_conv j) x y)

/-- In a complete real inner product space, `stringProj Cfam t` across nonempty closed convex sets
is $1$-Lipschitz. -/
theorem lipschitzWith_one_stringProj {Cfam : ι → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i)) (t : List ι) :
    LipschitzWith 1 (stringProj Cfam t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using norm_stringProj_sub_le hC_ne hC_closed hC_conv t x y

/-- Norm nonexpansiveness of `stringAvgProj` for any convex weights (`0 ≤ w t` on `Ω` and
`∑ t ∈ Ω, w t = 1`) across nonempty closed convex sets in a complete real inner product space. -/
theorem norm_stringAvgProj_sub_le {Cfam : ι → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : Finset (List ι)} {w : List ι → ℝ} (hw_nn : ∀ t ∈ Ω, 0 ≤ w t)
    (hw_sum : ∑ t ∈ Ω, w t = 1) (x y : X) :
    ‖stringAvgProj Cfam Ω w x - stringAvgProj Cfam Ω w y‖ ≤ ‖x - y‖ := by
  rw [stringAvgProj_def, stringAvgProj_def, ← Finset.sum_sub_distrib]
  have hsub :
      ∑ t ∈ Ω, (w t • stringProj Cfam t x - w t • stringProj Cfam t y) =
        ∑ t ∈ Ω, w t • (stringProj Cfam t x - stringProj Cfam t y) :=
    Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  rw [hsub]
  calc ‖∑ t ∈ Ω, w t • (stringProj Cfam t x - stringProj Cfam t y)‖
      ≤ ∑ t ∈ Ω, ‖w t • (stringProj Cfam t x - stringProj Cfam t y)‖ := norm_sum_le Ω _
    _ = ∑ t ∈ Ω, w t * ‖stringProj Cfam t x - stringProj Cfam t y‖ :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn t ht)]
    _ ≤ ∑ t ∈ Ω, w t * ‖x - y‖ :=
        Finset.sum_le_sum fun t ht ↦
          mul_le_mul_of_nonneg_left (norm_stringProj_sub_le hC_ne hC_closed hC_conv t x y)
            (hw_nn t ht)
    _ = (∑ t ∈ Ω, w t) * ‖x - y‖ := (Finset.sum_mul Ω w ‖x - y‖).symm
    _ = ‖x - y‖ := by rw [hw_sum, one_mul]

/-- $1$-Lipschitz continuity of `stringAvgProj` for any convex weights (`0 ≤ w t` on `Ω` and
`∑ t ∈ Ω, w t = 1`) across nonempty closed convex sets in a complete real inner product space. -/
theorem lipschitzWith_one_stringAvgProj {Cfam : ι → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : Finset (List ι)} {w : List ι → ℝ} (hw_nn : ∀ t ∈ Ω, 0 ≤ w t)
    (hw_sum : ∑ t ∈ Ω, w t = 1) :
    LipschitzWith 1 (stringAvgProj Cfam Ω w) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using
      norm_stringAvgProj_sub_le hC_ne hC_closed hC_conv hw_nn hw_sum x y

/-- $1$-Lipschitz continuity of `stringAvgProj` for admissible string weights. -/
theorem IsAdmissibleStringWeights.lipschitzWith_one_stringAvgProj {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw : IsAdmissibleStringWeights Ω w) :
    LipschitzWith 1 (stringAvgProj Cfam Ω w) :=
  Optimization.lipschitzWith_one_stringAvgProj hC_ne hC_closed hC_conv
    (fun _ ht ↦ hw.nonneg ht) hw.sum_eq_one

/-- Norm nonexpansiveness of `stringAvgProj` for admissible string weights. -/
theorem IsAdmissibleStringWeights.norm_stringAvgProj_sub_le {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw : IsAdmissibleStringWeights Ω w) (x y : X) :
    ‖stringAvgProj Cfam Ω w x - stringAvgProj Cfam Ω w y‖ ≤ ‖x - y‖ :=
  Optimization.norm_stringAvgProj_sub_le hC_ne hC_closed hC_conv
    (fun _ ht ↦ hw.nonneg ht) hw.sum_eq_one x y

/-- Telescoping Pythagoras inequality along an index string `t`: for every `u : X` and
`z ∈ ⋂ i, Cfam i`,
`‖stringProj Cfam t u - z‖ ^ 2 ≤ ‖u - z‖ ^ 2 - stringDissipation Cfam t u`. -/
theorem norm_stringProj_sub_sq_le_sub_stringDissipation {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (t : List ι) (u : X) {z : X} (hz : z ∈ ⋂ i, Cfam i) :
    ‖stringProj Cfam t u - z‖ ^ 2 ≤ ‖u - z‖ ^ 2 - stringDissipation Cfam t u := by
  induction t generalizing u with
  | nil => simp
  | cons j rest ih =>
    rw [stringProj_cons, stringDissipation_cons]
    have hstep :=
      Metric.norm_nearestPointProj_sub_sq_le (hC_ne j) (hC_closed j) (hC_conv j) u
        (Set.mem_iInter.mp hz j)
    have hrest := ih (Metric.nearestPointProj (Cfam j) u)
    linarith

private lemma exists_mem_and_norm_sub_sq_le_mul_stringDissipation {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {t : List ι} {i : ι} (hi : i ∈ t) (u : X) :
    ∃ v ∈ Cfam i, ∃ s : ℕ, 1 ≤ s ∧ s ≤ t.length ∧
      ‖u - v‖ ^ 2 ≤ (s : ℝ) * stringDissipation Cfam t u := by
  induction t generalizing u with
  | nil => cases hi
  | cons j rest ih =>
    set p : X := Metric.nearestPointProj (Cfam j) u
    have hp_mem : p ∈ Cfam j :=
      Metric.nearestPointProj_mem_of_isClosed_convex (hC_ne j) (hC_closed j) (hC_conv j) u
    rcases List.mem_cons.mp hi with rfl | hi_rest
    · refine ⟨p, hp_mem, 1, le_rfl, by simp, ?_⟩
      rw [stringDissipation_cons, Nat.cast_one, one_mul]
      linarith [stringDissipation_nonneg Cfam rest p]
    · obtain ⟨v, hv_mem, s, hs_one, hs_le, hsv⟩ := ih hi_rest p
      refine ⟨v, hv_mem, s + 1, by omega, by simpa using hs_le, ?_⟩
      rw [stringDissipation_cons, Nat.cast_add, Nat.cast_one]
      set a : ℝ := ‖u - p‖
      set b : ℝ := ‖p - v‖
      set S : ℝ := stringDissipation Cfam rest p
      set k : ℝ := (s : ℝ)
      have hk_one : 1 ≤ k := Nat.one_le_cast.mpr hs_one
      have hk_pos : 0 < k := by linarith
      have htri : ‖u - v‖ ^ 2 ≤ (a + b) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub u p v) 2
      have hmul : k * (a + b) ^ 2 ≤ k * ((k + 1) * (a ^ 2 + S)) := by
        have hdiff_nn : 0 ≤ (k + 1) * (k * S - b ^ 2) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [sq_nonneg (k * a - b)]
      exact htri.trans (le_of_mul_le_mul_left hmul hk_pos)

/-- If an index `i` occurs in a string `t`, the squared distance from `u` to `Cfam i` is bounded
by `(t.length : ℝ) * stringDissipation Cfam t u`. -/
theorem infDist_sq_le_length_mul_stringDissipation {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {t : List ι} {i : ι} (hi : i ∈ t) (u : X) :
    (Metric.infDist u (Cfam i)) ^ 2 ≤ (t.length : ℝ) * stringDissipation Cfam t u := by
  obtain ⟨v, hv_mem, s, _, hs_le, hsv⟩ :=
    exists_mem_and_norm_sub_sq_le_mul_stringDissipation hC_ne hC_closed hC_conv hi u
  have hdist : Metric.infDist u (Cfam i) ≤ ‖u - v‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hv_mem
  calc (Metric.infDist u (Cfam i)) ^ 2
      ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
    _ ≤ (s : ℝ) * stringDissipation Cfam t u := hsv
    _ ≤ (t.length : ℝ) * stringDissipation Cfam t u :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs_le) (stringDissipation_nonneg Cfam t u)

/-- Single-string feasibility dissipation inequality: for any `z ∈ ⋂ j, Cfam j`, `u : X`,
`t : List ι`, and `i ∈ t`,
`‖stringProj Cfam t u - z‖ ^ 2 ≤ ‖u - z‖ ^ 2 - (Metric.infDist u (Cfam i)) ^ 2 / (t.length : ℝ)`. -/
theorem norm_stringProj_sub_sq_le_sub_infDist_sq_div {Cfam : ι → Set X}
    (hC_ne : ∀ j, (Cfam j).Nonempty) (hC_closed : ∀ j, IsClosed (Cfam j))
    (hC_conv : ∀ j, Convex ℝ (Cfam j)) {t : List ι} {i : ι} (hi : i ∈ t) (u : X) {z : X}
    (hz : z ∈ ⋂ j, Cfam j) :
    ‖stringProj Cfam t u - z‖ ^ 2 ≤
      ‖u - z‖ ^ 2 - (Metric.infDist u (Cfam i)) ^ 2 / (t.length : ℝ) := by
  have ht_pos : (0 : ℝ) < t.length := Nat.cast_pos.mpr (List.length_pos_of_mem hi)
  have hdiv : (Metric.infDist u (Cfam i)) ^ 2 / (t.length : ℝ) ≤ stringDissipation Cfam t u :=
    (div_le_iff₀ ht_pos).mpr
      (mul_comm (t.length : ℝ) _ ▸
        infDist_sq_le_length_mul_stringDissipation hC_ne hC_closed hC_conv hi u)
  linarith [norm_stringProj_sub_sq_le_sub_stringDissipation hC_ne hC_closed hC_conv t u hz]

private lemma norm_stringAvgProj_sub_sq_le_sub_weight_div {Cfam : ι → Set X}
    (hC_ne : ∀ j, (Cfam j).Nonempty) (hC_closed : ∀ j, IsClosed (Cfam j))
    (hC_conv : ∀ j, Convex ℝ (Cfam j)) {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw : IsAdmissibleStringWeights Ω w) {tStar : List ι} (htStar : tStar ∈ Ω) {i : ι}
    (hi : i ∈ tStar) (u : X) {z : X} (hz : z ∈ ⋂ j, Cfam j) :
    ‖stringAvgProj Cfam Ω w u - z‖ ^ 2 ≤
      ‖u - z‖ ^ 2 - (w tStar / (tStar.length : ℝ)) * (Metric.infDist u (Cfam i)) ^ 2 := by
  classical
  have hsub_eq :
      stringAvgProj Cfam Ω w u - z = ∑ t ∈ Ω, w t • (stringProj Cfam t u - z) := by
    rw [stringAvgProj_def]
    calc (∑ t ∈ Ω, w t • stringProj Cfam t u) - z
        = (∑ t ∈ Ω, w t • stringProj Cfam t u) - (∑ t ∈ Ω, w t) • z := by
            rw [hw.sum_eq_one, one_smul]
      _ = (∑ t ∈ Ω, w t • stringProj Cfam t u) - ∑ t ∈ Ω, w t • z := by
            rw [Finset.sum_smul]
      _ = ∑ t ∈ Ω, w t • (stringProj Cfam t u - z) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  have hconv_sq :
      ‖stringAvgProj Cfam Ω w u - z‖ ^ 2 ≤ ∑ t ∈ Ω, w t * ‖stringProj Cfam t u - z‖ ^ 2 := by
    rw [hsub_eq]
    exact norm_sum_smul_sq_le (fun _ ht ↦ hw.nonneg ht) hw.sum_eq_one _
  have htStar_bound :
      w tStar * ‖stringProj Cfam tStar u - z‖ ^ 2 ≤
        w tStar * ‖u - z‖ ^ 2 -
          (w tStar / (tStar.length : ℝ)) * (Metric.infDist u (Cfam i)) ^ 2 := by
    have h1 := norm_stringProj_sub_sq_le_sub_infDist_sq_div hC_ne hC_closed hC_conv hi u hz
    have hmul := mul_le_mul_of_nonneg_left h1 (hw.nonneg htStar)
    calc w tStar * ‖stringProj Cfam tStar u - z‖ ^ 2
        ≤ w tStar * (‖u - z‖ ^ 2 - (Metric.infDist u (Cfam i)) ^ 2 / (tStar.length : ℝ)) := hmul
      _ = w tStar * ‖u - z‖ ^ 2 -
            (w tStar / (tStar.length : ℝ)) * (Metric.infDist u (Cfam i)) ^ 2 := by ring
  have herase_bound :
      ∑ t ∈ Ω.erase tStar, w t * ‖stringProj Cfam t u - z‖ ^ 2 ≤
        ∑ t ∈ Ω.erase tStar, w t * ‖u - z‖ ^ 2 := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hle : ‖stringProj Cfam t u - z‖ ≤ ‖u - z‖ := by
      simpa [stringProj_eq_self_of_mem_iInter t hz] using
        norm_stringProj_sub_le hC_ne hC_closed hC_conv t u z
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2)
      (hw.nonneg (Finset.mem_of_mem_erase ht))
  have hsum_norm :
      w tStar * ‖u - z‖ ^ 2 + ∑ t ∈ Ω.erase tStar, w t * ‖u - z‖ ^ 2 = ‖u - z‖ ^ 2 := by
    rw [Finset.add_sum_erase Ω (fun t ↦ w t * ‖u - z‖ ^ 2) htStar,
      ← Finset.sum_mul, hw.sum_eq_one, one_mul]
  have hsplit :=
    (Finset.add_sum_erase Ω (fun t ↦ w t * ‖stringProj Cfam t u - z‖ ^ 2) htStar).symm
  linarith

/-- Exact fixed-point characterization for admissible string-averaging operators: when
`(⋂ i, Cfam i).Nonempty`, `Function.fixedPoints (stringAvgProj Cfam Ω w) = ⋂ i, Cfam i`. -/
theorem fixedPoints_stringAvgProj_eq_iInter {Cfam : ι → Set X}
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    (hInter : (⋂ i, Cfam i).Nonempty) {Ω : Finset (List ι)} {w : List ι → ℝ}
    (hw : IsAdmissibleStringWeights Ω w) :
    Function.fixedPoints (stringAvgProj Cfam Ω w) = ⋂ i, Cfam i := by
  have hC_ne : ∀ i, (Cfam i).Nonempty := fun i ↦ hInter.mono (Set.iInter_subset Cfam i)
  ext u
  simp only [Function.mem_fixedPoints]
  refine ⟨fun hfix ↦ Set.mem_iInter.mpr fun i ↦ ?_,
    fun hu ↦ hw.stringAvgProj_eq_self_of_mem_iInter hu⟩
  obtain ⟨z, hz⟩ := hInter
  obtain ⟨tStar, htStar, hi⟩ := hw.isFitStringSet.exists_mem i
  have hdiss :=
    norm_stringAvgProj_sub_sq_le_sub_weight_div hC_ne hC_closed hC_conv hw htStar hi u hz
  rw [hfix] at hdiss
  have hcoef_pos : 0 < w tStar / (tStar.length : ℝ) :=
    div_pos (hw.pos htStar) (Nat.cast_pos.mpr (hw.isFitStringSet.length_pos htStar))
  have hprod_le : (w tStar / (tStar.length : ℝ)) * (Metric.infDist u (Cfam i)) ^ 2 ≤ 0 := by
    linarith
  have hsq_le : (Metric.infDist u (Cfam i)) ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    linarith [mul_pos hcoef_pos hpos]
  have hsq_eq : (Metric.infDist u (Cfam i)) ^ 2 = 0 :=
    le_antisymm hsq_le (sq_nonneg _)
  have hdist_zero : Metric.infDist u (Cfam i) = 0 := sq_eq_zero_iff.mp hsq_eq
  exact ((hC_closed i).mem_iff_infDist_zero (hC_ne i)).mpr hdist_zero

/-- **Uniform feasibility dissipation** across `IsBoundedStringWeights Δ qBar Ω w` (`0 < Δ`): for
every `z ∈ ⋂ i, Cfam i`, `u : X`, and `i : ι`,
`‖stringAvgProj Cfam Ω w u - z‖ ^ 2 ≤ ‖u - z‖ ^ 2 - (Δ / (qBar : ℝ)) * (infDist u (Cfam i)) ^ 2`. -/
theorem norm_stringAvgProj_sub_sq_le_sub_div_mul_infDist_sq {Cfam : ι → Set X}
    (hC_ne : ∀ j, (Cfam j).Nonempty) (hC_closed : ∀ j, IsClosed (Cfam j))
    (hC_conv : ∀ j, Convex ℝ (Cfam j)) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : Finset (List ι)} {w : List ι → ℝ} (hw : IsBoundedStringWeights Δ qBar Ω w)
    {z : X} (hz : z ∈ ⋂ j, Cfam j) (u : X) (i : ι) :
    ‖stringAvgProj Cfam Ω w u - z‖ ^ 2 ≤
      ‖u - z‖ ^ 2 - (Δ / (qBar : ℝ)) * (Metric.infDist u (Cfam i)) ^ 2 := by
  obtain ⟨tStar, htStar, hi⟩ := hw.isAdmissibleStringWeights.isFitStringSet.exists_mem i
  have hdiss :=
    norm_stringAvgProj_sub_sq_le_sub_weight_div hC_ne hC_closed hC_conv
      hw.isAdmissibleStringWeights htStar hi u hz
  have ht_pos : (0 : ℝ) < tStar.length :=
    Nat.cast_pos.mpr (hw.isAdmissibleStringWeights.isFitStringSet.length_pos htStar)
  have hlen_le : (tStar.length : ℝ) ≤ qBar := Nat.cast_le.mpr (hw.length_le htStar)
  have hcoef_le : Δ / (qBar : ℝ) ≤ w tStar / (tStar.length : ℝ) :=
    calc Δ / (qBar : ℝ)
        ≤ Δ / (tStar.length : ℝ) := div_le_div_of_nonneg_left hΔ.le ht_pos hlen_le
      _ ≤ w tStar / (tStar.length : ℝ) :=
          div_le_div_of_nonneg_right (hw.le_weight htStar) ht_pos.le
  have hmul_le :
      (Δ / (qBar : ℝ)) * (Metric.infDist u (Cfam i)) ^ 2 ≤
        (w tStar / (tStar.length : ℝ)) * (Metric.infDist u (Cfam i)) ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
  linarith

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Total string displacement bound via discrete Cauchy–Schwarz: for any index string `t : List ι`
and `u : X`, `‖u - stringProj Cfam t u‖ ^ 2 ≤ (t.length : ℝ) * stringDissipation Cfam t u`. -/
theorem norm_sub_stringProj_sq_le_length_mul_stringDissipation {Cfam : ι → Set X}
    (t : List ι) (u : X) :
    ‖u - stringProj Cfam t u‖ ^ 2 ≤ (t.length : ℝ) * stringDissipation Cfam t u := by
  induction t generalizing u with
  | nil => simp
  | cons j rest ih =>
    set p : X := Metric.nearestPointProj (Cfam j) u
    rw [stringProj_cons, stringDissipation_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hlen : rest.length = 0
    · obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hlen
      simp
    · set k : ℝ := (rest.length : ℝ)
      have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen)
      set a : ℝ := ‖u - p‖
      set b : ℝ := ‖p - stringProj Cfam rest p‖
      set S : ℝ := stringDissipation Cfam rest p
      have hrest : b ^ 2 ≤ k * S := ih p
      have htri : ‖u - stringProj Cfam rest p‖ ^ 2 ≤ (a + b) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_norm_sub_add_norm_sub u p (stringProj Cfam rest p)) 2
      have hmul : k * (a + b) ^ 2 ≤ k * ((k + 1) * (a ^ 2 + S)) := by
        have hdiff_nn : 0 ≤ (k + 1) * (k * S - b ^ 2) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [sq_nonneg (k * a - b)]
      exact htri.trans (le_of_mul_le_mul_left hmul hk_pos)

/-- String-projection step-residual Fejér descent: for any `t : List ι`, `u : X`, and
`z ∈ ⋂ i, Cfam i`,
`‖u - stringProj Cfam t u‖ ^ 2 ≤ (t.length : ℝ) * (‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2)`. -/
theorem norm_sub_stringProj_sq_le {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (t : List ι) (u : X) {z : X} (hz : z ∈ ⋂ i, Cfam i) :
    ‖u - stringProj Cfam t u‖ ^ 2 ≤
      (t.length : ℝ) * (‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2) := by
  refine (norm_sub_stringProj_sq_le_length_mul_stringDissipation t u).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t.length)
  linarith [norm_stringProj_sub_sq_le_sub_stringDissipation hC_ne hC_closed hC_conv t u hz]

/-- Step-residual Fejér descent for `stringAvgProj` under `IsBoundedStringWeights Δ qBar Ω w`: for
every `u : X` and `z ∈ ⋂ i, Cfam i`,
`‖u - stringAvgProj Cfam Ω w u‖ ^ 2 ≤
  (qBar : ℝ) * (‖u - z‖ ^ 2 - ‖stringAvgProj Cfam Ω w u - z‖ ^ 2)`. -/
theorem norm_sub_stringAvgProj_sq_le {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {Δ : ℝ} {qBar : ℕ}
    {Ω : Finset (List ι)} {w : List ι → ℝ} (hw : IsBoundedStringWeights Δ qBar Ω w)
    (u : X) {z : X} (hz : z ∈ ⋂ i, Cfam i) :
    ‖u - stringAvgProj Cfam Ω w u‖ ^ 2 ≤
      (qBar : ℝ) * (‖u - z‖ ^ 2 - ‖stringAvgProj Cfam Ω w u - z‖ ^ 2) := by
  have hw_adm := hw.isAdmissibleStringWeights
  have hw_nn : ∀ t ∈ Ω, 0 ≤ w t := fun _ ht ↦ hw_adm.nonneg ht
  have hsub_u : u - stringAvgProj Cfam Ω w u = ∑ t ∈ Ω, w t • (u - stringProj Cfam t u) := by
    rw [stringAvgProj_def, Finset.sum_congr rfl fun t _ ↦ smul_sub (w t) u (stringProj Cfam t u),
      Finset.sum_sub_distrib, ← Finset.sum_smul, hw_adm.sum_eq_one, one_smul]
  have hsub_z : stringAvgProj Cfam Ω w u - z = ∑ t ∈ Ω, w t • (stringProj Cfam t u - z) := by
    rw [stringAvgProj_def, Finset.sum_congr rfl fun t _ ↦ smul_sub (w t) (stringProj Cfam t u) z,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hw_adm.sum_eq_one, one_smul]
  have hjen_u : ‖u - stringAvgProj Cfam Ω w u‖ ^ 2 ≤
      ∑ t ∈ Ω, w t * ‖u - stringProj Cfam t u‖ ^ 2 := by
    rw [hsub_u]
    exact norm_sum_smul_sq_le hw_nn hw_adm.sum_eq_one _
  have hjen_z : ‖stringAvgProj Cfam Ω w u - z‖ ^ 2 ≤
      ∑ t ∈ Ω, w t * ‖stringProj Cfam t u - z‖ ^ 2 := by
    rw [hsub_z]
    exact norm_sum_smul_sq_le hw_nn hw_adm.sum_eq_one _
  have hterm : ∀ t ∈ Ω, w t * ‖u - stringProj Cfam t u‖ ^ 2 ≤
      (qBar : ℝ) * (w t * (‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2)) := fun t ht ↦ by
    have hdiff_nn : 0 ≤ ‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2 := by
      have hle : ‖stringProj Cfam t u - z‖ ≤ ‖u - z‖ := by
        simpa [stringProj_eq_self_of_mem_iInter t hz] using
          norm_stringProj_sub_le hC_ne hC_closed hC_conv t u z
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    have hstep := (norm_sub_stringProj_sq_le hC_ne hC_closed hC_conv t u hz).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hw.length_le ht)) hdiff_nn)
    calc w t * ‖u - stringProj Cfam t u‖ ^ 2
        ≤ w t * ((qBar : ℝ) * (‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep (hw_nn t ht)
      _ = (qBar : ℝ) * (w t * (‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2)) := by ring
  have hsum_desc : ∑ t ∈ Ω, w t * (‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2) ≤
      ‖u - z‖ ^ 2 - ‖stringAvgProj Cfam Ω w u - z‖ ^ 2 := by
    have hsplit : ∑ t ∈ Ω, w t * (‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2) =
        ‖u - z‖ ^ 2 - ∑ t ∈ Ω, w t * ‖stringProj Cfam t u - z‖ ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_adm.sum_eq_one, one_mul]
    linarith
  calc ‖u - stringAvgProj Cfam Ω w u‖ ^ 2
      ≤ ∑ t ∈ Ω, (qBar : ℝ) * (w t * (‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2)) :=
        hjen_u.trans (Finset.sum_le_sum hterm)
    _ = (qBar : ℝ) * ∑ t ∈ Ω, w t * (‖u - z‖ ^ 2 - ‖stringProj Cfam t u - z‖ ^ 2) :=
        (Finset.mul_sum Ω _ _).symm
    _ ≤ (qBar : ℝ) * (‖u - z‖ ^ 2 - ‖stringAvgProj Cfam Ω w u - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_desc (Nat.cast_nonneg qBar)

/-- Projection-residual form of uniform feasibility dissipation across
`IsBoundedStringWeights Δ qBar Ω w` (`0 < Δ`): for every `z ∈ ⋂ j, Cfam j`, `u : X`, and `i : ι`,
`‖u - nearestPointProj (Cfam i) u‖ ^ 2 ≤
  ((qBar : ℝ) / Δ) * (‖u - z‖ ^ 2 - ‖stringAvgProj Cfam Ω w u - z‖ ^ 2)`. -/
theorem norm_sub_nearestPointProj_sq_le_mul_sub_stringAvgProj_sq {Cfam : ι → Set X}
    (hC_ne : ∀ j, (Cfam j).Nonempty) (hC_closed : ∀ j, IsClosed (Cfam j))
    (hC_conv : ∀ j, Convex ℝ (Cfam j)) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : Finset (List ι)} {w : List ι → ℝ} (hw : IsBoundedStringWeights Δ qBar Ω w)
    {z : X} (hz : z ∈ ⋂ j, Cfam j) (u : X) (i : ι) :
    ‖u - Metric.nearestPointProj (Cfam i) u‖ ^ 2 ≤
      ((qBar : ℝ) / Δ) * (‖u - z‖ ^ 2 - ‖stringAvgProj Cfam Ω w u - z‖ ^ 2) := by
  have : Nonempty ι := ⟨i⟩
  have hq_pos : (0 : ℝ) < qBar := Nat.cast_pos.mpr hw.one_le_qBar
  have hdiss := norm_stringAvgProj_sub_sq_le_sub_div_mul_infDist_sq hC_ne hC_closed hC_conv
    hΔ hw hz u i
  rw [Metric.norm_sub_nearestPointProj_eq_infDist (hC_ne i) (hC_closed i) (hC_conv i) u]
  have h1 : (Δ / (qBar : ℝ)) * (Metric.infDist u (Cfam i)) ^ 2 ≤
      ‖u - z‖ ^ 2 - ‖stringAvgProj Cfam Ω w u - z‖ ^ 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hq_pos.le hΔ.le)
  have hcancel : ((qBar : ℝ) / Δ) * ((Δ / (qBar : ℝ)) * (Metric.infDist u (Cfam i)) ^ 2) =
      (Metric.infDist u (Cfam i)) ^ 2 := by
    field_simp [hΔ.ne', hq_pos.ne']
  rwa [hcancel] at h2

end StringCalculus

end Optimization
