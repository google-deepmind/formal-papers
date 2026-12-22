module

public import PaperLib.Optimization.Multiobjective.LocalCriticality

/-!
# Weighted-Constraint Scalarization

This module develops the Burachik–Kaya–Rizvi weighted-constraint scalarization theory (Burachik,
Kaya, and Rizvi, *Journal of Optimization Theory and Applications* 162(2), 428–446, 2014) for
real-valued multiobjective optimization over a decision space `U`, feasible set `S : Set U`,
criterion index type `ι`, and objective map `J : U → ι → ℝ`:

- **Positive open simplex**: `posSimplexSet ι`, subset inclusion into `stdSimplexSet ℓ`,
  two-criterion characterization on `Fin 2`, convexity, and nonemptiness via the uniform
  barycenter on `[Nonempty ι]`.
- **Weighted-constraint feasible sets and subproblem optimality**: `weightedConstraintSet S J w i`
  and `IsWeightedConstraintOpt S J w i uStar`, two-criterion reductions on `Fin 2`, positive
  scalar rescaling invariance (`0 < c`), finite covering `(⋃ i, weightedConstraintSet S J w i) = S`,
  diagonal equalization on `⋂ k, weightedConstraintSet S J w k`, and the zero-reference Chebyshev
  bridge `chebyshevObj_zero_eq_of_mem_weightedConstraintSet` for nonnegative objectives.
- **Burachik–Kaya–Rizvi sufficiency**: zero-reference Chebyshev minimization on nonnegative
  objectives, together with unconditional weak Pareto efficiency and unique-minimizer Pareto
  efficiency without convexity or sign hypotheses on `J`.
- **Reciprocal simplex weights and non-convex completeness**: `reciprocalSimplexWeight`, positivity
  and simplex normalization, reciprocal product equalization, non-convex completeness under strict
  target positivity `∀ i, 0 < J uStar i`, and utopia-shifted completeness via `shiftedObj z₀ J`
  under `∀ i, z₀ i < J uStar i`.
- **Separating and sharpness witnesses**: exact unique recovery of `![4, 4]` on the disconnected
  non-scalarizable three-point set `{![1, 5], ![5, 1], ![4, 4]}`, sharpness of subproblem
  uniqueness in every coordinate on `{![2, 2], ![2, 1]}`, and sharpness of strict target
  positivity `0 < J uStar i` on `{![1, 0], ![2, 1]}`.

## Main declarations

- `Multiobjective.posSimplexSet`, `Multiobjective.posSimplexSet_subset_stdSimplexSet`,
  `Multiobjective.convex_posSimplexSet`, `Multiobjective.posSimplexSet_nonempty`.
- `Multiobjective.weightedConstraintSet`, `Multiobjective.iUnion_weightedConstraintSet_eq`,
  `Multiobjective.mul_eq_mul_of_mem_iInter_weightedConstraintSet`,
  `Multiobjective.chebyshevObj_zero_eq_of_mem_weightedConstraintSet`,
  `Multiobjective.IsWeightedConstraintOpt`, `Multiobjective.isWeightedConstraintOpt_smul_pos_iff`.
- `Multiobjective.isMinOn_chebyshevObj_zero_of_forall_isWeightedConstraintOpt`,
  `Multiobjective.isWeaklyEfficient_of_forall_isWeightedConstraintOpt`,
  `Multiobjective.isEfficient_of_forall_unique_obj_isWeightedConstraintOpt`,
  `Multiobjective.isEfficient_of_forall_unique_isWeightedConstraintOpt`.
- `Multiobjective.reciprocalSimplexWeight`,
  `Multiobjective.reciprocalSimplexWeight_mem_posSimplexSet`,
  `Multiobjective.forall_isWeightedConstraintOpt_reciprocalSimplexWeight_of_isWeaklyEfficient`,
  `Multiobjective.isWeaklyEfficient_iff_exists_posSimplexSet_forall_isWeightedConstraintOpt`,
  `Multiobjective.exists_posSimplexSet_forall_isWeightedConstraintOpt_of_isEfficient`,
  `Multiobjective.shiftedObj`,
  `Multiobjective.isWeaklyEfficient_iff_exists_posSimplexSet_shiftedObj`.
- `Multiobjective.exists_unique_isWeightedConstraintOpt_not_isMinOn_weightedObj`,
  `Multiobjective.forall_isWeightedConstraintOpt_sharpness_uniqueness`,
  `Multiobjective.not_mem_weightedConstraintSet_sharpness_positivity`.

## References

* Nahid Sultana, M M Rizvi, Indu Wadhawan, *A Multiobjective Water Allocation Model for Economic
  Efficiency and Environmental Sustainability: Case Study*, arXiv:2601.19746 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

/-! ### Positive open simplex -/

section PosSimplex

/-- The positive open simplex `{w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}` of strictly positive
probability weight vectors on a finite index type `ι`. -/
def posSimplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}

/-- Definitional equality for `Multiobjective.posSimplexSet`. -/
theorem posSimplexSet_def (ι : Type*) [Fintype ι] :
    posSimplexSet ι = {w | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} := rfl

/-- Membership characterization for `Multiobjective.posSimplexSet`. -/
@[simp, grind =]
theorem mem_posSimplexSet_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} :
    w ∈ posSimplexSet ι ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- Inclusion of `posSimplexSet (Fin ℓ)` into the standard probability simplex `stdSimplexSet ℓ`. -/
theorem posSimplexSet_subset_stdSimplexSet (ℓ : ℕ) :
    posSimplexSet (Fin ℓ) ⊆ stdSimplexSet ℓ :=
  fun _ hw ↦ mem_stdSimplexSet_iff.mpr ⟨fun i ↦ (hw.1 i).le, hw.2⟩

/-- Explicit characterization of `posSimplexSet (Fin 2)` in coordinates. -/
theorem posSimplexSet_fin_two :
    posSimplexSet (Fin 2) = {w | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 = 1} := by
  ext w
  simp only [mem_posSimplexSet_iff, Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.sum_univ_two,
    and_assoc]

/-- The positive open simplex `posSimplexSet ι` is convex in `ι → ℝ`. -/
theorem convex_posSimplexSet (ι : Type*) [Fintype ι] : Convex ℝ (posSimplexSet ι) := by
  rintro w₁ ⟨hw₁_pos, hw₁_sum⟩ w₂ ⟨hw₂_pos, hw₂_sum⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      subst hb'
      simpa only [zero_mul, one_mul, zero_add] using hw₂_pos i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hw₁_pos i)) (mul_nonneg hb (hw₂_pos i).le)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hab]

/-- When `ι` is finite and nonempty, `posSimplexSet ι` is nonempty (witnessed by the uniform
barycenter `fun _ ↦ (Fintype.card ι : ℝ)⁻¹`). -/
theorem posSimplexSet_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] :
    (posSimplexSet ι).Nonempty := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, fun _ ↦ inv_pos.mpr hcard, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']

end PosSimplex

/-! ### Weighted-constraint feasible sets and subproblem optimality -/

section WeightedConstraintSet

/-- The `i`-th weighted-constraint feasible set `{u ∈ S | ∀ j, w j * J u j ≤ w i * J u i}`,
consisting of feasible decisions where weighted criterion `i` dominates all other weighted
criteria. -/
def weightedConstraintSet {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (i : ι) : Set U :=
  {u ∈ S | ∀ j, w j * J u j ≤ w i * J u i}

/-- Definitional equality for `Multiobjective.weightedConstraintSet`. -/
theorem weightedConstraintSet_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (i : ι) :
    weightedConstraintSet S J w i = {u ∈ S | ∀ j, w j * J u j ≤ w i * J u i} := rfl

/-- Membership characterization for `Multiobjective.weightedConstraintSet`. -/
@[simp, grind =]
theorem mem_weightedConstraintSet_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {i : ι} {u : U} :
    u ∈ weightedConstraintSet S J w i ↔ u ∈ S ∧ ∀ j, w j * J u j ≤ w i * J u i := Iff.rfl

/-- Every weighted-constraint feasible set `weightedConstraintSet S J w i` is a subset of `S`. -/
theorem weightedConstraintSet_subset {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ)
    (i : ι) : weightedConstraintSet S J w i ⊆ S :=
  fun _ hu ↦ hu.1

/-- Explicit two-criterion reduction of `weightedConstraintSet S J w 0` on `Fin 2`. -/
theorem weightedConstraintSet_fin_two_zero {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ)
    (w : Fin 2 → ℝ) :
    weightedConstraintSet S J w 0 = {u ∈ S | w 1 * J u 1 ≤ w 0 * J u 0} := by
  ext u
  simp only [mem_weightedConstraintSet_iff, Set.mem_ofPred_eq, Fin.forall_fin_two, le_rfl,
    true_and]

/-- Explicit two-criterion reduction of `weightedConstraintSet S J w 1` on `Fin 2`. -/
theorem weightedConstraintSet_fin_two_one {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ)
    (w : Fin 2 → ℝ) :
    weightedConstraintSet S J w 1 = {u ∈ S | w 0 * J u 0 ≤ w 1 * J u 1} := by
  ext u
  simp only [mem_weightedConstraintSet_iff, Set.mem_ofPred_eq, Fin.forall_fin_two, le_rfl,
    and_true]

/-- Rescaling the weight vector `w` by a positive scalar `c > 0` leaves `weightedConstraintSet`
unchanged. -/
theorem weightedConstraintSet_smul_pos {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {i : ι} {c : ℝ} (hc : 0 < c) :
    weightedConstraintSet S J (c • w) i = weightedConstraintSet S J w i := by
  ext u
  simp only [mem_weightedConstraintSet_iff, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_le_mul_iff_right₀ hc]

/-- For a finite nonempty criterion index type `ι`, the weighted-constraint feasible sets cover
the entire feasible set `S`. -/
theorem iUnion_weightedConstraintSet_eq {U ι : Type*} [Finite ι] [Nonempty ι] (S : Set U)
    (J : U → ι → ℝ) (w : ι → ℝ) :
    (⋃ i, weightedConstraintSet S J w i) = S := by
  let _ := Fintype.ofFinite ι
  refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ weightedConstraintSet_subset S J w i)
    fun u hu ↦ ?_
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ w j * J u j) Finset.univ_nonempty
  exact Set.mem_iUnion.mpr ⟨i, hu, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Any decision lying in the intersection `⋂ k, weightedConstraintSet S J w k` equalizes all
weighted objective values `w i * J u i = w j * J u j`. -/
theorem mul_eq_mul_of_mem_iInter_weightedConstraintSet {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {u : U} (hu : u ∈ ⋂ k, weightedConstraintSet S J w k) (i j : ι) :
    w i * J u i = w j * J u j :=
  le_antisymm ((Set.mem_iInter.mp hu j).2 i) ((Set.mem_iInter.mp hu i).2 j)

/-- When `J u` is coordinatewise nonnegative (`∀ j, 0 ≤ J u j`), the zero-reference Chebyshev
objective `chebyshevObj w 0 J u` reduces on `weightedConstraintSet S J w i` to `w i * J u i`. -/
theorem chebyshevObj_zero_eq_of_mem_weightedConstraintSet {U ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {i : ι} {u : U}
    (hu : u ∈ weightedConstraintSet S J w i) (hJ : ∀ j, 0 ≤ J u j) :
    chebyshevObj w 0 J u = w i * J u i := by
  have hz : ∀ j, (0 : ι → ℝ) j ≤ J u j := hJ
  rw [chebyshevObj_eq_sup'_sub hz]
  simp only [Pi.zero_apply, sub_zero]
  exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hu.2 j)
    (Finset.le_sup' (fun j ↦ w j * J u j) (Finset.mem_univ i))

/-- `uStar` is an optimal solution of the `i`-th weighted-constraint subproblem for `(S, J, w)` if
`uStar ∈ weightedConstraintSet S J w i` and `uStar` minimizes `u ↦ w i * J u i` over
`weightedConstraintSet S J w i`. -/
def IsWeightedConstraintOpt {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (i : ι)
    (uStar : U) : Prop :=
  uStar ∈ weightedConstraintSet S J w i ∧
    IsMinOn (fun u ↦ w i * J u i) (weightedConstraintSet S J w i) uStar

/-- Definitional equality for `Multiobjective.IsWeightedConstraintOpt`. -/
theorem isWeightedConstraintOpt_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (i : ι)
    (uStar : U) :
    IsWeightedConstraintOpt S J w i uStar =
      (uStar ∈ weightedConstraintSet S J w i ∧
        IsMinOn (fun u ↦ w i * J u i) (weightedConstraintSet S J w i) uStar) := rfl

/-- Logical characterization of `Multiobjective.IsWeightedConstraintOpt`. -/
@[simp, grind =]
theorem isWeightedConstraintOpt_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {i : ι} {uStar : U} :
    IsWeightedConstraintOpt S J w i uStar ↔
      uStar ∈ weightedConstraintSet S J w i ∧
        IsMinOn (fun u ↦ w i * J u i) (weightedConstraintSet S J w i) uStar := Iff.rfl

/-- Subproblem feasibility projection `uStar ∈ weightedConstraintSet S J w i` for
`IsWeightedConstraintOpt`. -/
theorem IsWeightedConstraintOpt.mem_weightedConstraintSet {U ι : Type*} {S : Set U}
    {J : U → ι → ℝ} {w : ι → ℝ} {i : ι} {uStar : U}
    (h : IsWeightedConstraintOpt S J w i uStar) :
    uStar ∈ weightedConstraintSet S J w i := h.1

/-- Ambient feasibility projection `uStar ∈ S` for `IsWeightedConstraintOpt`. -/
theorem IsWeightedConstraintOpt.mem {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {i : ι} {uStar : U} (h : IsWeightedConstraintOpt S J w i uStar) :
    uStar ∈ S := h.1.1

/-- Optimality projection `IsMinOn (fun u ↦ w i * J u i) (weightedConstraintSet S J w i) uStar`
for `IsWeightedConstraintOpt`. -/
theorem IsWeightedConstraintOpt.isMinOn {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {i : ι} {uStar : U} (h : IsWeightedConstraintOpt S J w i uStar) :
    IsMinOn (fun u ↦ w i * J u i) (weightedConstraintSet S J w i) uStar := h.2

/-- When `0 < w i`, `IsWeightedConstraintOpt S J w i uStar` is equivalent to feasibility in
`weightedConstraintSet S J w i` and minimizing the unscaled coordinate `J · i` over
`weightedConstraintSet S J w i`. -/
theorem isWeightedConstraintOpt_iff_isMinOn_coord {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {i : ι} {uStar : U} (hwi : 0 < w i) :
    IsWeightedConstraintOpt S J w i uStar ↔
      uStar ∈ weightedConstraintSet S J w i ∧
        IsMinOn (fun u ↦ J u i) (weightedConstraintSet S J w i) uStar := by
  simp only [isWeightedConstraintOpt_iff, isMinOn_iff, mul_le_mul_iff_right₀ hwi]

/-- Positive scalar rescaling (`0 < c`) of the weight vector `w` preserves
`IsWeightedConstraintOpt`. -/
theorem isWeightedConstraintOpt_smul_pos_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {i : ι} {uStar : U} {c : ℝ} (hc : 0 < c) :
    IsWeightedConstraintOpt S J (c • w) i uStar ↔ IsWeightedConstraintOpt S J w i uStar := by
  simp only [isWeightedConstraintOpt_iff, weightedConstraintSet_smul_pos hc, isMinOn_iff,
    Pi.smul_apply, smul_eq_mul, mul_assoc, mul_le_mul_iff_right₀ hc]

end WeightedConstraintSet

/-! ### Burachik–Kaya–Rizvi sufficiency theorems -/

section Sufficiency

/-- If `uStar` solves `IsWeightedConstraintOpt S J w i` for every `i : ι` and `J` is coordinatewise
nonnegative on `S`, then `uStar` globally minimizes `chebyshevObj w 0 J` over `S`. -/
theorem isMinOn_chebyshevObj_zero_of_forall_isWeightedConstraintOpt {U ι : Type*} [Fintype ι]
    [Nonempty ι] {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {uStar : U}
    (hOpt : ∀ i, IsWeightedConstraintOpt S J w i uStar) (hJ : ∀ u ∈ S, ∀ i, 0 ≤ J u i) :
    IsMinOn (chebyshevObj w 0 J) S uStar := by
  refine isMinOn_iff.mpr fun u hu ↦ ?_
  have hu_union : u ∈ ⋃ i, weightedConstraintSet S J w i := by
    rwa [iUnion_weightedConstraintSet_eq]
  obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu_union
  rw [chebyshevObj_zero_eq_of_mem_weightedConstraintSet (hOpt i).mem_weightedConstraintSet
      (hJ uStar (hOpt i).mem),
    chebyshevObj_zero_eq_of_mem_weightedConstraintSet hui (hJ u hu)]
  exact isMinOn_iff.mp (hOpt i).isMinOn u hui

variable {U ι : Type*} [Finite ι] [Nonempty ι]

/-- **Burachik–Kaya–Rizvi weak-efficiency sufficiency**: if `w` has strictly positive coordinates
(`∀ i, 0 < w i`) and `uStar` solves `IsWeightedConstraintOpt S J w i` for every `i : ι`, then
`uStar` is weakly Pareto efficient on `S` for `J` (requiring neither convexity nor nonnegativity of
`J`). -/
theorem isWeaklyEfficient_of_forall_isWeightedConstraintOpt {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {uStar : U} (hw : ∀ i, 0 < w i)
    (hOpt : ∀ i, IsWeightedConstraintOpt S J w i uStar) :
    IsWeaklyEfficient S J uStar := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine isWeaklyEfficient_iff.mpr ⟨(hOpt i₀).mem, fun u hu hdom ↦ ?_⟩
  have hu_union : u ∈ ⋃ i, weightedConstraintSet S J w i := by
    rwa [iUnion_weightedConstraintSet_eq]
  obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu_union
  exact not_lt_of_ge ((hOpt i).isMinOn hui)
    (mul_lt_mul_of_pos_left (stronglyDominates_iff.mp hdom i) (hw i))

/-- **Burachik–Kaya–Rizvi objective-uniqueness Pareto sufficiency**: if `∀ i, 0 < w i`, `uStar`
solves every weighted-constraint subproblem `i : ι`, and every `u ∈ weightedConstraintSet S J w i`
with `w i * J u i ≤ w i * J uStar i` satisfies `J u = J uStar`, then `uStar` is Pareto efficient on
`S` for `J`. -/
theorem isEfficient_of_forall_unique_obj_isWeightedConstraintOpt {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {uStar : U} (hw : ∀ i, 0 < w i)
    (hOpt : ∀ i, IsWeightedConstraintOpt S J w i uStar)
    (hUniq : ∀ i u, u ∈ weightedConstraintSet S J w i →
      w i * J u i ≤ w i * J uStar i → J u = J uStar) :
    IsEfficient S J uStar := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine isEfficient_iff_eq_of_le.mpr ⟨(hOpt i₀).mem, fun u hu hle ↦ ?_⟩
  have hu_union : u ∈ ⋃ i, weightedConstraintSet S J w i := by
    rwa [iUnion_weightedConstraintSet_eq]
  obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu_union
  exact hUniq i u hui (mul_le_mul_of_nonneg_left (hle i) (hw i).le)

/-- **Burachik–Kaya–Rizvi unique-minimizer Pareto sufficiency**: if `∀ i, 0 < w i`, `uStar` solves
every weighted-constraint subproblem `i : ι`, and every `u ∈ weightedConstraintSet S J w i` with
`w i * J u i ≤ w i * J uStar i` equals `uStar`, then `uStar` is Pareto efficient on `S` for `J`. -/
theorem isEfficient_of_forall_unique_isWeightedConstraintOpt {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {uStar : U} (hw : ∀ i, 0 < w i)
    (hOpt : ∀ i, IsWeightedConstraintOpt S J w i uStar)
    (hUniq : ∀ i u, u ∈ weightedConstraintSet S J w i →
      w i * J u i ≤ w i * J uStar i → u = uStar) :
    IsEfficient S J uStar :=
  isEfficient_of_forall_unique_obj_isWeightedConstraintOpt hw hOpt fun i u hui hle ↦
    congrArg J (hUniq i u hui hle)

/-- Point-uniqueness Pareto sufficiency phrased directly in terms of uniqueness of
`IsWeightedConstraintOpt S J w i` for every `i : ι`. -/
theorem isEfficient_of_forall_isWeightedConstraintOpt_unique {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {uStar : U} (hw : ∀ i, 0 < w i)
    (hOpt : ∀ i, IsWeightedConstraintOpt S J w i uStar)
    (hUniq : ∀ i u, IsWeightedConstraintOpt S J w i u → u = uStar) :
    IsEfficient S J uStar :=
  isEfficient_of_forall_unique_isWeightedConstraintOpt hw hOpt fun i u hui hle ↦
    hUniq i u ⟨hui, isMinOn_iff.mpr fun v hv ↦ hle.trans (isMinOn_iff.mp (hOpt i).isMinOn v hv)⟩

end Sufficiency

/-! ### Reciprocal simplex weights, non-convex completeness, and utopia shifting -/

section Completeness

/-- Normalized reciprocal weight vector `reciprocalSimplexWeight z i := (z i)⁻¹ / ∑ j, (z j)⁻¹`
associated with a strictly positive target vector `z : ι → ℝ`. -/
noncomputable def reciprocalSimplexWeight {ι : Type*} [Fintype ι] (z : ι → ℝ) (i : ι) : ℝ :=
  (z i)⁻¹ / ∑ j, (z j)⁻¹

/-- Definitional equality for `Multiobjective.reciprocalSimplexWeight`. -/
theorem reciprocalSimplexWeight_def {ι : Type*} [Fintype ι] (z : ι → ℝ) (i : ι) :
    reciprocalSimplexWeight z i = (z i)⁻¹ / ∑ j, (z j)⁻¹ := rfl

/-- Evaluation lemma for `Multiobjective.reciprocalSimplexWeight`. -/
@[simp, grind =]
theorem reciprocalSimplexWeight_apply {ι : Type*} [Fintype ι] (z : ι → ℝ) (i : ι) :
    reciprocalSimplexWeight z i = (z i)⁻¹ / ∑ j, (z j)⁻¹ := rfl

/-- When all coordinates of `z` are strictly positive (`∀ j, 0 < z j`), every coordinate of
`reciprocalSimplexWeight z` is strictly positive. -/
theorem reciprocalSimplexWeight_pos {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : ∀ j, 0 < z j)
    (i : ι) : 0 < reciprocalSimplexWeight z i :=
  div_pos (inv_pos.mpr (hz i))
    (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hz j)) ⟨i, Finset.mem_univ i⟩)

/-- For a finite nonempty index type `ι` and `∀ i, 0 < z i`, the coordinates of
`reciprocalSimplexWeight z` sum to `1`. -/
theorem sum_reciprocalSimplexWeight {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → ℝ}
    (hz : ∀ i, 0 < z i) : ∑ i, reciprocalSimplexWeight z i = 1 := by
  simp only [reciprocalSimplexWeight_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hz j)) Finset.univ_nonempty).ne'

/-- For `[Fintype ι] [Nonempty ι]` and `∀ i, 0 < z i`, `reciprocalSimplexWeight z` belongs to the
positive open simplex `posSimplexSet ι`. -/
theorem reciprocalSimplexWeight_mem_posSimplexSet {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → ℝ}
    (hz : ∀ i, 0 < z i) : reciprocalSimplexWeight z ∈ posSimplexSet ι :=
  ⟨reciprocalSimplexWeight_pos hz, sum_reciprocalSimplexWeight hz⟩

/-- When `∀ j, 0 < z j`, every weighted product `reciprocalSimplexWeight z i * z i` equals the
common constant `(∑ j, (z j)⁻¹)⁻¹`. -/
theorem reciprocalSimplexWeight_mul_eq {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : ∀ j, 0 < z j)
    (i : ι) : reciprocalSimplexWeight z i * z i = (∑ j, (z j)⁻¹)⁻¹ := by
  rw [reciprocalSimplexWeight_apply, div_mul_eq_mul_div, inv_mul_cancel₀ (hz i).ne', one_div]

/-- When `∀ k, 0 < z k`, `reciprocalSimplexWeight z` equalizes all products
`reciprocalSimplexWeight z i * z i = reciprocalSimplexWeight z j * z j`. -/
theorem reciprocalSimplexWeight_mul_eq_mul {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : ∀ k, 0 < z k)
    (i j : ι) :
    reciprocalSimplexWeight z i * z i = reciprocalSimplexWeight z j * z j := by
  rw [reciprocalSimplexWeight_mul_eq hz i, reciprocalSimplexWeight_mul_eq hz j]

/-- **Burachik–Kaya–Rizvi reciprocal-weight completeness**: if `uStar` is weakly Pareto efficient
on `S` for `J` and `∀ i, 0 < J uStar i` (with no sign or convexity assumption elsewhere on `S`),
then `uStar` solves `IsWeightedConstraintOpt S J (reciprocalSimplexWeight (J uStar)) i` for every
`i : ι`. -/
theorem forall_isWeightedConstraintOpt_reciprocalSimplexWeight_of_isWeaklyEfficient
    {U ι : Type*} [Fintype ι] {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (hW : IsWeaklyEfficient S J uStar) (hpos : ∀ i, 0 < J uStar i) :
    ∀ i, IsWeightedConstraintOpt S J (reciprocalSimplexWeight (J uStar)) i uStar := by
  intro i
  refine ⟨⟨hW.mem, fun j ↦ (reciprocalSimplexWeight_mul_eq_mul hpos j i).le⟩,
    isMinOn_iff.mpr fun u hu ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  refine hW.not_stronglyDominates hu.1 (stronglyDominates_iff.mpr fun j ↦ ?_)
  have hmul :
      reciprocalSimplexWeight (J uStar) j * J u j <
        reciprocalSimplexWeight (J uStar) j * J uStar j :=
    (hu.2 j).trans_lt (hlt.trans_eq (reciprocalSimplexWeight_mul_eq_mul hpos i j))
  exact lt_of_mul_lt_mul_left hmul (reciprocalSimplexWeight_pos hpos j).le

/-- **Non-convex characterization of weak Pareto efficiency**: when `[Fintype ι] [Nonempty ι]` and
`∀ i, 0 < J uStar i`, `uStar` is weakly Pareto efficient on `S` for `J` if and only if there exists
`w ∈ posSimplexSet ι` such that `uStar` solves every weighted-constraint subproblem `i : ι`. -/
theorem isWeaklyEfficient_iff_exists_posSimplexSet_forall_isWeightedConstraintOpt
    {U ι : Type*} [Fintype ι] [Nonempty ι] {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (hpos : ∀ i, 0 < J uStar i) :
    IsWeaklyEfficient S J uStar ↔
      ∃ w ∈ posSimplexSet ι, ∀ i, IsWeightedConstraintOpt S J w i uStar :=
  ⟨fun hW ↦ ⟨reciprocalSimplexWeight (J uStar), reciprocalSimplexWeight_mem_posSimplexSet hpos,
    forall_isWeightedConstraintOpt_reciprocalSimplexWeight_of_isWeaklyEfficient hW hpos⟩,
   fun ⟨_, hw, hOpt⟩ ↦ isWeaklyEfficient_of_forall_isWeightedConstraintOpt hw.1 hOpt⟩

/-- **Non-convex completeness for Pareto-efficient points**: if `[Fintype ι] [Nonempty ι]`, `uStar`
is Pareto efficient on `S` for `J`, and `∀ i, 0 < J uStar i`, then there exists
`w ∈ posSimplexSet ι` such that `uStar` solves every weighted-constraint subproblem `i : ι`. -/
theorem exists_posSimplexSet_forall_isWeightedConstraintOpt_of_isEfficient
    {U ι : Type*} [Fintype ι] [Nonempty ι] {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (hEff : IsEfficient S J uStar) (hpos : ∀ i, 0 < J uStar i) :
    ∃ w ∈ posSimplexSet ι, ∀ i, IsWeightedConstraintOpt S J w i uStar :=
  (isWeaklyEfficient_iff_exists_posSimplexSet_forall_isWeightedConstraintOpt hpos).mp
    hEff.isWeaklyEfficient

/-- **Non-convex characterization of Pareto efficiency**: when `[Fintype ι] [Nonempty ι]` and
`∀ i, 0 < J uStar i`, `uStar` is Pareto efficient on `S` for `J` if and only if there exists
`w ∈ posSimplexSet ι` such that `uStar` solves every subproblem `i : ι` with objective uniqueness
on `weightedConstraintSet S J w i`. -/
theorem isEfficient_iff_exists_posSimplexSet_forall_unique_obj_isWeightedConstraintOpt
    {U ι : Type*} [Fintype ι] [Nonempty ι] {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (hpos : ∀ i, 0 < J uStar i) :
    IsEfficient S J uStar ↔
      ∃ w ∈ posSimplexSet ι, (∀ i, IsWeightedConstraintOpt S J w i uStar) ∧
        ∀ i u, u ∈ weightedConstraintSet S J w i →
          w i * J u i ≤ w i * J uStar i → J u = J uStar := by
  refine ⟨fun hEff ↦ ⟨reciprocalSimplexWeight (J uStar),
    reciprocalSimplexWeight_mem_posSimplexSet hpos,
    forall_isWeightedConstraintOpt_reciprocalSimplexWeight_of_isWeaklyEfficient
      hEff.isWeaklyEfficient hpos,
    fun i u hu hle ↦ ?_⟩,
    fun ⟨_, hw, hOpt, hUniq⟩ ↦
      isEfficient_of_forall_unique_obj_isWeightedConstraintOpt hw.1 hOpt hUniq⟩
  refine (isEfficient_iff_eq_of_le.mp hEff).2 u hu.1 fun j ↦ ?_
  have hmul :
      reciprocalSimplexWeight (J uStar) j * J u j ≤
        reciprocalSimplexWeight (J uStar) j * J uStar j :=
    (hu.2 j).trans (hle.trans_eq (reciprocalSimplexWeight_mul_eq_mul hpos i j))
  exact le_of_mul_le_mul_left hmul (reciprocalSimplexWeight_pos hpos j)

/-- Reference-shifted objective map `shiftedObj z₀ J u i := J u i - z₀ i`, translating `J` by a
reference (or utopia) vector `z₀ : ι → ℝ`. -/
def shiftedObj {U ι : Type*} (z₀ : ι → ℝ) (J : U → ι → ℝ) (u : U) (i : ι) : ℝ :=
  J u i - z₀ i

/-- Definitional equality for `Multiobjective.shiftedObj`. -/
theorem shiftedObj_def {U ι : Type*} (z₀ : ι → ℝ) (J : U → ι → ℝ) (u : U) (i : ι) :
    shiftedObj z₀ J u i = J u i - z₀ i := rfl

/-- Evaluation lemma for `Multiobjective.shiftedObj`. -/
@[simp, grind =]
theorem shiftedObj_apply {U ι : Type*} (z₀ : ι → ℝ) (J : U → ι → ℝ) (u : U) (i : ι) :
    shiftedObj z₀ J u i = J u i - z₀ i := rfl

/-- Translation invariance of `StronglyDominates` under `shiftedObj z₀`. -/
@[grind =]
theorem stronglyDominates_shiftedObj_iff {U ι : Type*} {z₀ : ι → ℝ} {J : U → ι → ℝ} {u v : U} :
    StronglyDominates (shiftedObj z₀ J u) (shiftedObj z₀ J v) ↔ StronglyDominates (J u) (J v) := by
  simp only [stronglyDominates_iff, shiftedObj_apply, sub_lt_sub_iff_right]

/-- Translation invariance of `IsEfficient` under `shiftedObj z₀`. -/
@[grind =]
theorem isEfficient_shiftedObj_iff {U ι : Type*} {S : Set U} {z₀ : ι → ℝ} {J : U → ι → ℝ}
    {uStar : U} :
    IsEfficient S (shiftedObj z₀ J) uStar ↔ IsEfficient S J uStar := by
  simp only [isEfficient_iff_forall_lt, shiftedObj_apply, sub_le_sub_iff_right,
    sub_lt_sub_iff_right]

/-- Translation invariance of `IsWeaklyEfficient` under `shiftedObj z₀`. -/
@[grind =]
theorem isWeaklyEfficient_shiftedObj_iff {U ι : Type*} {S : Set U} {z₀ : ι → ℝ} {J : U → ι → ℝ}
    {uStar : U} :
    IsWeaklyEfficient S (shiftedObj z₀ J) uStar ↔ IsWeaklyEfficient S J uStar := by
  simp only [isWeaklyEfficient_iff, stronglyDominates_shiftedObj_iff]

/-- **Utopia-shifted weak-efficiency characterization**: for `[Fintype ι] [Nonempty ι]` and any
reference vector `z₀` strictly below `J uStar` coordinatewise (`∀ i, z₀ i < J uStar i`), `uStar` is
weakly Pareto efficient on `S` for `J` if and only if there exists `w ∈ posSimplexSet ι` such that
`uStar` solves every weighted-constraint subproblem for `shiftedObj z₀ J`. -/
theorem isWeaklyEfficient_iff_exists_posSimplexSet_shiftedObj {U ι : Type*}
    [Fintype ι] [Nonempty ι] {S : Set U} {z₀ : ι → ℝ} {J : U → ι → ℝ} {uStar : U}
    (hz₀ : ∀ i, z₀ i < J uStar i) :
    IsWeaklyEfficient S J uStar ↔
      ∃ w ∈ posSimplexSet ι, ∀ i, IsWeightedConstraintOpt S (shiftedObj z₀ J) w i uStar := by
  rw [← isWeaklyEfficient_shiftedObj_iff (z₀ := z₀)]
  exact isWeaklyEfficient_iff_exists_posSimplexSet_forall_isWeightedConstraintOpt
    fun i ↦ sub_pos.mpr (hz₀ i)

/-- **Utopia-shifted Pareto-efficiency characterization**: for `[Fintype ι] [Nonempty ι]` and
`∀ i, z₀ i < J uStar i`, `uStar` is Pareto efficient on `S` for `J` if and only if there exists
`w ∈ posSimplexSet ι` such that `uStar` solves every weighted-constraint subproblem for
`shiftedObj z₀ J` with objective uniqueness. -/
theorem isEfficient_iff_exists_posSimplexSet_shiftedObj {U ι : Type*}
    [Fintype ι] [Nonempty ι] {S : Set U} {z₀ : ι → ℝ} {J : U → ι → ℝ} {uStar : U}
    (hz₀ : ∀ i, z₀ i < J uStar i) :
    IsEfficient S J uStar ↔
      ∃ w ∈ posSimplexSet ι, (∀ i, IsWeightedConstraintOpt S (shiftedObj z₀ J) w i uStar) ∧
        ∀ i u, u ∈ weightedConstraintSet S (shiftedObj z₀ J) w i →
          w i * shiftedObj z₀ J u i ≤ w i * shiftedObj z₀ J uStar i → J u = J uStar := by
  rw [← isEfficient_shiftedObj_iff (z₀ := z₀)]
  refine (isEfficient_iff_exists_posSimplexSet_forall_unique_obj_isWeightedConstraintOpt
    (S := S) (J := shiftedObj z₀ J) fun i ↦ sub_pos.mpr (hz₀ i)).trans ?_
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ forall_congr' fun u ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> ext j
  · have hj := congrFun h j
    simp only [shiftedObj_apply] at hj
    linarith
  · simp only [shiftedObj_apply, h]

end Completeness

/-! ### Separating and sharpness witnesses -/

section Witnesses

/-- The symmetric weight vector `![1 / 2, 1 / 2]` belongs to `posSimplexSet (Fin 2)`. -/
theorem half_half_mem_posSimplexSet :
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ posSimplexSet (Fin 2) := by
  rw [posSimplexSet_fin_two]
  norm_num

/-- On the disconnected non-convex set `{![1, 5], ![5, 1], ![4, 4]}`, `![4, 4]` solves both
weighted-constraint subproblems `i = 0, 1` at `![1 / 2, 1 / 2]`. -/
theorem forall_isWeightedConstraintOpt_nonscalarizable_fin_two :
    ∀ i : Fin 2, IsWeightedConstraintOpt ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id
      ![1 / 2, 1 / 2] i ![4, 4] := by
  intro i
  fin_cases i
  · refine ⟨⟨by simp, fun j ↦ ?_⟩, isMinOn_iff.mpr fun u hu ↦ ?_⟩
    · fin_cases j <;> norm_num
    · rcases hu.1 with rfl | rfl | rfl
      · have h1 := hu.2 1
        norm_num at h1
      · norm_num
      · norm_num
  · refine ⟨⟨by simp, fun j ↦ ?_⟩, isMinOn_iff.mpr fun u hu ↦ ?_⟩
    · fin_cases j <;> norm_num
    · rcases hu.1 with rfl | rfl | rfl
      · norm_num
      · have h0 := hu.2 0
        norm_num at h0
      · norm_num

/-- On `{![1, 5], ![5, 1], ![4, 4]}`, `![4, 4]` is the unique optimal solution of both
weighted-constraint subproblems `i = 0, 1` at `![1 / 2, 1 / 2]`. -/
theorem unique_isWeightedConstraintOpt_nonscalarizable_fin_two (i : Fin 2)
    {u : Fin 2 → ℝ}
    (hu : u ∈ weightedConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id
      ![1 / 2, 1 / 2] i)
    (hle : (![1 / 2, 1 / 2] : Fin 2 → ℝ) i * u i ≤
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (![4, 4] : Fin 2 → ℝ) i) :
    u = ![4, 4] := by
  rcases hu.1 with rfl | rfl | rfl
  · fin_cases i
    · have h1 := hu.2 1
      norm_num at h1
    · norm_num at hle
  · fin_cases i
    · norm_num at hle
    · have h0 := hu.2 0
      norm_num at h0
  · rfl

/-- **Separation of weighted-constraint scalarization from weighted-sum scalarization**: on
`{![1, 5], ![5, 1], ![4, 4]}`, `![4, 4]` is uniquely recovered across all weighted-constraint
subproblems at `![1 / 2, 1 / 2] ∈ posSimplexSet (Fin 2)`, whereas no nonnegative nonzero weight
vector minimizes `weightedObj w id` at `![4, 4]`. -/
theorem exists_unique_isWeightedConstraintOpt_not_isMinOn_weightedObj :
    ∃ (S : Set (Fin 2 → ℝ)) (uStar : Fin 2 → ℝ) (w : Fin 2 → ℝ),
      w ∈ posSimplexSet (Fin 2) ∧
      IsEfficient S id uStar ∧
      (∀ i, IsWeightedConstraintOpt S id w i uStar) ∧
      (∀ i u, u ∈ weightedConstraintSet S id w i → w i * u i ≤ w i * uStar i → u = uStar) ∧
      ∀ w' : Fin 2 → ℝ, (∀ i, 0 ≤ w' i) → (∃ i₀, 0 < w' i₀) →
        ¬ IsMinOn (weightedObj w' id) S uStar :=
  ⟨{![1, 5], ![5, 1], ![4, 4]}, ![4, 4], ![1 / 2, 1 / 2], half_half_mem_posSimplexSet,
    isEfficient_nonscalarizable_fin_two, forall_isWeightedConstraintOpt_nonscalarizable_fin_two,
    fun i _ hu hle ↦ unique_isWeightedConstraintOpt_nonscalarizable_fin_two i hu hle,
    fun _ hw' hw'_pos ↦ not_isMinOn_weightedObj_nonscalarizable_fin_two hw' hw'_pos⟩

/-- On `{![2, 2], ![2, 1]}` at `![1 / 2, 1 / 2]`, `![2, 2]` is the unique element of
`weightedConstraintSet {![2, 2], ![2, 1]} id ![1 / 2, 1 / 2] 1`. -/
theorem weightedConstraintSet_sharpness_uniqueness_one :
    weightedConstraintSet ({![2, 2], ![2, 1]} : Set (Fin 2 → ℝ)) id ![1 / 2, 1 / 2] 1 =
      {![2, 2]} := by
  ext u
  rw [weightedConstraintSet_fin_two_one]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, id_eq]
  constructor
  · rintro ⟨rfl | rfl, hle⟩
    · rfl
    · norm_num at hle
  · rintro rfl
    exact ⟨Or.inl rfl, by norm_num⟩

/-- **Sharpness of subproblem uniqueness (part 1)**: on `{![2, 2], ![2, 1]}`, `![2, 2]` solves
both weighted-constraint subproblems `i = 0, 1` at `![1 / 2, 1 / 2]`. -/
theorem forall_isWeightedConstraintOpt_sharpness_uniqueness :
    ∀ i : Fin 2, IsWeightedConstraintOpt ({![2, 2], ![2, 1]} : Set (Fin 2 → ℝ)) id
      ![1 / 2, 1 / 2] i ![2, 2] := by
  intro i
  fin_cases i
  · refine ⟨⟨by simp, fun j ↦ ?_⟩, isMinOn_iff.mpr fun u hu ↦ ?_⟩
    · fin_cases j <;> norm_num
    · rcases hu.1 with rfl | rfl <;> norm_num
  · refine ⟨⟨by simp, fun j ↦ ?_⟩, isMinOn_iff.mpr fun u hu ↦ ?_⟩
    · fin_cases j <;> norm_num
    · rcases hu.1 with rfl | rfl
      · norm_num
      · have h0 := hu.2 0
        norm_num at h0

/-- On `{![2, 2], ![2, 1]}`, `![2, 2]` is weakly Pareto efficient. -/
theorem isWeaklyEfficient_sharpness_uniqueness :
    IsWeaklyEfficient ({![2, 2], ![2, 1]} : Set (Fin 2 → ℝ)) id ![2, 2] :=
  isWeaklyEfficient_of_forall_isWeightedConstraintOpt half_half_mem_posSimplexSet.1
    forall_isWeightedConstraintOpt_sharpness_uniqueness

/-- **Sharpness of subproblem uniqueness (part 2)**: although `![2, 2]` solves both subproblems
`i = 0, 1` at `![1 / 2, 1 / 2] ∈ posSimplexSet (Fin 2)` and is the unique element of subproblem
`i = 1`, `![2, 2]` fails Pareto efficiency on `{![2, 2], ![2, 1]}`. -/
theorem not_isEfficient_sharpness_uniqueness :
    ¬ IsEfficient ({![2, 2], ![2, 1]} : Set (Fin 2 → ℝ)) id ![2, 2] := by
  intro hEff
  refine hEff.not_lt (u := ![2, 1]) (by simp) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 1, by norm_num⟩)
  fin_cases i <;> norm_num

/-- **Sharpness of strict target positivity (part 1)**: on `{![1, 0], ![2, 1]}`, `![1, 0]` has
nonnegative coordinates and is Pareto efficient. -/
theorem isEfficient_sharpness_positivity :
    IsEfficient ({![1, 0], ![2, 1]} : Set (Fin 2 → ℝ)) id ![1, 0] := by
  refine isEfficient_of_forall_isMinOn (by simp) fun i u hu ↦ ?_
  rcases hu with rfl | rfl
  · exact le_rfl
  · fin_cases i <;> norm_num

/-- **Sharpness of strict target positivity (part 2)**: despite `![1, 0]` being Pareto efficient on
`{![1, 0], ![2, 1]}` with `0 ≤ (![1, 0] : Fin 2 → ℝ) i` for all `i`, for every
`w ∈ posSimplexSet (Fin 2)` the point `![1, 0]` is infeasible for subproblem `i = 1`. -/
theorem not_mem_weightedConstraintSet_sharpness_positivity {w : Fin 2 → ℝ}
    (hw : w ∈ posSimplexSet (Fin 2)) :
    ![1, 0] ∉ weightedConstraintSet ({![1, 0], ![2, 1]} : Set (Fin 2 → ℝ)) id w 1 := by
  intro hmem
  have h01 : w 0 * 1 ≤ w 1 * 0 := hmem.2 0
  linarith [hw.1 0]

/-- Corollary of `not_mem_weightedConstraintSet_sharpness_positivity`: no
`w ∈ posSimplexSet (Fin 2)` makes `![1, 0]` solve subproblem `i = 1` on `{![1, 0], ![2, 1]}`. -/
theorem not_isWeightedConstraintOpt_sharpness_positivity {w : Fin 2 → ℝ}
    (hw : w ∈ posSimplexSet (Fin 2)) :
    ¬ IsWeightedConstraintOpt ({![1, 0], ![2, 1]} : Set (Fin 2 → ℝ)) id w 1 ![1, 0] :=
  fun hOpt ↦ not_mem_weightedConstraintSet_sharpness_positivity hw hOpt.mem_weightedConstraintSet

end Witnesses

end Multiobjective
