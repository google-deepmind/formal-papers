module

public import PaperLib.Dynamics.ThermodynamicFormalism.TransferOperator
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.OneManifold
public import Mathlib.Dynamics.SymbolicDynamics.Basic

/-!
# Two-Sided Topological Markov Shifts, Word Cylinders, and Trace Period Counting

Two-sided topological Markov shifts, admissible words, clopen cylinders, periodic cycles,
`{0, 1}`-transition matrices, trace period formulas, expansivity, shadowing, topological Anosov
structure, transitivity and mixing, and golden-mean and reducible witnesses.

## Main declarations
- `Matrix.IsZeroOneMatrix`, `Matrix.supportRel`, `Matrix.transitionMatrix`.
- `Dynamics.IsTwoSidedMarkovAdmissible`, `Dynamics.twoSidedMarkovSet`,
  `Dynamics.twoSidedMarkovSubshift`, `Dynamics.TwoSidedMarkovSpace`,
  `Dynamics.twoSidedMarkovMetricSpace`, `Dynamics.twoSidedMarkovShift`.
- `Dynamics.IsMarkovWord`, `Dynamics.markovWordCylinder`, `Dynamics.IsMarkovPeriodicCycle`,
  `Dynamics.twoSidedMarkovPeriodicEquiv`, `Dynamics.pow_transitionMatrix_nat_apply_eq_card`,
  `Dynamics.sum_pow_transitionMatrix_nat_eq_card`, `Dynamics.sum_pow_transitionMatrix_eq_card`,
  `Dynamics.card_isPeriodicPt_twoSidedMarkovShift`,
  `Dynamics.natCast_card_isPeriodicPt_twoSidedMarkovShift`.
- `Dynamics.isTwoSidedExpansiveWith_twoSidedMarkovShift_of_mem_Ioo`,
  `Dynamics.hasTwoSidedShadowing_twoSidedMarkovShift`,
  `Dynamics.isTopologicalAnosov_twoSidedMarkovShift`,
  `Dynamics.exists_isPeriodicPt_mem_markovWordCylinder_of_isIrreducible`,
  `Dynamics.dense_periodicPts_twoSidedMarkovShift_of_isIrreducible`,
  `Dynamics.isTopologicallyTransitive_twoSidedMarkovShift_of_isIrreducible`,
  `Dynamics.isTopologicallyMixing_twoSidedMarkovShift_of_isPrimitive`, `Dynamics.GoldenMeanRel`,
  `Dynamics.not_isZeroOneMatrix_two_smul_one_fin_two`,
  `Dynamics.not_isTwoSidedMarkovAdmissible_const_one_goldenMeanRel`,
  `Dynamics.not_isMarkovWord_const_one_goldenMeanRel`,
  `Dynamics.not_isMarkovPeriodicCycle_const_one_goldenMeanRel`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix
section ZeroOneAndSupport
variable {ι R : Type*}
/-- Every entry of `M` equals `0` or `1`. -/
def IsZeroOneMatrix [Zero R] [One R] (M : Matrix ι ι R) : Prop := ∀ i j : ι, M i j = 0 ∨ M i j = 1

lemma isZeroOneMatrix_def [Zero R] [One R] (M : Matrix ι ι R) :
    IsZeroOneMatrix M = (∀ i j : ι, M i j = 0 ∨ M i j = 1) := rfl

@[simp, grind =] lemma isZeroOneMatrix_iff [Zero R] [One R] {M : Matrix ι ι R} :
    IsZeroOneMatrix M ↔ ∀ i j : ι, M i j = 0 ∨ M i j = 1 := Iff.rfl

/-- The support transition relation `M i j ≠ 0` of a square matrix `M`. -/
def supportRel [Zero R] (M : Matrix ι ι R) (i j : ι) : Prop := M i j ≠ 0

lemma supportRel_def [Zero R] (M : Matrix ι ι R) (i j : ι) : supportRel M i j = (M i j ≠ 0) := rfl

@[simp, grind =] lemma supportRel_iff [Zero R] {M : Matrix ι ι R} {i j : ι} :
    supportRel M i j ↔ M i j ≠ 0 := Iff.rfl
end ZeroOneAndSupport
section TransitionMatrix
variable {ι : Type*}
/-- The `{0, 1}`-indicator transition matrix over `R` associated with `T : ι → ι → Prop`. -/
noncomputable def transitionMatrix (R : Type*) [Semiring R] (T : ι → ι → Prop) : Matrix ι ι R := by
  classical exact Matrix.of fun i j ↦ if T i j then 1 else 0

lemma transitionMatrix_def (R : Type*) [Semiring R] (T : ι → ι → Prop) :
    transitionMatrix R T = (by classical exact Matrix.of fun i j ↦ if T i j then 1 else 0) := rfl

@[simp, grind =] lemma transitionMatrix_apply (R : Type*) [Semiring R] (T : ι → ι → Prop) (i j : ι)
    [Decidable (T i j)] : transitionMatrix R T i j = if T i j then 1 else 0 := by
  rw [transitionMatrix_def]; simp only [Matrix.of_apply]; split_ifs <;> rfl

lemma transitionMatrix_apply_of (R : Type*) [Semiring R] {T : ι → ι → Prop} {i j : ι} (h : T i j) :
    transitionMatrix R T i j = 1 := by classical rw [transitionMatrix_apply, ite_eq_left h]

lemma transitionMatrix_apply_of_not (R : Type*) [Semiring R] {T : ι → ι → Prop} {i j : ι}
    (h : ¬ T i j) : transitionMatrix R T i j = 0 := by
  classical rw [transitionMatrix_apply, ite_eq_right h]

@[simp, grind =] lemma transitionMatrix_eq_one_iff (R : Type*) [Semiring R] [Nontrivial R]
    {T : ι → ι → Prop} {i j : ι} : transitionMatrix R T i j = 1 ↔ T i j := by
  classical rw [transitionMatrix_apply]; split_ifs with h <;> simp [h]

@[simp, grind =] lemma transitionMatrix_eq_zero_iff (R : Type*) [Semiring R] [Nontrivial R]
    {T : ι → ι → Prop} {i j : ι} : transitionMatrix R T i j = 0 ↔ ¬ T i j := by
  classical rw [transitionMatrix_apply]; split_ifs with h <;> simp [h]

/-- Every indicator transition matrix `Matrix.transitionMatrix R T` is a `{0, 1}`-matrix. -/
theorem isZeroOneMatrix_transitionMatrix (R : Type*) [Semiring R] (T : ι → ι → Prop) :
    (transitionMatrix R T).IsZeroOneMatrix := fun i j ↦ by
  classical rw [transitionMatrix_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Over a nontrivial semiring `R`, `(transitionMatrix R T).supportRel` recovers `T`. -/
@[simp, grind =] theorem supportRel_transitionMatrix (R : Type*) [Semiring R] [Nontrivial R]
    (T : ι → ι → Prop) : (transitionMatrix R T).supportRel = T := by
  ext i j; rw [supportRel_iff, not_iff_comm, transitionMatrix_eq_zero_iff]

/-- Any `{0, 1}`-matrix `M` equals the indicator transition matrix of `M.supportRel`. -/
theorem IsZeroOneMatrix.transitionMatrix_supportRel {R : Type*} [Semiring R] {M : Matrix ι ι R}
    (hM : M.IsZeroOneMatrix) : transitionMatrix R M.supportRel = M := by
  classical ext i j; rw [transitionMatrix_apply, supportRel_iff]
  rcases hM i j with h0 | h1
  · simp [h0]
  · by_cases h0 : M i j = 0 <;> [rw [ite_eq_right (not_not.mpr h0), h0]; rw [ite_eq_left h0, h1]]

/-- Entrywise ring-homomorphism compatibility of `Matrix.transitionMatrix`. -/
@[simp] theorem transitionMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (T : ι → ι → Prop) : (transitionMatrix R T).map f = transitionMatrix S T := by
  classical ext i j; rw [Matrix.map_apply, transitionMatrix_apply, transitionMatrix_apply]
  split_ifs <;> [exact map_one f; exact map_zero f]

/-- Nonnegativity of `Matrix.transitionMatrix R T` when `0 ≤ 1`. -/
theorem transitionMatrix_nonneg (R : Type*) [Semiring R] [Preorder R] [ZeroLEOneClass R]
    (T : ι → ι → Prop) (i j : ι) : 0 ≤ transitionMatrix R T i j := by
  classical rw [transitionMatrix_apply]; split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- Strict positivity equivalence `0 < transitionMatrix R T i j ↔ T i j` when `0 < 1`. -/
@[simp, grind =] theorem transitionMatrix_pos_iff (R : Type*) [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] [Nontrivial R] {T : ι → ι → Prop} {i j : ι} :
    0 < transitionMatrix R T i j ↔ T i j := by
  classical rw [transitionMatrix_apply]; split_ifs with h <;> simp [h, zero_lt_one]
end TransitionMatrix
end Matrix

namespace Dynamics
section AdmissibilityAndLocus
variable {A : Type*}
/-- Two-sided `T`-admissibility `∀ k : ℤ, T (ω k) (ω (k + 1))`. -/
def IsTwoSidedMarkovAdmissible (T : A → A → Prop) (ω : ℤ → A) : Prop := ∀ k : ℤ, T (ω k) (ω (k + 1))

lemma isTwoSidedMarkovAdmissible_def (T : A → A → Prop) (ω : ℤ → A) :
    IsTwoSidedMarkovAdmissible T ω = ∀ k : ℤ, T (ω k) (ω (k + 1)) := rfl

@[simp, grind =] lemma isTwoSidedMarkovAdmissible_iff {T : A → A → Prop} {ω : ℤ → A} :
    IsTwoSidedMarkovAdmissible T ω ↔ ∀ k : ℤ, T (ω k) (ω (k + 1)) := Iff.rfl

/-- Integer coordinate translation preserves `Dynamics.IsTwoSidedMarkovAdmissible`. -/
theorem isTwoSidedMarkovAdmissible_shift_iff {T : A → A → Prop} {ω : ℤ → A} (m : ℤ) :
    IsTwoSidedMarkovAdmissible T (fun k ↦ ω (k + m)) ↔ IsTwoSidedMarkovAdmissible T ω :=
  ⟨fun h k ↦ by
    simpa only [show k - m + m = k by omega, show k - m + 1 + m = k + 1 by omega] using h (k - m),
    fun h k ↦ by simpa only [show k + 1 + m = k + m + 1 by omega] using h (k + m)⟩

/-- The two-sided topological Markov locus `Σ_T ⊆ ℤ → A` of two-sided `T`-admissible sequences. -/
def twoSidedMarkovSet (T : A → A → Prop) : Set (ℤ → A) := {ω | IsTwoSidedMarkovAdmissible T ω}

lemma twoSidedMarkovSet_def (T : A → A → Prop) :
    twoSidedMarkovSet T = {ω | IsTwoSidedMarkovAdmissible T ω} := rfl

@[simp, grind =] lemma mem_twoSidedMarkovSet_iff {T : A → A → Prop} {ω : ℤ → A} :
    ω ∈ twoSidedMarkovSet T ↔ IsTwoSidedMarkovAdmissible T ω := Iff.rfl

/-- The subtype carrier `Σ_T` of two-sided `T`-admissible bilateral configurations. -/
abbrev TwoSidedMarkovSpace (T : A → A → Prop) : Type _ := ↥(twoSidedMarkovSet T)

/-- Every coordinate step of `ω : TwoSidedMarkovSpace T` satisfies `T`. -/
theorem twoSidedMarkovSpace_step {T : A → A → Prop} (ω : TwoSidedMarkovSpace T) (k : ℤ) :
    T (ω.val k) (ω.val (k + 1)) := ω.property k
end AdmissibilityAndLocus
section TopologicalSubshiftAndShift
variable {A : Type*} [TopologicalSpace A]
@[grind =] lemma isTwoSidedMarkovAdmissible_twoSidedShift_iff {T : A → A → Prop} {ω : ℤ → A} :
    IsTwoSidedMarkovAdmissible T (twoSidedShift A ω) ↔ IsTwoSidedMarkovAdmissible T ω :=
  isTwoSidedMarkovAdmissible_shift_iff 1

@[grind =] lemma isTwoSidedMarkovAdmissible_twoSidedShift_symm_iff {T : A → A → Prop}
    {ω : ℤ → A} :
    IsTwoSidedMarkovAdmissible T ((twoSidedShift A).symm ω) ↔ IsTwoSidedMarkovAdmissible T ω := by
  simpa only [show (twoSidedShift A).symm ω = fun k ↦ ω (k + (-1)) from
    funext fun k ↦ by simp [sub_eq_add_neg]] using isTwoSidedMarkovAdmissible_shift_iff (-1)

@[grind =] lemma isTwoSidedMarkovAdmissible_twoSidedShift_zpow_iff {T : A → A → Prop}
    {ω : ℤ → A} (n : ℤ) :
    IsTwoSidedMarkovAdmissible T ((twoSidedShift A ^ n) ω) ↔ IsTwoSidedMarkovAdmissible T ω := by
  simpa only [show (twoSidedShift A ^ n) ω = fun k ↦ ω (k + n) from
    funext fun k ↦ twoSidedShift_zpow_apply n ω k] using isTwoSidedMarkovAdmissible_shift_iff n

@[grind =] lemma isTwoSidedMarkovAdmissible_twoSidedShift_pow_iff {T : A → A → Prop}
    {ω : ℤ → A} (n : ℕ) :
    IsTwoSidedMarkovAdmissible T ((twoSidedShift A ^ n) ω) ↔ IsTwoSidedMarkovAdmissible T ω := by
  simpa only [← zpow_natCast] using isTwoSidedMarkovAdmissible_twoSidedShift_zpow_iff (n : ℤ)

/-- Forward `Set.MapsTo` invariance of `twoSidedMarkovSet T` under `twoSidedShift A`. -/
theorem mapsTo_twoSidedShift_twoSidedMarkovSet (T : A → A → Prop) :
    Set.MapsTo ⇑(twoSidedShift A) (twoSidedMarkovSet T) (twoSidedMarkovSet T) :=
  fun _ hω ↦ isTwoSidedMarkovAdmissible_twoSidedShift_iff.mpr hω

/-- Backward `Set.MapsTo` invariance of `twoSidedMarkovSet T` under `(twoSidedShift A).symm`. -/
theorem mapsTo_twoSidedShift_symm_twoSidedMarkovSet (T : A → A → Prop) :
    Set.MapsTo ⇑(twoSidedShift A).symm (twoSidedMarkovSet T) (twoSidedMarkovSet T) :=
  fun _ hω ↦ isTwoSidedMarkovAdmissible_twoSidedShift_symm_iff.mpr hω

/-- Strict shift invariance `twoSidedShift A '' twoSidedMarkovSet T = twoSidedMarkovSet T`. -/
@[simp] theorem image_twoSidedShift_twoSidedMarkovSet (T : A → A → Prop) :
    ⇑(twoSidedShift A) '' twoSidedMarkovSet T = twoSidedMarkovSet T := by
  ext ω; refine ⟨fun ⟨η, hη, hηω⟩ ↦ hηω ▸ mapsTo_twoSidedShift_twoSidedMarkovSet T hη, fun hω ↦ ?_⟩
  exact ⟨(twoSidedShift A).symm ω, mapsTo_twoSidedShift_symm_twoSidedMarkovSet T hω,
    (twoSidedShift A).apply_symm_apply ω⟩

/-- Over a discrete alphabet `A`, `Dynamics.twoSidedMarkovSet T` is closed in `ℤ → A`. -/
theorem isClosed_twoSidedMarkovSet [DiscreteTopology A] (T : A → A → Prop) :
    IsClosed (twoSidedMarkovSet T) := by
  rw [show twoSidedMarkovSet T =
    ⋂ k : ℤ, (fun ω : ℤ → A ↦ (ω k, ω (k + 1))) ⁻¹' {p : A × A | T p.1 p.2} by
      ext ω; simp [twoSidedMarkovSet, IsTwoSidedMarkovAdmissible]]
  exact isClosed_iInter fun k ↦
    (isClosed_discrete _).preimage ((continuous_apply k).prodMk (continuous_apply (k + 1)))

/-- Over a discrete alphabet `A`, `Dynamics.twoSidedMarkovSet T` packaged as `Subshift A ℤ`. -/
def twoSidedMarkovSubshift [DiscreteTopology A] (T : A → A → Prop) :
    SymbolicDynamics.FullShift.Subshift A ℤ where
  carrier := twoSidedMarkovSet T
  isClosed := isClosed_twoSidedMarkovSet T
  mapsTo g _ hω k := by
    simpa only [SymbolicDynamics.FullShift.shift_apply, add_comm g, add_assoc] using hω (k + g)

@[simp, grind =] lemma carrier_twoSidedMarkovSubshift [DiscreteTopology A] (T : A → A → Prop) :
    (twoSidedMarkovSubshift T).carrier = twoSidedMarkovSet T := rfl

/-- Over a finite discrete alphabet `A`, `Dynamics.TwoSidedMarkovSpace T` is compact. -/
instance instCompactSpaceTwoSidedMarkovSpace [Finite A] [DiscreteTopology A]
    (T : A → A → Prop) : CompactSpace (TwoSidedMarkovSpace T) :=
  isCompact_iff_compactSpace.mp (isClosed_twoSidedMarkovSet T).isCompact

/-- Over a discrete alphabet `A`, `Dynamics.TwoSidedMarkovSpace T` is zero-dimensional. -/
instance instZeroDimensionalSpaceTwoSidedMarkovSpace [DiscreteTopology A]
    (T : A → A → Prop) : ZeroDimensionalSpace (TwoSidedMarkovSpace T) := by
  refine ZeroDimensionalSpace.of_hasBasis fun ω ↦ ⟨Finset ℤ, fun _ ↦ True,
    fun F ↦ {η : TwoSidedMarkovSpace T | ∀ k ∈ F, η.val k = ω.val k}, fun F _ ↦ ?_, ?_⟩
  · dsimp only; rw [show {η : TwoSidedMarkovSpace T | ∀ k ∈ F, η.val k = ω.val k} =
      ⋂ k ∈ F, (fun η : TwoSidedMarkovSpace T ↦ η.val k) ⁻¹' {ω.val k} by ext η; simp]
    exact F.finite_toSet.isClopen_biInter fun k _ ↦
      (isClopen_discrete _).preimage ((continuous_apply k).comp continuous_subtypeVal)
  · rw [nhds_induced, Filter.hasBasis_iff]; intro U; constructor
    · intro hU; obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
      rw [nhds_pi, Filter.mem_pi'] at hV; obtain ⟨F, t, ht, hFt⟩ := hV
      exact ⟨F, trivial, fun η hη ↦ hVU (hFt fun k hk ↦ hη k hk ▸ mem_of_mem_nhds (ht k))⟩
    · rintro ⟨F, -, hFU⟩; refine Filter.mem_of_superset ?_ hFU
      refine Filter.mem_comap.mpr ⟨(↑F : Set ℤ).pi fun k ↦ {ω.val k}, ?_, fun _ hη k hk ↦ hη k hk⟩
      exact (isOpen_set_pi F.finite_toSet fun _ _ ↦ isOpen_discrete _).mem_nhds fun _ _ ↦ rfl

/-- Induced combinatorial metric space on `Dynamics.TwoSidedMarkovSpace T` over discrete `A`. -/
@[instance_reducible] noncomputable def twoSidedMarkovMetricSpace [DiscreteTopology A]
    (T : A → A → Prop) : MetricSpace (TwoSidedMarkovSpace T) :=
  let _ : MetricSpace (ℤ → A) := twoSidedShiftMetricSpace A; Subtype.metricSpace

/-- The metric topology of `twoSidedMarkovMetricSpace T` equals the subtype product topology. -/
theorem toTopologicalSpace_twoSidedMarkovMetricSpace [DiscreteTopology A] (T : A → A → Prop) :
    (twoSidedMarkovMetricSpace T).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (TwoSidedMarkovSpace T)) := rfl

/-- The two-sided topological Markov shift homeomorphism restricting `twoSidedShift A`. -/
def twoSidedMarkovShift (T : A → A → Prop) : TwoSidedMarkovSpace T ≃ₜ TwoSidedMarkovSpace T where
  toFun ω := ⟨twoSidedShift A ω.val, mapsTo_twoSidedShift_twoSidedMarkovSet T ω.property⟩
  invFun ω := ⟨(twoSidedShift A).symm ω.val, mapsTo_twoSidedShift_symm_twoSidedMarkovSet T
      ω.property⟩
  left_inv ω := Subtype.ext ((twoSidedShift A).left_inv ω.val)
  right_inv ω := Subtype.ext ((twoSidedShift A).right_inv ω.val)
  continuous_toFun := ((twoSidedShift A).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((twoSidedShift A).symm.continuous.comp continuous_subtypeVal).subtype_mk _

lemma twoSidedMarkovShift_def (T : A → A → Prop) (ω : TwoSidedMarkovSpace T) :
    twoSidedMarkovShift T ω =
      ⟨twoSidedShift A ω.val, mapsTo_twoSidedShift_twoSidedMarkovSet T ω.property⟩ := rfl

@[simp, grind =] lemma coe_twoSidedMarkovShift (T : A → A → Prop) (ω : TwoSidedMarkovSpace T) :
    (twoSidedMarkovShift T ω : ℤ → A) = twoSidedShift A ω.val := rfl

@[simp, grind =] lemma coe_twoSidedMarkovShift_symm (T : A → A → Prop) (ω : TwoSidedMarkovSpace T) :
    ((twoSidedMarkovShift T).symm ω : ℤ → A) = (twoSidedShift A).symm ω.val := rfl

@[simp, grind =] lemma twoSidedMarkovShift_coe_apply (T : A → A → Prop) (ω : TwoSidedMarkovSpace T)
    (k : ℤ) : (twoSidedMarkovShift T ω : ℤ → A) k = ω.val (k + 1) := rfl

@[simp, grind =] lemma twoSidedMarkovShift_symm_coe_apply (T : A → A → Prop)
    (ω : TwoSidedMarkovSpace T) (k : ℤ) :
    ((twoSidedMarkovShift T).symm ω : ℤ → A) k = ω.val (k - 1) := rfl

/-- `Subtype.val` semiconjugates `Dynamics.twoSidedMarkovShift T` to `Dynamics.twoSidedShift A`. -/
theorem semiconj_subtype_val_twoSidedMarkovShift (T : A → A → Prop) :
    Function.Semiconj Subtype.val ⇑(twoSidedMarkovShift T) ⇑(twoSidedShift A) := fun _ ↦ rfl

@[simp, grind =] lemma coe_twoSidedMarkovShift_iterate (T : A → A → Prop) (n : ℕ)
    (ω : TwoSidedMarkovSpace T) :
    ((⇑(twoSidedMarkovShift T))^[n] ω : ℤ → A) = (⇑(twoSidedShift A))^[n] ω.val :=
  (semiconj_subtype_val_twoSidedMarkovShift T).iterate_right n ω

@[simp, grind =] lemma twoSidedMarkovShift_iterate_coe_apply (T : A → A → Prop) (n : ℕ)
    (ω : TwoSidedMarkovSpace T) (k : ℤ) :
    ((⇑(twoSidedMarkovShift T))^[n] ω : ℤ → A) k = ω.val (k + n) := by
  rw [coe_twoSidedMarkovShift_iterate, twoSidedShift_iterate_apply]

@[simp, grind =] lemma coe_twoSidedMarkovShift_zpow (T : A → A → Prop) (n : ℤ)
    (ω : TwoSidedMarkovSpace T) :
    ((twoSidedMarkovShift T ^ n) ω : ℤ → A) = (twoSidedShift A ^ n) ω.val := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact coe_twoSidedMarkovShift_iterate T m ω
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_neg, ← inv_zpow,
      ← inv_zpow, show (twoSidedMarkovShift T)⁻¹ = (twoSidedMarkovShift T).symm from rfl,
      show (twoSidedShift A)⁻¹ = (twoSidedShift A).symm from rfl,
      homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    exact (show Function.Semiconj Subtype.val ⇑(twoSidedMarkovShift T).symm
      ⇑(twoSidedShift A).symm from fun _ ↦ rfl).iterate_right (m + 1) ω

@[simp, grind =] lemma coe_twoSidedMarkovShift_pow (T : A → A → Prop) (n : ℕ)
    (ω : TwoSidedMarkovSpace T) :
    ((twoSidedMarkovShift T ^ n) ω : ℤ → A) = (twoSidedShift A ^ n) ω.val := by
  simpa only [← zpow_natCast] using coe_twoSidedMarkovShift_zpow T (n : ℤ) ω

/-- Coordinate evaluation formula `((twoSidedMarkovShift T ^ n) ω)_k = ω_{k + n}` for all `n, k`. -/
@[simp, grind =] theorem twoSidedMarkovShift_zpow_coe_apply (T : A → A → Prop) (n : ℤ)
    (ω : TwoSidedMarkovSpace T) (k : ℤ) :
    ((twoSidedMarkovShift T ^ n) ω : ℤ → A) k = ω.val (k + n) := by
  rw [coe_twoSidedMarkovShift_zpow, twoSidedShift_zpow_apply]
end TopologicalSubshiftAndShift
section WordsCylindersCycles
variable {A : Type*}
/-- A finite tuple `w : Fin (n + 1) → A` is a `T`-admissible word of step length `n`. -/
def IsMarkovWord (T : A → A → Prop) {n : ℕ} (w : Fin (n + 1) → A) : Prop :=
  ∀ j : Fin n, T (w j.castSucc) (w j.succ)

lemma isMarkovWord_def (T : A → A → Prop) {n : ℕ} (w : Fin (n + 1) → A) :
    IsMarkovWord T w = ∀ j : Fin n, T (w j.castSucc) (w j.succ) := rfl

@[simp, grind =] lemma isMarkovWord_iff {T : A → A → Prop} {n : ℕ} {w : Fin (n + 1) → A} :
    IsMarkovWord T w ↔ ∀ j : Fin n, T (w j.castSucc) (w j.succ) := Iff.rfl

lemma isMarkovWord_zero (T : A → A → Prop) (w : Fin 1 → A) : IsMarkovWord T w := fun j ↦
  Fin.elim0 j

/-- Restricting any `ω : TwoSidedMarkovSpace T` to `[k₀, k₀ + n]` yields a `T`-admissible word. -/
theorem isMarkovWord_of_twoSidedMarkovSpace {T : A → A → Prop} (ω : TwoSidedMarkovSpace T)
    (k₀ : ℤ) (n : ℕ) : IsMarkovWord T (fun j : Fin (n + 1) ↦ ω.val (k₀ + (j : ℤ))) := fun j ↦ by
  simpa only [Fin.val_castSucc, Fin.val_succ,
    show k₀ + ((j.val + 1 : ℕ) : ℤ) =
        (k₀ + (j.val : ℤ)) + 1 by omega] using ω.property (k₀ + (j.val : ℤ))

/-- The anchored word cylinder `C_T(k₀, w)` matching `w` on `[k₀, k₀ + n]`. -/
def markovWordCylinder (T : A → A → Prop) (k₀ : ℤ) {n : ℕ} (w : Fin (n + 1) → A) :
    Set (TwoSidedMarkovSpace T) := {ω | ∀ j : Fin (n + 1), ω.val (k₀ + (j : ℤ)) = w j}

lemma markovWordCylinder_def (T : A → A → Prop) (k₀ : ℤ) {n : ℕ} (w : Fin (n + 1) → A) :
    markovWordCylinder T k₀ w = {ω | ∀ j : Fin (n + 1), ω.val (k₀ + (j : ℤ)) = w j} := rfl

@[simp, grind =] lemma mem_markovWordCylinder_iff {T : A → A → Prop} {k₀ : ℤ} {n : ℕ}
    {w : Fin (n + 1) → A} {ω : TwoSidedMarkovSpace T} :
    ω ∈ markovWordCylinder T k₀ w ↔ ∀ j : Fin (n + 1), ω.val (k₀ + (j : ℤ)) = w j := Iff.rfl

/-- Any nonempty anchored word cylinder forces `w` to be a `T`-admissible word. -/
theorem isMarkovWord_of_nonempty_markovWordCylinder {T : A → A → Prop} {k₀ : ℤ} {n : ℕ}
    {w : Fin (n + 1) → A} (hne : (markovWordCylinder T k₀ w).Nonempty) : IsMarkovWord T w := by
  obtain ⟨ω, hω⟩ := hne
  rw [show w = fun j : Fin (n + 1) ↦ ω.val (k₀ + (j : ℤ)) from funext fun j ↦ (hω j).symm]
  exact isMarkovWord_of_twoSidedMarkovSpace ω k₀ n

/-- A tuple `w : Fin p → A` (`p > 0`) is a `T`-admissible periodic cycle. -/
def IsMarkovPeriodicCycle (T : A → A → Prop) {p : ℕ} (hp : 0 < p) (w : Fin p → A) : Prop :=
  ∀ j : Fin p, T (w j) (w ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩)

lemma isMarkovPeriodicCycle_def (T : A → A → Prop) {p : ℕ} (hp : 0 < p) (w : Fin p → A) :
    IsMarkovPeriodicCycle T hp w =
        ∀ j : Fin p, T (w j) (w ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩) := rfl

@[simp, grind =] lemma isMarkovPeriodicCycle_iff {T : A → A → Prop} {p : ℕ} {hp : 0 < p}
    {w : Fin p → A} : IsMarkovPeriodicCycle T hp w ↔
      ∀ j : Fin p, T (w j) (w ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩) := Iff.rfl
end WordsCylindersCycles
section CylinderTopology
variable {A : Type*} [TopologicalSpace A]
/-- Over discrete `A`, every anchored word cylinder is open in `TwoSidedMarkovSpace T`. -/
theorem isOpen_markovWordCylinder [DiscreteTopology A] (T : A → A → Prop) (k₀ : ℤ) {n : ℕ}
    (w : Fin (n + 1) → A) : IsOpen (markovWordCylinder T k₀ w) := by
  rw [show markovWordCylinder T k₀ w =
    ⋂ j : Fin (n + 1), (fun ω : TwoSidedMarkovSpace T ↦ ω.val (k₀ + (j : ℤ))) ⁻¹' {w j} by
      ext ω; simp [markovWordCylinder]]
  exact isOpen_iInter_of_finite fun j ↦
    (isOpen_discrete _).preimage ((continuous_apply _).comp continuous_subtypeVal)

/-- Over a `T₁` alphabet `A`, every anchored word cylinder is closed in `TwoSidedMarkovSpace T`. -/
theorem isClosed_markovWordCylinder [T1Space A] (T : A → A → Prop) (k₀ : ℤ) {n : ℕ}
    (w : Fin (n + 1) → A) : IsClosed (markovWordCylinder T k₀ w) := by
  rw [show markovWordCylinder T k₀ w =
    ⋂ j : Fin (n + 1), (fun ω : TwoSidedMarkovSpace T ↦ ω.val (k₀ + (j : ℤ))) ⁻¹' {w j} by
      ext ω; simp [markovWordCylinder]]
  exact isClosed_iInter fun j ↦
    isClosed_singleton.preimage ((continuous_apply _).comp continuous_subtypeVal)

/-- Over discrete `A`, every anchored word cylinder is clopen in `TwoSidedMarkovSpace T`. -/
theorem isClopen_markovWordCylinder [DiscreteTopology A] (T : A → A → Prop) (k₀ : ℤ) {n : ℕ}
    (w : Fin (n + 1) → A) : IsClopen (markovWordCylinder T k₀ w) :=
  ⟨isClosed_markovWordCylinder T k₀ w, isOpen_markovWordCylinder T k₀ w⟩

/-- Symmetric anchored word cylinders around `0` form a neighborhood basis of every point. -/
theorem exists_markovWordCylinder_subset_of_isOpen {T : A → A → Prop}
    {U : Set (TwoSidedMarkovSpace T)} (hU : IsOpen U) {ω : TwoSidedMarkovSpace T} (hω : ω ∈ U) :
    ∃ N : ℕ, markovWordCylinder T (-(N : ℤ))
      (fun j : Fin (2 * N + 1) ↦ ω.val (-(N : ℤ) + (j : ℤ))) ⊆ U := by
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
  have hV_nhds : V ∈ nhds ω.val := hV_open.mem_nhds hω
  rw [nhds_pi, Filter.mem_pi'] at hV_nhds; obtain ⟨F, t, ht, hFt⟩ := hV_nhds
  let N : ℕ := F.sup Int.natAbs
  refine ⟨N, fun η hη ↦ hFt fun k hk ↦ ?_⟩
  have hk_abs : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
  have hk_bounds : -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := abs_le.mp (by rw [Int.abs_eq_natAbs]; omega)
  let j : Fin (2 * N + 1) := ⟨(k + (N : ℤ)).toNat, by omega⟩
  have heval : η.val k = ω.val k := by
    simpa only [show -(N : ℤ) + (j : ℤ) = k by dsimp [j]; omega] using hη j
  rw [heval]; exact mem_of_mem_nhds (ht k)
end CylinderTopology
section PeriodicAndTrace
private lemma natMod_natCast {p : ℕ} (m : ℕ) : Int.natMod (m : ℤ) (p : ℤ) = m % p := by
  simp only [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast]

private lemma natMod_add_one {p : ℕ} (hp : 0 < p) (k : ℤ) :
    Int.natMod (k + 1) (p : ℤ) = (Int.natMod k (p : ℤ) + 1) % p := by
  have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
  have hr : (Int.natMod k (p : ℤ) : ℤ) = k % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hpz.ne')
  have h1 : (k + 1) % (p : ℤ) = ((Int.natMod k (p : ℤ) + 1 : ℕ) : ℤ) % (p : ℤ) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k (p : ℤ)]
    rw [show k % (p : ℤ) + (p : ℤ) * (k / (p : ℤ)) + 1 =
      (k % (p : ℤ) + 1) + (p : ℤ) * (k / (p : ℤ)) by ring, Int.add_mul_emod_self_left]
    push_cast; rw [hr]
  simp only [Int.natMod, h1, ← Int.natCast_emod, Int.toNat_natCast]

private lemma periodic_coord_eq_natMod {A : Type*} [TopologicalSpace A] {T : A → A → Prop} {p : ℕ}
    (hp : 0 < p) {ω : TwoSidedMarkovSpace T}
    (hω : Function.IsPeriodicPt ⇑(twoSidedMarkovShift T) p ω) (k : ℤ) :
    ω.val k = ω.val (Int.natMod k (p : ℤ) : ℤ) := by
  have hfix : (twoSidedMarkovShift T ^ (p : ℤ)) ω = ω := by
    rw [homeomorph_zpow_natCast_eq_iterate]; exact hω.eq
  have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
  have hr : (Int.natMod k (p : ℤ) : ℤ) = k % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hpz.ne')
  have hk : k = (Int.natMod k (p : ℤ) : ℤ) + (p : ℤ) * (k / (p : ℤ)) := by
    rw [hr, Int.emod_add_mul_ediv]
  have hval := congrFun (congrArg Subtype.val (homeomorph_zpow_fixed_of_fixed hfix (k / (p : ℤ))))
    (Int.natMod k (p : ℤ) : ℤ)
  rw [← zpow_mul, twoSidedMarkovShift_zpow_coe_apply, ← hk] at hval; exact hval

/-- Explicit equivalence between period-`p` periodic points (`p > 0`) and periodic cycles. -/
def twoSidedMarkovPeriodicEquiv {A : Type*} (T : A → A → Prop) [TopologicalSpace A] {p : ℕ}
    (hp : 0 < p) :
    {ω : TwoSidedMarkovSpace T | Function.IsPeriodicPt ⇑(twoSidedMarkovShift T) p ω} ≃
      {w : Fin p → A | IsMarkovPeriodicCycle T hp w} where
  toFun ω := ⟨fun j ↦ ω.val.val (j.val : ℤ), fun j ↦ by
    have hstep := ω.val.property (j.val : ℤ)
    rw [periodic_coord_eq_natMod hp ω.property ((j.val : ℤ) + 1),
      show (j.val : ℤ) + 1 = ((j.val + 1 : ℕ) : ℤ) by push_cast; rfl,
      natMod_natCast (j.val + 1)] at hstep; exact hstep⟩
  invFun w :=
    ⟨⟨fun k ↦ w.val ⟨Int.natMod k (p : ℤ), Int.natMod_lt hp.ne'⟩, fun k ↦ by
      dsimp only
      rw [show (⟨Int.natMod (k + 1) (p : ℤ), Int.natMod_lt hp.ne'⟩ : Fin p) =
          ⟨(Int.natMod k (p : ℤ) + 1) % p, Nat.mod_lt _ hp⟩ from Fin.ext (natMod_add_one hp k)]
      exact w.property ⟨Int.natMod k (p : ℤ), Int.natMod_lt hp.ne'⟩⟩, by
      change (⇑(twoSidedMarkovShift T))^[p] _ = _; ext k; rw [twoSidedMarkovShift_iterate_coe_apply]
      exact congrArg w.val (Fin.ext (by
        dsimp only [Int.natMod]
        rw [show k + (p : ℤ) = k + (p : ℤ) * 1 by ring, Int.add_mul_emod_self_left]))⟩
  left_inv ω := by ext k; exact (periodic_coord_eq_natMod hp ω.property k).symm
  right_inv w := by
    ext j; exact congrArg w.val (Fin.ext
        (by dsimp only; rw [natMod_natCast, Nat.mod_eq_of_lt j.isLt]))

@[simp, grind =] lemma twoSidedMarkovPeriodicEquiv_apply {A : Type*} (T : A → A → Prop)
    [TopologicalSpace A] {p : ℕ} (hp : 0 < p)
    (ω : {ω : TwoSidedMarkovSpace T | Function.IsPeriodicPt ⇑(twoSidedMarkovShift T) p ω})
    (j : Fin p) : (twoSidedMarkovPeriodicEquiv T hp ω).val j = ω.val.val (j.val : ℤ) := rfl

lemma twoSidedMarkovPeriodicEquiv_symm_apply_coe_fin {A : Type*} (T : A → A → Prop)
    [TopologicalSpace A] {p : ℕ} (hp : 0 < p)
    (w : {w : Fin p → A | IsMarkovPeriodicCycle T hp w}) (j : Fin p) :
    (((twoSidedMarkovPeriodicEquiv T hp).symm w).val : ℤ → A) (j.val : ℤ) = w.val j := by
  dsimp only [twoSidedMarkovPeriodicEquiv, Equiv.coe_fn_symm_mk]
  exact congrArg w.val (Fin.ext (by dsimp only; rw [natMod_natCast, Nat.mod_eq_of_lt j.isLt]))

@[simp] lemma twoSidedMarkovPeriodicEquiv_symm_apply_natCast {A : Type*} (T : A → A → Prop)
    [TopologicalSpace A] {p : ℕ} (hp : 0 < p)
    (w : {w : Fin p → A | IsMarkovPeriodicCycle T hp w}) (m : ℕ) :
    (((twoSidedMarkovPeriodicEquiv T hp).symm w).val : ℤ → A) (m : ℤ) =
      w.val ⟨m % p, Nat.mod_lt m hp⟩ := by
  dsimp only [twoSidedMarkovPeriodicEquiv, Equiv.coe_fn_symm_mk]
  exact congrArg w.val (Fin.ext (natMod_natCast m))

private def extendWord {A : Type*} {m : ℕ} (u : Fin m → A) (b : A) (j : Fin (m + 1)) : A :=
  if h : j.val < m then u ⟨j.val, h⟩ else b

private lemma extendWord_castSucc {A : Type*} {m : ℕ} (u : Fin m → A) (b : A) (j : Fin m) :
    extendWord u b j.castSucc = u j := dite_eq_left j.isLt

private lemma extendWord_last {A : Type*} {m : ℕ} (u : Fin m → A) (b : A) :
    extendWord u b (Fin.last m) = b := dite_eq_right (lt_irrefl m)

/-- `(Matrix.transitionMatrix ℕ T ^ n) a b` counts step-`n` admissible words from `a` to `b`. -/
theorem pow_transitionMatrix_nat_apply_eq_card {A : Type*} [Fintype A] [DecidableEq A]
    (T : A → A → Prop) (n : ℕ) (a b : A) :
    (Matrix.transitionMatrix ℕ T ^ n) a b =
      Nat.card {w : Fin (n + 1) → A | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b} := by
  classical
  induction n generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl]
      have : Unique {w : Fin 1 → A | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last 0) = a} :=
        { default := ⟨fun _ ↦ a, fun j ↦ Fin.elim0 j, rfl, rfl⟩
          uniq := fun w ↦ Subtype.ext (funext fun j ↦ by fin_cases j; exact w.property.2.1) }
      exact Nat.card_unique.symm
    · rw [ite_eq_right hab]; exact (@Nat.card_of_isEmpty _
        ⟨fun w ↦ hab (w.property.2.1.symm.trans w.property.2.2)⟩).symm
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hstep (c : A) : (Matrix.transitionMatrix ℕ T ^ n) a c * Matrix.transitionMatrix ℕ T c b =
        Nat.card {w : Fin (n + 2) → A |
          IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n).castSucc = c ∧ w (Fin.last (n + 1)) = b} := by
      rw [ih c, Matrix.transitionMatrix_apply]; split_ifs with hcb
      · rw [mul_one]
        refine Nat.card_congr
          { toFun := fun u ↦ ⟨extendWord u.val b, ⟨?_,
              (extendWord_castSucc u.val b 0).trans u.property.2.1,
              (extendWord_castSucc u.val b
                  (Fin.last n)).trans u.property.2.2, extendWord_last u.val b⟩⟩
            invFun := fun w ↦ ⟨fun j ↦ w.val j.castSucc, ⟨?_, w.property.2.1, w.property.2.2.1⟩⟩
            left_inv := fun u ↦ Subtype.ext (funext fun i ↦ extendWord_castSucc u.val b i)
            right_inv := fun w ↦ Subtype.ext (funext fun j ↦ ?_) }
        · intro j; rw [extendWord_castSucc]; by_cases hj : j.val < n
          · rw [show j.succ = (⟨j.val + 1, Nat.add_lt_add_right hj 1⟩ : Fin (n + 1)).castSucc from
              Fin.ext rfl, extendWord_castSucc]; exact u.property.1 ⟨j.val, hj⟩
          · rw [show j = Fin.last n from Fin.ext (by dsimp; omega), Fin.succ_last,
              extendWord_last, u.property.2.2]; exact hcb
        · intro i; simpa only [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl] using
            w.property.1 i.castSucc
        · dsimp only; by_cases hj : j.val < n + 1
          · rw [show j = (⟨j.val, hj⟩ : Fin (n + 1)).castSucc from Fin.ext rfl, extendWord_castSucc]
          · rw [show j = Fin.last (n + 1) from Fin.ext (by dsimp; omega), extendWord_last,
              w.property.2.2.2]
      · rw [mul_zero]; exact (@Nat.card_of_isEmpty _ ⟨fun w ↦ hcb (by
          have ht := w.property.1
              (Fin.last n); rwa [w.property.2.2.1, Fin.succ_last, w.property.2.2.2] at ht)⟩).symm
    simp_rw [hstep, ← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun s ↦ ⟨s.2.val, s.2.property.1, s.2.property.2.1, s.2.property.2.2.2⟩
        invFun := fun w ↦ ⟨w.val
            (Fin.last n).castSucc, w.val, w.property.1, w.property.2.1, rfl, w.property.2.2⟩
        left_inv := fun ⟨c, w, _, _, hwc, _⟩ ↦ by subst hwc; rfl
        right_inv := fun _ ↦ rfl }

private lemma natCast_pow_transitionMatrix_apply {R A : Type*} [Semiring R] [Fintype A]
    [DecidableEq A] (T : A → A → Prop) (n : ℕ) (a b : A) :
    (((Matrix.transitionMatrix ℕ T ^ n) a b : ℕ) : R) = (Matrix.transitionMatrix R T ^ n) a b := by
  have hmap : (Nat.castRingHom R).mapMatrix (Matrix.transitionMatrix ℕ T ^ n) =
      Matrix.transitionMatrix R T ^ n := by
    rw [map_pow, RingHom.mapMatrix_apply, Matrix.transitionMatrix_map]
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Nat.coe_castRingHom] using
    congrFun (congrFun hmap a) b

/-- Total entry sum of `Matrix.transitionMatrix ℕ T ^ n` equals total `T`-admissible word count. -/
theorem sum_pow_transitionMatrix_nat_eq_card {A : Type*} [Fintype A] [DecidableEq A]
    (T : A → A → Prop) (n : ℕ) :
    ∑ a : A, ∑ b : A, (Matrix.transitionMatrix ℕ T ^ n) a b =
      Nat.card {w : Fin (n + 1) → A | IsMarkovWord T w} := by
  classical simp_rw [pow_transitionMatrix_nat_apply_eq_card, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun s ↦ ⟨s.2.2.val, s.2.2.property.1⟩
      invFun := fun w ↦ ⟨w.val 0, w.val (Fin.last n), w.val, w.property, rfl, rfl⟩
      left_inv := fun ⟨a, b, w, _, ha, hb⟩ ↦ by subst ha; subst hb; rfl
      right_inv := fun _ ↦ rfl }

/-- Semiring-cast form of `Dynamics.sum_pow_transitionMatrix_nat_eq_card`. -/
theorem sum_pow_transitionMatrix_eq_card {A : Type*} [Fintype A] [DecidableEq A] (R : Type*)
    [Semiring R] (T : A → A → Prop) (n : ℕ) :
    ((Nat.card {w : Fin (n + 1) → A | IsMarkovWord T w} : ℕ) : R) =
      ∑ a : A, ∑ b : A, (Matrix.transitionMatrix R T ^ n) a b := by
  rw [← sum_pow_transitionMatrix_nat_eq_card]; push_cast
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    natCast_pow_transitionMatrix_apply T n a b

private lemma card_isMarkovPeriodicCycle_eq_trace {A : Type*} [Fintype A] [DecidableEq A]
    (T : A → A → Prop) {p : ℕ} (hp : 0 < p) :
    Nat.card {w : Fin p → A | IsMarkovPeriodicCycle T hp w} =
      (Matrix.transitionMatrix ℕ T ^ p).trace := by
  classical rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, pow_transitionMatrix_nat_apply_eq_card, ← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun u ↦ ⟨u.val ⟨0, hp⟩, extendWord u.val (u.val ⟨0, hp⟩),
        ⟨?_, by rw [show (0 : Fin (p + 1)) = (⟨0, hp⟩ : Fin p).castSucc from Fin.ext rfl,
          extendWord_castSucc], extendWord_last u.val (u.val ⟨0, hp⟩)⟩⟩
      invFun := fun s ↦ ⟨fun j ↦ s.2.val j.castSucc, ?_⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ extendWord_castSucc u.val _ i)
      right_inv := fun ⟨a, w, hw1, hw0, hwp⟩ ↦ ?_ }
  · intro j; rw [extendWord_castSucc]; by_cases hj : j.val + 1 < p
    · rw [show j.succ = (⟨j.val + 1, hj⟩ : Fin p).castSucc from Fin.ext rfl, extendWord_castSucc,
        ← show (⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨j.val + 1, hj⟩ from
          Fin.ext (Nat.mod_eq_of_lt hj)]; exact u.property j
    · have hjeq : j.val + 1 = p := by omega
      rw [show j.succ = Fin.last p from Fin.ext hjeq, extendWord_last,
        ← show (⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ from Fin.ext (by simp [hjeq])]
      exact u.property j
  · rcases s with ⟨a, w, hw1, hw0, hwp⟩; intro j; dsimp only; by_cases hj : j.val + 1 < p
    · rw [show (⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p).castSucc = j.succ from
        Fin.ext (Nat.mod_eq_of_lt hj)]; exact hw1 j
    · have hjeq : j.val + 1 = p := by omega
      rw [show (⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p).castSucc = 0 from
        Fin.ext (by simp [hjeq]), hw0, ← hwp, ← show j.succ = Fin.last p from Fin.ext hjeq]
      exact hw1 j
  · have h0 : (⟨0, hp⟩ : Fin p).castSucc = 0 := Fin.ext rfl
    have ha : w (⟨0, hp⟩ : Fin p).castSucc = a := h0.symm ▸ hw0; subst ha
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦ ?_))); dsimp only
    by_cases hj : j.val < p
    · rw [show j = (⟨j.val, hj⟩ : Fin p).castSucc from Fin.ext rfl, extendWord_castSucc]
    · rw [show j = Fin.last p from Fin.ext (by dsimp; omega), extendWord_last, h0, hw0, hwp]

/-- **Trace Period Counting Formula (`ℕ`)**: for `p > 0`, `|Fix(σ_T^p)| = tr(M_T^p)`. -/
theorem card_isPeriodicPt_twoSidedMarkovShift {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] (T : A → A → Prop) {p : ℕ} (hp : 0 < p) :
    Nat.card {ω : TwoSidedMarkovSpace T | Function.IsPeriodicPt ⇑(twoSidedMarkovShift T) p ω} =
      (Matrix.transitionMatrix ℕ T ^ p).trace := by
  rw [Nat.card_congr (twoSidedMarkovPeriodicEquiv T hp), card_isMarkovPeriodicCycle_eq_trace T hp]

/-- **Trace Period Counting Formula (semiring `R`)**: cast of `|Fix(σ_T^p)|` equals `tr(M_T^p)`. -/
theorem natCast_card_isPeriodicPt_twoSidedMarkovShift {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] (R : Type*) [Semiring R] (T : A → A → Prop) {p : ℕ} (hp : 0 < p) :
    ((Nat.card {ω : TwoSidedMarkovSpace T |
      Function.IsPeriodicPt ⇑(twoSidedMarkovShift T) p ω} : ℕ) : R) =
      (Matrix.transitionMatrix R T ^ p).trace := by
  rw [card_isPeriodicPt_twoSidedMarkovShift T hp, Matrix.trace, Matrix.trace]; push_cast
  exact Finset.sum_congr rfl fun a _ ↦ natCast_pow_transitionMatrix_apply T p a a
end PeriodicAndTrace
section ExpansivityShadowingAnosov
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
attribute [local instance] twoSidedMarkovMetricSpace
private lemma dist_twoSidedMarkovSpace_le_pow {T : A → A → Prop} {ω ω' : TwoSidedMarkovSpace T}
    {N : ℕ} (heq : ∀ m : ℕ, m < N → ω.val (intNatEquiv.symm m) = ω'.val (intNatEquiv.symm m)) :
    dist ω ω' ≤ (1 / 2 : ℝ) ^ N := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  change dist (fun m ↦ ω.val (intNatEquiv.symm m)) (fun m ↦ ω'.val (intNatEquiv.symm m)) ≤ _
  exact PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr heq)

private lemma apply_eq_of_dist_twoSidedMarkovSpace_lt {T : A → A → Prop}
    {ω ω' : TwoSidedMarkovSpace T} {M : ℕ} (hlt : dist ω ω' < (1 / 2 : ℝ) ^ M) {j : ℤ}
    (hj : intNatEquiv j ≤ M) : ω.val j = ω'.val j := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  have hlt' : dist (fun m ↦ ω.val (intNatEquiv.symm m)) (fun m ↦ ω'.val (intNatEquiv.symm m)) <
      (1 / 2 : ℝ) ^ M := hlt
  simpa only [Equiv.symm_apply_apply] using PiNat.apply_eq_of_dist_lt hlt' hj

/-- `twoSidedMarkovShift T` is two-sided expansive with any constant `c ∈ Set.Ioo 0 1`. -/
theorem isTwoSidedExpansiveWith_twoSidedMarkovShift_of_mem_Ioo (T : A → A → Prop) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) : IsTwoSidedExpansiveWith c (twoSidedMarkovShift T) := by
  let ms : MetricSpace (ℤ → A) := twoSidedShiftMetricSpace A
  refine ⟨hc.1, fun ω ω' hle ↦ Subtype.ext <|
    (@isTwoSidedExpansiveWith_twoSidedShift_of_mem_Ioo A _ _ c hc).2 fun n ↦ ?_⟩
  rw [show @dist (ℤ → A) ms.toDist ((twoSidedShift A ^ n) ω.val) ((twoSidedShift A ^ n) ω'.val) =
    dist ((twoSidedMarkovShift T ^ n) ω) ((twoSidedMarkovShift T ^ n) ω') by
      rw [← coe_twoSidedMarkovShift_zpow, ← coe_twoSidedMarkovShift_zpow]; rfl]; exact hle n

/-- `twoSidedMarkovShift T` is two-sided expansive with constant `1 / 2`. -/
theorem isTwoSidedExpansiveWith_twoSidedMarkovShift (T : A → A → Prop) :
    IsTwoSidedExpansiveWith (1 / 2) (twoSidedMarkovShift T) :=
  isTwoSidedExpansiveWith_twoSidedMarkovShift_of_mem_Ioo T ⟨by norm_num, by norm_num⟩

/-- `twoSidedMarkovShift T` is two-sided expansive. -/
theorem isTwoSidedExpansive_twoSidedMarkovShift (T : A → A → Prop) :
    IsTwoSidedExpansive (twoSidedMarkovShift T) :=
  ⟨1 / 2, isTwoSidedExpansiveWith_twoSidedMarkovShift T⟩

/-- Over any discrete alphabet `A`, `twoSidedMarkovShift T` has two-sided shadowing. -/
theorem hasTwoSidedShadowing_twoSidedMarkovShift (T : A → A → Prop) :
    HasTwoSidedShadowing (twoSidedMarkovShift T) := by
  intro ε hε
  obtain ⟨N, hN_lt⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  let K : ℕ := max 1 ((Finset.range N).sup fun m ↦ (intNatEquiv.symm m).natAbs)
  let M₀ : ℕ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).sup intNatEquiv + 1
  refine ⟨(1 / 2 : ℝ) ^ M₀, by positivity, fun ξ hξ ↦ ?_⟩
  have hstep_coord : ∀ (n j : ℤ), |j| ≤ (K : ℤ) → (ξ n).val (j + 1) = (ξ (n + 1)).val j :=
    fun n j hj ↦ apply_eq_of_dist_twoSidedMarkovSpace_lt (hξ.2 n)
      ((Finset.le_sup (f := intNatEquiv) (Finset.mem_Icc.mpr (abs_le.mp hj))).trans (Nat.le_succ _))
  let zSeq : ℤ → A := fun n ↦ (ξ n).val 0
  have hz_adm : IsTwoSidedMarkovAdmissible T zSeq := fun n ↦ by
    dsimp only [zSeq]; rw [← hstep_coord n 0 (by simp), zero_add]; exact (ξ n).property 0
  have hz_step : ∀ d : ℕ, d ≤ K → ∀ n : ℤ,
      (ξ n).val (d : ℤ) = zSeq (n + (d : ℤ)) ∧ (ξ n).val (-(d : ℤ)) = zSeq (n - (d : ℤ)) := by
    intro d hd; induction d with
    | zero => intro n; simp [zSeq]
    | succ d ih =>
      intro n; have hd_lt : d < K := Nat.lt_of_succ_le hd
      have habs1 : |(d : ℤ)| ≤ (K : ℤ) := by rw [abs_of_nonneg (Nat.cast_nonneg d)]; omega
      have habs2 : |-((d + 1 : ℕ) : ℤ)| ≤ (K : ℤ) := by
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; omega
      have hback := hstep_coord (n - 1) (-((d + 1 : ℕ) : ℤ)) habs2
      rw [show -((d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) by omega, show n - 1 + 1 = n by omega] at hback
      exact ⟨by
        rw [show ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 by push_cast; rfl,
          hstep_coord n (d : ℤ) habs1, (ih hd_lt.le (n + 1)).1]; exact congrArg zSeq (by omega),
        by rw [← hback, (ih hd_lt.le (n - 1)).2]; exact congrArg zSeq (by omega)⟩
  refine ⟨⟨zSeq, hz_adm⟩, hε, fun n ↦
    lt_of_le_of_lt (dist_twoSidedMarkovSpace_le_pow fun m hm ↦ ?_) hN_lt⟩
  set j : ℤ := intNatEquiv.symm m
  have hj_le : j.natAbs ≤ K := (Finset.le_sup (f := fun m ↦ (intNatEquiv.symm m).natAbs)
    (Finset.mem_range.mpr hm)).trans (le_max_right 1 _)
  rw [twoSidedMarkovShift_zpow_coe_apply]
  rcases Int.natAbs_eq j with hj_pos | hj_neg
  · rw [hj_pos, (hz_step j.natAbs hj_le n).1]; exact congrArg zSeq (by omega)
  · rw [hj_neg, (hz_step j.natAbs hj_le n).2]; exact congrArg zSeq (by omega)

/-- Over any discrete alphabet `A`, `twoSidedMarkovShift T` is topological Anosov. -/
theorem isTopologicalAnosov_twoSidedMarkovShift (T : A → A → Prop) :
    IsTopologicalAnosov (twoSidedMarkovShift T) :=
  ⟨isTwoSidedExpansive_twoSidedMarkovShift T, hasTwoSidedShadowing_twoSidedMarkovShift T⟩
end ExpansivityShadowingAnosov
section TransitivityAndMixing
private lemma exists_isMarkovWord_of_pow_real_pos {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {r : ℕ} {a b : A} (hpos : 0 < (Matrix.transitionMatrix ℝ T ^ r) a b) :
    ∃ v : Fin (r + 1) → A, IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b := by
  classical rw [← natCast_pow_transitionMatrix_apply (R := ℝ) T r a b,
    pow_transitionMatrix_nat_apply_eq_card] at hpos
  have hcard_pos := Nat.cast_pos.mp hpos; by_contra! hall
  have hemp : IsEmpty {v : Fin (r + 1) → A | IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b} :=
    ⟨fun ⟨v, hv⟩ ↦ hall v hv.1 hv.2.1 hv.2.2⟩
  rw [@Nat.card_of_isEmpty _ hemp] at hcard_pos; exact lt_irrefl 0 hcard_pos

private lemma isMarkovPeriodicCycle_concat {A : Type*} {T : A → A → Prop} {n r : ℕ} (hr : 0 < r)
    {w : Fin (n + 1) → A} {v : Fin (r + 1) → A} (hw : IsMarkovWord T w) (hv : IsMarkovWord T v)
    (hv0 : v 0 = w (Fin.last n)) (hvr : v (Fin.last r) = w 0) :
    IsMarkovPeriodicCycle T (Nat.add_pos_right n hr)
      (fun j : Fin (n + r) ↦ if h : j.val < n then w ⟨j.val, Nat.lt_succ_of_lt h⟩
        else v ⟨j.val - n, by omega⟩) := by
  intro j
  let u : Fin (n + r) → A := fun i ↦ if h : i.val < n then w ⟨i.val, Nat.lt_succ_of_lt h⟩
    else v ⟨i.val - n, by omega⟩
  change T (u j) (u ⟨(j.val + 1) % (n + r), Nat.mod_lt _ (Nat.add_pos_right n hr)⟩)
  rcases lt_trichotomy (j.val + 1) n with hlt | heq | hgt
  · have hj1 : j.val < n := by omega
    have hu2 : u ⟨(j.val + 1) % (n + r), Nat.mod_lt _ (Nat.add_pos_right n hr)⟩ =
        w (⟨j.val, hj1⟩ : Fin n).succ := by
      dsimp [u]; simp only [Nat.mod_eq_of_lt (by omega : j.val + 1 < n + r), dite_eq_left hlt]
    rw [show u j = w (⟨j.val, hj1⟩ : Fin n).castSucc by dsimp [u]; rw [dite_eq_left hj1], hu2]
    exact hw ⟨j.val, hj1⟩
  · have hj1 : j.val < n := by omega
    have hu2 : u ⟨(j.val + 1) % (n + r), Nat.mod_lt _ (Nat.add_pos_right n hr)⟩ =
        w (⟨j.val, hj1⟩ : Fin n).succ := by
      dsimp [u]; simp only [Nat.mod_eq_of_lt (by omega : j.val + 1 < n + r),
        show ¬ j.val + 1 < n by omega, dite_false]
      exact (congrArg v (Fin.ext (by dsimp; omega))).trans
        (hv0.trans (congrArg w (Fin.ext heq.symm)))
    rw [show u j = w (⟨j.val, hj1⟩ : Fin n).castSucc by dsimp [u]; rw [dite_eq_left hj1], hu2]
    exact hw ⟨j.val, hj1⟩
  · have hjge : ¬ j.val < n := by omega
    have hu1 : u j = v (⟨j.val - n, by omega⟩ : Fin r).castSucc := by
      dsimp [u]; rw [dite_eq_right hjge]
    by_cases hlast : j.val + 1 < n + r
    · have hu2 : u ⟨(j.val + 1) % (n + r), Nat.mod_lt _ (Nat.add_pos_right n hr)⟩ =
          v (⟨j.val - n, by omega⟩ : Fin r).succ := by
        dsimp [u]; simp only [Nat.mod_eq_of_lt hlast, show ¬ j.val + 1 < n by omega, dite_false]
        exact congrArg v (by ext; dsimp; omega)
      rw [hu1, hu2]; exact hv ⟨j.val - n, by omega⟩
    · have hmod : (j.val + 1) % (n + r) = 0 := by rw [show j.val + 1 = n + r by omega, Nat.mod_self]
      have hu2 : u ⟨(j.val + 1) % (n + r), Nat.mod_lt _ (Nat.add_pos_right n hr)⟩ =
          v (⟨j.val - n, by omega⟩ : Fin r).succ := by
        rw [show v (⟨j.val - n, by omega⟩ : Fin r).succ = w 0 by
          rw [show (⟨j.val - n, by omega⟩ : Fin r).succ = Fin.last r by ext; dsimp; omega, hvr]]
        dsimp [u]; simp only [hmod]
        by_cases hn0 : 0 < n
        · rw [dite_eq_left hn0]; rfl
        · rw [dite_eq_right hn0]; obtain rfl : n = 0 := by omega
          exact (congrArg v (Fin.ext rfl)).trans hv0
      rw [hu1, hu2]; exact hv ⟨j.val - n, by omega⟩

private def spliceSeq {A : Type*} {r : ℕ} (ω₁ ω₂ : ℤ → A) (k₁ k₂ : ℤ)
    (b : Fin (r + 1) → A) (k : ℤ) : A :=
  if k < k₁ then ω₁ k else if h : k ≤ k₁ + (r : ℤ) then b ⟨(k - k₁).toNat, by omega⟩
  else ω₂ (k - (k₁ + (r : ℤ)) + k₂)

private lemma isTwoSidedMarkovAdmissible_spliceSeq {A : Type*} {T : A → A → Prop} {r : ℕ}
    {ω₁ ω₂ : ℤ → A} (hω₁ : IsTwoSidedMarkovAdmissible T ω₁)
    (hω₂ : IsTwoSidedMarkovAdmissible T ω₂) {k₁ k₂ : ℤ} {b : Fin (r + 1) → A}
    (hb : IsMarkovWord T b) (hb0 : b 0 = ω₁ k₁) (hbr : b (Fin.last r) = ω₂ k₂) :
    IsTwoSidedMarkovAdmissible T (spliceSeq ω₁ ω₂ k₁ k₂ b) := by
  intro k; dsimp only [spliceSeq]
  by_cases hlt1 : k + 1 < k₁
  · rw [ite_eq_left (by omega : k < k₁), ite_eq_left hlt1]; exact hω₁ k
  · by_cases hlt0 : k < k₁
    · obtain rfl : k + 1 = k₁ := by omega
      rw [ite_eq_left hlt0, ite_eq_right hlt1, dite_eq_left (by omega : k + 1 ≤ k + 1 + (r : ℤ)),
        show (⟨(k + 1 - (k + 1)).toNat, by omega⟩ : Fin (r + 1)) = 0 by ext; simp, hb0]
      exact hω₁ k
    · rw [ite_eq_right hlt0, ite_eq_right hlt1]
      by_cases hle1 : k + 1 ≤ k₁ + (r : ℤ)
      · rw [dite_eq_left (by omega : k ≤ k₁ + (r : ℤ)), dite_eq_left hle1]
        let idx : Fin r := ⟨(k - k₁).toNat, by omega⟩
        rw [show (⟨(k - k₁).toNat, by omega⟩ : Fin (r + 1)) = idx.castSucc from rfl,
          show (⟨(k + 1 - k₁).toNat, by omega⟩ : Fin (r + 1)) = idx.succ by ext; dsimp [idx]; omega]
        exact hb idx
      · by_cases hle0 : k ≤ k₁ + (r : ℤ)
        · rw [dite_eq_left hle0, dite_eq_right hle1,
            show (⟨(k - k₁).toNat, by omega⟩ : Fin (r + 1)) = Fin.last r by ext; dsimp; omega,
            hbr, show k + 1 - (k₁ + (r : ℤ)) + k₂ = k₂ + 1 by omega]
          exact hω₂ k₂
        · rw [dite_eq_right hle0, dite_eq_right hle1,
            show k + 1 - (k₁ + (r : ℤ)) + k₂ = (k - (k₁ + (r : ℤ)) + k₂) + 1 by omega]
          exact hω₂ (k - (k₁ + (r : ℤ)) + k₂)

/-- Under irreducibility, every `T`-admissible word extends to a periodic point in its cylinder. -/
theorem exists_isPeriodicPt_mem_markovWordCylinder_of_isIrreducible {A : Type*} [Finite A]
    [TopologicalSpace A] {T : A → A → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    (k₀ : ℤ) {n : ℕ} {w : Fin (n + 1) → A} (hw : IsMarkovWord T w) :
    ∃ (p : ℕ) (ω : TwoSidedMarkovSpace T), 0 < p ∧
      Function.IsPeriodicPt ⇑(twoSidedMarkovShift T) p ω ∧ ω ∈ markovWordCylinder T k₀ w := by
  classical
  cases nonempty_fintype A
  obtain ⟨r, hr_pos, hpow_pos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ T)).mp hirr
      (w (Fin.last n)) (w 0)
  obtain ⟨v, hv, hv0, hvr⟩ := exists_isMarkovWord_of_pow_real_pos hpow_pos
  let p : ℕ := n + r; have hp : 0 < p := Nat.add_pos_right n hr_pos
  let u : Fin p → A := fun j ↦ if h : j.val < n then w ⟨j.val, Nat.lt_succ_of_lt h⟩
    else v ⟨j.val - n, by omega⟩
  have hu : IsMarkovPeriodicCycle T hp u := isMarkovPeriodicCycle_concat hr_pos hw hv hv0 hvr
  let η := (twoSidedMarkovPeriodicEquiv T hp).symm ⟨u, hu⟩
  let ζ : TwoSidedMarkovSpace T := (twoSidedMarkovShift T ^ (-k₀)) η.val
  have hζ_per : Function.IsPeriodicPt ⇑(twoSidedMarkovShift T) p ζ := by
    change (⇑(twoSidedMarkovShift T))^[p] ζ = ζ
    rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply, add_comm (p : ℤ) (-k₀),
      homeomorph_zpow_add_apply, homeomorph_zpow_natCast_eq_iterate, η.property.eq]
  refine ⟨p, ζ, hp, hζ_per, fun j ↦ ?_⟩
  change ((twoSidedMarkovShift T ^ (-k₀)) η.val : ℤ → A) (k₀ + (j : ℤ)) = w j
  rw [twoSidedMarkovShift_zpow_coe_apply, show k₀ + (j : ℤ) + -k₀ = (j.val : ℤ) by omega]
  have hlt : j.val < p := by omega
  rw [show η.val.val (j.val : ℤ) = u ⟨j.val, hlt⟩ from
    twoSidedMarkovPeriodicEquiv_symm_apply_coe_fin T hp ⟨u, hu⟩ ⟨j.val, hlt⟩]; dsimp only [u]
  by_cases hjn : j.val < n
  · rw [dite_eq_left hjn]
  · obtain rfl : j = Fin.last n := by ext; dsimp; omega
    rw [dite_eq_right hjn]; exact (congrArg v (Fin.ext (by dsimp; omega))).trans hv0

/-- Under irreducibility, `(markovWordCylinder T k₀ w).Nonempty ↔ IsMarkovWord T w`. -/
theorem nonempty_markovWordCylinder_iff_of_isIrreducible {A : Type*} [Finite A]
    [TopologicalSpace A] {T : A → A → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    (k₀ : ℤ) {n : ℕ} {w : Fin (n + 1) → A} :
    (markovWordCylinder T k₀ w).Nonempty ↔ IsMarkovWord T w :=
  ⟨isMarkovWord_of_nonempty_markovWordCylinder, fun hw ↦
    let ⟨_, ω, _, _, hω⟩ := exists_isPeriodicPt_mem_markovWordCylinder_of_isIrreducible hirr k₀ hw
    ⟨ω, hω⟩⟩

/-- Under irreducibility over finite discrete `A`, periodic points of `σ_T` are dense. -/
theorem dense_periodicPts_twoSidedMarkovShift_of_isIrreducible {A : Type*} [Finite A]
    [TopologicalSpace A] {T : A → A → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) :
    Dense (Function.periodicPts ⇑(twoSidedMarkovShift T)) := by
  rw [dense_iff_inter_open]; intro U hU ⟨ω, hωU⟩
  obtain ⟨N, hsub⟩ := exists_markovWordCylinder_subset_of_isOpen hU hωU
  obtain ⟨p, ζ, hp, hper, hζ_cyl⟩ := exists_isPeriodicPt_mem_markovWordCylinder_of_isIrreducible
    hirr (-(N : ℤ)) (isMarkovWord_of_twoSidedMarkovSpace ω (-(N : ℤ)) (2 * N))
  exact ⟨ζ, hsub hζ_cyl, p, hp, hper⟩

private lemma spliceSeq_mem_cylinders {A : Type*} [TopologicalSpace A] {T : A → A → Prop}
    {N₁ N₂ r : ℕ} {ω₁ ω₂ : TwoSidedMarkovSpace T} {b : Fin (r + 1) → A}
    (hb : IsMarkovWord T b) (hb0 : b 0 = ω₁.val (N₁ : ℤ)) (hbr : b (Fin.last r) =
        ω₂.val (-(N₂ : ℤ)))
    {U V : Set (TwoSidedMarkovSpace T)}
    (hsub₁ : markovWordCylinder T (-(N₁ : ℤ))
      (fun j : Fin (2 * N₁ + 1) ↦ ω₁.val (-(N₁ : ℤ) + (j : ℤ))) ⊆ U)
    (hsub₂ : markovWordCylinder T (-(N₂ : ℤ))
      (fun j : Fin (2 * N₂ + 1) ↦ ω₂.val (-(N₂ : ℤ) + (j : ℤ))) ⊆ V) :
    ((⇑(twoSidedMarkovShift T))^[N₁ + r + N₂] '' U ∩ V).Nonempty := by
  let ξ : TwoSidedMarkovSpace T :=
    ⟨spliceSeq ω₁.val ω₂.val (N₁ : ℤ) (-(N₂ : ℤ)) b,
      isTwoSidedMarkovAdmissible_spliceSeq ω₁.property ω₂.property hb hb0 hbr⟩
  have hξU : ξ ∈ U := hsub₁ fun j ↦ by
    dsimp only [ξ, spliceSeq]; by_cases hlt : -(N₁ : ℤ) + (j : ℤ) < (N₁ : ℤ)
    · rw [ite_eq_left hlt]
    · rw [show -(N₁ : ℤ) + (j : ℤ) = (N₁ : ℤ) by omega, ite_eq_right (lt_irrefl _),
        dite_eq_left (by omega)]
      exact (congrArg b (Fin.ext (by dsimp; omega))).trans hb0
  have hξV : (⇑(twoSidedMarkovShift T))^[N₁ + r + N₂] ξ ∈ V := hsub₂ fun j ↦ by
    change ((⇑(twoSidedMarkovShift T))^[N₁ + r + N₂] ξ : ℤ → A) (-(N₂ : ℤ) + (j : ℤ)) =
      ω₂.val (-(N₂ : ℤ) + (j : ℤ))
    rw [twoSidedMarkovShift_iterate_coe_apply]
    let k : ℤ := -(N₂ : ℤ) + (j : ℤ) + ((N₁ + r + N₂ : ℕ) : ℤ)
    change spliceSeq ω₁.val ω₂.val (N₁ : ℤ) (-(N₂ : ℤ)) b k = ω₂.val (-(N₂ : ℤ) + (j : ℤ))
    dsimp only [spliceSeq]; rw [ite_eq_right (by dsimp [k]; omega : ¬ k < (N₁ : ℤ))]
    by_cases hle : k ≤ (N₁ : ℤ) + (r : ℤ)
    · rw [dite_eq_left hle,
        show (⟨(k - (N₁ : ℤ)).toNat, by omega⟩ : Fin (r + 1)) = Fin.last r by ext; dsimp [k]; omega,
        hbr]
      exact congrArg ω₂.val (by dsimp [k] at hle; omega)
    · rw [dite_eq_right hle]; exact congrArg ω₂.val (by dsimp [k]; omega)
  exact ⟨(⇑(twoSidedMarkovShift T))^[N₁ + r + N₂] ξ, ⟨ξ, hξU, rfl⟩, hξV⟩

/-- Under irreducibility, `twoSidedMarkovShift T` is topologically transitive. -/
theorem isTopologicallyTransitive_twoSidedMarkovShift_of_isIrreducible {A : Type*} [Finite A]
    [TopologicalSpace A] {T : A → A → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) :
    ∀ U V : Set (TwoSidedMarkovSpace T), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ m : ℕ, ((⇑(twoSidedMarkovShift T))^[m] '' U ∩ V).Nonempty := by
  classical
  cases nonempty_fintype A
  intro U V hU ⟨ω₁, hω₁⟩ hV ⟨ω₂, hω₂⟩
  obtain ⟨N₁, hsub₁⟩ := exists_markovWordCylinder_subset_of_isOpen hU hω₁
  obtain ⟨N₂, hsub₂⟩ := exists_markovWordCylinder_subset_of_isOpen hV hω₂
  obtain ⟨r, _, hpow_pos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ T)).mp hirr
      (ω₁.val (N₁ : ℤ)) (ω₂.val (-(N₂ : ℤ)))
  obtain ⟨b, hb, hb0, hbr⟩ := exists_isMarkovWord_of_pow_real_pos hpow_pos
  exact ⟨N₁ + r + N₂, spliceSeq_mem_cylinders hb hb0 hbr hsub₁ hsub₂⟩

/-- Under primitivity, `twoSidedMarkovShift T` is topologically mixing. -/
theorem isTopologicallyMixing_twoSidedMarkovShift_of_isPrimitive {A : Type*} [Fintype A]
    [DecidableEq A] [TopologicalSpace A] {T : A → A → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∀ U V : Set (TwoSidedMarkovSpace T), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ N₀ : ℕ, ∀ m ≥ N₀, ((⇑(twoSidedMarkovShift T))^[m] '' U ∩ V).Nonempty := by
  intro U V hU ⟨ω₁, hω₁⟩ hV ⟨ω₂, hω₂⟩
  obtain ⟨N₁, hsub₁⟩ := exists_markovWordCylinder_subset_of_isOpen hU hω₁
  obtain ⟨N₂, hsub₂⟩ := exists_markovWordCylinder_subset_of_isOpen hV hω₂
  obtain ⟨r₀, hr₀_pos, hpow₀⟩ := hprim.exists_pos_pow
  refine ⟨N₁ + r₀ + N₂, fun m hm ↦ ?_⟩
  let r : ℕ := m - (N₁ + N₂)
  have hpos : 0 < (Matrix.transitionMatrix ℝ T ^ r) (ω₁.val (N₁ : ℤ)) (ω₂.val (-(N₂ : ℤ))) :=
    Matrix.pow_apply_pos_of_le hprim.nonneg hr₀_pos hpow₀ (by omega) _ _
  obtain ⟨b, hb, hb0, hbr⟩ := exists_isMarkovWord_of_pow_real_pos hpos
  rw [show m = N₁ + r + N₂ by omega]; exact spliceSeq_mem_cylinders hb hb0 hbr hsub₁ hsub₂
end TransitivityAndMixing
section Witnesses
/-- The golden-mean transition relation on `Fin 2`, forbidding only consecutive `(1, 1)` steps. -/
def GoldenMeanRel (i j : Fin 2) : Prop := ¬ (i = 1 ∧ j = 1)

lemma goldenMeanRel_def (i j : Fin 2) : GoldenMeanRel i j = ¬ (i = 1 ∧ j = 1) := rfl

@[simp, grind =] lemma goldenMeanRel_iff {i j : Fin 2} : GoldenMeanRel i j ↔ ¬ (i = 1 ∧ j = 1) :=
  Iff.rfl

private lemma transitionMatrix_nat_goldenMeanRel :
    Matrix.transitionMatrix ℕ GoldenMeanRel =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 0 else 1 := by
  classical
  ext i j; rw [Matrix.transitionMatrix_apply, Matrix.of_apply, goldenMeanRel_iff]
  by_cases h : i = 1 ∧ j = 1 <;> simp [h]

/-- Bridge identifying `Matrix.transitionMatrix ℝ GoldenMeanRel` with `Matrix.goldenMeanMatrix`. -/
@[simp] theorem transitionMatrix_real_goldenMeanRel :
    Matrix.transitionMatrix ℝ GoldenMeanRel = Matrix.goldenMeanMatrix := by
  classical
  ext i j; rw [Matrix.transitionMatrix_apply, Matrix.goldenMeanMatrix_apply, goldenMeanRel_iff]
  by_cases h : i = 1 ∧ j = 1 <;> simp [h]

/-- Primitivity of `Matrix.transitionMatrix ℝ GoldenMeanRel`. -/
theorem isPrimitive_transitionMatrix_goldenMeanRel :
    (Matrix.transitionMatrix ℝ GoldenMeanRel).IsPrimitive :=
  transitionMatrix_real_goldenMeanRel.symm ▸ Matrix.isPrimitive_goldenMeanMatrix

/-- Irreducibility of `Matrix.transitionMatrix ℝ GoldenMeanRel`. -/
theorem isIrreducible_transitionMatrix_goldenMeanRel :
    (Matrix.transitionMatrix ℝ GoldenMeanRel).IsIrreducible :=
  isPrimitive_transitionMatrix_goldenMeanRel.isIrreducible

/-- Nontriviality of `TwoSidedMarkovSpace GoldenMeanRel` (constant-`0` vs `01`-alternating). -/
instance instNontrivialTwoSidedMarkovSpaceGoldenMeanRel :
    Nontrivial (TwoSidedMarkovSpace GoldenMeanRel) := by
  let ω₀ : TwoSidedMarkovSpace GoldenMeanRel := ⟨fun _ ↦ 0, fun _ ⟨h, _⟩ ↦ Fin.zero_ne_one h⟩
  let ω₁ : TwoSidedMarkovSpace GoldenMeanRel :=
    ⟨fun k ↦ if k % 2 = 0 then 1 else 0, fun k ↦ by
      rw [goldenMeanRel_iff]; rintro ⟨hk0, hk1⟩; dsimp only at hk0 hk1
      by_cases hpar : k % 2 = 0
      · rw [ite_eq_right (by omega : (k + 1) % 2 ≠ 0)] at hk1; exact Fin.zero_ne_one hk1
      · rw [ite_eq_right hpar] at hk0; exact Fin.zero_ne_one hk0⟩
  exact ⟨ω₀, ω₁, fun heq ↦ Fin.zero_ne_one (congrFun (congrArg Subtype.val heq) 0)⟩

/-- Strict inclusion `twoSidedMarkovSet GoldenMeanRel ⊂ Set.univ` inside `ℤ → Fin 2`. -/
theorem twoSidedMarkovSet_goldenMeanRel_ssubset_univ :
    twoSidedMarkovSet GoldenMeanRel ⊂ Set.univ :=
  ⟨Set.subset_univ _, fun hsub ↦ hsub (Set.mem_univ (fun _ : ℤ ↦ (1 : Fin 2))) 0 ⟨rfl, rfl⟩⟩

/-- Topological Anosov property of `twoSidedMarkovShift GoldenMeanRel`. -/
theorem isTopologicalAnosov_twoSidedMarkovShift_goldenMeanRel : @IsTopologicalAnosov _
    (twoSidedMarkovMetricSpace GoldenMeanRel) (twoSidedMarkovShift GoldenMeanRel) :=
  isTopologicalAnosov_twoSidedMarkovShift GoldenMeanRel

/-- Topological mixing of `twoSidedMarkovShift GoldenMeanRel`. -/
theorem isTopologicallyMixing_twoSidedMarkovShift_goldenMeanRel :
    ∀ U V : Set (TwoSidedMarkovSpace GoldenMeanRel), IsOpen U → U.Nonempty →
      IsOpen V → V.Nonempty →
      ∃ N₀ : ℕ, ∀ m ≥ N₀, ((⇑(twoSidedMarkovShift GoldenMeanRel))^[m] '' U ∩ V).Nonempty :=
  isTopologicallyMixing_twoSidedMarkovShift_of_isPrimitive
    isPrimitive_transitionMatrix_goldenMeanRel

/-- The golden-mean shift has `1` fixed point (`p = 1`). -/
theorem card_isPeriodicPt_goldenMeanRel_one :
    Nat.card {ω : TwoSidedMarkovSpace GoldenMeanRel |
      Function.IsPeriodicPt ⇑(twoSidedMarkovShift GoldenMeanRel) 1 ω} = 1 := by
  rw [card_isPeriodicPt_twoSidedMarkovShift GoldenMeanRel (by norm_num),
    transitionMatrix_nat_goldenMeanRel, pow_one, Matrix.trace, Fin.sum_univ_two]; rfl

/-- The golden-mean shift has `3` periodic points of period `p = 2`. -/
theorem card_isPeriodicPt_goldenMeanRel_two :
    Nat.card {ω : TwoSidedMarkovSpace GoldenMeanRel |
      Function.IsPeriodicPt ⇑(twoSidedMarkovShift GoldenMeanRel) 2 ω} = 3 := by
  rw [card_isPeriodicPt_twoSidedMarkovShift GoldenMeanRel (by norm_num),
    transitionMatrix_nat_goldenMeanRel, sq, Matrix.trace, Fin.sum_univ_two]; rfl

/-- The golden-mean shift has `4` periodic points of period `p = 3`. -/
theorem card_isPeriodicPt_goldenMeanRel_three :
    Nat.card {ω : TwoSidedMarkovSpace GoldenMeanRel |
      Function.IsPeriodicPt ⇑(twoSidedMarkovShift GoldenMeanRel) 3 ω} = 4 := by
  rw [card_isPeriodicPt_twoSidedMarkovShift GoldenMeanRel (by norm_num),
    transitionMatrix_nat_goldenMeanRel, show 3 = 2 + 1 from rfl, pow_succ, sq, Matrix.trace,
    Fin.sum_univ_two]; rfl

/-- Nontriviality of `TwoSidedMarkovSpace (@Eq (Fin 2))` (the two constant sequences). -/
instance instNontrivialTwoSidedMarkovSpaceEqFinTwo :
    Nontrivial (TwoSidedMarkovSpace (@Eq (Fin 2))) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ rfl⟩, ⟨fun _ ↦ 1, fun _ ↦ rfl⟩,
    fun heq ↦ Fin.zero_ne_one (congrFun (congrArg Subtype.val heq) 0)⟩

/-- Topological Anosov property of `twoSidedMarkovShift (@Eq (Fin 2))`. -/
theorem isTopologicalAnosov_twoSidedMarkovShift_eq_fin_two : @IsTopologicalAnosov _
    (twoSidedMarkovMetricSpace (@Eq (Fin 2))) (twoSidedMarkovShift (@Eq (Fin 2))) :=
  isTopologicalAnosov_twoSidedMarkovShift (@Eq (Fin 2))

/-- Reducibility of `Matrix.transitionMatrix ℝ (@Eq (Fin 2))`. -/
theorem not_isIrreducible_transitionMatrix_eq_fin_two :
    ¬ (Matrix.transitionMatrix ℝ (@Eq (Fin 2))).IsIrreducible := by
  intro hirr
  have hone : Matrix.transitionMatrix ℝ (@Eq (Fin 2)) = 1 := by
    classical ext i j; rw [Matrix.transitionMatrix_apply, Matrix.one_apply]
  obtain ⟨k, _, hpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ (@Eq (Fin 2)))).mp
      hirr 0 1
  rw [hone, one_pow, Matrix.one_apply, ite_eq_right Fin.zero_ne_one] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-- Failure of topological transitivity for `twoSidedMarkovShift (@Eq (Fin 2))`. -/
theorem not_isTopologicallyTransitive_twoSidedMarkovShift_eq_fin_two :
    ¬ (∀ U V : Set (TwoSidedMarkovSpace (@Eq (Fin 2))), IsOpen U → U.Nonempty →
      IsOpen V → V.Nonempty →
      ∃ m : ℕ, ((⇑(twoSidedMarkovShift (@Eq (Fin 2))))^[m] '' U ∩ V).Nonempty) := by
  intro htrans
  obtain ⟨n, _, ⟨ω, hωU, rfl⟩, hωV⟩ := htrans
    (markovWordCylinder (@Eq (Fin 2)) 0 fun _ : Fin 1 ↦ 0)
    (markovWordCylinder (@Eq (Fin 2)) 0 fun _ : Fin 1 ↦ 1)
    (isOpen_markovWordCylinder _ 0 _) ⟨⟨fun _ ↦ 0, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
    (isOpen_markovWordCylinder _ 0 _) ⟨⟨fun _ ↦ 1, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
  have hconst : ∀ m : ℕ, ω.val (m : ℤ) = 0 := by
    intro m
    induction m with
    | zero => simpa using hωU 0
    | succ m ih => exact (ω.property (m : ℤ)).symm.trans ih
  exact Fin.zero_ne_one ((hconst n).symm.trans
    (by simpa [twoSidedMarkovShift_iterate_coe_apply] using hωV 0))

/-- Negative witness for `Matrix.IsZeroOneMatrix`: `2 • (1 : Matrix (Fin 2) (Fin 2) ℕ)` has
diagonal entry `2 ∉ {0, 1}`. -/
theorem not_isZeroOneMatrix_two_smul_one_fin_two :
    ¬ Matrix.IsZeroOneMatrix ((2 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) ℕ)) := fun h ↦ by
  have h00 := h 0 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  omega

/-- Negative witness for `Dynamics.IsTwoSidedMarkovAdmissible`: the constant `1` sequence is
inadmissible for `GoldenMeanRel`. -/
theorem not_isTwoSidedMarkovAdmissible_const_one_goldenMeanRel :
    ¬ IsTwoSidedMarkovAdmissible GoldenMeanRel (fun _ : ℤ ↦ (1 : Fin 2)) :=
  fun h ↦ h 0 ⟨rfl, rfl⟩

/-- Negative witness for `Dynamics.IsMarkovWord`: the length-`2` word `(1, 1)` is inadmissible for
`GoldenMeanRel`. -/
theorem not_isMarkovWord_const_one_goldenMeanRel :
    ¬ IsMarkovWord GoldenMeanRel (fun _ : Fin 2 ↦ (1 : Fin 2)) :=
  fun h ↦ h 0 ⟨rfl, rfl⟩

/-- Negative witness for `Dynamics.IsMarkovPeriodicCycle`: the period-`2` constant `1` cycle is
inadmissible for `GoldenMeanRel`. -/
theorem not_isMarkovPeriodicCycle_const_one_goldenMeanRel :
    ¬ IsMarkovPeriodicCycle GoldenMeanRel (by norm_num : 0 < 2) (fun _ : Fin 2 ↦ (1 : Fin 2)) :=
  fun h ↦ h 0 ⟨rfl, rfl⟩
end Witnesses
end Dynamics
