module

public import PaperLib.Logic.ManyValued.Aggregation
public import PaperLib.Logic.ManyValued.FuzzySet

/-!
# Unit-Interval Fuzzy Sets, Compositional Inference, and Matching Impossibility

This module develops unit-interval fuzzy sets $U \to [0, 1]$, finite Ruspini partitions, the
Magrez–Smets generalized modus ponens rules, Zadeh's compositional rule of inference, and
Turksen–Zhong matching functions:

1. **Unit-interval fuzzy sets and Ruspini partitions**: the canonical order isomorphism
   `fuzzySetOrderIsoLFuzzySet` to `FuzzySet.LFuzzySet`, standard complement `fuzzyCompl`, crisp
   indicator sets `crispFuzzySet` and `IsCrispFuzzySet`, normality `IsNormalFuzzySet`, non-nullness
   `IsNonNullFuzzySet`, disjoint fuzzy supports `AreDisjointFuzzySets`, and finite Ruspini
   partitions `IsRuspiniPartition` (with binary partition `binaryFuzzyPartition`).
2. **Generalized modus ponens and compositional rule of inference**: the Magrez–Smets validity
   rules `SatisfiesGMP1`, `SatisfiesGMP1Op`, `SatisfiesGMP2`, `SatisfiesGMP3`, `SatisfiesGMP4`,
   their joint witness `gmpWitnessOp`, $\sup$-$A$ composition of binary fuzzy relations
   `fuzzyRelSupComp`, and Zadeh's compositional rule of inference operators `criFMP` and `criFMT`.
3. **Turksen–Zhong matching and literal impossibility**: inconsistency of literal
   self-complementary matching `IsLiteralMatchingFunction` and of crisp-complement matching under
   unconstrained right antitonicity, consistency of `IsMatchingFunction`, the Łukasiewicz
   bi-residuum `lukasiewiczBiResid`, the Chebyshev–Łukasiewicz matching witness
   `chebyshevMatching`, and the modification operator `turksenModFMP`.

## Main declarations

- `fuzzySetOrderIsoLFuzzySet`, `fuzzyCompl`, `crispFuzzySet`, `IsCrispFuzzySet`,
  `IsNormalFuzzySet`, `IsNonNullFuzzySet`, `AreDisjointFuzzySets`, `IsRuspiniPartition`,
  `binaryFuzzyPartition`: unit-interval fuzzy sets, standard complement, crispness, normality,
  non-nullness, support disjointness, and finite Ruspini partitions.
- `SatisfiesGMP1`, `SatisfiesGMP1Op`, `SatisfiesGMP2`, `SatisfiesGMP3`, `SatisfiesGMP4`,
  `gmpWitnessOp`, `fuzzyRelSupComp`, `criFMP`, `criFMT`: Magrez–Smets generalized modus ponens
  axioms, $\sup$-$A$ relation composition, and compositional rule of inference.
- `IsLiteralMatchingFunction`, `not_isLiteralMatchingFunction`, `IsMatchingFunction`,
  `lukasiewiczBiResid`, `chebyshevMatching`, `isMatchingFunction_chebyshevMatching`,
  `turksenModFMP`: literal and consistent Turksen–Zhong matching axioms, impossibility theorems,
  Chebyshev–Łukasiewicz matching witness, and modification-based inference.

## References

* L. A. Zadeh (1971, 1973, 1975), Similarity relations and fuzzy orderings / The concept of a
  linguistic variable and compositional rule of inference, Information Sciences / IEEE Trans.
  SMC, missing from CompositionalInference.lean and FuzzyCovering.lean.
* E. H. Ruspini (1969), A new approach to clustering, Information and Control 15(1):22-32,
  missing for IsRuspiniPartition in CompositionalInference.lean.
* P. Magrez and P. Smets (1989), Fuzzy modus ponens: A new model suitable for applications in
  knowledge-based systems, Int. J. Intelligent Systems 4(2):181-200, missing for
  SatisfiesGMP1-SatisfiesGMP4 in CompositionalInference.lean.
* I. B. Turksen and Z. Zhong (1988), An approximate analogical reasoning approach based on
  similarity measures, IEEE Trans. SMC 18(6):1049-1056, missing for IsMatchingFunction and
  turksenModFMP in CompositionalInference.lean.
* Guangming Lang, Qingguo Li, Lankun Guo, *Generalized fuzzy rough sets based on fuzzy
  coverings*, arXiv:1204.0072 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

section UnitIntervalFuzzySets

open unitInterval

variable {U : Type*}

/-- Canonical order isomorphism between unit-interval fuzzy sets $U \to [0, 1]$ and bundled
`unitInterval`-valued fuzzy sets in `FuzzySet.LFuzzySet`. -/
def fuzzySetOrderIsoLFuzzySet (U : Type*) :
    (U → unitInterval) ≃o FuzzySet.LFuzzySet unitInterval U :=
  { toFun := fun D ↦ ⟨D⟩, invFun := FuzzySet.LFuzzySet.memGrade,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Pointwise evaluation of `fuzzySetOrderIsoLFuzzySet`. -/
@[simp, grind =] lemma fuzzySetOrderIsoLFuzzySet_apply (D : U → unitInterval) (x : U) :
    fuzzySetOrderIsoLFuzzySet U D x = D x := rfl

/-- Pointwise evaluation of the inverse of `fuzzySetOrderIsoLFuzzySet`. -/
@[simp, grind =] lemma fuzzySetOrderIsoLFuzzySet_symm_apply
    (μ : FuzzySet.LFuzzySet unitInterval U) (x : U) :
    (fuzzySetOrderIsoLFuzzySet U).symm μ x = μ x := rfl

/-- Definitional unfolding of `fuzzySetOrderIsoLFuzzySet`. -/
lemma fuzzySetOrderIsoLFuzzySet_def (D : U → unitInterval) :
    fuzzySetOrderIsoLFuzzySet U D = ⟨D⟩ := rfl

/-- The standard fuzzy complement $D^C(x) = 1 - D(x)$ of a fuzzy set $D : U \to [0, 1]$. -/
def fuzzyCompl (D : U → unitInterval) : U → unitInterval := fun x ↦ σ (D x)

/-- Pointwise evaluation of `fuzzyCompl`. -/
@[simp, grind =] lemma fuzzyCompl_apply (D : U → unitInterval) (x : U) :
    fuzzyCompl D x = σ (D x) := rfl

/-- Function-level definitional unfolding of `fuzzyCompl`. -/
lemma fuzzyCompl_def (D : U → unitInterval) : fuzzyCompl D = fun x ↦ σ (D x) := rfl

/-- Double complementation is the identity on unit-interval fuzzy sets: $(D^C)^C = D$. -/
@[simp, grind =] theorem fuzzyCompl_fuzzyCompl (D : U → unitInterval) :
    fuzzyCompl (fuzzyCompl D) = D := funext fun x ↦ symm_symm (D x)

/-- The standard fuzzy complement reverses inclusion: $D_1 \le D_2 \implies D_2^C \le D_1^C$. -/
theorem fuzzyCompl_anti : Antitone (fuzzyCompl (U := U)) :=
  fun _ _ h x ↦ symm_le_symm.mpr (h x)

/-- Standard fuzzy complementation reverses pointwise inclusion of unit-interval fuzzy sets:
$D_1^C \le D_2^C \iff D_2 \le D_1$. -/
@[simp, grind =] theorem fuzzyCompl_le_fuzzyCompl_iff {D₁ D₂ : U → unitInterval} :
    fuzzyCompl D₁ ≤ fuzzyCompl D₂ ↔ D₂ ≤ D₁ :=
  ⟨fun h x ↦ symm_le_symm.mp (h x), fun h ↦ fuzzyCompl_anti h⟩

/-- De Morgan's law for binary join of fuzzy sets: $(D_1 \sqcup D_2)^C = D_1^C \sqcap D_2^C$. -/
theorem fuzzyCompl_sup (D₁ D₂ : U → unitInterval) :
    fuzzyCompl (D₁ ⊔ D₂) = fuzzyCompl D₁ ⊓ fuzzyCompl D₂ :=
  funext fun x ↦ symm_max (D₁ x) (D₂ x)

/-- De Morgan's law for binary meet of fuzzy sets: $(D_1 \sqcap D_2)^C = D_1^C \sqcup D_2^C$. -/
theorem fuzzyCompl_inf (D₁ D₂ : U → unitInterval) :
    fuzzyCompl (D₁ ⊓ D₂) = fuzzyCompl D₁ ⊔ fuzzyCompl D₂ :=
  funext fun x ↦ symm_min (D₁ x) (D₂ x)

/-- The complement of the empty fuzzy set $\bot$ is the universal fuzzy set $\top$. -/
@[simp, grind =] theorem fuzzyCompl_bot : fuzzyCompl (⊥ : U → unitInterval) = ⊤ :=
  funext fun _ ↦ symm_zero

/-- The complement of the universal fuzzy set $\top$ is the empty fuzzy set $\bot$. -/
@[simp, grind =] theorem fuzzyCompl_top : fuzzyCompl (⊤ : U → unitInterval) = ⊥ :=
  funext fun _ ↦ symm_one

/-- The constant $1/2$ fuzzy set is fixed by the standard fuzzy complement. -/
theorem fuzzyCompl_const_halfUnitInterval :
    fuzzyCompl (Function.const U halfUnitInterval) = Function.const U halfUnitInterval :=
  funext fun _ ↦ symm_halfUnitInterval

/-- Crisp $\{0, 1\}$-valued indicator fuzzy set of a subset $s \subseteq U$. -/
noncomputable def crispFuzzySet (s : Set U) : U → unitInterval := by
  classical exact fun x ↦ if x ∈ s then 1 else 0

/-- Pointwise evaluation of `crispFuzzySet`. -/
@[simp, grind =] lemma crispFuzzySet_apply (s : Set U) (x : U) [Decidable (x ∈ s)] :
    crispFuzzySet s x = if x ∈ s then 1 else 0 := by dsimp only [crispFuzzySet]; split_ifs <;> rfl

/-- Function-level definitional unfolding of `crispFuzzySet`. -/
lemma crispFuzzySet_def (s : Set U) [DecidablePred (· ∈ s)] :
    crispFuzzySet s = fun x ↦ if x ∈ s then 1 else 0 := funext fun x ↦ by simp

/-- On a member `x ∈ s`, `crispFuzzySet s x` equals `1`. -/
lemma crispFuzzySet_of_mem {s : Set U} {x : U} (hx : x ∈ s) : crispFuzzySet s x = 1 := by
  classical simp [hx]

/-- On a non-member `x ∉ s`, `crispFuzzySet s x` equals `0`. -/
lemma crispFuzzySet_of_notMem {s : Set U} {x : U} (hx : x ∉ s) : crispFuzzySet s x = 0 := by
  classical simp [hx]

/-- Fuzzy complement commutes with set complement for crisp indicator fuzzy sets. -/
theorem fuzzyCompl_crispFuzzySet (s : Set U) :
    fuzzyCompl (crispFuzzySet s) = crispFuzzySet sᶜ := by
  classical ext x; simp only [fuzzyCompl_apply, crispFuzzySet_apply, Set.mem_compl_iff]
  split_ifs <;> simp

/-- A fuzzy set $D : U \to [0, 1]$ is crisp if every membership value lies in $\{0, 1\}$. -/
def IsCrispFuzzySet (D : U → unitInterval) : Prop := ∀ x, D x = 0 ∨ D x = 1

/-- Definitional unfolding of `IsCrispFuzzySet`. -/
@[simp, grind =] lemma isCrispFuzzySet_iff {D : U → unitInterval} :
    IsCrispFuzzySet D ↔ ∀ x, D x = 0 ∨ D x = 1 := Iff.rfl

/-- Every indicator fuzzy set constructed by `crispFuzzySet` is crisp. -/
theorem isCrispFuzzySet_crispFuzzySet (s : Set U) : IsCrispFuzzySet (crispFuzzySet s) := by
  classical intro x; by_cases hx : x ∈ s <;> simp [hx]

/-- The universal fuzzy set $\top$ is crisp. -/
theorem isCrispFuzzySet_top : IsCrispFuzzySet (⊤ : U → unitInterval) := fun _ ↦ Or.inr rfl

/-- The empty fuzzy set $\bot$ is crisp. -/
theorem isCrispFuzzySet_bot : IsCrispFuzzySet (⊥ : U → unitInterval) := fun _ ↦ Or.inl rfl

/-- The standard fuzzy complement of a crisp fuzzy set is crisp. -/
theorem isCrispFuzzySet_fuzzyCompl {D : U → unitInterval} (hD : IsCrispFuzzySet D) :
    IsCrispFuzzySet (fuzzyCompl D) := fun x ↦ by
  rcases hD x with hx | hx; exacts [Or.inr (by simp [hx]), Or.inl (by simp [hx])]

/-- A crisp fuzzy set and its standard complement have pointwise zero minimum. -/
theorem IsCrispFuzzySet.min_fuzzyCompl_eq_zero {D : U → unitInterval} (hD : IsCrispFuzzySet D)
    (x : U) : min (D x) (fuzzyCompl D x) = 0 := by rcases hD x with hx | hx <;> simp [hx]

/-- Non-vacuity witness for `IsCrispFuzzySet`. -/
lemma exists_isCrispFuzzySet :
    ∃ D : Fin 2 → unitInterval, IsCrispFuzzySet D :=
  ⟨crispFuzzySet {0}, isCrispFuzzySet_crispFuzzySet {0}⟩

/-- Non-tautology witness showing that not every unit-interval fuzzy set is crisp. -/
lemma exists_not_isCrispFuzzySet :
    ∃ D : Fin 2 → unitInterval, ¬ IsCrispFuzzySet D :=
  ⟨fun _ ↦ halfUnitInterval, fun h ↦
    (h 0).elim halfUnitInterval_ne_zero halfUnitInterval_ne_one⟩

/-- A fuzzy set $D : U \to [0, 1]$ is normal if there exists $x \in U$ with $D(x) = 1$. -/
def IsNormalFuzzySet (D : U → unitInterval) : Prop := ∃ x, D x = 1

/-- Definitional unfolding of `IsNormalFuzzySet`. -/
@[simp, grind =] lemma isNormalFuzzySet_iff {D : U → unitInterval} :
    IsNormalFuzzySet D ↔ ∃ x, D x = 1 := Iff.rfl

/-- The carrier universe of any normal fuzzy set is nonempty. -/
theorem IsNormalFuzzySet.nonempty {D : U → unitInterval} (hD : IsNormalFuzzySet D) : Nonempty U :=
  let ⟨x, _⟩ := hD; ⟨x⟩

/-- Any fuzzy superset of a normal fuzzy set is normal. -/
theorem IsNormalFuzzySet.mono {D₁ D₂ : U → unitInterval} (h₁ : IsNormalFuzzySet D₁)
    (hle : D₁ ≤ D₂) : IsNormalFuzzySet D₂ :=
  let ⟨x, hx⟩ := h₁; ⟨x, le_antisymm (le_one (D₂ x)) (hx ▸ hle x)⟩

/-- On a nonempty universe, the universal fuzzy set $\top$ is normal. -/
theorem isNormalFuzzySet_top [Nonempty U] : IsNormalFuzzySet (⊤ : U → unitInterval) :=
  let ⟨x⟩ := ‹Nonempty U›; ⟨x, rfl⟩

/-- The empty fuzzy set $\bot$ is never normal. -/
theorem not_isNormalFuzzySet_bot : ¬ IsNormalFuzzySet (⊥ : U → unitInterval) :=
  fun ⟨_, hx⟩ ↦ zero_ne_one hx

/-- A crisp indicator fuzzy set is normal if and only if the underlying set is nonempty. -/
theorem isNormalFuzzySet_crispFuzzySet_iff {s : Set U} :
    IsNormalFuzzySet (crispFuzzySet s) ↔ s.Nonempty := by
  classical
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, crispFuzzySet_of_mem hx⟩⟩
  by_contra hns; exact zero_ne_one ((crispFuzzySet_of_notMem hns).symm.trans hx)

/-- The complement $D^C$ of $D$ is normal if and only if $D$ vanishes at some point of $U$. -/
theorem isNormalFuzzySet_fuzzyCompl_iff {D : U → unitInterval} :
    IsNormalFuzzySet (fuzzyCompl D) ↔ ∃ x, D x = 0 :=
  exists_congr fun x ↦ by rw [fuzzyCompl_apply, symm_eq_one]

/-- Non-vacuity witness for `IsNormalFuzzySet`. -/
lemma exists_isNormalFuzzySet :
    ∃ D : Fin 2 → unitInterval, IsNormalFuzzySet D :=
  ⟨crispFuzzySet {0}, isNormalFuzzySet_crispFuzzySet_iff.mpr (Set.singleton_nonempty 0)⟩

/-- Non-tautology witness showing that not every unit-interval fuzzy set is normal. -/
lemma exists_not_isNormalFuzzySet :
    ∃ D : Fin 2 → unitInterval, ¬ IsNormalFuzzySet D :=
  ⟨fun _ ↦ halfUnitInterval, fun ⟨_, hx⟩ ↦ halfUnitInterval_ne_one hx⟩

/-- A fuzzy set $D : U \to [0, 1]$ is non-null if $D(x) > 0$ for at least one $x \in U$. -/
def IsNonNullFuzzySet (D : U → unitInterval) : Prop := ∃ x, 0 < D x

/-- Definitional unfolding of `IsNonNullFuzzySet`. -/
@[simp, grind =] lemma isNonNullFuzzySet_iff {D : U → unitInterval} :
    IsNonNullFuzzySet D ↔ ∃ x, 0 < D x := Iff.rfl

/-- A fuzzy set is non-null if and only if it is not equal to the empty fuzzy set $\bot$. -/
theorem isNonNullFuzzySet_iff_ne_bot {D : U → unitInterval} :
    IsNonNullFuzzySet D ↔ D ≠ ⊥ := by
  refine ⟨fun ⟨x, hx⟩ hbot ↦ hx.ne' (congrFun hbot x), fun hne ↦ ?_⟩
  by_contra hall; rw [isNonNullFuzzySet_iff] at hall; push Not at hall
  exact hne (funext fun x ↦ le_antisymm (hall x) (nonneg (D x)))

/-- Every normal fuzzy set is non-null. -/
theorem IsNormalFuzzySet.isNonNullFuzzySet {D : U → unitInterval} (hD : IsNormalFuzzySet D) :
    IsNonNullFuzzySet D :=
  let ⟨x, hx⟩ := hD; ⟨x, hx.symm ▸ zero_lt_one⟩

/-- The carrier universe of any non-null fuzzy set is nonempty. -/
theorem IsNonNullFuzzySet.nonempty {D : U → unitInterval} (hD : IsNonNullFuzzySet D) :
    Nonempty U :=
  let ⟨x, _⟩ := hD; ⟨x⟩

/-- Non-vacuity witness for `IsNonNullFuzzySet`. -/
lemma exists_isNonNullFuzzySet :
    ∃ D : Fin 2 → unitInterval, IsNonNullFuzzySet D :=
  ⟨crispFuzzySet {0},
    (isNormalFuzzySet_crispFuzzySet_iff.mpr (Set.singleton_nonempty 0)).isNonNullFuzzySet⟩

/-- Non-tautology witness showing that not every unit-interval fuzzy set is non-null. -/
lemma exists_not_isNonNullFuzzySet :
    ∃ D : Fin 2 → unitInterval, ¬ IsNonNullFuzzySet D :=
  ⟨⊥, by simp⟩

/-- Two fuzzy sets $D, D' : U \to [0, 1]$ have disjoint fuzzy supports if $D(x) = 0$ or $D'(x) = 0$
for every $x \in U$. -/
def AreDisjointFuzzySets (D D' : U → unitInterval) : Prop := ∀ x, D x = 0 ∨ D' x = 0

/-- Definitional unfolding of `AreDisjointFuzzySets`. -/
@[simp, grind =] lemma areDisjointFuzzySets_iff {D D' : U → unitInterval} :
    AreDisjointFuzzySets D D' ↔ ∀ x, D x = 0 ∨ D' x = 0 := Iff.rfl

/-- Characterization of `AreDisjointFuzzySets` via pointwise minimum $\min(D(x), D'(x)) = 0$. -/
theorem areDisjointFuzzySets_iff_min_eq_zero {D D' : U → unitInterval} :
    AreDisjointFuzzySets D D' ↔ ∀ x, min (D x) (D' x) = 0 :=
  forall_congr' fun _ ↦ unitInterval.min_eq_zero_iff.symm

/-- Characterization of `AreDisjointFuzzySets` via lattice meet $D \sqcap D' = \bot$. -/
theorem areDisjointFuzzySets_iff_inf_eq_bot {D D' : U → unitInterval} :
    AreDisjointFuzzySets D D' ↔ D ⊓ D' = ⊥ := by
  rw [areDisjointFuzzySets_iff_min_eq_zero, funext_iff]; rfl

/-- Support disjointness (`AreDisjointFuzzySets`) of unit-interval fuzzy sets is symmetric. -/
theorem AreDisjointFuzzySets.symm {D D' : U → unitInterval} (h : AreDisjointFuzzySets D D') :
    AreDisjointFuzzySets D' D := fun x ↦ (h x).symm

/-- Two unit-interval fuzzy sets $D$ and $D'$ have disjoint fuzzy supports if and only if $D'$ and
$D$ have disjoint fuzzy supports. -/
theorem areDisjointFuzzySets_comm {D D' : U → unitInterval} :
    AreDisjointFuzzySets D D' ↔ AreDisjointFuzzySets D' D :=
  ⟨AreDisjointFuzzySets.symm, AreDisjointFuzzySets.symm⟩

/-- Every crisp fuzzy set has disjoint support from its standard fuzzy complement. -/
theorem IsCrispFuzzySet.areDisjointFuzzySets_fuzzyCompl {D : U → unitInterval}
    (hD : IsCrispFuzzySet D) : AreDisjointFuzzySets D (fuzzyCompl D) :=
  areDisjointFuzzySets_iff_min_eq_zero.mpr hD.min_fuzzyCompl_eq_zero

/-- Non-vacuity witness for `AreDisjointFuzzySets` on distinct fuzzy sets. -/
lemma exists_areDisjointFuzzySets :
    ∃ D D' : Fin 2 → unitInterval, D ≠ D' ∧ AreDisjointFuzzySets D D' :=
  ⟨crispFuzzySet {0}, fuzzyCompl (crispFuzzySet {0}),
    ⟨fun h ↦ (zero_ne_one : (0 : unitInterval) ≠ 1) (by
      have h0 := congrFun h 0
      rw [crispFuzzySet_of_mem (Set.mem_singleton 0), fuzzyCompl_apply,
        crispFuzzySet_of_mem (Set.mem_singleton 0), symm_one] at h0
      exact h0.symm),
    (isCrispFuzzySet_crispFuzzySet {0}).areDisjointFuzzySets_fuzzyCompl⟩⟩

/-- Non-tautology witness showing that not every pair of fuzzy sets has disjoint supports. -/
lemma exists_not_areDisjointFuzzySets :
    ∃ D D' : Fin 2 → unitInterval, ¬ AreDisjointFuzzySets D D' :=
  ⟨fun _ ↦ halfUnitInterval, fun _ ↦ halfUnitInterval,
    fun h ↦ (h 0).elim halfUnitInterval_ne_zero halfUnitInterval_ne_zero⟩

/-- A finite indexed family $P : \iota \to U \to [0, 1]$ of fuzzy sets forms a Ruspini partition
of $U$ if $\sum_{i \in \iota} P_i(x) = 1$ for every $x \in U$. -/
def IsRuspiniPartition {ι : Type*} [Fintype ι] (P : ι → U → unitInterval) : Prop :=
  ∀ x, ∑ i, (P i x : ℝ) = 1

/-- Definitional unfolding of `IsRuspiniPartition`. -/
@[simp, grind =] lemma isRuspiniPartition_iff {ι : Type*} [Fintype ι]
    {P : ι → U → unitInterval} :
    IsRuspiniPartition P ↔ ∀ x, ∑ i, (P i x : ℝ) = 1 := Iff.rfl

/-- Any Ruspini partition of a nonempty universe has a nonempty index set. -/
theorem IsRuspiniPartition.nonempty_index {ι : Type*} [Fintype ι] {P : ι → U → unitInterval}
    (hP : IsRuspiniPartition P) [Nonempty U] : Nonempty ι := by
  let ⟨x₀⟩ := ‹Nonempty U›
  by_contra hemp; rw [not_nonempty_iff] at hemp
  have hsum := hP x₀; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

/-- At every point $x \in U$, a Ruspini partition has at least one strictly positive member. -/
theorem IsRuspiniPartition.exists_pos {ι : Type*} [Fintype ι] {P : ι → U → unitInterval}
    (hP : IsRuspiniPartition P) (x : U) : ∃ i, 0 < P i x := by
  by_contra hall; push Not at hall
  have hzero : ∀ i, (P i x : ℝ) = 0 := fun i ↦
    Subtype.ext_iff.mp (le_antisymm (hall i) (nonneg (P i x)))
  have hsum := hP x; simp only [hzero, Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum

/-- In a Ruspini partition, if one member takes value $1$ at $x$, every other member vanishes
at $x$. -/
theorem IsRuspiniPartition.eq_zero_of_eq_one {ι : Type*} [Fintype ι] {P : ι → U → unitInterval}
    (hP : IsRuspiniPartition P) {i j : ι} {x : U} (hij : i ≠ j) (hi : P i x = 1) :
    P j x = 0 := by
  classical
  have hsum := hP x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, Set.Icc.coe_one] at hsum
  have herase : ∑ k ∈ Finset.univ.erase i, (P k x : ℝ) = 0 := by linarith
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  exact Subtype.ext ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      (P k x).property.1).mp herase j hjmem)

/-- Two-element fuzzy family $(D, D^C)$ indexed by `Fin 2`. -/
def binaryFuzzyPartition (D : U → unitInterval) : Fin 2 → U → unitInterval :=
  fun i ↦ if i = 0 then D else fuzzyCompl D

/-- Index-`0` evaluation of `binaryFuzzyPartition`. -/
@[simp, grind =] lemma binaryFuzzyPartition_zero (D : U → unitInterval) :
    binaryFuzzyPartition D 0 = D := rfl

/-- Index-`1` evaluation of `binaryFuzzyPartition`. -/
@[simp, grind =] lemma binaryFuzzyPartition_one (D : U → unitInterval) :
    binaryFuzzyPartition D 1 = fuzzyCompl D := rfl

/-- Definitional unfolding of `binaryFuzzyPartition`. -/
lemma binaryFuzzyPartition_def (D : U → unitInterval) (i : Fin 2) :
    binaryFuzzyPartition D i = if i = 0 then D else fuzzyCompl D := rfl

/-- Any fuzzy set $D$ and its standard complement $D^C$ form a $2$-element Ruspini partition. -/
theorem isRuspiniPartition_binaryFuzzyPartition (D : U → unitInterval) :
    IsRuspiniPartition (binaryFuzzyPartition D) := fun x ↦ by
  rw [Fin.sum_univ_two, binaryFuzzyPartition_zero, binaryFuzzyPartition_one, fuzzyCompl_apply,
    coe_symm_eq]
  ring

/-- Non-vacuity witness for `IsRuspiniPartition`. -/
lemma exists_isRuspiniPartition :
    ∃ P : Fin 2 → Fin 2 → unitInterval, IsRuspiniPartition P :=
  ⟨binaryFuzzyPartition (crispFuzzySet {0}),
    isRuspiniPartition_binaryFuzzyPartition (crispFuzzySet {0})⟩

/-- Non-tautology witness showing that not every finite fuzzy family is a Ruspini partition. -/
lemma exists_not_isRuspiniPartition :
    ∃ P : Fin 2 → Fin 2 → unitInterval, ¬ IsRuspiniPartition P :=
  ⟨fun _ _ ↦ 0, fun h ↦ by simpa using h 0⟩

end UnitIntervalFuzzySets

section GeneralizedModusPonensAndCRI

variable {U V W Z : Type*}

/-- First Magrez–Smets generalized modus ponens rule ($\mathrm{GMP1}$) at the conclusion level:
the rule consequent $B$ is included in the inferred conclusion $B'$ ($B \le B'$). -/
def SatisfiesGMP1 (B B' : V → unitInterval) : Prop := B ≤ B'

/-- Definitional unfolding of `SatisfiesGMP1`. -/
@[simp, grind =] lemma satisfiesGMP1_iff {B B' : V → unitInterval} :
    SatisfiesGMP1 B B' ↔ B ≤ B' := Iff.rfl

/-- Operator form of the first Magrez–Smets generalized modus ponens rule ($\mathrm{GMP1}$) for an
inference map $F : (U \to [0, 1]) \to (V \to [0, 1])$: $B \le F(D')$ for every input premise
$D' : U \to [0, 1]$. -/
def SatisfiesGMP1Op (B : V → unitInterval)
    (F : (U → unitInterval) → (V → unitInterval)) : Prop := ∀ D', B ≤ F D'

/-- Definitional unfolding of `SatisfiesGMP1Op`. -/
@[simp, grind =] lemma satisfiesGMP1Op_iff {B : V → unitInterval}
    {F : (U → unitInterval) → (V → unitInterval)} :
    SatisfiesGMP1Op B F ↔ ∀ D', B ≤ F D' := Iff.rfl

/-- Second Magrez–Smets generalized modus ponens rule ($\mathrm{GMP2}$):
the inference map $F$ is monotone ($D' \le D'' \implies F(D') \le F(D'')$). -/
def SatisfiesGMP2 (F : (U → unitInterval) → (V → unitInterval)) : Prop := Monotone F

/-- Definitional unfolding of `SatisfiesGMP2`. -/
@[simp, grind =] lemma satisfiesGMP2_iff {F : (U → unitInterval) → (V → unitInterval)} :
    SatisfiesGMP2 F ↔ Monotone F := Iff.rfl

/-- Third Magrez–Smets generalized modus ponens rule ($\mathrm{GMP3}$):
at the standard fuzzy complement $D^C$ of the rule antecedent $D$, the inferred conclusion is the
universal fuzzy set $\top$ ($F(D^C)(y) = 1$ for every $y \in V$). -/
def SatisfiesGMP3 (D : U → unitInterval)
    (F : (U → unitInterval) → (V → unitInterval)) : Prop := F (fuzzyCompl D) = ⊤

/-- Definitional unfolding of `SatisfiesGMP3`. -/
@[simp, grind =] lemma satisfiesGMP3_iff {D : U → unitInterval}
    {F : (U → unitInterval) → (V → unitInterval)} :
    SatisfiesGMP3 D F ↔ F (fuzzyCompl D) = ⊤ := Iff.rfl

/-- Pointwise evaluation form of `SatisfiesGMP3`. -/
lemma satisfiesGMP3_iff_forall {D : U → unitInterval}
    {F : (U → unitInterval) → (V → unitInterval)} :
    SatisfiesGMP3 D F ↔ ∀ y, F (fuzzyCompl D) y = 1 := funext_iff

/-- Fourth Magrez–Smets generalized modus ponens rule ($\mathrm{GMP4}$, exact modus ponens):
when the input coincides with the rule antecedent $D$, the inferred conclusion equals the rule
consequent $B$ ($F(D) = B$). -/
def SatisfiesGMP4 (D : U → unitInterval) (B : V → unitInterval)
    (F : (U → unitInterval) → (V → unitInterval)) : Prop := F D = B

/-- Definitional unfolding of `SatisfiesGMP4`. -/
@[simp, grind =] lemma satisfiesGMP4_iff {D : U → unitInterval} {B : V → unitInterval}
    {F : (U → unitInterval) → (V → unitInterval)} :
    SatisfiesGMP4 D B F ↔ F D = B := Iff.rfl

/-- Pointwise evaluation form of `SatisfiesGMP4`. -/
lemma satisfiesGMP4_iff_forall {D : U → unitInterval} {B : V → unitInterval}
    {F : (U → unitInterval) → (V → unitInterval)} :
    SatisfiesGMP4 D B F ↔ ∀ y, F D y = B y := funext_iff

/-- Point-evaluation inference map $F(D')(y) = \max(B(y), D'(x_1))$ witnessing joint
satisfiability of `SatisfiesGMP1Op`, `SatisfiesGMP2`, `SatisfiesGMP3`, and `SatisfiesGMP4` when
$D(x_1) = 0$. -/
def gmpWitnessOp (B : V → unitInterval) (x₁ : U) (D' : U → unitInterval) (y : V) :
    unitInterval := max (B y) (D' x₁)

/-- Pointwise evaluation of `gmpWitnessOp`. -/
@[simp, grind =] lemma gmpWitnessOp_apply (B : V → unitInterval) (x₁ : U)
    (D' : U → unitInterval) (y : V) :
    gmpWitnessOp B x₁ D' y = max (B y) (D' x₁) := rfl

/-- Function-level definitional unfolding of `gmpWitnessOp`. -/
lemma gmpWitnessOp_def (B : V → unitInterval) (x₁ : U) (D' : U → unitInterval) :
    gmpWitnessOp B x₁ D' = fun y ↦ max (B y) (D' x₁) := rfl

/-- For every consequent $B$ and point $x_1 \in U$, `gmpWitnessOp` at $(B, x_1)$ satisfies
`SatisfiesGMP1Op` ($B \le F(D')$ for every input $D'$). -/
theorem gmpWitnessOp_satisfiesGMP1Op (B : V → unitInterval) (x₁ : U) :
    SatisfiesGMP1Op B (gmpWitnessOp B x₁) :=
  satisfiesGMP1Op_iff.mpr fun _ _ ↦ le_max_left _ _

/-- For every consequent $B$ and point $x_1 \in U$, `gmpWitnessOp` at $(B, x_1)$ is monotone in
the input fuzzy set (`SatisfiesGMP2`). -/
theorem gmpWitnessOp_satisfiesGMP2 (B : V → unitInterval) (x₁ : U) :
    SatisfiesGMP2 (gmpWitnessOp B x₁) :=
  satisfiesGMP2_iff.mpr fun _ _ h _ ↦ max_le_max_left _ (h x₁)

/-- Whenever $D(x_1) = 0$, `gmpWitnessOp` at $(B, x_1)$ maps $D^C$ to $\top$ (`SatisfiesGMP3`). -/
theorem gmpWitnessOp_satisfiesGMP3 {D : U → unitInterval} (B : V → unitInterval) {x₁ : U}
    (hx₁ : D x₁ = 0) : SatisfiesGMP3 D (gmpWitnessOp B x₁) :=
  satisfiesGMP3_iff_forall.mpr fun _ ↦
    le_antisymm (unitInterval.le_one _) (le_max_of_le_right (by simp [hx₁]))

/-- Whenever $D(x_1) = 0$, `gmpWitnessOp` at $(B, x_1)$ recovers $B$ at input $D$
(`SatisfiesGMP4`). -/
theorem gmpWitnessOp_satisfiesGMP4 {D : U → unitInterval} (B : V → unitInterval) {x₁ : U}
    (hx₁ : D x₁ = 0) : SatisfiesGMP4 D B (gmpWitnessOp B x₁) :=
  satisfiesGMP4_iff_forall.mpr fun y ↦ by simp [gmpWitnessOp_apply, hx₁]

/-- Non-vacuity witness for `SatisfiesGMP1` on distinct fuzzy sets. -/
lemma exists_satisfiesGMP1 :
    ∃ B B' : Fin 2 → unitInterval, B ≠ B' ∧ SatisfiesGMP1 B B' :=
  ⟨crispFuzzySet {0}, ⊤,
    ⟨fun h ↦ (zero_ne_one : (0 : unitInterval) ≠ 1)
      ((crispFuzzySet_of_notMem (by decide : (1 : Fin 2) ∉ ({0} : Set (Fin 2)))).symm.trans
        (congrFun h 1)), le_top⟩⟩

/-- Non-tautology witness for `SatisfiesGMP1`. -/
lemma exists_not_satisfiesGMP1 :
    ∃ B B' : Fin 2 → unitInterval, ¬ SatisfiesGMP1 B B' :=
  ⟨⊤, ⊥, fun h ↦ (one_ne_zero : (1 : unitInterval) ≠ 0)
    (le_antisymm (h 0) (unitInterval.nonneg 1))⟩

/-- Non-vacuity witness for `SatisfiesGMP1Op`. -/
lemma exists_satisfiesGMP1Op :
    ∃ (B : Fin 2 → unitInterval) (F : (Fin 2 → unitInterval) → (Fin 2 → unitInterval)),
      SatisfiesGMP1Op B F :=
  ⟨crispFuzzySet {0}, gmpWitnessOp (crispFuzzySet {0}) 1, gmpWitnessOp_satisfiesGMP1Op _ 1⟩

/-- Non-tautology witness for `SatisfiesGMP1Op`. -/
lemma exists_not_satisfiesGMP1Op :
    ∃ (B : Fin 2 → unitInterval) (F : (Fin 2 → unitInterval) → (Fin 2 → unitInterval)),
      ¬ SatisfiesGMP1Op B F :=
  ⟨⊤, fun _ ↦ ⊥,
    fun h ↦ (one_ne_zero : (1 : unitInterval) ≠ 0) (le_antisymm (h ⊥ 0) (unitInterval.nonneg 1))⟩

/-- Non-vacuity witness for `SatisfiesGMP2`. -/
lemma exists_satisfiesGMP2 :
    ∃ F : (Fin 2 → unitInterval) → (Fin 2 → unitInterval), SatisfiesGMP2 F :=
  ⟨gmpWitnessOp (crispFuzzySet {0}) 1, gmpWitnessOp_satisfiesGMP2 _ 1⟩

/-- Non-tautology witness for `SatisfiesGMP2`. -/
lemma exists_not_satisfiesGMP2 :
    ∃ F : (Fin 2 → unitInterval) → (Fin 2 → unitInterval), ¬ SatisfiesGMP2 F :=
  ⟨fuzzyCompl, fun h ↦ (one_ne_zero : (1 : unitInterval) ≠ 0) <| by
    have hle := h (bot_le : (⊥ : Fin 2 → unitInterval) ≤ ⊤) 0
    rw [fuzzyCompl_bot, fuzzyCompl_top] at hle; exact le_antisymm hle (unitInterval.nonneg 1)⟩

/-- Non-vacuity witness for `SatisfiesGMP3`. -/
lemma exists_satisfiesGMP3 :
    ∃ (D : Fin 2 → unitInterval) (F : (Fin 2 → unitInterval) → (Fin 2 → unitInterval)),
      SatisfiesGMP3 D F :=
  ⟨crispFuzzySet {0}, gmpWitnessOp (crispFuzzySet {0}) 1,
    gmpWitnessOp_satisfiesGMP3 _ (crispFuzzySet_of_notMem (by decide))⟩

/-- Non-tautology witness for `SatisfiesGMP3`. -/
lemma exists_not_satisfiesGMP3 :
    ∃ (D : Fin 2 → unitInterval) (F : (Fin 2 → unitInterval) → (Fin 2 → unitInterval)),
      ¬ SatisfiesGMP3 D F :=
  ⟨crispFuzzySet {0}, fun _ ↦ ⊥,
    fun h ↦ (zero_ne_one : (0 : unitInterval) ≠ 1) (congrFun h 0)⟩

/-- Non-vacuity witness for `SatisfiesGMP4`. -/
lemma exists_satisfiesGMP4 :
    ∃ (D B : Fin 2 → unitInterval) (F : (Fin 2 → unitInterval) → (Fin 2 → unitInterval)),
      SatisfiesGMP4 D B F :=
  ⟨crispFuzzySet {0}, crispFuzzySet {0}, gmpWitnessOp (crispFuzzySet {0}) 1,
    gmpWitnessOp_satisfiesGMP4 _ (crispFuzzySet_of_notMem (by decide))⟩

/-- Non-tautology witness for `SatisfiesGMP4`. -/
lemma exists_not_satisfiesGMP4 :
    ∃ (D B : Fin 2 → unitInterval) (F : (Fin 2 → unitInterval) → (Fin 2 → unitInterval)),
      ¬ SatisfiesGMP4 D B F :=
  ⟨crispFuzzySet {0}, ⊤, fun _ ↦ ⊥,
    fun h ↦ (zero_ne_one : (0 : unitInterval) ≠ 1) (congrFun h 0)⟩

/-- The $\sup$-$A$ composition $(S \circ_A R)(x, z) = \bigsqcup_{y \in V} A(S(x, y), R(y, z))$
of two binary fuzzy relations $S : U \to V \to [0, 1]$ and $R : V \to W \to [0, 1]$. -/
noncomputable def fuzzyRelSupComp (A : unitInterval → unitInterval → unitInterval)
    (S : U → V → unitInterval) (R : V → W → unitInterval) (x : U) (z : W) : unitInterval :=
  ⨆ y : V, A (S x y) (R y z)

/-- Pointwise evaluation of `fuzzyRelSupComp`. -/
@[simp, grind =] lemma fuzzyRelSupComp_apply (A : unitInterval → unitInterval → unitInterval)
    (S : U → V → unitInterval) (R : V → W → unitInterval) (x : U) (z : W) :
    fuzzyRelSupComp A S R x z = ⨆ y : V, A (S x y) (R y z) := rfl

/-- Function-level definitional unfolding of `fuzzyRelSupComp`. -/
lemma fuzzyRelSupComp_def (A : unitInterval → unitInterval → unitInterval)
    (S : U → V → unitInterval) (R : V → W → unitInterval) :
    fuzzyRelSupComp A S R = fun x z ↦ ⨆ y : V, A (S x y) (R y z) := rfl

/-- Monotonicity of $\sup$-$A$ composition of binary fuzzy relations when $A$ is coordinatewise
non-decreasing. -/
theorem fuzzyRelSupComp_mono {A : unitInterval → unitInterval → unitInterval}
    (hA : ∀ ⦃u₁ u₂ v₁ v₂⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → A u₁ v₁ ≤ A u₂ v₂)
    {S₁ S₂ : U → V → unitInterval} {R₁ R₂ : V → W → unitInterval}
    (hS : S₁ ≤ S₂) (hR : R₁ ≤ R₂) :
    fuzzyRelSupComp A S₁ R₁ ≤ fuzzyRelSupComp A S₂ R₂ :=
  fun x z ↦ iSup_mono fun y ↦ hA (hS x y) (hR y z)

/-- Associativity of $\sup$-$T$ composition of binary fuzzy relations for any residuated
triangular norm $T$. -/
theorem TNorm.IsResiduated.fuzzyRelSupComp_assoc {T : TNorm} (hT : T.IsResiduated)
    (P : U → V → unitInterval) (Q : V → W → unitInterval) (R : W → Z → unitInterval) :
    fuzzyRelSupComp T (fuzzyRelSupComp T P Q) R =
      fuzzyRelSupComp T P (fuzzyRelSupComp T Q R) := by
  funext x w
  simp only [fuzzyRelSupComp_apply, hT.map_iSup_left, hT.map_iSup_right, T.assoc]
  exact iSup_comm

/-- Zadeh's compositional rule of inference (CRI) for fuzzy modus ponens (FMP):
$B'(y) = \bigsqcup_{x \in U} A(D'(x), I(D(x), B(y)))$. -/
noncomputable def criFMP (A I : unitInterval → unitInterval → unitInterval)
    (D : U → unitInterval) (B : V → unitInterval) (D' : U → unitInterval) (y : V) :
    unitInterval := ⨆ x : U, A (D' x) (I (D x) (B y))

/-- Pointwise evaluation of `criFMP`. -/
@[simp, grind =] lemma criFMP_apply (A I : unitInterval → unitInterval → unitInterval)
    (D : U → unitInterval) (B : V → unitInterval) (D' : U → unitInterval) (y : V) :
    criFMP A I D B D' y = ⨆ x : U, A (D' x) (I (D x) (B y)) := rfl

/-- Function-level definitional unfolding of `criFMP`. -/
lemma criFMP_def (A I : unitInterval → unitInterval → unitInterval)
    (D : U → unitInterval) (B : V → unitInterval) (D' : U → unitInterval) :
    criFMP A I D B D' = fun y ↦ ⨆ x : U, A (D' x) (I (D x) (B y)) := rfl

/-- Compositional rule of inference (CRI) for fuzzy modus tollens (FMT):
$D'(x) = \bigsqcup_{y \in V} A(B'(y), I(D(x), B(y)))$. -/
noncomputable def criFMT (A I : unitInterval → unitInterval → unitInterval)
    (D : U → unitInterval) (B : V → unitInterval) (B' : V → unitInterval) (x : U) :
    unitInterval := ⨆ y : V, A (B' y) (I (D x) (B y))

/-- Pointwise evaluation of `criFMT`. -/
@[simp, grind =] lemma criFMT_apply (A I : unitInterval → unitInterval → unitInterval)
    (D : U → unitInterval) (B : V → unitInterval) (B' : V → unitInterval) (x : U) :
    criFMT A I D B B' x = ⨆ y : V, A (B' y) (I (D x) (B y)) := rfl

/-- Function-level definitional unfolding of `criFMT`. -/
lemma criFMT_def (A I : unitInterval → unitInterval → unitInterval)
    (D : U → unitInterval) (B : V → unitInterval) (B' : V → unitInterval) :
    criFMT A I D B B' = fun x ↦ ⨆ y : V, A (B' y) (I (D x) (B y)) := rfl

/-- When $D'$ is normal, $1$ is left-neutral for both $A$ and $I$, and $I$ is antitone in its
first variable, the consequent $B$ is bounded above by the `criFMP` output at $D'$
(`SatisfiesGMP1`). -/
theorem le_criFMP_of_isNormalFuzzySet {A I : unitInterval → unitInterval → unitInterval}
    {D D' : U → unitInterval} (hD' : IsNormalFuzzySet D') (hA1 : IsLeftNeutral A 1)
    (hI1 : IsLeftNeutral I 1) (hI_anti : ∀ z, Antitone (fun u ↦ I u z))
    (B : V → unitInterval) : SatisfiesGMP1 B (criFMP A I D B D') := by
  rcases hD' with ⟨x₀, hx₀⟩; intro y
  calc
    B y = A 1 (I 1 (B y)) := by rw [hI1 (B y), hA1 (B y)]
    _ ≤ A 1 (I (D x₀) (B y)) := by
      rw [hA1, hA1]; exact hI_anti (B y) (unitInterval.le_one (D x₀))
    _ = A (D' x₀) (I (D x₀) (B y)) := by rw [hx₀]
    _ ≤ criFMP A I D B D' y := le_iSup (fun x ↦ A (D' x) (I (D x) (B y))) x₀

/-- When $A$ is non-decreasing in its first variable, `criFMP` is monotone in the input premise
(`SatisfiesGMP2`). -/
theorem criFMP_satisfiesGMP2 {A I : unitInterval → unitInterval → unitInterval}
    (hA : ∀ r, Monotone (fun u ↦ A u r)) (D : U → unitInterval) (B : V → unitInterval) :
    SatisfiesGMP2 (criFMP A I D B) :=
  fun _ _ h _ ↦ iSup_mono fun x ↦ hA (I (D x) _) (h x)

/-- When $A$ is non-decreasing in its first variable, `criFMT` is monotone in $B'$. -/
theorem criFMT_mono {A I : unitInterval → unitInterval → unitInterval}
    (hA : ∀ r, Monotone (fun u ↦ A u r)) (D : U → unitInterval) (B : V → unitInterval) :
    Monotone (criFMT A I D B) :=
  fun _ _ h _ ↦ iSup_mono fun y ↦ hA (I (D _) (B y)) (h y)

/-- When $D^C$ is normal, $A(1, 1) = 1$, and $I(0, \cdot) = 1$, `criFMP` maps $D^C$ to $\top$
(`SatisfiesGMP3`). -/
theorem criFMP_satisfiesGMP3 {A I : unitInterval → unitInterval → unitInterval}
    {D : U → unitInterval} (hDc : IsNormalFuzzySet (fuzzyCompl D)) (hA11 : A 1 1 = 1)
    (hI0 : ∀ z, I 0 z = 1) (B : V → unitInterval) : SatisfiesGMP3 D (criFMP A I D B) := by
  rcases isNormalFuzzySet_fuzzyCompl_iff.mp hDc with ⟨x₀, hx₀⟩
  rw [satisfiesGMP3_iff_forall]; intro y
  refine le_antisymm (unitInterval.le_one _) ?_
  calc
    (1 : unitInterval) = A (fuzzyCompl D x₀) (I (D x₀) (B y)) := by
      rw [fuzzyCompl_apply, hx₀, unitInterval.symm_zero, hI0 (B y), hA11]
    _ ≤ criFMP A I D B (fuzzyCompl D) y :=
      le_iSup (fun x ↦ A (fuzzyCompl D x) (I (D x) (B y))) x₀

/-- When $D$ is normal and $1$ is left-neutral for both $A$ and $I$, the consequent $B$ is
included in the `criFMP` output at input $D$. -/
theorem le_criFMP_self {A I : unitInterval → unitInterval → unitInterval}
    {D : U → unitInterval} (hD : IsNormalFuzzySet D) (hA1 : IsLeftNeutral A 1)
    (hI1 : IsLeftNeutral I 1) (B : V → unitInterval) : B ≤ criFMP A I D B D := by
  rcases hD with ⟨x₀, hx₀⟩; intro y
  calc
    B y = A (D x₀) (I (D x₀) (B y)) := by rw [hx₀, hI1 (B y), hA1 (B y)]
    _ ≤ criFMP A I D B D y := le_iSup (fun x ↦ A (D x) (I (D x) (B y))) x₀

/-- For any triangular norm $T$, when $D^C$ is normal, `criFMP` with $T$ and `TNorm.resid` maps
$D^C$ to $\top$ (`SatisfiesGMP3`). -/
theorem TNorm.criFMP_resid_satisfiesGMP3 (T : TNorm) {D : U → unitInterval}
    (hDc : IsNormalFuzzySet (fuzzyCompl D)) (B : V → unitInterval) :
    SatisfiesGMP3 D (criFMP T T.resid D B) :=
  criFMP_satisfiesGMP3 hDc (T.one_left 1) T.zero_resid B

/-- Soundness of modus ponens for `criFMP` with a residuated triangular norm $T$ and `TNorm.resid`:
$\bigsqcup_{x \in U} T(D(x), R_T(D(x), B(y))) \le B(y)$ for all $D$, $B$, and $y \in V$. -/
theorem TNorm.IsResiduated.criFMP_resid_self_le {T : TNorm} (hT : T.IsResiduated)
    (D : U → unitInterval) (B : V → unitInterval) : criFMP T T.resid D B D ≤ B :=
  fun y ↦ iSup_le fun x ↦ hT.mul_resid_le (D x) (B y)

/-- Exact modus ponens (`SatisfiesGMP4`) for `criFMP` with a residuated triangular norm $T$ and
`TNorm.resid` when the rule antecedent $D$ is normal: the inferred fuzzy set at input $D$ equals
$B$. -/
theorem TNorm.IsResiduated.criFMP_resid_satisfiesGMP4 {T : TNorm} (hT : T.IsResiduated)
    {D : U → unitInterval} (hD : IsNormalFuzzySet D) (B : V → unitInterval) :
    SatisfiesGMP4 D B (criFMP T T.resid D B) :=
  le_antisymm (hT.criFMP_resid_self_le D B) (le_criFMP_self hD T.one_left hT.one_resid B)

end GeneralizedModusPonensAndCRI

section MatchingFunctions

open unitInterval

variable {U V : Type*}

/-- Literal self-complementary matching axioms on unit-interval fuzzy sets:
$M(D, D^C) = 0$, $M(D, D') = M(D', D)$, $M(D, D) = 1$, and $D' \le D'' \implies
M(D, D'') \le M(D, D')$. These literal axioms are mutually inconsistent on every universe $U$
(see `not_isLiteralMatchingFunction`). -/
def IsLiteralMatchingFunction
    (M : (U → unitInterval) → (U → unitInterval) → unitInterval) : Prop :=
  (∀ D, M D (fuzzyCompl D) = 0) ∧ (∀ D D', M D D' = M D' D) ∧ (∀ D, M D D = 1) ∧
    ∀ ⦃D D' D''⦄, D' ≤ D'' → M D D'' ≤ M D D'

/-- Definitional unfolding of `IsLiteralMatchingFunction`. -/
@[simp, grind =] lemma isLiteralMatchingFunction_iff
    {M : (U → unitInterval) → (U → unitInterval) → unitInterval} :
    IsLiteralMatchingFunction M ↔
      (∀ D, M D (fuzzyCompl D) = 0) ∧ (∀ D D', M D D' = M D' D) ∧ (∀ D, M D D = 1) ∧
        ∀ ⦃D D' D''⦄, D' ≤ D'' → M D D'' ≤ M D D' := Iff.rfl

/-- Impossibility of literal self-complementary matching: no function $M$ on fuzzy sets over $U$
can simultaneously satisfy $M(D, D^C) = 0$ and $M(D, D) = 1$ for all $D : U \to [0, 1]$, since the
constant $1/2$ fuzzy set equals its own standard complement. -/
theorem not_exists_map_fuzzyCompl_eq_zero_and_refl
    (M : (U → unitInterval) → (U → unitInterval) → unitInterval)
    (hcompl : ∀ D, M D (fuzzyCompl D) = 0) (hrefl : ∀ D, M D D = 1) : False := by
  let Dhalf : U → unitInterval := Function.const U halfUnitInterval
  have h0 : M Dhalf Dhalf = 0 := by
    simpa [Dhalf, fuzzyCompl_const_halfUnitInterval] using hcompl Dhalf
  exact zero_ne_one (h0.symm.trans (hrefl Dhalf))

/-- Every candidate map $M$ fails the literal matching axioms `IsLiteralMatchingFunction`. -/
theorem not_isLiteralMatchingFunction
    (M : (U → unitInterval) → (U → unitInterval) → unitInterval) :
    ¬ IsLiteralMatchingFunction M :=
  fun h ↦ not_exists_map_fuzzyCompl_eq_zero_and_refl M h.1 h.2.2.1

/-- Even when complement orthogonality $M(D, D^C) = 0$ is restricted to crisp fuzzy sets $D$,
combining it with reflexivity $M(D, D) = 1$ and unconstrained right antitonicity
$D' \le D'' \implies M(D, D'') \le M(D, D')$ remains inconsistent (witnessed at $D = \top$,
$D' = \bot$, $D'' = \top$). -/
theorem not_exists_crisp_fuzzyCompl_eq_zero_and_anti_right
    (M : (U → unitInterval) → (U → unitInterval) → unitInterval)
    (hcrisp : ∀ D, IsCrispFuzzySet D → M D (fuzzyCompl D) = 0)
    (hrefl : ∀ D, M D D = 1)
    (hanti : ∀ ⦃D D' D''⦄, D' ≤ D'' → M D D'' ≤ M D D') : False := by
  have htop_bot : M ⊤ ⊥ = 0 := by simpa [fuzzyCompl_top] using hcrisp ⊤ isCrispFuzzySet_top
  have hle : (1 : unitInterval) ≤ 0 :=
    (hrefl ⊤).symm.trans_le ((hanti (bot_le : (⊥ : U → unitInterval) ≤ ⊤)).trans_eq htop_bot)
  exact one_ne_zero (le_antisymm hle (nonneg 1))

/-- Non-tautology witness for `IsLiteralMatchingFunction`. -/
lemma exists_not_isLiteralMatchingFunction :
    ∃ M : (Fin 2 → unitInterval) → (Fin 2 → unitInterval) → unitInterval,
      ¬ IsLiteralMatchingFunction M :=
  ⟨fun _ _ ↦ 0, not_isLiteralMatchingFunction _⟩

/-- Consistent Turksen–Zhong matching function on unit-interval fuzzy sets:
(1) $M(D, D^C) = 0$ for every crisp fuzzy set $D$,
(2) symmetry $M(D, D') = M(D', D)$,
(3) reflexivity $M(D, D) = 1$, and
(4) interval monotonicity $D \le D' \le D'' \implies M(D, D'') \le M(D, D')$. -/
def IsMatchingFunction
    (M : (U → unitInterval) → (U → unitInterval) → unitInterval) : Prop :=
  (∀ D, IsCrispFuzzySet D → M D (fuzzyCompl D) = 0) ∧ (∀ D D', M D D' = M D' D) ∧
    (∀ D, M D D = 1) ∧ ∀ ⦃D D' D''⦄, D ≤ D' → D' ≤ D'' → M D D'' ≤ M D D'

/-- Definitional unfolding of `IsMatchingFunction`. -/
@[simp, grind =] lemma isMatchingFunction_iff
    {M : (U → unitInterval) → (U → unitInterval) → unitInterval} :
    IsMatchingFunction M ↔
      (∀ D, IsCrispFuzzySet D → M D (fuzzyCompl D) = 0) ∧ (∀ D D', M D D' = M D' D) ∧
        (∀ D, M D D = 1) ∧ ∀ ⦃D D' D''⦄, D ≤ D' → D' ≤ D'' → M D D'' ≤ M D D' := Iff.rfl

/-- Crisp-complement orthogonality of a Turksen–Zhong matching function: $M(D, D^C) = 0$ whenever
$D$ is crisp. -/
lemma IsMatchingFunction.map_fuzzyCompl_of_isCrispFuzzySet
    {M : (U → unitInterval) → (U → unitInterval) → unitInterval} (hM : IsMatchingFunction M)
    {D : U → unitInterval} (hD : IsCrispFuzzySet D) : M D (fuzzyCompl D) = 0 := hM.1 D hD

/-- Symmetry of a Turksen–Zhong matching function: $M(D, D') = M(D', D)$. -/
lemma IsMatchingFunction.symm
    {M : (U → unitInterval) → (U → unitInterval) → unitInterval} (hM : IsMatchingFunction M)
    (D D' : U → unitInterval) : M D D' = M D' D := hM.2.1 D D'

/-- Reflexivity of a Turksen–Zhong matching function: $M(D, D) = 1$. -/
lemma IsMatchingFunction.refl
    {M : (U → unitInterval) → (U → unitInterval) → unitInterval} (hM : IsMatchingFunction M)
    (D : U → unitInterval) : M D D = 1 := hM.2.2.1 D

/-- Interval right antitonicity of a Turksen–Zhong matching function:
$D \le D' \le D'' \implies M(D, D'') \le M(D, D')$. -/
lemma IsMatchingFunction.anti_right_of_le
    {M : (U → unitInterval) → (U → unitInterval) → unitInterval} (hM : IsMatchingFunction M)
    {D D' D'' : U → unitInterval} (h₁ : D ≤ D') (h₂ : D' ≤ D'') : M D D'' ≤ M D D' := hM.2.2.2 h₁ h₂

/-- The Łukasiewicz bi-residuum $1 - |a - b| \in [0, 1]$ measuring pointwise proximity on
`unitInterval`. -/
def lukasiewiczBiResid (a b : unitInterval) : unitInterval :=
  ⟨1 - |(a : ℝ) - (b : ℝ)|, by
    have hab : |(a : ℝ) - (b : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [a.property.1, b.property.2], by linarith [a.property.2,
          b.property.1]⟩
    exact ⟨by linarith, by linarith [abs_nonneg ((a : ℝ) - (b : ℝ))]⟩⟩

/-- Real coercion of `lukasiewiczBiResid`. -/
@[simp, grind =] lemma coe_lukasiewiczBiResid (a b : unitInterval) :
    (lukasiewiczBiResid a b : ℝ) = 1 - |(a : ℝ) - (b : ℝ)| := rfl

/-- Commutativity of `lukasiewiczBiResid`. -/
lemma lukasiewiczBiResid_comm (a b : unitInterval) :
    lukasiewiczBiResid a b = lukasiewiczBiResid b a := by ext; simp [abs_sub_comm]

/-- Diagonal evaluation `lukasiewiczBiResid a a = 1`. -/
@[simp, grind =] lemma lukasiewiczBiResid_self (a : unitInterval) :
    lukasiewiczBiResid a a = 1 := by ext; simp

/-- Boundary evaluation `lukasiewiczBiResid 0 1 = 0`. -/
lemma lukasiewiczBiResid_zero_one : lukasiewiczBiResid 0 1 = 0 := by ext; norm_num

/-- Boundary evaluation `lukasiewiczBiResid 1 0 = 0`. -/
lemma lukasiewiczBiResid_one_zero : lukasiewiczBiResid 1 0 = 0 := by ext; norm_num

/-- The Chebyshev–Łukasiewicz matching function
$M_\infty(D, D') = \bigsqcap_{x \in U} (1 - |D(x) - D'(x)|)$ on unit-interval fuzzy sets. -/
noncomputable def chebyshevMatching (D D' : U → unitInterval) : unitInterval :=
  ⨅ x : U, lukasiewiczBiResid (D x) (D' x)

/-- Pointwise evaluation of `chebyshevMatching`. -/
@[simp, grind =] lemma chebyshevMatching_apply (D D' : U → unitInterval) :
    chebyshevMatching D D' = ⨅ x : U, lukasiewiczBiResid (D x) (D' x) := rfl

/-- Symmetry of `chebyshevMatching`. -/
theorem chebyshevMatching_comm (D D' : U → unitInterval) :
    chebyshevMatching D D' = chebyshevMatching D' D :=
  iInf_congr fun x ↦ lukasiewiczBiResid_comm (D x) (D' x)

/-- Reflexivity of `chebyshevMatching`: $M_\infty(D, D) = 1$. -/
@[grind =] theorem chebyshevMatching_self (D : U → unitInterval) :
    chebyshevMatching D D = 1 :=
  le_antisymm (le_one _) (le_iInf fun x ↦ (lukasiewiczBiResid_self (D x)).ge)

/-- Interval monotonicity of `chebyshevMatching`: if $D \le D' \le D''$, then
$M_\infty(D, D'') \le M_\infty(D, D')$. -/
theorem chebyshevMatching_anti_right_of_le {D D' D'' : U → unitInterval}
    (h₁ : D ≤ D') (h₂ : D' ≤ D'') :
    chebyshevMatching D D'' ≤ chebyshevMatching D D' := by
  refine iInf_mono fun x ↦ ?_
  rw [← Subtype.coe_le_coe, coe_lukasiewiczBiResid, coe_lukasiewiczBiResid]
  have hx₁ : (D x : ℝ) ≤ D' x := h₁ x
  have hx₂ : (D' x : ℝ) ≤ D'' x := h₂ x
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- On a nonempty universe $U$, `chebyshevMatching` assigns $0$ to any crisp fuzzy set and its
standard complement. -/
theorem chebyshevMatching_fuzzyCompl_of_isCrispFuzzySet [Nonempty U] {D : U → unitInterval}
    (hD : IsCrispFuzzySet D) :
    chebyshevMatching D (fuzzyCompl D) = 0 := by
  let ⟨x₀⟩ := ‹Nonempty U›
  refine le_antisymm ?_ (nonneg _)
  refine (iInf_le (fun x ↦ lukasiewiczBiResid (D x) (fuzzyCompl D x)) x₀).trans ?_
  rcases hD x₀ with hx₀ | hx₀
  · simp [hx₀, lukasiewiczBiResid_zero_one]
  · simp [hx₀, lukasiewiczBiResid_one_zero]

/-- On any nonempty universe $U$, `chebyshevMatching` satisfies `IsMatchingFunction`. -/
theorem isMatchingFunction_chebyshevMatching [Nonempty U] :
    IsMatchingFunction (chebyshevMatching (U := U)) :=
  ⟨fun _ hD ↦ chebyshevMatching_fuzzyCompl_of_isCrispFuzzySet hD,
    chebyshevMatching_comm, chebyshevMatching_self,
    fun _ _ _ h₁ h₂ ↦ chebyshevMatching_anti_right_of_le h₁ h₂⟩

/-- Non-vacuity witness for `IsMatchingFunction`. -/
lemma exists_isMatchingFunction :
    ∃ M : (Fin 2 → unitInterval) → (Fin 2 → unitInterval) → unitInterval,
      IsMatchingFunction M :=
  ⟨chebyshevMatching, isMatchingFunction_chebyshevMatching⟩

/-- Non-tautology witness for `IsMatchingFunction`. -/
lemma exists_not_isMatchingFunction :
    ∃ M : (Fin 2 → unitInterval) → (Fin 2 → unitInterval) → unitInterval,
      ¬ IsMatchingFunction M :=
  ⟨fun _ _ ↦ 0, fun h ↦ zero_ne_one (h.refl ⊥)⟩

/-- Turksen–Zhong similarity-modification inference scheme for fuzzy modus ponens:
$B'(y) = J(S(D', D), B(y))$ for a modification function $J : [0, 1]^2 \to [0, 1]$. -/
def turksenModFMP (J : unitInterval → unitInterval → unitInterval)
    (S : (U → unitInterval) → (U → unitInterval) → unitInterval)
    (D : U → unitInterval) (B : V → unitInterval) (D' : U → unitInterval) (y : V) :
    unitInterval := J (S D' D) (B y)

/-- Pointwise evaluation of `turksenModFMP`. -/
@[simp, grind =] lemma turksenModFMP_apply (J : unitInterval → unitInterval → unitInterval)
    (S : (U → unitInterval) → (U → unitInterval) → unitInterval)
    (D : U → unitInterval) (B : V → unitInterval) (D' : U → unitInterval) (y : V) :
    turksenModFMP J S D B D' y = J (S D' D) (B y) := rfl

/-- Function-level definitional unfolding of `turksenModFMP`. -/
lemma turksenModFMP_def (J : unitInterval → unitInterval → unitInterval)
    (S : (U → unitInterval) → (U → unitInterval) → unitInterval)
    (D : U → unitInterval) (B : V → unitInterval) (D' : U → unitInterval) :
    turksenModFMP J S D B D' = fun y ↦ J (S D' D) (B y) := rfl

/-- When $S(D, D) = 1$ and $1$ is left-neutral for $J$, `turksenModFMP` recovers $B$ at input $D$
(`SatisfiesGMP4`). -/
theorem turksenModFMP_eq_self_of_refl {J : unitInterval → unitInterval → unitInterval}
    {S : (U → unitInterval) → (U → unitInterval) → unitInterval}
    {D : U → unitInterval} (hS : S D D = 1) (hJ1 : IsLeftNeutral J 1)
    (B : V → unitInterval) : SatisfiesGMP4 D B (turksenModFMP J S D B) := by
  funext y; rw [turksenModFMP_apply, hS, hJ1 (B y)]

end MatchingFunctions
