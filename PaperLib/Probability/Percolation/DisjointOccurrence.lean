module

public import PaperLib.Probability.Percolation.BernoulliProduct

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disjoint Witness Occurrence and the van den Berg–Kesten Inequality

Building on `PaperLib.Probability.Percolation.BernoulliProduct`, this module develops the
combinatorics and probability theory of disjoint witness occurrence $A \mathbin{\square} B$ for
events on Boolean configuration spaces $\iota \to \mathrm{Bool}$:

1. **Cylinder fibers, open witnesses, and disjoint occurrence**: cylinder fibers
   `ProbabilityTheory.cylinderFiber`, open coordinate sets `ProbabilityTheory.openCoords`,
   indicator configurations `ProbabilityTheory.indicatorConfig`, witness predicates, and binary /
   $m$-fold disjoint occurrence `ProbabilityTheory.disjointOccur` and
   `ProbabilityTheory.disjointOccurFin`.
2. **Algebraic laws and monotone open-witness theory**: commutativity, monotonicity, intersection
   containment, identity/absorber laws, open-witness equivalence, upward-closure preservation,
   associativity, and pairwise-disjoint three-witness and $m$-witness characterizations.
3. **The van den Berg–Kesten (BK) inequality and sharpness witnesses**: finite-volume binary,
   ternary, and $m$-fold BK inequalities via coordinate-splitting induction, together with strict
   positive and negative sharpness witnesses on `Fin 2 → Bool`.

## Main declarations

- `ProbabilityTheory.cylinderFiber`, `ProbabilityTheory.IsCylinderWitness`,
  `ProbabilityTheory.openCoords`, `ProbabilityTheory.indicatorConfig`,
  `ProbabilityTheory.IsOpenWitness`: cylinder fibers, open coordinates, indicator configurations,
  and witness relations.
- `ProbabilityTheory.disjointOccur`, `ProbabilityTheory.disjointOccurFin`: binary and $m$-fold
  disjoint witness occurrence, with open-witness characterizations and associativity for upper sets.
- `ProbabilityTheory.bernoulliProdMeasure_real_disjointOccur_le`,
  `ProbabilityTheory.bernoulliProdMeasure_disjointOccur_le`,
  `ProbabilityTheory.bernoulliProdMeasure_real_disjointOccur_three_le`,
  `ProbabilityTheory.bernoulliProdMeasure_real_disjointOccurFin_le`: binary, ternary, and $m$-fold
  van den Berg–Kesten inequalities on finite index sets.

## References

* Mriganka Basu Roy Chowdhury, *Universality in Prelimiting Tail Behavior for Regular Subgraph
  Counts in the Poisson Regime*, arXiv:2304.01162 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal

/-! ### Cylinder fibers, open witnesses, and disjoint witness occurrence -/

section Definitions

/-- Cylinder fiber $[\omega]_K = \{\omega' : \iota \to \mathrm{Bool} \mid \forall i \in K,\,
\omega'(i) = \omega(i)\}$ of configurations agreeing with $\omega$ on $K \subseteq \iota$. -/
def cylinderFiber {ι : Type*} (ω : ι → Bool) (K : Set ι) : Set (ι → Bool) :=
  {ω' | ∀ i ∈ K, ω' i = ω i}

/-- Definitional expansion of `cylinderFiber`. -/
theorem cylinderFiber_def {ι : Type*} (ω : ι → Bool) (K : Set ι) :
    cylinderFiber ω K = {ω' | ∀ i ∈ K, ω' i = ω i} := rfl

/-- Membership characterization of the cylinder fiber `cylinderFiber ω K`. -/
@[simp, grind =]
theorem mem_cylinderFiber {ι : Type*} {ω ω' : ι → Bool} {K : Set ι} :
    ω' ∈ cylinderFiber ω K ↔ ∀ i ∈ K, ω' i = ω i := Iff.rfl

/-- The cylinder fiber over the empty coordinate subset is `Set.univ`. -/
@[simp]
theorem cylinderFiber_empty {ι : Type*} (ω : ι → Bool) :
    cylinderFiber ω ∅ = Set.univ := by ext ω'; simp

/-- The cylinder fiber over `Set.univ` is the singleton `{ω}`. -/
@[simp]
theorem cylinderFiber_univ {ι : Type*} (ω : ι → Bool) :
    cylinderFiber ω Set.univ = {ω} := by ext ω'; simp [funext_iff]

/-- Every configuration belongs to its own cylinder fiber over any coordinate subset $K$. -/
theorem self_mem_cylinderFiber {ι : Type*} (ω : ι → Bool) (K : Set ι) :
    ω ∈ cylinderFiber ω K := fun _ _ ↦ rfl

/-- The cylinder fiber `cylinderFiber ω K` is antitone in the coordinate subset $K$. -/
theorem cylinderFiber_anti {ι : Type*} (ω : ι → Bool) : Antitone (cylinderFiber ω) :=
  fun _ _ hKL _ hω' i hi ↦ hω' i (hKL hi)

/-- A coordinate subset $K \subseteq \iota$ is a cylinder witness for $A$ in $\omega$ if the
cylinder fiber $[\omega]_K$ is contained in $A$. -/
def IsCylinderWitness {ι : Type*} (A : Set (ι → Bool)) (ω : ι → Bool) (K : Set ι) : Prop :=
  cylinderFiber ω K ⊆ A

/-- Characterization of `IsCylinderWitness A ω K` as fiber inclusion `cylinderFiber ω K ⊆ A`. -/
@[simp, grind =]
theorem isCylinderWitness_iff {ι : Type*} {A : Set (ι → Bool)} {ω : ι → Bool} {K : Set ι} :
    IsCylinderWitness A ω K ↔ cylinderFiber ω K ⊆ A := Iff.rfl

/-- Set $O(\omega) = \{i \in \iota \mid \omega(i) = \mathrm{true}\}$ of open coordinates of a
Boolean configuration $\omega : \iota \to \mathrm{Bool}$. -/
def openCoords {ι : Type*} (ω : ι → Bool) : Set ι := {i | ω i = true}

/-- Definitional expansion of `openCoords`. -/
theorem openCoords_def {ι : Type*} (ω : ι → Bool) : openCoords ω = {i | ω i = true} := rfl

/-- Coordinate $i$ belongs to `openCoords ω` iff $\omega(i) = \mathrm{true}$. -/
@[simp, grind =]
theorem mem_openCoords {ι : Type*} {ω : ι → Bool} {i : ι} :
    i ∈ openCoords ω ↔ ω i = true := Iff.rfl

/-- The open-coordinate map `openCoords` is monotone with respect to the pointwise order. -/
theorem openCoords_mono {ι : Type*} : Monotone (openCoords (ι := ι)) :=
  fun _ _ hle i hi ↦ Bool.le_iff_imp.mp (hle i) hi

/-- Indicator configuration $\mathbf{1}_K : \iota \to \mathrm{Bool}$ taking value `true` on $K$
and `false` outside $K$. -/
noncomputable def indicatorConfig {ι : Type*} (K : Set ι) (i : ι) : Bool := by
  classical
  exact decide (i ∈ K)

/-- Definitional expansion of `indicatorConfig`. -/
theorem indicatorConfig_def {ι : Type*} (K : Set ι) (i : ι) :
    indicatorConfig K i = @decide (i ∈ K) (Classical.propDecidable (i ∈ K)) := rfl

/-- Indicator configuration `indicatorConfig K` evaluates to `true` at $i$ iff $i \in K$. -/
@[simp, grind =]
theorem indicatorConfig_apply_eq_true {ι : Type*} {K : Set ι} {i : ι} :
    indicatorConfig K i = true ↔ i ∈ K := by classical simp [indicatorConfig_def]

/-- Indicator configuration `indicatorConfig K` evaluates to `false` at $i$ iff $i \notin K$. -/
@[simp, grind =]
theorem indicatorConfig_apply_eq_false {ι : Type*} {K : Set ι} {i : ι} :
    indicatorConfig K i = false ↔ i ∉ K := by classical simp [indicatorConfig_def]

/-- Open coordinates of `indicatorConfig K` recover $K$. -/
@[simp, grind =]
theorem openCoords_indicatorConfig {ι : Type*} (K : Set ι) :
    openCoords (indicatorConfig K) = K := by ext i; simp

/-- Indicator configuration of `openCoords ω` recovers $\omega$. -/
@[simp]
theorem indicatorConfig_openCoords {ι : Type*} (ω : ι → Bool) :
    indicatorConfig (openCoords ω) = ω := by ext i; cases h : ω i <;> simp [h]

/-- The indicator configuration map $K \mapsto \mathbf{1}_K$ is monotone in $K \subseteq \iota$. -/
theorem indicatorConfig_mono {ι : Type*} : Monotone (indicatorConfig (ι := ι)) :=
  fun _ _ hKL _ ↦ Bool.le_iff_imp.mpr fun hi ↦
    indicatorConfig_apply_eq_true.mpr (hKL (indicatorConfig_apply_eq_true.mp hi))

/-- Pointwise dominance $\mathbf{1}_K \le \omega$ holds if and only if $K \subseteq O(\omega)$. -/
@[simp, grind =]
theorem indicatorConfig_le_iff_subset_openCoords {ι : Type*} {K : Set ι} {ω : ι → Bool} :
    indicatorConfig K ≤ ω ↔ K ⊆ openCoords ω :=
  ⟨fun h i hi ↦ Bool.le_iff_imp.mp (h i) (indicatorConfig_apply_eq_true.mpr hi),
    fun h _ ↦ Bool.le_iff_imp.mpr fun hi ↦ h (indicatorConfig_apply_eq_true.mp hi)⟩

/-- A coordinate subset $K \subseteq \iota$ is an open witness for $A$ in $\omega$ if
$K \subseteq O(\omega)$ and every configuration open on all of $K$ belongs to $A$. -/
def IsOpenWitness {ι : Type*} (A : Set (ι → Bool)) (ω : ι → Bool) (K : Set ι) : Prop :=
  K ⊆ openCoords ω ∧ {ω' : ι → Bool | ∀ i ∈ K, ω' i = true} ⊆ A

/-- Definitional equivalence characterizing `IsOpenWitness A ω K`. -/
@[simp, grind =]
theorem isOpenWitness_iff {ι : Type*} {A : Set (ι → Bool)} {ω : ι → Bool} {K : Set ι} :
    IsOpenWitness A ω K ↔ K ⊆ openCoords ω ∧ {ω' : ι → Bool | ∀ i ∈ K, ω' i = true} ⊆ A :=
  Iff.rfl

/-- For an increasing (upper-set) event $A$, $K$ is an open witness for $A$ in $\omega$ if and only
if $K \subseteq O(\omega)$ and $\mathbf{1}_K \in A$. -/
theorem isOpenWitness_iff_of_isUpperSet {ι : Type*} {A : Set (ι → Bool)} (hA : IsUpperSet A)
    {ω : ι → Bool} {K : Set ι} :
    IsOpenWitness A ω K ↔ K ⊆ openCoords ω ∧ indicatorConfig K ∈ A := by
  rw [isOpenWitness_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hsub ↦ hsub fun _ hi ↦ indicatorConfig_apply_eq_true.mpr hi,
      fun hmem _ hω' ↦ hA (indicatorConfig_le_iff_subset_openCoords.mpr hω') hmem⟩

/-- Disjoint witness occurrence $A \mathbin{\square} B$ of two events $A, B \subseteq (\iota \to
\mathrm{Bool})$, consisting of all configurations $\omega$ admitting disjoint cylinder witnesses
$K, L \subseteq \iota$ with $[\omega]_K \subseteq A$ and $[\omega]_L \subseteq B$. -/
def disjointOccur {ι : Type*} (A B : Set (ι → Bool)) : Set (ι → Bool) :=
  {ω | ∃ K L : Set ι, Disjoint K L ∧ cylinderFiber ω K ⊆ A ∧ cylinderFiber ω L ⊆ B}

/-- Definitional expansion of `disjointOccur`. -/
theorem disjointOccur_def {ι : Type*} (A B : Set (ι → Bool)) :
    disjointOccur A B =
      {ω | ∃ K L : Set ι, Disjoint K L ∧ cylinderFiber ω K ⊆ A ∧ cylinderFiber ω L ⊆ B} := rfl

/-- Membership characterization of `disjointOccur A B`. -/
@[simp, grind =]
theorem mem_disjointOccur {ι : Type*} {A B : Set (ι → Bool)} {ω : ι → Bool} :
    ω ∈ disjointOccur A B ↔
      ∃ K L : Set ι, Disjoint K L ∧ cylinderFiber ω K ⊆ A ∧ cylinderFiber ω L ⊆ B := Iff.rfl

/-- Left-associated $m$-fold disjoint witness occurrence $A_0 \mathbin{\square} \cdots
\mathbin{\square} A_{m-1}$ of a finite family $A : \mathrm{Fin}\;m \to \mathrm{Set}(\iota \to
\mathrm{Bool})$, with empty-product identity `Set.univ` at $m = 0$. -/
def disjointOccurFin {ι : Type*} : ∀ m : ℕ, (Fin m → Set (ι → Bool)) → Set (ι → Bool)
  | 0, _ => Set.univ
  | 1, A => A 0
  | m + 2, A =>
    disjointOccur (disjointOccurFin (m + 1) (fun r ↦ A r.castSucc)) (A (Fin.last (m + 1)))

/-- Empty-family evaluation of `disjointOccurFin` at $m = 0$. -/
@[simp, grind =]
theorem disjointOccurFin_zero {ι : Type*} (A : Fin 0 → Set (ι → Bool)) :
    disjointOccurFin 0 A = Set.univ := rfl

/-- Singleton-family evaluation of `disjointOccurFin` at $m = 1$. -/
@[simp, grind =]
theorem disjointOccurFin_one {ι : Type*} (A : Fin 1 → Set (ι → Bool)) :
    disjointOccurFin 1 A = A 0 := rfl

/-- Recursive left-associated step for `disjointOccurFin` at $m + 2$. -/
@[simp, grind =]
theorem disjointOccurFin_succ_succ {ι : Type*} (m : ℕ) (A : Fin (m + 2) → Set (ι → Bool)) :
    disjointOccurFin (m + 2) A =
      disjointOccur (disjointOccurFin (m + 1) (fun r ↦ A r.castSucc)) (A (Fin.last (m + 1))) := rfl

/-- Evaluation of `disjointOccurFin` at $m = 2$. -/
theorem disjointOccurFin_two {ι : Type*} (A : Fin 2 → Set (ι → Bool)) :
    disjointOccurFin 2 A = disjointOccur (A 0) (A 1) := rfl

/-- Evaluation of `disjointOccurFin` at $m = 3$. -/
theorem disjointOccurFin_three {ι : Type*} (A : Fin 3 → Set (ι → Bool)) :
    disjointOccurFin 3 A = disjointOccur (disjointOccur (A 0) (A 1)) (A 2) := rfl

end Definitions

/-! ### Universal algebraic laws and increasing-event open-witness theory -/

section AlgebraicAndMonotoneLaws

/-- Disjoint witness occurrence is commutative for arbitrary events over any index set $\iota$. -/
theorem disjointOccur_comm {ι : Type*} (A B : Set (ι → Bool)) :
    disjointOccur A B = disjointOccur B A := by
  ext ω
  exact ⟨fun ⟨K, L, hKL, hK, hL⟩ ↦ ⟨L, K, hKL.symm, hL, hK⟩,
    fun ⟨L, K, hLK, hL, hK⟩ ↦ ⟨K, L, hLK.symm, hK, hL⟩⟩

/-- Disjoint witness occurrence is monotone in both event arguments. -/
theorem disjointOccur_mono {ι : Type*} {A A' B B' : Set (ι → Bool)} (hA : A ⊆ A') (hB : B ⊆ B') :
    disjointOccur A B ⊆ disjointOccur A' B' :=
  fun _ ⟨K, L, hKL, hKA, hLB⟩ ↦ ⟨K, L, hKL, hKA.trans hA, hLB.trans hB⟩

/-- Disjoint witness occurrence is always contained in the ordinary intersection $A \cap B$. -/
theorem disjointOccur_subset_inter {ι : Type*} (A B : Set (ι → Bool)) :
    disjointOccur A B ⊆ A ∩ B :=
  fun ω ⟨K, L, _, hKA, hLB⟩ ↦ ⟨hKA (self_mem_cylinderFiber ω K), hLB (self_mem_cylinderFiber ω L)⟩

/-- The full configuration space `Set.univ` is a right identity for `disjointOccur`. -/
@[simp, grind =]
theorem disjointOccur_univ {ι : Type*} (A : Set (ι → Bool)) :
    disjointOccur A Set.univ = A := by
  refine Set.Subset.antisymm ((disjointOccur_subset_inter A Set.univ).trans Set.inter_subset_left)
    fun ω hω ↦ ⟨Set.univ, ∅, Set.disjoint_empty _, ?_, Set.subset_univ _⟩
  rw [cylinderFiber_univ]
  exact Set.singleton_subset_iff.mpr hω

/-- The full configuration space `Set.univ` is a left identity for `disjointOccur`. -/
@[simp, grind =]
theorem univ_disjointOccur {ι : Type*} (A : Set (ι → Bool)) :
    disjointOccur Set.univ A = A := by rw [disjointOccur_comm, disjointOccur_univ]

/-- The empty event `∅` is a right absorber for `disjointOccur`. -/
@[simp, grind =]
theorem disjointOccur_empty {ι : Type*} (A : Set (ι → Bool)) :
    disjointOccur A ∅ = ∅ :=
  Set.subset_empty_iff.mp ((disjointOccur_subset_inter A ∅).trans Set.inter_subset_right)

/-- The empty event `∅` is a left absorber for `disjointOccur`. -/
@[simp, grind =]
theorem empty_disjointOccur {ι : Type*} (A : Set (ι → Bool)) :
    disjointOccur ∅ A = ∅ := by rw [disjointOccur_comm, disjointOccur_empty]

/-- Uniform step recurrence for `disjointOccurFin` across all $m \in \mathbb{N}$. -/
theorem disjointOccurFin_succ {ι : Type*} (m : ℕ) (A : Fin (m + 1) → Set (ι → Bool)) :
    disjointOccurFin (m + 1) A =
      disjointOccur (disjointOccurFin m (fun r ↦ A r.castSucc)) (A (Fin.last m)) := by
  cases m <;> [simp [Fin.last]; rfl]

/-- **Open-witness characterization of disjoint occurrence**: for increasing events $A, B \subseteq
(\iota \to \mathrm{Bool})$, $\omega \in A \mathbin{\square} B$ holds if and only if there exist
disjoint subsets $K, L \subseteq O(\omega)$ such that $\mathbf{1}_K \in A$ and
$\mathbf{1}_L \in B$. -/
theorem mem_disjointOccur_iff_of_isUpperSet {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) {ω : ι → Bool} :
    ω ∈ disjointOccur A B ↔
      ∃ K L : Set ι, K ⊆ openCoords ω ∧ L ⊆ openCoords ω ∧ Disjoint K L ∧
        indicatorConfig K ∈ A ∧ indicatorConfig L ∈ B := by
  have hinter : ∀ (S : Set ι) {i : ι}, i ∈ S → indicatorConfig (S ∩ openCoords ω) i = ω i := by
    intro S i hi
    cases hωi : ω i
    · exact indicatorConfig_apply_eq_false.mpr fun hmem ↦ by simp [hωi] at hmem
    · exact indicatorConfig_apply_eq_true.mpr ⟨hi, hωi⟩
  refine ⟨fun ⟨K₀, L₀, hKL₀, hK₀, hL₀⟩ ↦ ⟨K₀ ∩ openCoords ω, L₀ ∩ openCoords ω,
      Set.inter_subset_right, Set.inter_subset_right,
      hKL₀.mono Set.inter_subset_left Set.inter_subset_left,
      hK₀ fun _ hi ↦ hinter K₀ hi, hL₀ fun _ hi ↦ hinter L₀ hi⟩,
    fun ⟨K, L, hKω, hLω, hKL, hKA, hLB⟩ ↦ ⟨K, L, hKL,
      fun _ hω' ↦ hA (indicatorConfig_le_iff_subset_openCoords.mpr fun i hi ↦
        (hω' i hi).trans (hKω hi)) hKA,
      fun _ hω' ↦ hB (indicatorConfig_le_iff_subset_openCoords.mpr fun i hi ↦
        (hω' i hi).trans (hLω hi)) hLB⟩⟩

/-- Disjoint witness occurrence preserves upward-closure: if $A$ and $B$ are increasing events,
then $A \mathbin{\square} B$ is an increasing event. -/
theorem _root_.IsUpperSet.disjointOccur {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    IsUpperSet (disjointOccur A B) := by
  intro ω ω' hle hω
  obtain ⟨K, L, hK, hL, hKL, hKA, hLB⟩ := (mem_disjointOccur_iff_of_isUpperSet hA hB).mp hω
  exact (mem_disjointOccur_iff_of_isUpperSet hA hB).mpr
    ⟨K, L, hK.trans (openCoords_mono hle), hL.trans (openCoords_mono hle), hKL, hKA, hLB⟩

/-- **Three-witness characterization of iterated disjoint occurrence**: for increasing events
$A, B, C \subseteq (\iota \to \mathrm{Bool})$, $\omega \in (A \mathbin{\square} B)
\mathbin{\square} C$ holds if and only if there exist pairwise disjoint subsets
$K_1, K_2, K_3 \subseteq O(\omega)$ with $\mathbf{1}_{K_1} \in A$, $\mathbf{1}_{K_2} \in B$, and
$\mathbf{1}_{K_3} \in C$. -/
theorem mem_disjointOccur_three_iff_of_isUpperSet {ι : Type*} {A B C : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C) {ω : ι → Bool} :
    ω ∈ disjointOccur (disjointOccur A B) C ↔
      ∃ K₁ K₂ K₃ : Set ι, K₁ ⊆ openCoords ω ∧ K₂ ⊆ openCoords ω ∧ K₃ ⊆ openCoords ω ∧
        Disjoint K₁ K₂ ∧ Disjoint K₁ K₃ ∧ Disjoint K₂ K₃ ∧
        indicatorConfig K₁ ∈ A ∧ indicatorConfig K₂ ∈ B ∧ indicatorConfig K₃ ∈ C := by
  rw [mem_disjointOccur_iff_of_isUpperSet (hA.disjointOccur hB) hC]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, K₃, hMω, hK₃ω, hMK₃, hMAB, hK₃C⟩
    rw [mem_disjointOccur_iff_of_isUpperSet hA hB, openCoords_indicatorConfig] at hMAB
    obtain ⟨K₁, K₂, hK₁M, hK₂M, hK₁₂, hK₁A, hK₂B⟩ := hMAB
    exact ⟨K₁, K₂, K₃, hK₁M.trans hMω, hK₂M.trans hMω, hK₃ω, hK₁₂,
      hMK₃.mono_left hK₁M, hMK₃.mono_left hK₂M, hK₁A, hK₂B, hK₃C⟩
  · rintro ⟨K₁, K₂, K₃, hK₁ω, hK₂ω, hK₃ω, h₁₂, h₁₃, h₂₃, hK₁A, hK₂B, hK₃C⟩
    refine ⟨K₁ ∪ K₂, K₃, Set.union_subset hK₁ω hK₂ω, hK₃ω, h₁₃.sup_left h₂₃, ?_, hK₃C⟩
    rw [mem_disjointOccur_iff_of_isUpperSet hA hB, openCoords_indicatorConfig]
    exact ⟨K₁, K₂, Set.subset_union_left, Set.subset_union_right, h₁₂, hK₁A, hK₂B⟩

/-- **Associativity of disjoint occurrence for increasing events**: if $A, B, C \subseteq
(\iota \to \mathrm{Bool})$ are increasing events, then $(A \mathbin{\square} B) \mathbin{\square} C
= A \mathbin{\square} (B \mathbin{\square} C)$. -/
theorem disjointOccur_assoc_of_isUpperSet {ι : Type*} {A B C : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C) :
    disjointOccur (disjointOccur A B) C = disjointOccur A (disjointOccur B C) := by
  ext ω
  rw [mem_disjointOccur_three_iff_of_isUpperSet hA hB hC, disjointOccur_comm A (disjointOccur B C),
    mem_disjointOccur_three_iff_of_isUpperSet hB hC hA]
  exact ⟨fun ⟨K₁, K₂, K₃, h₁, h₂, h₃, d₁₂, d₁₃, d₂₃, m₁, m₂, m₃⟩ ↦
      ⟨K₂, K₃, K₁, h₂, h₃, h₁, d₂₃, d₁₂.symm, d₁₃.symm, m₂, m₃, m₁⟩,
    fun ⟨K₂, K₃, K₁, h₂, h₃, h₁, d₂₃, d₂₁, d₃₁, m₂, m₃, m₁⟩ ↦
      ⟨K₁, K₂, K₃, h₁, h₂, h₃, d₂₁.symm, d₃₁.symm, d₂₃, m₁, m₂, m₃⟩⟩

/-- For any family of increasing events $A : \mathrm{Fin}\;m \to \mathrm{Set}(\iota \to
\mathrm{Bool})$, the $m$-fold disjoint occurrence `disjointOccurFin m A` is an increasing event. -/
theorem _root_.IsUpperSet.disjointOccurFin {ι : Type*} :
    ∀ {m : ℕ} {A : Fin m → Set (ι → Bool)}, (∀ r, IsUpperSet (A r)) →
      IsUpperSet (disjointOccurFin m A)
  | 0, _, _ => isUpperSet_univ
  | m + 1, A, hA => by
    rw [disjointOccurFin_succ]
    exact (IsUpperSet.disjointOccurFin fun r ↦ hA r.castSucc).disjointOccur (hA (Fin.last m))

/-- **Pairwise-disjoint $m$-witness characterization** of `disjointOccurFin m A` for increasing
events over an arbitrary index set $\iota$. -/
theorem mem_disjointOccurFin_iff_of_isUpperSet {ι : Type*} :
    ∀ {m : ℕ} {A : Fin m → Set (ι → Bool)}, (∀ r, IsUpperSet (A r)) → ∀ {ω : ι → Bool},
      ω ∈ disjointOccurFin m A ↔
        ∃ K : Fin m → Set ι, (∀ r, K r ⊆ openCoords ω) ∧ Pairwise (Function.onFun Disjoint K) ∧
          ∀ r, indicatorConfig (K r) ∈ A r
  | 0, _, _, _ => by
    simp only [disjointOccurFin_zero, Set.mem_univ, IsEmpty.forall_iff, true_and, true_iff]
    exact ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, trivial⟩⟩
  | m + 1, A, hA, ω => by
    rw [disjointOccurFin_succ,
      mem_disjointOccur_iff_of_isUpperSet (IsUpperSet.disjointOccurFin fun r ↦ hA r.castSucc)
        (hA (Fin.last m))]
    refine ⟨?_, ?_⟩
    · rintro ⟨M, L, hMω, hLω, hML, hMmem, hLmem⟩
      rw [mem_disjointOccurFin_iff_of_isUpperSet (fun r ↦ hA r.castSucc),
        openCoords_indicatorConfig] at hMmem
      obtain ⟨K₀, hK₀M, hK₀disj, hK₀A⟩ := hMmem
      let K' : Fin (m + 1) → Set ι := @Fin.snoc m (fun _ ↦ Set ι) K₀ L
      refine ⟨K', Fin.lastCases (by simpa [K'] using hLω)
          (fun r ↦ by simpa [K'] using (hK₀M r).trans hMω), ?_,
        Fin.lastCases (by simpa [K'] using hLmem) (fun r ↦ by simpa [K'] using hK₀A r)⟩
      intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · intro j
        refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
        change Disjoint (K' (Fin.last m)) (K' j'.castSucc)
        simp only [K', Fin.snoc_last, Fin.snoc_castSucc]
        exact (hML.mono_left (hK₀M j')).symm
      · intro j
        refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
        · change Disjoint (K' i'.castSucc) (K' (Fin.last m))
          simp only [K', Fin.snoc_castSucc, Fin.snoc_last]
          exact hML.mono_left (hK₀M i')
        · change Disjoint (K' i'.castSucc) (K' j'.castSucc)
          simp only [K', Fin.snoc_castSucc]
          exact hK₀disj fun h ↦ hij (congrArg Fin.castSucc h)
    · rintro ⟨K, hKω, hKdisj, hKA⟩
      refine ⟨⋃ r : Fin m, K r.castSucc, K (Fin.last m),
        Set.iUnion_subset fun r ↦ hKω r.castSucc, hKω (Fin.last m),
        Set.disjoint_iUnion_left.mpr fun r ↦ hKdisj (Fin.castSucc_ne_last r), ?_, hKA (Fin.last m)⟩
      rw [mem_disjointOccurFin_iff_of_isUpperSet (fun r ↦ hA r.castSucc),
        openCoords_indicatorConfig]
      exact ⟨fun r ↦ K r.castSucc, fun r ↦ Set.subset_iUnion (fun s : Fin m ↦ K s.castSucc) r,
        fun _ _ hij ↦ hKdisj ((Fin.castSucc_injective m).ne_iff.mpr hij), fun r ↦ hKA r.castSucc⟩

end AlgebraicAndMonotoneLaws

/-! ### The van den Berg–Kesten inequality on finite index sets -/

section VanDenBergKesten

private noncomputable def bkHybridConfig {ι : Type*} (S : Set ι) (ω ω' : ι → Bool) (j : ι) :
    Bool := by
  classical
  exact if j ∈ S then ω' j else ω j

private lemma bkHybridConfig_of_mem {ι : Type*} {S : Set ι} (ω ω' : ι → Bool) {j : ι}
    (hj : j ∈ S) : bkHybridConfig S ω ω' j = ω' j := by
  classical simp [bkHybridConfig, hj]

private lemma bkHybridConfig_of_notMem {ι : Type*} {S : Set ι} (ω ω' : ι → Bool) {j : ι}
    (hj : j ∉ S) : bkHybridConfig S ω ω' j = ω j := by
  classical simp [bkHybridConfig, hj]

private lemma bkHybridConfig_empty {ι : Type*} (ω ω' : ι → Bool) : bkHybridConfig ∅ ω ω' = ω := by
  ext j; exact bkHybridConfig_of_notMem ω ω' (Set.notMem_empty j)

private lemma bkHybridConfig_univ {ι : Type*} (ω ω' : ι → Bool) :
    bkHybridConfig Set.univ ω ω' = ω' := by ext j; exact bkHybridConfig_of_mem ω ω' (Set.mem_univ j)

private def bkSplitEvent {ι : Type*} (A B : Set (ι → Bool)) (S : Set ι) :
    Set ((ι → Bool) × (ι → Bool)) :=
  {z | ∃ K L : Set ι, K ⊆ openCoords z.1 ∧ L ⊆ openCoords (bkHybridConfig S z.1 z.2) ∧
    K ∩ L ⊆ S ∧ indicatorConfig K ∈ A ∧ indicatorConfig L ∈ B}

private lemma bkSplitEvent_empty {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bkSplitEvent A B ∅ = disjointOccur A B ×ˢ Set.univ := by
  ext ⟨ω, ω'⟩
  simp only [bkSplitEvent, bkHybridConfig_empty, Set.subset_empty_iff,
    ← Set.disjoint_iff_inter_eq_empty, Set.mem_prod, Set.mem_univ, and_true,
    mem_disjointOccur_iff_of_isUpperSet hA hB, Set.mem_ofPred_eq]

private lemma bkSplitEvent_univ {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bkSplitEvent A B Set.univ = A ×ˢ B := by
  ext ⟨ω, ω'⟩
  simp only [bkSplitEvent, bkHybridConfig_univ, Set.subset_univ, true_and, Set.mem_prod,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨K, L, hK, hL, hKA, hLB⟩ ↦
      ⟨hA (indicatorConfig_le_iff_subset_openCoords.mpr hK) hKA,
        hB (indicatorConfig_le_iff_subset_openCoords.mpr hL) hLB⟩,
    fun ⟨hωA, hω'B⟩ ↦ ⟨openCoords ω, openCoords ω', Set.Subset.rfl, Set.Subset.rfl,
      by simpa using hωA, by simpa using hω'B⟩⟩

private lemma bk_pointwise_step {ι : Type*} {A B : Set (ι → Bool)} {S : Set ι} {i₀ : ι}
    (hi₀ : i₀ ∉ S) (p₀ : unitInterval) (ω₀ ω'₀ : ι → Bool) :
    let U : Bool → Bool → ℝ := fun x y ↦
      (bkSplitEvent A B S).indicator 1 (setCoord ω₀ i₀ x, setCoord ω'₀ i₀ y)
    let V : Bool → Bool → ℝ := fun x y ↦
      (bkSplitEvent A B (insert i₀ S)).indicator 1 (setCoord ω₀ i₀ x, setCoord ω'₀ i₀ y)
    (1 - (p₀ : ℝ)) ^ 2 * U false false +
        (p₀ : ℝ) * (1 - (p₀ : ℝ)) * (U false true + U true false) +
        (p₀ : ℝ) ^ 2 * U true true ≤
      (1 - (p₀ : ℝ)) ^ 2 * V false false +
        (p₀ : ℝ) * (1 - (p₀ : ℝ)) * (V false true + V true false) +
        (p₀ : ℝ) ^ 2 * V true true := by
  classical
  intro U V
  have hhyb_S : ∀ (x y : Bool) (j : ι),
      bkHybridConfig S (setCoord ω₀ i₀ x) (setCoord ω'₀ i₀ y) j =
        if j = i₀ then x else bkHybridConfig S ω₀ ω'₀ j := fun x y j ↦ by
    by_cases hji : j = i₀
    · subst hji; rw [bkHybridConfig_of_notMem _ _ hi₀, setCoord_same]; simp
    · by_cases hjS : j ∈ S <;> simp [bkHybridConfig, hji, hjS, setCoord_of_ne _ _ hji]
  have hhyb_S' : ∀ (x y : Bool) (j : ι),
      bkHybridConfig (insert i₀ S) (setCoord ω₀ i₀ x) (setCoord ω'₀ i₀ y) j =
        if j = i₀ then y else bkHybridConfig S ω₀ ω'₀ j := fun x y j ↦ by
    by_cases hji : j = i₀
    · subst hji; rw [bkHybridConfig_of_mem _ _ (Set.mem_insert _ _), setCoord_same]; simp
    · by_cases hjS : j ∈ S <;> simp [bkHybridConfig, hji, hjS, setCoord_of_ne _ _ hji]
  have h00_iff : (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ false) ∈ bkSplitEvent A B S ↔
      (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ false) ∈ bkSplitEvent A B (insert i₀ S) := by
    refine ⟨fun ⟨K, L, hK, hL, hKL, hKA, hLB⟩ ↦ ⟨K, L, hK, fun j hj ↦ ?_,
        hKL.trans (Set.subset_insert i₀ S), hKA, hLB⟩,
      fun ⟨K, L, hK, hL, hKL, hKA, hLB⟩ ↦ ⟨K, L, hK, fun j hj ↦ ?_, fun j hj ↦ ?_, hKA, hLB⟩⟩
    · have hj' := mem_openCoords.mp (hL hj); dsimp only at hj' ⊢
      rwa [mem_openCoords, hhyb_S', ← hhyb_S]
    · have hj' := mem_openCoords.mp (hL hj); dsimp only at hj' ⊢
      rwa [mem_openCoords, hhyb_S, ← hhyb_S']
    · rcases hKL hj with rfl | hjS
      · have hiK := mem_openCoords.mp (hK hj.1); simp at hiK
      · exact hjS
  have h11_imp : (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ true) ∈ bkSplitEvent A B S →
      (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ true) ∈ bkSplitEvent A B (insert i₀ S) := by
    rintro ⟨K, L, hK, hL, hKL, hKA, hLB⟩
    refine ⟨K, L, hK, fun j hj ↦ ?_, hKL.trans (Set.subset_insert i₀ S), hKA, hLB⟩
    have hj' := mem_openCoords.mp (hL hj); dsimp only at hj' ⊢
    rwa [mem_openCoords, hhyb_S', ← hhyb_S]
  have h01_eq_00 : (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ true) ∈ bkSplitEvent A B S ↔
      (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ false) ∈ bkSplitEvent A B S := by
    refine ⟨fun ⟨K, L, hK, hL, hKL, hKA, hLB⟩ ↦ ⟨K, L, hK, fun j hj ↦ ?_, hKL, hKA, hLB⟩,
      fun ⟨K, L, hK, hL, hKL, hKA, hLB⟩ ↦ ⟨K, L, hK, fun j hj ↦ ?_, hKL, hKA, hLB⟩⟩ <;>
    · have hj' := mem_openCoords.mp (hL hj); dsimp only at hj' ⊢
      rw [hhyb_S] at hj'; rwa [mem_openCoords, hhyb_S]
  have hV_mono_x : ∀ y : Bool,
      (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ y) ∈ bkSplitEvent A B (insert i₀ S) →
      (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ y) ∈ bkSplitEvent A B (insert i₀ S) := by
    rintro y ⟨K, L, hK, hL, hKL, hKA, hLB⟩
    refine ⟨K, L, fun j hj ↦ Bool.le_iff_imp.mp
      (setCoord_mono_right ω₀ i₀ (Bool.false_le true) j) (hK hj), fun j hj ↦ ?_, hKL, hKA, hLB⟩
    have hj' := mem_openCoords.mp (hL hj); dsimp only at hj' ⊢
    rw [hhyb_S'] at hj'; rwa [mem_openCoords, hhyb_S']
  have hV_mono_y : ∀ x : Bool,
      (setCoord ω₀ i₀ x, setCoord ω'₀ i₀ false) ∈ bkSplitEvent A B (insert i₀ S) →
      (setCoord ω₀ i₀ x, setCoord ω'₀ i₀ true) ∈ bkSplitEvent A B (insert i₀ S) := by
    rintro x ⟨K, L, hK, hL, hKL, hKA, hLB⟩
    refine ⟨K, L, hK, fun j hj ↦ ?_, hKL, hKA, hLB⟩
    have hj' := mem_openCoords.mp (hL hj); dsimp only at hj' ⊢
    rw [hhyb_S'] at hj'; rw [mem_openCoords, hhyb_S']
    by_cases hji : j = i₀
    · simp [hji]
    · simp only [hji, ↓reduceIte] at hj' ⊢; exact hj'
  have h10_split : (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ false) ∈ bkSplitEvent A B S →
      (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ false) ∈ bkSplitEvent A B (insert i₀ S) ∨
        (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ true) ∈ bkSplitEvent A B (insert i₀ S) := by
    rintro ⟨K, L, hK, hL, hKL, hKA, hLB⟩
    by_cases hiL : i₀ ∈ L
    · have hiK : i₀ ∉ K := fun hiK ↦ hi₀ (hKL ⟨hiK, hiL⟩)
      right
      refine ⟨K, L, fun j hj ↦ ?_, fun j hj ↦ ?_, hKL.trans (Set.subset_insert i₀ S), hKA, hLB⟩
      · have hne : j ≠ i₀ := fun h ↦ hiK (h ▸ hj)
        have hj' := mem_openCoords.mp (hK hj); dsimp only at hj' ⊢
        rw [setCoord_of_ne _ _ hne] at hj'; rwa [mem_openCoords, setCoord_of_ne _ _ hne]
      · have hj' := mem_openCoords.mp (hL hj); dsimp only at hj' ⊢
        rwa [mem_openCoords, hhyb_S', ← hhyb_S]
    · left
      refine ⟨K, L, hK, fun j hj ↦ ?_, hKL.trans (Set.subset_insert i₀ S), hKA, hLB⟩
      have hne : j ≠ i₀ := fun h ↦ hiL (h ▸ hj)
      have hj' := mem_openCoords.mp (hL hj); dsimp only at hj' ⊢
      rw [hhyb_S] at hj'; rw [mem_openCoords, hhyb_S']
      simp only [hne, ↓reduceIte] at hj' ⊢; exact hj'
  have hU00 : U false false = V false false := by
    by_cases h : (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ false) ∈ bkSplitEvent A B S <;>
      [simp [U, V, h, h00_iff.mp h]; simp [U, V, h, mt h00_iff.mpr h]]
  have hU11 : U true true ≤ V true true := by
    by_cases h : (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ true) ∈ bkSplitEvent A B S
    · simp [U, V, h, h11_imp h]
    · rw [show U true true = 0 by simp [U, h]]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hcross : U false true + U true false ≤ V false true + V true false := by
    by_cases h01 : (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ true) ∈ bkSplitEvent A B S
    · have hv00 := h00_iff.mp (h01_eq_00.mp h01)
      have hle : U true false ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
      simp only [U, V, Set.indicator_of_mem h01, Set.indicator_of_mem (hV_mono_y false hv00),
        Set.indicator_of_mem (hV_mono_x false hv00), Pi.one_apply]
      linarith
    · by_cases h10 : (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ false) ∈ bkSplitEvent A B S
      · rcases h10_split h10 with hv10 | hv01
        · have hv01_nn : 0 ≤ V false true := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          simp only [U, V, Set.indicator_of_notMem h01, Set.indicator_of_mem h10,
            Set.indicator_of_mem hv10, Pi.one_apply]
          linarith
        · have hv10_nn : 0 ≤ V true false := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          simp only [U, V, Set.indicator_of_notMem h01, Set.indicator_of_mem h10,
            Set.indicator_of_mem hv01, Pi.one_apply]
          linarith
      · have hv01_nn : 0 ≤ V false true := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hv10_nn : 0 ≤ V true false := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        simp only [U, Set.indicator_of_notMem h01, Set.indicator_of_notMem h10]
        linarith
  have hp0 : 0 ≤ (p₀ : ℝ) := p₀.property.1
  have hp1 : 0 ≤ 1 - (p₀ : ℝ) := sub_nonneg.mpr p₀.property.2
  nlinarith [sq_nonneg (1 - (p₀ : ℝ)), sq_nonneg (p₀ : ℝ), mul_nonneg hp0 hp1]

private lemma integral_bernoulliProdMeasure_split_coord {ι : Type*} [Finite ι]
    (p : ι → unitInterval) (i₀ : ι) (f : (ι → Bool) → ℝ) :
    ∫ ω, f ω ∂bernoulliProdMeasure p =
      ∫ η : ({i₀}ᶜ : Set ι) → Bool,
        ((p i₀ : ℝ) *
            f (setCoord ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)) i₀ true) +
          (1 - (p i₀ : ℝ)) *
            f (setCoord ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)) i₀ false))
        ∂bernoulliProdMeasure (fun j : ({i₀}ᶜ : Set ι) ↦ p j) := by
  have hmap_symm : ((bernoulliProdMeasure (fun j : ({i₀} : Set ι) ↦ p j)).prod
      (bernoulliProdMeasure (fun j : ({i₀}ᶜ : Set ι) ↦ p j))).map
      (splitSetMeasurableEquiv {i₀}).symm = bernoulliProdMeasure p :=
    (measurePreserving_splitSetMeasurableEquiv p {i₀}).symm.map_eq
  rw [← hmap_symm,
    integral_map (splitSetMeasurableEquiv {i₀}).symm.measurable.aemeasurable
      Integrable.of_finite.aestronglyMeasurable,
    integral_prod_symm _ Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  classical
  let _ : Fintype ({i₀} : Set ι) := Fintype.ofFinite _
  let _ : Fintype (({i₀} : Set ι) → Bool) := Fintype.ofFinite _
  let gT : ({i₀} : Set ι) → Bool := fun _ ↦ true
  let gF : ({i₀} : Set ι) → Bool := fun _ ↦ false
  have huniv : (Finset.univ : Finset (({i₀} : Set ι) → Bool)) = {gT, gF} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hb : g ⟨i₀, Set.mem_singleton i₀⟩
    · right; ext x; rw [Subsingleton.elim x ⟨i₀, Set.mem_singleton i₀⟩, hb]
    · left; ext x; rw [Subsingleton.elim x ⟨i₀, Set.mem_singleton i₀⟩, hb]
  have hne : gT ≠ gF := fun h ↦ Bool.false_ne_true (congrFun h ⟨i₀, Set.mem_singleton i₀⟩).symm
  have h1 : (Finset.univ : Finset ({i₀} : Set ι)) = {⟨i₀, Set.mem_singleton i₀⟩} := by
    ext x; simp [Subsingleton.elim x ⟨i₀, Set.mem_singleton i₀⟩]
  have hcfg : ∀ b : Bool, (splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ b, η) =
      setCoord ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)) i₀ b := fun b ↦ by
    ext j; by_cases hji : j = i₀
    · subst hji; simp
    · rw [setCoord_of_ne _ _ hji, splitSetMeasurableEquiv_symm_apply_of_notMem _ _ (by simp [hji]),
        splitSetMeasurableEquiv_symm_apply_of_notMem _ _ (by simp [hji])]
  rw [integral_bernoulliProdMeasure_fintype, tsum_fintype, huniv, Finset.sum_pair hne, h1]
  simp only [Finset.prod_singleton, gT, gF, Bool.false_eq_true, ↓reduceIte]
  change (p i₀ : ℝ) * f ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ true, η)) +
      (1 - (p i₀ : ℝ)) * f ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)) = _
  rw [hcfg true, hcfg false]; simp only [setCoord_idem]

private lemma bk_measure_insert_step {ι : Type*} [Finite ι] (p : ι → unitInterval)
    (A B : Set (ι → Bool)) {S : Set ι} {i₀ : ι} (hi₀ : i₀ ∉ S) :
    ((bernoulliProdMeasure p).prod (bernoulliProdMeasure p)).real (bkSplitEvent A B S) ≤
      ((bernoulliProdMeasure p).prod (bernoulliProdMeasure p)).real
        (bkSplitEvent A B (insert i₀ S)) := by
  let μ := bernoulliProdMeasure p
  let μRest := bernoulliProdMeasure (fun j : ({i₀}ᶜ : Set ι) ↦ p j)
  let baseCfg : (({i₀}ᶜ : Set ι) → Bool) → (ι → Bool) :=
    fun η ↦ (splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)
  have hexpand : ∀ E : Set ((ι → Bool) × (ι → Bool)),
      (μ.prod μ).real E =
        ∫ z : (({i₀}ᶜ : Set ι) → Bool) × (({i₀}ᶜ : Set ι) → Bool),
          ((1 - (p i₀ : ℝ)) ^ 2 *
              E.indicator 1 (setCoord (baseCfg z.1) i₀ false, setCoord (baseCfg z.2) i₀ false) +
            (p i₀ : ℝ) * (1 - (p i₀ : ℝ)) *
              (E.indicator 1 (setCoord (baseCfg z.1) i₀ false, setCoord (baseCfg z.2) i₀ true) +
                E.indicator 1 (setCoord (baseCfg z.1) i₀ true, setCoord (baseCfg z.2) i₀ false)) +
            (p i₀ : ℝ) ^ 2 *
              E.indicator 1 (setCoord (baseCfg z.1) i₀ true, setCoord (baseCfg z.2) i₀ true))
          ∂μRest.prod μRest := by
    intro E
    rw [← integral_indicator_one (Set.Countable.measurableSet (Set.to_countable E)),
      integral_prod _ Integrable.of_finite]
    have hstep1 : ∀ ω : ι → Bool,
        ∫ ω', E.indicator (1 : ((ι → Bool) × (ι → Bool)) → ℝ) (ω, ω') ∂μ =
          ∫ η', ((p i₀ : ℝ) * E.indicator 1 (ω, setCoord (baseCfg η') i₀ true) +
            (1 - (p i₀ : ℝ)) * E.indicator 1 (ω, setCoord (baseCfg η') i₀ false)) ∂μRest :=
      fun ω ↦ integral_bernoulliProdMeasure_split_coord p i₀ (fun ω' ↦ E.indicator 1 (ω, ω'))
    simp_rw [hstep1]
    rw [integral_bernoulliProdMeasure_split_coord p i₀]
    refine (integral_congr_ae (ae_of_all _ fun η ↦ ?_)).trans
      (integral_prod _ Integrable.of_finite).symm
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add Integrable.of_finite Integrable.of_finite]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hexpand (bkSplitEvent A B S), hexpand (bkSplitEvent A B (insert i₀ S))]
  exact integral_mono Integrable.of_finite Integrable.of_finite fun z ↦
    bk_pointwise_step hi₀ (p i₀) (baseCfg z.1) (baseCfg z.2)

/-- **Van den Berg–Kesten (BK) inequality** (`ℝ`-valued): over a finite index set $\iota$, for any
parameter profile $p : \iota \to [0, 1]$ and any two increasing events $A, B \subseteq
(\iota \to \mathrm{Bool})$,
$\mathbb{P}_p(A \mathbin{\square} B) \le \mathbb{P}_p(A)\,\mathbb{P}_p(B)$. -/
theorem bernoulliProdMeasure_real_disjointOccur_le {ι : Type*} [Finite ι]
    (p : ι → unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (bernoulliProdMeasure p).real (disjointOccur A B) ≤
      (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real B := by
  cases nonempty_fintype ι
  classical
  let μ := bernoulliProdMeasure p
  have hfinset : ∀ T : Finset ι,
      (μ.prod μ).real (bkSplitEvent A B ∅) ≤ (μ.prod μ).real (bkSplitEvent A B (T : Set ι)) := by
    intro T
    induction T using Finset.induction with
    | empty => rw [Finset.coe_empty]
    | insert i₀ s hi₀ ih =>
      rw [Finset.coe_insert]
      exact ih.trans (bk_measure_insert_step p A B (by simpa using hi₀))
  have hall := hfinset Finset.univ
  rw [Finset.coe_univ, bkSplitEvent_empty hA hB, bkSplitEvent_univ hA hB,
    measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one] at hall
  exact hall

/-- **Van den Berg–Kesten (BK) inequality** (`ℝ≥0∞`-valued) for increasing events over a finite
index set. -/
theorem bernoulliProdMeasure_disjointOccur_le {ι : Type*} [Finite ι]
    (p : ι → unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bernoulliProdMeasure p (disjointOccur A B) ≤
      bernoulliProdMeasure p A * bernoulliProdMeasure p B := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact bernoulliProdMeasure_real_disjointOccur_le p hA hB

/-- Homogeneous `ℝ`-valued van den Berg–Kesten inequality on a finite index set. -/
theorem bernoulliHomMeasure_real_disjointOccur_le {ι : Type*} [Finite ι]
    (p : unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (bernoulliHomMeasure ι p).real (disjointOccur A B) ≤
      (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B := by
  rw [bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_disjointOccur_le (fun _ ↦ p) hA hB

/-- Homogeneous `ℝ≥0∞`-valued van den Berg–Kesten inequality on a finite index set. -/
theorem bernoulliHomMeasure_disjointOccur_le {ι : Type*} [Finite ι]
    (p : unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bernoulliHomMeasure ι p (disjointOccur A B) ≤
      bernoulliHomMeasure ι p A * bernoulliHomMeasure ι p B := by
  rw [bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_disjointOccur_le (fun _ ↦ p) hA hB

/-- **Ternary van den Berg–Kesten inequality** (`ℝ`-valued): for increasing events $A, B, C$ over a
finite index set $\iota$, $\mathbb{P}_p((A \mathbin{\square} B) \mathbin{\square} C) \le
\mathbb{P}_p(A)\,\mathbb{P}_p(B)\,\mathbb{P}_p(C)$. -/
theorem bernoulliProdMeasure_real_disjointOccur_three_le {ι : Type*} [Finite ι]
    (p : ι → unitInterval) {A B C : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C) :
    (bernoulliProdMeasure p).real (disjointOccur (disjointOccur A B) C) ≤
      (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real B *
        (bernoulliProdMeasure p).real C :=
  (bernoulliProdMeasure_real_disjointOccur_le p (hA.disjointOccur hB) hC).trans
    (mul_le_mul_of_nonneg_right (bernoulliProdMeasure_real_disjointOccur_le p hA hB)
      measureReal_nonneg)

/-- Homogeneous ternary `ℝ`-valued van den Berg–Kesten inequality on a finite index set. -/
theorem bernoulliHomMeasure_real_disjointOccur_three_le {ι : Type*} [Finite ι]
    (p : unitInterval) {A B C : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C) :
    (bernoulliHomMeasure ι p).real (disjointOccur (disjointOccur A B) C) ≤
      (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B *
        (bernoulliHomMeasure ι p).real C := by
  rw [bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_disjointOccur_three_le (fun _ ↦ p) hA hB hC

/-- **$m$-fold van den Berg–Kesten inequality** (`ℝ`-valued): for every $m \in \mathbb{N}$ and any
family $A : \mathrm{Fin}\;m \to \mathrm{Set}(\iota \to \mathrm{Bool})$ of increasing events over a
finite index set $\iota$,
$\mathbb{P}_p(A_0 \mathbin{\square} \cdots \mathbin{\square} A_{m-1}) \le
\prod_{r : \mathrm{Fin}\;m} \mathbb{P}_p(A_r)$. -/
theorem bernoulliProdMeasure_real_disjointOccurFin_le {ι : Type*} [Finite ι]
    (p : ι → unitInterval) :
    ∀ {m : ℕ} {A : Fin m → Set (ι → Bool)}, (∀ r, IsUpperSet (A r)) →
      (bernoulliProdMeasure p).real (disjointOccurFin m A) ≤
        ∏ r : Fin m, (bernoulliProdMeasure p).real (A r)
  | 0, _, _ => by simp
  | m + 1, A, hA => by
    rw [disjointOccurFin_succ, Fin.prod_univ_castSucc]
    exact (bernoulliProdMeasure_real_disjointOccur_le p
      (IsUpperSet.disjointOccurFin fun r ↦ hA r.castSucc) (hA (Fin.last m))).trans
      (mul_le_mul_of_nonneg_right
        (bernoulliProdMeasure_real_disjointOccurFin_le p fun r ↦ hA r.castSucc) measureReal_nonneg)

/-- **$(m + 1)$-fold van den Berg–Kesten inequality** (`ℝ`-valued) for nonempty finite families
$A : \mathrm{Fin}\;(m + 1) \to \mathrm{Set}(\iota \to \mathrm{Bool})$ of increasing events. -/
theorem bernoulliProdMeasure_real_disjointOccurFin_succ_le {ι : Type*} [Finite ι]
    (p : ι → unitInterval) {m : ℕ} {A : Fin (m + 1) → Set (ι → Bool)}
    (hA : ∀ r, IsUpperSet (A r)) :
    (bernoulliProdMeasure p).real (disjointOccurFin (m + 1) A) ≤
      ∏ r : Fin (m + 1), (bernoulliProdMeasure p).real (A r) :=
  bernoulliProdMeasure_real_disjointOccurFin_le p hA

/-- **$m$-fold van den Berg–Kesten inequality** (`ℝ≥0∞`-valued) over a finite index set. -/
theorem bernoulliProdMeasure_disjointOccurFin_le {ι : Type*} [Finite ι]
    (p : ι → unitInterval) {m : ℕ} {A : Fin m → Set (ι → Bool)} (hA : ∀ r, IsUpperSet (A r)) :
    bernoulliProdMeasure p (disjointOccurFin m A) ≤
      ∏ r : Fin m, bernoulliProdMeasure p (A r) := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun r _ ↦ measure_ne_top _ _), ENNReal.toReal_prod]
  exact bernoulliProdMeasure_real_disjointOccurFin_le p hA

/-- Homogeneous $m$-fold `ℝ`-valued van den Berg–Kesten inequality over a finite index set. -/
theorem bernoulliHomMeasure_real_disjointOccurFin_le {ι : Type*} [Finite ι]
    (p : unitInterval) {m : ℕ} {A : Fin m → Set (ι → Bool)} (hA : ∀ r, IsUpperSet (A r)) :
    (bernoulliHomMeasure ι p).real (disjointOccurFin m A) ≤
      ∏ r : Fin m, (bernoulliHomMeasure ι p).real (A r) := by
  rw [bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_disjointOccurFin_le (fun _ ↦ p) hA

end VanDenBergKesten

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → Bool` -/

section NonVacuityWitnesses

/-- Positive non-vacuity witness on `Fin 2 → Bool`: for the increasing event $A = \{\omega \mid
\omega_0 \lor \omega_1\}$ at uniform density $p = 1/2$, $A \mathbin{\square} A =
\{(1, 1)\} \subsetneq A \cap A = A$ is nonempty and satisfies the BK inequality with strict
inequality $1/4 < (3/4)^2 = 9/16$. -/
theorem exists_nontrivial_strict_bk_witness :
    ∃ (p : Fin 2 → unitInterval) (A B : Set (Fin 2 → Bool)),
      IsUpperSet A ∧ IsUpperSet B ∧ (disjointOccur A B).Nonempty ∧ disjointOccur A B ⊂ A ∩ B ∧
      (bernoulliProdMeasure p).real (disjointOccur A B) <
        (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real B := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true ∨ ω 1 = true}
  have hA : IsUpperSet A := by
    rintro ω ω' hle (h0 | h1)
    · exact Or.inl (Bool.eq_true_of_true_le (h0 ▸ hle 0))
    · exact Or.inr (Bool.eq_true_of_true_le (h1 ▸ hle 1))
  have hAA_box : disjointOccur A A = {![true, true]} := by
    ext ω
    rw [mem_disjointOccur_iff_of_isUpperSet hA hA, Set.mem_singleton_iff]
    refine ⟨?_, fun hω ↦ ?_⟩
    · rintro ⟨K, L, hKω, hLω, hKL, hKA, hLA⟩
      obtain ⟨i, hiK⟩ : ∃ i : Fin 2, i ∈ K :=
        hKA.elim (fun h0 ↦ ⟨0, indicatorConfig_apply_eq_true.mp h0⟩)
          (fun h1 ↦ ⟨1, indicatorConfig_apply_eq_true.mp h1⟩)
      obtain ⟨j, hjL⟩ : ∃ j : Fin 2, j ∈ L :=
        hLA.elim (fun h0 ↦ ⟨0, indicatorConfig_apply_eq_true.mp h0⟩)
          (fun h1 ↦ ⟨1, indicatorConfig_apply_eq_true.mp h1⟩)
      have hij : i ≠ j := fun h ↦ Set.disjoint_left.mp hKL hiK (h ▸ hjL)
      have hall : ∀ r : Fin 2, ω r = true := fun r ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases r
        exacts [absurd rfl hij, absurd rfl hij, hKω hiK, hLω hjL, hLω hjL, hKω hiK,
          absurd rfl hij, absurd rfl hij]
      exact funext fun r ↦ by fin_cases r; exacts [hall 0, hall 1]
    · subst hω
      refine ⟨{0}, {1}, fun _ hi ↦ ?_, fun _ hi ↦ ?_, by simp, Or.inl (by simp), Or.inr (by simp)⟩
      · rw [Set.mem_singleton_iff.mp hi]; rfl
      · rw [Set.mem_singleton_iff.mp hi]; rfl
  have hssub : disjointOccur A A ⊂ A ∩ A := by
    rw [hAA_box, Set.inter_self]
    refine ⟨Set.singleton_subset_iff.mpr (Or.inl rfl), fun hsub ↦ ?_⟩
    have htf : ![true, false] ∈ A := Or.inl rfl
    have h1 := congrFun (Set.mem_singleton_iff.mp (hsub htf)) 1
    simp at h1
  have hprob_box : (bernoulliProdMeasure p).real (disjointOccur A A) = 1 / 4 := by
    rw [hAA_box, bernoulliProdMeasure_real_singleton, Fin.prod_univ_two]
    norm_num [p, half]
  have hA_compl : Aᶜ = {![false, false]} := by
    ext ω; rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hnot ↦ funext fun i ↦ by
      fin_cases i
      exacts [Bool.eq_false_iff.mpr fun h0 ↦ hnot (Or.inl h0),
        Bool.eq_false_iff.mpr fun h1 ↦ hnot (Or.inr h1)], fun hω hmem ↦ ?_⟩
    subst hω; rcases hmem with h0 | h1 <;> [simp at h0; simp at h1]
  have hprob_A : (bernoulliProdMeasure p).real A = 3 / 4 := by
    have hmA : MeasurableSet A := Set.Countable.measurableSet (Set.to_countable A)
    have hc : (bernoulliProdMeasure p).real Aᶜ = 1 / 4 := by
      rw [hA_compl, bernoulliProdMeasure_real_singleton, Fin.prod_univ_two]
      norm_num [p, half]
    rw [probReal_compl_eq_one_sub hmA] at hc
    linarith
  refine ⟨p, A, A, hA, hA, ?_, hssub, ?_⟩
  · rw [hAA_box]; exact Set.singleton_nonempty _
  · rw [hprob_box, hprob_A]; norm_num

/-- **Failure of associativity of `disjointOccur` without upward-closure**: on `Fin 2 → Bool`,
explicit non-monotone events $A, B, C$ satisfy
$(A \mathbin{\square} B) \mathbin{\square} C \ne A \mathbin{\square} (B \mathbin{\square} C)$
(taking $A = \{(0, 0), (1, 0), (1, 1)\}$, $B = \{(0, 0), (0, 1), (1, 0)\}$, and
$C = \{(0, 0), (0, 1)\}$ yields $(0, 0) \in (A \mathbin{\square} B) \mathbin{\square} C$ whereas
$(0, 0) \notin A \mathbin{\square} (B \mathbin{\square} C)$). -/
theorem exists_nontrivial_disjointOccur_not_assoc :
    ∃ A B C : Set (Fin 2 → Bool),
      disjointOccur (disjointOccur A B) C ≠ disjointOccur A (disjointOccur B C) := by
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true ∨ ω 1 = false}
  let B : Set (Fin 2 → Bool) := {ω | ω 0 = false ∨ ω 1 = false}
  let C : Set (Fin 2 → Bool) := {ω | ω 0 = false}
  refine ⟨A, B, C, fun heq ↦ ?_⟩
  let ω₀ : Fin 2 → Bool := ![false, false]
  have hLHS : ω₀ ∈ disjointOccur (disjointOccur A B) C := by
    refine ⟨{1}, {0}, by simp, fun η hη ↦ ?_, fun η hη ↦ hη 0 (Set.mem_singleton 0)⟩
    have hη1 : η 1 = false := hη 1 (Set.mem_singleton 1)
    cases hη0 : η 0
    · exact ⟨{1}, {0}, by simp,
        fun ξ hξ ↦ Or.inr ((hξ 1 (Set.mem_singleton 1)).trans hη1),
        fun ξ hξ ↦ Or.inl ((hξ 0 (Set.mem_singleton 0)).trans hη0)⟩
    · exact ⟨{0}, {1}, by simp,
        fun ξ hξ ↦ Or.inl ((hξ 0 (Set.mem_singleton 0)).trans hη0),
        fun ξ hξ ↦ Or.inr ((hξ 1 (Set.mem_singleton 1)).trans hη1)⟩
  have hRHS : ω₀ ∉ disjointOccur A (disjointOccur B C) := by
    rintro ⟨L, K, hLK, hLA, hKBC⟩
    have h0K : (0 : Fin 2) ∈ K := by
      by_contra h0K
      obtain ⟨_, M, _, _, hMC⟩ := hKBC (a := ![true, false]) fun i hi ↦ by
        fin_cases i; exacts [absurd hi h0K, rfl]
      exact Bool.true_eq_false_eq_False (hMC (self_mem_cylinderFiber _ M))
    have h1K : (1 : Fin 2) ∈ K := by
      by_contra h1K
      obtain ⟨N, M, hNM, hNB, hMC⟩ := hKBC (a := ![false, true]) fun i hi ↦ by
        fin_cases i; exacts [rfl, absurd hi h1K]
      have h0M : (0 : Fin 2) ∈ M := by
        by_contra h0M
        have hfalse : ![true, true] 0 = false := hMC fun i hi ↦ by
          fin_cases i; exacts [absurd hi h0M, rfl]
        simp at hfalse
      have h0N : (0 : Fin 2) ∉ N := Set.disjoint_right.mp hNM h0M
      rcases hNB (a := ![true, true]) (fun i hi ↦ by fin_cases i; exacts [absurd hi h0N, rfl])
        with h0 | h1 <;> [simp at h0; simp at h1]
    have hmemL : ![false, true] ∈ cylinderFiber ω₀ L := fun i hiL ↦ by
      fin_cases i
      · exact (Set.disjoint_left.mp hLK hiL h0K).elim
      · exact (Set.disjoint_left.mp hLK hiL h1K).elim
    rcases hLA hmemL with h0 | h1 <;> [simp at h0; simp at h1]
  exact hRHS (heq ▸ hLHS)

/-- Sharpness witness on `Fin 2 → Bool`: ordinary intersection $A \cap B$ of increasing events can
strictly exceed $\mathbb{P}_p(A)\,\mathbb{P}_p(B)$, showing that `disjointOccur` cannot be replaced
by `∩` in the van den Berg–Kesten inequality. -/
theorem exists_nontrivial_inter_gt_mul_of_isUpperSet :
    ∃ (p : Fin 2 → unitInterval) (A B : Set (Fin 2 → Bool)),
      IsUpperSet A ∧ IsUpperSet B ∧
      (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real B <
        (bernoulliProdMeasure p).real (A ∩ B) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true}
  have hA : IsUpperSet A := fun _ _ hle h0 ↦ Bool.eq_true_of_true_le (h0 ▸ hle 0)
  have hprob : (bernoulliProdMeasure p).real A = 1 / 2 := by simp [A, p, half]
  refine ⟨p, A, A, hA, hA, ?_⟩
  rw [Set.inter_self, hprob]
  norm_num

end NonVacuityWitnesses

end ProbabilityTheory
