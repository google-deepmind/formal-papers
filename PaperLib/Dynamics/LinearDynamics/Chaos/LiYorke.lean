module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Perfect

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Li--Yorke Chaos Criteria, Irregular Vectors, and Dense Scrambled Sets

This module develops the Baire-category and Fr\'echet-space theory of Li--Yorke chaos for
continuous linear operators $T : X \to_L[\mathbb{K}] X$, following Bernardes, Bonilla, M\"uller,
and Peris (2015):

- Null-orbit sets (`Dynamics.nullOrbitSet`), semi-irregular vectors
  (`Dynamics.IsSemiIrregularVector`), irregular vectors (`Dynamics.IsIrregularVector`), densely
  Li--Yorke chaotic operators (`Dynamics.IsDenselyLiYorkeChaotic`), and generically Li--Yorke
  chaotic operators (`Dynamics.IsGenericallyLiYorkeChaotic`).
- Residuality of dense null-orbit sets and unbounded-orbit residual sets for continuous linear
  sequences (`Dynamics.isGδ_nullOrbitSet`, `Dynamics.residual_nullOrbitSet`,
  `Dynamics.isGδ_setOf_tendsto_subseq_zero`, `Dynamics.residual_setOf_tendsto_subseq_zero`,
  `Dynamics.residual_setOf_not_bddAbove_of_unbounded`).
- The three-way equivalence between Li--Yorke chaos, existence of a semi-irregular vector, and
  existence of an irregular vector on Fr\'echet spaces (`Dynamics.isLiYorkeChaotic_tfae`).
- The Dense Li--Yorke Chaos Criterion giving a residual set of irregular vectors
  (`Dynamics.residual_isIrregularVector_of_exists`), together with a Baire--Mycielski
  construction for dense uncountable scrambled sets
  (`Dynamics.exists_dense_uncountable_pairwise_of_isMeagre`,
  `Dynamics.IsDenselyLiYorkeChaotic.of_residual_isIrregularVector`) and the null-orbit identity
  for generically Li--Yorke chaotic operators
  (`Dynamics.IsGenericallyLiYorkeChaotic.nullOrbitSet_eq_univ`).
- Concrete positive and negative realizations on $\mathbb{R}^{\mathbb{N}}$ and $\mathbb{R}$.

## Main declarations

- `Dynamics.nullOrbitSet`, `Dynamics.IsSemiIrregularVector`, `Dynamics.IsIrregularVector`,
  `Dynamics.IsDenselyLiYorkeChaotic`, `Dynamics.IsGenericallyLiYorkeChaotic`.
- `Dynamics.isGδ_nullOrbitSet`, `Dynamics.residual_nullOrbitSet`,
  `Dynamics.isGδ_setOf_tendsto_subseq_zero`, `Dynamics.residual_setOf_tendsto_subseq_zero`,
  `Dynamics.residual_setOf_not_bddAbove_of_unbounded`.
- `Dynamics.isLiYorkeChaotic_tfae`, `Dynamics.residual_isIrregularVector_of_exists`.
- `Dynamics.exists_dense_uncountable_pairwise_of_isMeagre`,
  `Dynamics.IsDenselyLiYorkeChaotic.of_residual_isIrregularVector`,
  `Dynamics.IsGenericallyLiYorkeChaotic.nullOrbitSet_eq_univ`.

## References

* Nilson C. Bernardes, Fernanda M. Vasconcellos, *Li-Yorke Chaotic Weighted Composition
  Operators*, arXiv:2407.19091 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Set Topology
open scoped Pointwise

section NullOrbitDefs

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- The null-orbit set $\mathrm{NS}(T)$ of a continuous linear operator
$T : X \to_L[\mathbb{K}] X$, consisting of all vectors $x \in X$ whose forward orbit
$(T^n x)_{n \in \mathbb{N}}$ has a subsequence converging to $0$. -/
@[expose] def nullOrbitSet (T : X →L[𝕜] X) : Set X :=
  {x : X | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦ (T ^ φ k) x) atTop (nhds 0)}

/-- Definitional equality for `Dynamics.nullOrbitSet`. -/
lemma nullOrbitSet_def (T : X →L[𝕜] X) :
    nullOrbitSet T =
      {x : X | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦ (T ^ φ k) x) atTop (nhds 0)} :=
  rfl

/-- Membership characterization for `Dynamics.nullOrbitSet`. -/
lemma mem_nullOrbitSet_iff {T : X →L[𝕜] X} {x : X} :
    x ∈ nullOrbitSet T ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦ (T ^ φ k) x) atTop (nhds 0) :=
  Iff.rfl

/-- Zero always belongs to `Dynamics.nullOrbitSet T`. -/
lemma zero_mem_nullOrbitSet (T : X →L[𝕜] X) : (0 : X) ∈ nullOrbitSet T :=
  ⟨id, strictMono_id, by simpa using tendsto_const_nhds⟩

/-- Any vector whose full forward orbit converges to $0$ belongs to `Dynamics.nullOrbitSet T`. -/
lemma mem_nullOrbitSet_of_tendsto_zero {T : X →L[𝕜] X} {x : X}
    (hx : Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0)) : x ∈ nullOrbitSet T :=
  ⟨id, strictMono_id, hx⟩

/-- Scalar multiplication invariance of `Dynamics.nullOrbitSet T`. -/
lemma nullOrbitSet_smul_mem [ContinuousConstSMul 𝕜 X] (T : X →L[𝕜] X) (c : 𝕜) {x : X}
    (hx : x ∈ nullOrbitSet T) : c • x ∈ nullOrbitSet T := by
  obtain ⟨φ, hφ, hlim⟩ := mem_nullOrbitSet_iff.mp hx
  refine ⟨φ, hφ, ?_⟩
  simpa only [map_smul, smul_zero] using hlim.const_smul c

/-- A vector $x \in X$ is semi-irregular for $T : X \to_L[\mathbb{K}] X$ if
$(T^n x)_{n \in \mathbb{N}}$ has a subsequence converging to $0$ but does not itself converge to
$0$. -/
@[expose] def IsSemiIrregularVector (T : X →L[𝕜] X) (x : X) : Prop :=
  x ∈ nullOrbitSet T ∧ ¬ Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0)

/-- Definitional equality for `Dynamics.IsSemiIrregularVector`. -/
lemma isSemiIrregularVector_def (T : X →L[𝕜] X) (x : X) :
    IsSemiIrregularVector T x =
      (x ∈ nullOrbitSet T ∧ ¬ Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsSemiIrregularVector`. -/
lemma isSemiIrregularVector_iff {T : X →L[𝕜] X} {x : X} :
    IsSemiIrregularVector T x ↔
      x ∈ nullOrbitSet T ∧ ¬ Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0) :=
  Iff.rfl

/-- Every semi-irregular vector is nonzero. -/
lemma IsSemiIrregularVector.ne_zero {T : X →L[𝕜] X} {x : X} (hx : IsSemiIrregularVector T x) :
    x ≠ 0 := by
  rintro rfl
  exact hx.2 (by simpa using tendsto_const_nhds)

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ is densely Li--Yorke chaotic if it
admits a dense uncountable scrambled set in $X$. -/
@[expose] def IsDenselyLiYorkeChaotic (T : X →L[𝕜] X) : Prop :=
  ∃ S : Set X, Dense S ∧ ¬ S.Countable ∧ S.Pairwise (IsLiYorkePair T)

/-- Definitional equality for `Dynamics.IsDenselyLiYorkeChaotic`. -/
lemma isDenselyLiYorkeChaotic_def (T : X →L[𝕜] X) :
    IsDenselyLiYorkeChaotic T =
      (∃ S : Set X, Dense S ∧ ¬ S.Countable ∧ S.Pairwise (IsLiYorkePair T)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsDenselyLiYorkeChaotic`. -/
lemma isDenselyLiYorkeChaotic_iff {T : X →L[𝕜] X} :
    IsDenselyLiYorkeChaotic T ↔
      ∃ S : Set X, Dense S ∧ ¬ S.Countable ∧ S.Pairwise (IsLiYorkePair T) :=
  Iff.rfl

/-- Every densely Li--Yorke chaotic operator is Li--Yorke chaotic. -/
lemma IsDenselyLiYorkeChaotic.isLiYorkeChaotic {T : X →L[𝕜] X}
    (h : IsDenselyLiYorkeChaotic T) : IsLiYorkeChaotic T :=
  let ⟨S, _, hunc, hpair⟩ := h
  ⟨S, hunc, hpair⟩

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ is generically Li--Yorke chaotic if it
admits a residual uncountable scrambled set in $X$. -/
@[expose] def IsGenericallyLiYorkeChaotic (T : X →L[𝕜] X) : Prop :=
  ∃ S : Set X, S ∈ residual X ∧ ¬ S.Countable ∧ S.Pairwise (IsLiYorkePair T)

/-- Definitional equality for `Dynamics.IsGenericallyLiYorkeChaotic`. -/
lemma isGenericallyLiYorkeChaotic_def (T : X →L[𝕜] X) :
    IsGenericallyLiYorkeChaotic T =
      (∃ S : Set X, S ∈ residual X ∧ ¬ S.Countable ∧ S.Pairwise (IsLiYorkePair T)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsGenericallyLiYorkeChaotic`. -/
lemma isGenericallyLiYorkeChaotic_iff {T : X →L[𝕜] X} :
    IsGenericallyLiYorkeChaotic T ↔
      ∃ S : Set X, S ∈ residual X ∧ ¬ S.Countable ∧ S.Pairwise (IsLiYorkePair T) :=
  Iff.rfl

/-- On a Baire space, every generically Li--Yorke chaotic operator is densely Li--Yorke chaotic. -/
lemma IsGenericallyLiYorkeChaotic.isDenselyLiYorkeChaotic [BaireSpace X] {T : X →L[𝕜] X}
    (h : IsGenericallyLiYorkeChaotic T) : IsDenselyLiYorkeChaotic T :=
  let ⟨S, hres, hunc, hpair⟩ := h
  ⟨S, dense_of_mem_residual hres, hunc, hpair⟩

/-- Every generically Li--Yorke chaotic operator is Li--Yorke chaotic. -/
lemma IsGenericallyLiYorkeChaotic.isLiYorkeChaotic {T : X →L[𝕜] X}
    (h : IsGenericallyLiYorkeChaotic T) : IsLiYorkeChaotic T :=
  let ⟨S, _, hunc, hpair⟩ := h
  ⟨S, hunc, hpair⟩

end NullOrbitDefs

section IrregularDefs

variable {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- A vector $x \in X$ is irregular for $T : X \to_L[\mathbb{K}] X$ if $(T^n x)_{n \in \mathbb{N}}$
has a subsequence converging to $0$ and is von Neumann unbounded in $X$. -/
@[expose] def IsIrregularVector (T : X →L[𝕜] X) (x : X) : Prop :=
  x ∈ nullOrbitSet T ∧ ¬ Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x)

/-- Definitional equality for `Dynamics.IsIrregularVector`. -/
lemma isIrregularVector_def (T : X →L[𝕜] X) (x : X) :
    IsIrregularVector T x =
      (x ∈ nullOrbitSet T ∧ ¬ Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsIrregularVector`. -/
lemma isIrregularVector_iff {T : X →L[𝕜] X} {x : X} :
    IsIrregularVector T x ↔
      x ∈ nullOrbitSet T ∧ ¬ Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) :=
  Iff.rfl

/-- Every irregular vector is nonzero. -/
lemma IsIrregularVector.ne_zero {T : X →L[𝕜] X} {x : X} (hx : IsIrregularVector T x) :
    x ≠ 0 := by
  rintro rfl
  refine hx.2 fun V hV ↦ Filter.Eventually.of_forall fun a x ha ↦ ?_
  rcases ha with ⟨n, rfl⟩
  dsimp only
  rw [map_zero]
  exact ⟨0, mem_of_mem_nhds hV, smul_zero a⟩

end IrregularDefs

section ScalarUncountable

/-- Any scalar field satisfying `[RCLike 𝕜]` is uncountable. -/
theorem uncountable_of_rcLike (𝕜 : Type*) [RCLike 𝕜] : Uncountable 𝕜 := by
  rw [← Set.not_countable_univ_iff]
  intro hcnt
  have hreal : (Set.univ : Set ℝ).Countable := by
    simpa [Set.preimage_range] using
      hcnt.preimage (RCLike.ofReal_injective : Function.Injective ((↑) : ℝ → 𝕜))
  exact Cardinal.not_countable_real hreal

end ScalarUncountable

section FirstCountableCharacterization

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- In a first-countable space, a vector $x$ belongs to `nullOrbitSet T` if and only if $(T^n x)$
frequently enters every neighborhood of $0$. -/
theorem mem_nullOrbitSet_iff_frequently [FirstCountableTopology X] (T : X →L[𝕜] X) (x : X) :
    x ∈ nullOrbitSet T ↔ ∀ V ∈ nhds (0 : X), ∃ᶠ n : ℕ in atTop, (T ^ n) x ∈ V := by
  constructor
  · rintro ⟨φ, hφ, hlim⟩ V hV
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim.eventually hV)
    let M := max K N
    have hle : M ≤ φ M := hφ.id_le M
    exact ⟨φ M, le_trans (le_max_right K N) hle, hK M (le_max_left K N)⟩
  · intro hfreq
    obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (nhds (0 : X))
    have hstep : ∀ (k : ℕ) (prev : ℕ), ∃ n : ℕ, prev < n ∧ (T ^ n) x ∈ B k := fun k prev ↦ by
      obtain ⟨n, hn1, hn2⟩ :=
        Filter.frequently_atTop.mp (hfreq (B k) (hB.mem k)) (prev + 1)
      exact ⟨n, by omega, hn2⟩
    choose next hnext_gt hnext_mem using hstep
    let φ : ℕ → ℕ := Nat.rec (next 0 0) fun k acc ↦ next (k + 1) acc
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (φ k)
    refine ⟨φ, hφ_strict, hB.toHasBasis.tendsto_right_iff.mpr fun k _ ↦ ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨k, fun j hj ↦ ?_⟩
    have hjmem : (T ^ φ j) x ∈ B j := by
      cases j with
      | zero => exact hnext_mem 0 0
      | succ m => exact hnext_mem (m + 1) (φ m)
    exact hB.antitone hj hjmem

/-- On a first-countable $T_1$ topological module, $x$ is a semi-irregular vector for $T$ if and
only if $(x, 0)$ is a Li--Yorke pair for $T$. -/
theorem isSemiIrregularVector_iff_isLiYorkePair_zero [T1Space X] [FirstCountableTopology X]
    (T : X →L[𝕜] X) (x : X) :
    IsSemiIrregularVector T x ↔ IsLiYorkePair T x 0 := by
  rw [isSemiIrregularVector_iff, mem_nullOrbitSet_iff_frequently, isLiYorkePair_iff_frequently]
  simp only [map_zero, sub_zero, and_congr_right_iff]
  intro _
  rw [Filter.tendsto_iff_forall_eventually_mem, not_forall]
  constructor
  · rintro ⟨U, hU⟩
    rw [not_imp] at hU
    exact ⟨U, hU.1, Filter.not_eventually.mp hU.2⟩
  · rintro ⟨U, hU, hfreq⟩
    exact ⟨U, fun hev ↦ hfreq ((hev hU).mono fun _ h hn ↦ hn h)⟩

private lemma nullOrbitSet_eq_iInter_countableBasis [FirstCountableTopology X] (T : X →L[𝕜] X) :
    ∃ B : ℕ → Set X, (∀ k, IsOpen (B k)) ∧
      nullOrbitSet T = ⋂ k : ℕ, ⋂ N : ℕ, ⋃ (n : ℕ) (_ : N ≤ n), ⇑(T ^ n) ⁻¹' B k := by
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (nhds (0 : X))
  have hmem0 : ∀ k, (0 : X) ∈ interior (U k) := fun k ↦
    mem_interior_iff_mem_nhds.mpr (hU.mem k)
  refine ⟨fun k ↦ interior (U k), fun _ ↦ isOpen_interior, ?_⟩
  ext x
  rw [mem_nullOrbitSet_iff_frequently, Set.mem_iInter]
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, exists_prop,
    Filter.frequently_atTop]
  constructor
  · intro h k N
    exact h (interior (U k)) (isOpen_interior.mem_nhds (hmem0 k)) N
  · intro h V hV N
    obtain ⟨k, _, hkV⟩ := hU.toHasBasis.mem_iff.mp hV
    obtain ⟨n, hnN, hnx⟩ := h k N
    exact ⟨n, hnN, hkV (interior_subset hnx)⟩

/-- On any first-countable topological module $X$, the null-orbit set $\mathrm{NS}(T)$ of any
continuous linear operator $T : X \to_L[\mathbb{K}] X$ is a $G_\delta$ subset of $X$. -/
theorem isGδ_nullOrbitSet [FirstCountableTopology X] (T : X →L[𝕜] X) :
    IsGδ (nullOrbitSet T) := by
  obtain ⟨B, hBo, hEq⟩ := nullOrbitSet_eq_iInter_countableBasis T
  rw [hEq]
  refine IsGδ.iInter fun k ↦ IsGδ.iInter_of_isOpen fun N ↦ ?_
  exact isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ (hBo k).preimage (T ^ n).continuous

/-- On any first-countable topological module $X$, if $\mathrm{NS}(T)$ is dense in $X$, then
$\mathrm{NS}(T)$ is residual in $X$ (Bernardes--Bonilla--M\"uller--Peris 2015, Proposition 3). -/
theorem residual_nullOrbitSet [FirstCountableTopology X] {T : X →L[𝕜] X}
    (h : Dense (nullOrbitSet T)) : nullOrbitSet T ∈ residual X :=
  residual_of_dense_Gδ (isGδ_nullOrbitSet T) h

end FirstCountableCharacterization

section ContinuousSequenceBaire

/-- For any sequence of continuous maps $F_n : Y \to Z$ into a first-countable space $Z$ with
$0 \in Z$, the set of points $y \in Y$ along which $(F_n(y))_{n \in \mathbb{N}}$ admits a
subsequence converging to $0$ is a $G_\delta$ subset of $Y$. -/
theorem isGδ_setOf_tendsto_subseq_zero {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Zero Z] [FirstCountableTopology Z] (F : ℕ → Y → Z) (hF : ∀ n : ℕ, Continuous (F n)) :
    IsGδ {y : Y | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦ F (φ k) y) atTop (nhds 0)} := by
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (nhds (0 : Z))
  have hmem0 : ∀ k, (0 : Z) ∈ interior (U k) := fun k ↦
    mem_interior_iff_mem_nhds.mpr (hU.mem k)
  have hEq : {y : Y | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k : ℕ ↦ F (φ k) y) atTop (nhds 0)} =
      ⋂ k : ℕ, ⋂ N : ℕ, ⋃ (n : ℕ) (_ : N ≤ n), F n ⁻¹' interior (U k) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    constructor
    · rintro ⟨φ, hφ, hlim⟩ k N
      obtain ⟨K, hK⟩ :=
        Filter.eventually_atTop.mp (hlim.eventually (isOpen_interior.mem_nhds (hmem0 k)))
      let M := max K N
      exact ⟨φ M, le_trans (le_max_right K N) (hφ.id_le M), hK M (le_max_left K N)⟩
    · intro h
      have hfreq : ∀ V ∈ nhds (0 : Z), ∃ᶠ n : ℕ in atTop, F n y ∈ V := by
        intro V hV
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨k, _, hkV⟩ := hU.toHasBasis.mem_iff.mp hV
        obtain ⟨n, hnN, hny⟩ := h k N
        exact ⟨n, hnN, hkV (interior_subset hny)⟩
      have hstep : ∀ (k : ℕ) (prev : ℕ), ∃ n : ℕ, prev < n ∧ F n y ∈ U k := fun k prev ↦ by
        obtain ⟨n, hn1, hn2⟩ :=
          Filter.frequently_atTop.mp (hfreq (U k) (hU.mem k)) (prev + 1)
        exact ⟨n, by omega, hn2⟩
      choose next hnext_gt hnext_mem using hstep
      let φ : ℕ → ℕ := Nat.rec (next 0 0) fun k acc ↦ next (k + 1) acc
      have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (φ k)
      refine ⟨φ, hφ_strict, hU.toHasBasis.tendsto_right_iff.mpr fun k _ ↦ ?_⟩
      rw [Filter.eventually_atTop]
      refine ⟨k, fun j hj ↦ ?_⟩
      have hjmem : F (φ j) y ∈ U j := by
        cases j with
        | zero => exact hnext_mem 0 0
        | succ m => exact hnext_mem (m + 1) (φ m)
      exact hU.antitone hj hjmem
  rw [hEq]
  refine IsGδ.iInter fun k ↦ IsGδ.iInter_of_isOpen fun N ↦ ?_
  exact isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ isOpen_interior.preimage (hF n)

/-- If the set of points $y \in Y$ along which $(F_n(y))_{n \in \mathbb{N}}$ admits a subsequence
converging to $0$ is dense in $Y$, then it is residual in $Y$. -/
theorem residual_setOf_tendsto_subseq_zero {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [Zero Z] [FirstCountableTopology Z] {F : ℕ → Y → Z}
    (hF : ∀ n : ℕ, Continuous (F n))
    (hdense : Dense
      {y : Y | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦ F (φ k) y) atTop (nhds 0)}) :
    {y : Y | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦ F (φ k) y) atTop (nhds 0)} ∈
      residual Y :=
  residual_of_dense_Gδ (isGδ_setOf_tendsto_subseq_zero F hF) hdense

/-- Banach--Steinhaus residuality for a pointwise-unbounded sequence of continuous linear maps
$F_n : Y \to_L[\mathbb{K}] Z$ on a seminormed space $Y$ over a nontrivially normed field: if
$(\|F_n y\|)$ is unbounded on the closed unit ball of $Y$, then
$\{y \in Y \mid (\|F_n y\|)_{n \in \mathbb{N}} \text{ is unbounded}\}$ is residual in $Y$. -/
theorem residual_setOf_not_bddAbove_of_unbounded {𝕜 Y Z : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] (F : ℕ → Y →L[𝕜] Z)
    (hunb : ∀ C : ℝ, ∃ n : ℕ, ∃ y : Y, ‖y‖ ≤ 1 ∧ C < ‖F n y‖) :
    {y : Y | ¬ BddAbove (Set.range fun n : ℕ ↦ ‖F n y‖)} ∈ residual Y := by
  have hEq : {y : Y | ¬ BddAbove (Set.range fun n : ℕ ↦ ‖F n y‖)} =
      ⋂ M : ℕ, ⋃ n : ℕ, {y : Y | (M : ℝ) < ‖F n y‖} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, bddAbove_def, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, not_exists, not_forall, not_le]
    constructor
    · intro h M
      exact h M
    · intro h r
      obtain ⟨M, hM⟩ := exists_nat_ge r
      obtain ⟨n, hn⟩ := h M
      exact ⟨n, hM.trans_lt hn⟩
  rw [hEq]
  refine countable_iInter_mem.mpr fun M ↦ residual_of_dense_open ?_ ?_
  · exact isOpen_iUnion fun n ↦ isOpen_lt continuous_const (F n).continuous.norm
  · rw [Metric.dense_iff]
    intro y₀ δ hδ
    by_contra! hdisj
    have hle : ∀ y ∈ Metric.ball y₀ δ, ∀ n : ℕ, ‖F n y‖ ≤ (M : ℝ) := by
      intro y hy n
      by_contra! hgt
      exact Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hy, Set.mem_iUnion.mpr ⟨n, hgt⟩⟩
    obtain ⟨c, hc0, hcδ⟩ := NormedField.exists_norm_lt 𝕜 hδ
    obtain ⟨n, y, hy1, hyC⟩ := hunb ((2 * (M : ℝ) + 1) / ‖c‖)
    have hcy_mem : y₀ + c • y ∈ Metric.ball y₀ δ := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul]
      calc ‖c‖ * ‖y‖ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hy1 (norm_nonneg c)
        _ = ‖c‖ := mul_one _
        _ < δ := hcδ
    have hy0_mem : y₀ ∈ Metric.ball y₀ δ := Metric.mem_ball_self hδ
    have hcy_le : ‖F n (c • y)‖ ≤ 2 * (M : ℝ) := by
      have heq : F n (c • y) = F n (y₀ + c • y) - F n y₀ := by
        rw [map_add, add_sub_cancel_left]
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith [hle _ hcy_mem n, hle _ hy0_mem n])
    rw [map_smul, norm_smul] at hcy_le
    have hc_pos : 0 < ‖c‖ := hc0
    have hy_lt : ‖F n y‖ ≤ (2 * (M : ℝ)) / ‖c‖ := (le_div_iff₀' hc_pos).mpr hcy_le
    have hdiv_lt : (2 * (M : ℝ)) / ‖c‖ < (2 * (M : ℝ) + 1) / ‖c‖ :=
      div_lt_div_of_pos_right (by linarith) hc_pos
    linarith

end ContinuousSequenceBaire

section IrregularAndBoundedness

variable {𝕜 X : Type*}

/-- Rescaling a semi-irregular vector by a nonzero scalar preserves semi-irregularity. -/
lemma IsSemiIrregularVector.smul [NormedDivisionRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} {x : X}
    (hx : IsSemiIrregularVector T x) {c : 𝕜} (hc : c ≠ 0) :
    IsSemiIrregularVector T (c • x) := by
  refine ⟨nullOrbitSet_smul_mem T c hx.1, fun hlim ↦ hx.2 ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ c⁻¹ • (T ^ n) (c • x)) atTop (nhds 0) := by
    simpa only [smul_zero] using hlim.const_smul c⁻¹
  refine h1.congr fun n ↦ ?_
  rw [map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Rescaling an irregular vector by a nonzero scalar preserves irregularity. -/
lemma IsIrregularVector.smul [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} {x : X}
    (hx : IsIrregularVector T x) {c : 𝕜} (hc : c ≠ 0) :
    IsIrregularVector T (c • x) := by
  refine ⟨nullOrbitSet_smul_mem T c hx.1, fun hbdd ↦ hx.2 ?_⟩
  have hsub : (Set.range fun n : ℕ ↦ (T ^ n) x) ⊆
      (c⁻¹ • ContinuousLinearMap.id 𝕜 X) '' Set.range fun n : ℕ ↦ (T ^ n) (c • x) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨(T ^ n) (c • x), ⟨n, rfl⟩, ?_⟩
    simp [map_smul, smul_smul, mul_inv_cancel₀ hc]
  exact Bornology.IsVonNBounded.subset hsub
    (Bornology.IsVonNBounded.image hbdd (c⁻¹ • ContinuousLinearMap.id 𝕜 X))

/-- Every irregular vector in a topological vector space is semi-irregular. -/
theorem IsIrregularVector.isSemiIrregularVector [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    {T : X →L[𝕜] X} {x : X} (hx : IsIrregularVector T x) :
    IsSemiIrregularVector T x :=
  ⟨hx.1, fun hlim ↦ hx.2 (hlim.isVonNBounded_range 𝕜)⟩

/-- On a seminormed space over a nontrivially normed field, $x$ is irregular for $T$ if and only
if $x \in \mathrm{NS}(T)$ and $(\|(T^n) x\|)_{n \in \mathbb{N}}$ is unbounded above. -/
theorem isIrregularVector_iff_norm [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X →L[𝕜] X) (x : X) :
    IsIrregularVector T x ↔
      x ∈ nullOrbitSet T ∧ ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(T ^ n) x‖) := by
  rw [isIrregularVector_iff, NormedSpace.isVonNBounded_iff' (𝕜 := 𝕜), bddAbove_def]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- On a locally convex space whose topology is generated by a seminorm family $p$, $x$ is
irregular for $T$ if and only if $x \in \mathrm{NS}(T)$ and $(p_i((T^n) x))_{n \in \mathbb{N}}$ is
unbounded above for some index $i \in \iota$. -/
theorem isIrregularVector_iff_withSeminorms {ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (T : X →L[𝕜] X) (x : X) :
    IsIrregularVector T x ↔
      x ∈ nullOrbitSet T ∧ ∃ i : ι, ¬ BddAbove (Set.range fun n : ℕ ↦ p i ((T ^ n) x)) := by
  rw [isIrregularVector_iff, hp.isVonNBounded_iff_seminorm_bddAbove]
  simp only [← Set.range_comp, Function.comp_def, not_forall]

end IrregularAndBoundedness

section FrechetTFAE

variable {𝕜 X : Type*}

/-- Every semi-irregular vector on a first-countable $T_1$ topological vector space over an
uncountable normed field yields a Li--Yorke chaotic operator via its scalar multiples. -/
theorem IsSemiIrregularVector.isLiYorkeChaotic [NormedField 𝕜] [Uncountable 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [FirstCountableTopology X]
    [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} {x : X} (hx : IsSemiIrregularVector T x) :
    IsLiYorkeChaotic T := by
  refine ⟨Set.range (fun c : 𝕜 ↦ c • x), ?_, ?_⟩
  · intro hcnt
    have hinj : Function.Injective (fun c : 𝕜 ↦ c • x) :=
      smul_left_injective 𝕜 hx.ne_zero
    have huniv : (Set.univ : Set 𝕜).Countable := by
      simpa [Set.preimage_range] using hcnt.preimage hinj
    exact Set.not_countable_univ huniv
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne
    have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hne (congrArg (· • x) heq)
    rw [isLiYorkePair_iff_sub_zero, ← sub_smul, ← isSemiIrregularVector_iff_isLiYorkePair_zero]
    exact hx.smul hsub

/-- Every irregular vector on a first-countable $T_1$ topological vector space over an uncountable
normed field yields a Li--Yorke chaotic operator. -/
theorem IsIrregularVector.isLiYorkeChaotic [NormedField 𝕜] [Uncountable 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [IsTopologicalAddGroup X]
    [FirstCountableTopology X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} {x : X}
    (hx : IsIrregularVector T x) :
    IsLiYorkeChaotic T :=
  hx.isSemiIrregularVector.isLiYorkeChaotic

private lemma exists_irregular_of_isSemiIrregular [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] (T : X →L[𝕜] X) {x : X}
    (hx : IsSemiIrregularVector T x) :
    ∃ y : X, IsIrregularVector T y := by
  by_contra! hno
  have := hX.isUniformAddGroup
  have := hX.t2Space
  have := hX.firstCountableTopology
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  obtain ⟨q, _, hq⟩ := hX.exists_monotone_nat
  let S₀ : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range fun m : ℕ ↦ (T ^ m) x)
  let Y : Submodule 𝕜 X := S₀.topologicalClosure
  have hY_closed : IsClosed (Y : Set X) := S₀.isClosed_topologicalClosure
  have hT_inv : ∀ y ∈ Y, T y ∈ Y := by
    have hS₀_inv : (S₀ : Set X) ⊆ ⇑T ⁻¹' (Y : Set X) := by
      intro z hz
      change T z ∈ Y
      refine S₀.le_topologicalClosure ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨m, rfl⟩
        refine Submodule.subset_span ⟨m + 1, ?_⟩
        dsimp only
        rw [pow_succ', mul_apply_eq_comp]
      · simpa only [map_zero] using S₀.zero_mem
      · intro a b _ _ ha hb
        simpa only [map_add] using S₀.add_mem ha hb
      · intro c a _ ha
        simpa only [map_smul] using S₀.smul_mem c ha
    exact (hY_closed.preimage T.continuous).closure_subset_iff.mpr hS₀_inv
  have hT_pow_inv : ∀ (n : ℕ) (y : Y), (T ^ n) (y : X) ∈ Y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih => intro y; rw [pow_succ', mul_apply_eq_comp]; exact hT_inv _ (ih y)
  let S : Y →L[𝕜] Y :=
    { toLinearMap :=
        { toFun := fun y ↦ ⟨T y.val, hT_inv y.val y.property⟩
          map_add' := fun a b ↦ Subtype.ext (map_add T a.val b.val)
          map_smul' := fun c a ↦ Subtype.ext (map_smul T c a.val) }
      cont := Topology.IsInducing.subtypeVal.continuous_iff.mpr
        (T.continuous.comp continuous_subtypeVal) }
  have hS_pow : ∀ (n : ℕ) (y : Y), ((S ^ n) y : X) = (T ^ n) (y : X) := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      exact congrArg T ih
  have : IsFrechetSpace 𝕜 Y := hX.submodule_of_isClosed hY_closed
  have : FirstCountableTopology Y := IsFrechetSpace.firstCountableTopology (𝕜 := 𝕜) (E := Y)
  have : BaireSpace Y := IsFrechetSpace.baireSpace (𝕜 := 𝕜) (E := Y)
  have hx_null := hx.1
  obtain ⟨φ, hφ, hφ_lim⟩ := mem_nullOrbitSet_iff.mp hx_null
  have hS₀_null : ∀ z ∈ S₀, Tendsto (fun k : ℕ ↦ (T ^ φ k) z) atTop (nhds 0) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨m, rfl⟩
      have hcomm : ∀ k : ℕ, (T ^ φ k) ((T ^ m) x) = (T ^ m) ((T ^ φ k) x) := fun k ↦ by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]
      simpa only [Function.comp_def, hcomm, map_zero] using
        ((T ^ m).continuous.tendsto 0).comp hφ_lim
    · simpa only [map_zero] using tendsto_const_nhds
    · intro a b _ _ ha hb
      simpa only [map_add, add_zero] using ha.add hb
    · intro c a _ ha
      simpa only [map_smul, smul_zero] using ha.const_smul c
  have hS_dense : Dense (nullOrbitSet S) := by
    have hS₀_sub : (fun y : Y ↦ (y : X)) ⁻¹' (S₀ : Set X) ⊆ nullOrbitSet S := by
      rintro y hy
      refine ⟨φ, hφ, Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr ?_⟩
      simpa only [Function.comp_def, hS_pow, Submodule.coe_zero] using hS₀_null (y : X) hy
    have hdense_pre : Dense ((fun y : Y ↦ (y : X)) ⁻¹' (S₀ : Set X)) := by
      rw [dense_iff_closure_eq]
      ext ⟨y, hy⟩
      simp only [Set.mem_univ, iff_true]
      rw [mem_closure_iff_nhds]
      intro V hV
      rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at hV
      obtain ⟨W, hW_nhds, hWV⟩ := Filter.mem_comap.mp hV
      have hy_cl : y ∈ closure (S₀ : Set X) := hy
      obtain ⟨z, hzW, hzS₀⟩ := mem_closure_iff_nhds.mp hy_cl W hW_nhds
      have hzY : z ∈ Y := S₀.le_topologicalClosure hzS₀
      exact ⟨⟨z, hzY⟩, hWV hzW, hzS₀⟩
    exact hdense_pre.mono hS₀_sub
  have hS_res : nullOrbitSet S ∈ residual Y := residual_nullOrbitSet hS_dense
  have hNS_all : ∀ y : Y, y ∈ nullOrbitSet S →
      Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) (y : X)) := by
    intro y hy
    by_contra hunb
    refine hno (y : X) ⟨?_, hunb⟩
    obtain ⟨ψ, hψ, hψ_lim⟩ := mem_nullOrbitSet_iff.mp hy
    refine ⟨ψ, hψ, ?_⟩
    simpa only [Function.comp_def, hS_pow, Submodule.coe_zero] using
      (continuous_subtypeVal.tendsto 0).comp hψ_lim
  have hbound_k : ∀ k : ℕ, ∃ (M : ℝ) (W : Set Y), W ∈ nhds (0 : Y) ∧
      ∀ z ∈ W, ∀ n : ℕ, q k ((T ^ n) (z : X)) ≤ M := by
    intro k
    let E : ℕ → Set Y := fun M ↦ {y : Y | ∀ n : ℕ, q k ((T ^ n) (y : X)) ≤ (M : ℝ)}
    have hE_closed : ∀ M : ℕ, IsClosed (E M) := fun M ↦ by
      have heq : E M = ⋂ n : ℕ, {y : Y | q k ((T ^ n) (y : X)) ≤ (M : ℝ)} := by
        ext y; simp [E]
      rw [heq]
      refine isClosed_iInter fun n ↦ isClosed_le ?_ (continuous_const (y := (M : ℝ)))
      exact (hq.continuous_seminorm k).comp ((T ^ n).continuous.comp continuous_subtypeVal)
    have hcov : nullOrbitSet S ⊆ ⋃ M : ℕ, E M := by
      intro y hy
      have hbdd := (hq.isVonNBounded_iff_seminorm_bddAbove.mp (hNS_all y hy)) k
      obtain ⟨r, hr⟩ := hbdd
      obtain ⟨M, hM⟩ := exists_nat_ge r
      refine Set.mem_iUnion.mpr ⟨M, fun n ↦ (hr ⟨(T ^ n) (y : X), ⟨n, rfl⟩, rfl⟩).trans hM⟩
    have hnot_meagre : ¬ IsMeagre (⋃ M : ℕ, E M) := fun hm ↦ by
      have hinter : (⋃ M : ℕ, E M)ᶜ ∩ nullOrbitSet S ∈ residual Y := Filter.inter_mem hm hS_res
      have hempty : (⋃ M : ℕ, E M)ᶜ ∩ nullOrbitSet S = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy ↦ hy.1 (hcov hy.2)
      rw [hempty] at hinter
      exact (dense_of_mem_residual hinter).nonempty.ne_empty rfl
    have hex_int : ∃ M : ℕ, (interior (E M)).Nonempty := by
      by_contra! hall
      exact hnot_meagre (isMeagre_iUnion fun M ↦
        IsNowhereDense.isMeagre ((hE_closed M).isNowhereDense_iff.mpr (hall M)))
    obtain ⟨M, y₀, hy₀⟩ := hex_int
    let W : Set Y := (fun z : Y ↦ y₀ + z) ⁻¹' interior (E M)
    have hW_nhds : W ∈ nhds (0 : Y) := by
      have hcont : Continuous (fun z : Y ↦ y₀ + z) := continuous_const.add continuous_id
      exact hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hy₀)
    refine ⟨2 * (M : ℝ), W, hW_nhds, fun z hz n ↦ ?_⟩
    have hy₀_mem : y₀ ∈ E M := interior_subset hy₀
    have hy₀z_mem : y₀ + z ∈ E M := interior_subset hz
    have hsub : (T ^ n) (z : X) = (T ^ n) ((y₀ + z : Y) : X) - (T ^ n) (y₀ : X) := by
      rw [Submodule.coe_add, map_add, add_sub_cancel_left]
    rw [hsub]
    exact (map_sub_le_add (q k) _ _).trans (by linarith [hy₀z_mem n, hy₀_mem n])
  have hxY : x ∈ Y := S₀.le_topologicalClosure (Submodule.subset_span ⟨0, by simp⟩)
  have hx_lim : Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (nhds 0) := by
    rw [hq.tendsto_nhds_atTop _ 0]
    intro k ε hε
    obtain ⟨M, W, hW_nhds, hW_le⟩ := hbound_k k
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (max (M / ε) 0)
    have hc_pos : 0 < ‖c‖ := (le_max_right _ _).trans_lt hc
    have hc_gt : M / ε < ‖c‖ := (le_max_left _ _).trans_lt hc
    have hU_nhds : (fun z : Y ↦ c • z) ⁻¹' W ∈ nhds (0 : Y) :=
      (continuous_const_smul c).continuousAt.preimage_mem_nhds (by simpa using hW_nhds)
    rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at hU_nhds
    obtain ⟨V, hV_nhds, hVU⟩ := Filter.mem_comap.mp hU_nhds
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hφ_lim.eventually hV_nhds)
    have hj := hN N le_rfl
    refine ⟨φ N, fun n hn ↦ ?_⟩
    have hn_eq : (T ^ n) x = (T ^ (n - φ N)) ((T ^ φ N) x) := by
      rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hn]
    let yj : Y := ⟨(T ^ φ N) x, hT_pow_inv (φ N) ⟨x, hxY⟩⟩
    have hcj_mem : c • yj ∈ W := hVU hj
    have hq_le : q k ((T ^ (n - φ N)) ((c • yj : Y) : X)) ≤ M :=
      hW_le (c • yj) hcj_mem (n - φ N)
    have hq_eq : q k ((T ^ (n - φ N)) ((c • yj : Y) : X)) = ‖c‖ * q k ((T ^ n) x) := by
      rw [Submodule.coe_smul, map_smul, map_smul_eq_mul, ← hn_eq]
    rw [sub_zero]
    rw [hq_eq] at hq_le
    have hmul_gt : M < ε * ‖c‖ := by
      rw [div_lt_iff₀ hε, mul_comm] at hc_gt
      exact hc_gt
    calc q k ((T ^ n) x) ≤ M / ‖c‖ := (le_div_iff₀' hc_pos).mpr hq_le
      _ < ε := (div_lt_iff₀ hc_pos).mpr hmul_gt
  exact hx.2 hx_lim

/-- On a Fr\'echet space over an uncountable nontrivially normed field, Li--Yorke chaos, existence
of a semi-irregular vector, and existence of an irregular vector are equivalent
(Bernardes--Bonilla--M\"uller--Peris 2015, Theorem 8). -/
theorem isLiYorkeChaotic_tfae [NontriviallyNormedField 𝕜] [Uncountable 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] (T : X →L[𝕜] X) :
    List.TFAE
      [ IsLiYorkeChaotic T,
        ∃ x : X, IsSemiIrregularVector T x,
        ∃ x : X, IsIrregularVector T x ] := by
  have := hX.isUniformAddGroup
  have := hX.t2Space
  have := hX.firstCountableTopology
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  tfae_have 1 → 2 := by
    rintro ⟨S, hS_unc, hS_pw⟩
    have hS_nt : S.Nontrivial := by
      by_contra hsub
      rw [Set.not_nontrivial_iff] at hsub
      exact hS_unc hsub.countable
    obtain ⟨x, hx, y, hy, hxy⟩ := hS_nt
    exact ⟨x - y, (isSemiIrregularVector_iff_isLiYorkePair_zero T (x - y)).mpr
      ((isLiYorkePair_iff_sub_zero T x y).mp (hS_pw hx hy hxy))⟩
  tfae_have 2 → 3 := fun ⟨x, hx⟩ ↦ exists_irregular_of_isSemiIrregular T hx
  tfae_have 3 → 1 := fun ⟨x, hx⟩ ↦ hx.isLiYorkeChaotic
  tfae_finish

/-- On a Fr\'echet space over an uncountable nontrivially normed field, $T$ is Li--Yorke chaotic if
and only if $T$ admits a semi-irregular vector. -/
theorem isLiYorkeChaotic_iff_exists_isSemiIrregularVector [NontriviallyNormedField 𝕜]
    [Uncountable 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X]
    (T : X →L[𝕜] X) :
    IsLiYorkeChaotic T ↔ ∃ x : X, IsSemiIrregularVector T x :=
  (isLiYorkeChaotic_tfae T).out 1 2

/-- On a Fr\'echet space over an uncountable nontrivially normed field, $T$ is Li--Yorke chaotic if
and only if $T$ admits an irregular vector. -/
theorem isLiYorkeChaotic_iff_exists_isIrregularVector [NontriviallyNormedField 𝕜]
    [Uncountable 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X]
    (T : X →L[𝕜] X) :
    IsLiYorkeChaotic T ↔ ∃ x : X, IsIrregularVector T x :=
  (isLiYorkeChaotic_tfae T).out 1 3

end FrechetTFAE

section DenseCriterionAndMycielski

variable {𝕜 X : Type*}

/-- **Dense Li--Yorke Chaos Criterion**: if $X$ is a Fr\'echet space over a nontrivially normed
field, $\mathrm{NS}(T)$ is dense in $X$, and $T$ admits an irregular vector, then the set of
irregular vectors of $T$ is residual in $X$ (Bernardes--Bonilla--M\"uller--Peris 2015,
Theorem 17). -/
theorem residual_isIrregularVector_of_exists [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] {T : X →L[𝕜] X}
    (hNS : Dense (nullOrbitSet T)) (hy : ∃ y : X, IsIrregularVector T y) :
    {x : X | IsIrregularVector T x} ∈ residual X := by
  have := hX.isUniformAddGroup
  have := hX.t2Space
  have := hX.firstCountableTopology
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  obtain ⟨q, _, hq⟩ := hX.exists_monotone_nat
  obtain ⟨y₀, hy₀⟩ := hy
  obtain ⟨k, hk_unb⟩ := (isIrregularVector_iff_withSeminorms hq T y₀).mp hy₀ |>.2
  have hUnb_res : {x : X | ¬ BddAbove (Set.range fun n : ℕ ↦ q k ((T ^ n) x))} ∈ residual X := by
    have hEq : {x : X | ¬ BddAbove (Set.range fun n : ℕ ↦ q k ((T ^ n) x))} =
        ⋂ M : ℕ, ⋃ n : ℕ, {x : X | (M : ℝ) < q k ((T ^ n) x)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, bddAbove_def, Set.mem_range,
        forall_exists_index, forall_apply_eq_imp_iff, not_exists, not_forall, not_le]
      constructor
      · intro h M
        exact h M
      · intro h r
        obtain ⟨M, hM⟩ := exists_nat_ge r
        obtain ⟨n, hn⟩ := h M
        exact ⟨n, hM.trans_lt hn⟩
    rw [hEq]
    refine countable_iInter_mem.mpr fun M ↦ residual_of_dense_open ?_ ?_
    · exact isOpen_iUnion fun n ↦
        isOpen_lt continuous_const ((hq.continuous_seminorm k).comp (T ^ n).continuous)
    · rw [dense_iff_inter_open]
      intro V hV ⟨x, hxV⟩
      by_cases hxU : ∃ n : ℕ, (M : ℝ) < q k ((T ^ n) x)
      · exact ⟨x, hxV, Set.mem_iUnion.mpr hxU⟩
      · push Not at hxU
        obtain ⟨r, hr0, hr_lt⟩ := NormedField.exists_norm_lt_one 𝕜
        have hlim : Tendsto (fun j : ℕ ↦ x + r ^ j • y₀) atTop (nhds x) := by
          have hpow : Tendsto (fun j : ℕ ↦ r ^ j) atTop (nhds (0 : 𝕜)) :=
            tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr_lt
          simpa only [zero_smul, add_zero] using
            tendsto_const_nhds.add (hpow.smul (tendsto_const_nhds (x := y₀)))
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (hV.mem_nhds hxV))
        have hj : x + r ^ N • y₀ ∈ V := hN N le_rfl
        have hc_pos : 0 < ‖r ^ N‖ := by
          rw [norm_pow]
          exact pow_pos hr0 N
        have hn_ex : ∃ n : ℕ, (2 * (M : ℝ) + 1) / ‖r ^ N‖ < q k ((T ^ n) y₀) := by
          by_contra! hle
          exact hk_unb ⟨(2 * (M : ℝ) + 1) / ‖r ^ N‖, by rintro _ ⟨n, rfl⟩; exact hle n⟩
        obtain ⟨n, hn⟩ := hn_ex
        refine ⟨x + r ^ N • y₀, hj, Set.mem_iUnion.mpr ⟨n, ?_⟩⟩
        have htri : ‖r ^ N‖ * q k ((T ^ n) y₀) - q k ((T ^ n) x) ≤
            q k ((T ^ n) (x + r ^ N • y₀)) := by
          have h1 : q k ((T ^ n) (r ^ N • y₀)) ≤
              q k ((T ^ n) (x + r ^ N • y₀)) + q k ((T ^ n) x) := by
            have heq : (T ^ n) (r ^ N • y₀) = (T ^ n) (x + r ^ N • y₀) - (T ^ n) x := by
              rw [map_add, add_sub_cancel_left]
            rw [heq]
            exact map_sub_le_add (q k) _ _
          rw [map_smul, map_smul_eq_mul] at h1
          linarith
        have hprod : 2 * (M : ℝ) + 1 < ‖r ^ N‖ * q k ((T ^ n) y₀) := by
          rwa [div_lt_iff₀' hc_pos] at hn
        dsimp only [Set.mem_ofPred_eq]
        linarith [hxU n]
  have hNS_res : nullOrbitSet T ∈ residual X := residual_nullOrbitSet hNS
  refine Filter.mem_of_superset (Filter.inter_mem hNS_res hUnb_res) fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, isIrregularVector_iff_withSeminorms hq]
  exact ⟨hx.1, k, hx.2⟩

private lemma not_countable_nat_bool : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro hcnt
  rw [Set.countable_univ_iff] at hcnt
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  have hnn := congrFun hn n
  cases h : g n n <;> simp [h] at hnn

private lemma isOpen_ne_prod [TopologicalSpace X] [T2Space X] :
    IsOpen {p : X × X | p.1 ≠ p.2} :=
  isClosed_diagonal.isOpen_compl

private lemma dense_ne_prod [TopologicalSpace X] [PerfectSpace X] :
    Dense {p : X × X | p.1 ≠ p.2} := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨⟨a, b⟩, hab⟩
  rcases eq_or_ne a b with rfl | hne
  · obtain ⟨U, V, hUo, hVo, haU, haV, hUV⟩ := isOpen_prod_iff.mp hO a a hab
    have hUVo : IsOpen (U ∩ V) := hUo.inter hVo
    have haUV : a ∈ U ∩ V := ⟨haU, haV⟩
    obtain ⟨c, hcUV, hca⟩ :=
      (preperfect_iff_nhds.mp hUVo.preperfect a haUV) (U ∩ V) (hUVo.mem_nhds haUV)
    exact ⟨(a, c), hUV ⟨haU, hcUV.1.2⟩, Ne.symm hca⟩
  · exact ⟨(a, b), hab, hne⟩

private lemma shrink_pair_mem_open_dense [TopologicalSpace X] {W : Set (X × X)}
    (hWo : IsOpen W) (hWd : Dense W) {ι : Type} (U : ι → Set X)
    (hUo : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty) (a b : ι) (hab : a ≠ b) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, (V i).Nonempty) ∧
      (∀ i, V i ⊆ U i) ∧ V a ×ˢ V b ⊆ W := by
  classical
  have hO_open : IsOpen (U a ×ˢ U b) := (hUo a).prod (hUo b)
  have hO_ne : (U a ×ˢ U b).Nonempty := (hUne a).prod (hUne b)
  obtain ⟨⟨x, y⟩, ⟨hxU, hyU⟩, hxyW⟩ := hWd.inter_open_nonempty (U a ×ˢ U b) hO_open hO_ne
  obtain ⟨A, B, hAo, hBo, hxA, hyB, hAB⟩ :=
    isOpen_prod_iff.mp (hO_open.inter hWo) x y ⟨⟨hxU, hyU⟩, hxyW⟩
  refine ⟨fun i ↦ if i = a then A else if i = b then B else U i, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> [exact hAo; exact hBo; exact hUo i]
  · intro i; dsimp only; split_ifs <;> [exact ⟨x, hxA⟩; exact ⟨y, hyB⟩; exact hUne i]
  · intro i
    dsimp only
    split_ifs with h1 h2
    · subst h1; exact fun z hz ↦ (hAB (Set.mk_mem_prod hz hyB)).1.1
    · subst h2; exact fun z hz ↦ (hAB (Set.mk_mem_prod hxA hz)).1.2
    · exact Subset.rfl
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    dsimp only at hu hv
    simp only [↓reduceIte, hab.symm] at hu hv
    exact (hAB (Set.mk_mem_prod hu hv)).2

private lemma shrink_list_mem_open_dense [TopologicalSpace X] {W : Set (X × X)}
    (hWo : IsOpen W) (hWd : Dense W) {ι : Type} :
    ∀ (L : List (ι × ι)), (∀ p ∈ L, p.1 ≠ p.2) →
      ∀ (U : ι → Set X), (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) →
      ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, (V i).Nonempty) ∧
        (∀ i, V i ⊆ U i) ∧ ∀ p ∈ L, V p.1 ×ˢ V p.2 ⊆ W
  | [], _, U, hUo, hUne => ⟨U, hUo, hUne, fun _ ↦ Subset.rfl, fun _ h ↦ by simp at h⟩
  | (a, b) :: L, hL, U, hUo, hUne => by
    have hab : a ≠ b := hL (a, b) (by simp)
    obtain ⟨V₁, hV₁o, hV₁ne, hV₁sub, hV₁W⟩ :=
      shrink_pair_mem_open_dense hWo hWd U hUo hUne a b hab
    obtain ⟨V₂, hV₂o, hV₂ne, hV₂sub, hV₂L⟩ :=
      shrink_list_mem_open_dense hWo hWd L (fun p hp ↦ hL p (by simp [hp])) V₁ hV₁o hV₁ne
    refine ⟨V₂, hV₂o, hV₂ne, fun i ↦ (hV₂sub i).trans (hV₁sub i), fun p hp ↦ ?_⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hpL
    · exact (Set.prod_mono (hV₂sub a) (hV₂sub b)).trans hV₁W
    · exact hV₂L p hpL

private lemma shrink_finset_open_dense [TopologicalSpace X] {ι : Type} [Finite ι] :
    ∀ (m : ℕ) (G : Fin m → Set (X × X)), (∀ k, IsOpen (G k)) → (∀ k, Dense (G k)) →
      ∀ (U : ι → Set X), (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) →
      ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, (V i).Nonempty) ∧
        (∀ i, V i ⊆ U i) ∧ ∀ k : Fin m, ∀ i j : ι, i ≠ j → V i ×ˢ V j ⊆ G k
  | 0, _, _, _, U, hUo, hUne => ⟨U, hUo, hUne, fun _ ↦ Subset.rfl, fun k ↦ Fin.elim0 k⟩
  | m + 1, G, hGo, hGd, U, hUo, hUne => by
    classical
    let := Fintype.ofFinite ι
    let L : List (ι × ι) := (Finset.offDiag (Finset.univ : Finset ι)).toList
    have hL : ∀ p ∈ L, p.1 ≠ p.2 := fun p hp ↦
      (Finset.mem_offDiag.mp (Finset.mem_toList.mp hp)).2.2
    obtain ⟨V₁, hV₁o, hV₁ne, hV₁sub, hV₁G⟩ :=
      shrink_list_mem_open_dense (hGo 0) (hGd 0) L hL U hUo hUne
    obtain ⟨V₂, hV₂o, hV₂ne, hV₂sub, hV₂G⟩ :=
      shrink_finset_open_dense m (fun k ↦ G k.succ) (fun k ↦ hGo k.succ) (fun k ↦ hGd k.succ)
        V₁ hV₁o hV₁ne
    refine ⟨V₂, hV₂o, hV₂ne, fun i ↦ (hV₂sub i).trans (hV₁sub i), fun k i j hij ↦ ?_⟩
    refine Fin.cases ?_ (fun k' ↦ hV₂G k' i j hij) k
    have hij_mem : (i, j) ∈ L :=
      Finset.mem_toList.mpr (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
    exact (Set.prod_mono (hV₂sub i) (hV₂sub j)).trans (hV₁G (i, j) hij_mem)

private structure MycielskiStage {X : Type*} [MetricSpace X] (O : ℕ → Set X)
    (W : ℕ → Set (X × X)) (n : ℕ) where
  center : (Σ k : Fin (n + 1), Fin (n - k.val) → Bool) → X
  radius : (Σ k : Fin (n + 1), Fin (n - k.val) → Bool) → ℝ
  radius_pos : ∀ i, 0 < radius i
  radius_le : ∀ i, radius i ≤ (1 / 2 : ℝ) ^ (n + 1)
  sub_basis : ∀ (k : Fin (n + 1)) (σ : Fin (n - k.val) → Bool),
    k.val = n → Metric.closedBall (center ⟨k, σ⟩) (radius ⟨k, σ⟩) ⊆ O n
  pairwise_mem : ∀ (w : Fin (n + 1)) (i j : Σ k : Fin (n + 1), Fin (n - k.val) → Bool),
    i ≠ j → Metric.ball (center i) (radius i) ×ˢ Metric.ball (center j) (radius j) ⊆ W w.val

private def mycielskiParent {n : ℕ} (j : Σ k : Fin (n + 2), Fin (n + 1 - k.val) → Bool)
    (hj : j.1.val < n + 1) : Σ k : Fin (n + 1), Fin (n - k.val) → Bool :=
  ⟨⟨j.1.val, hj⟩, fun t ↦ j.2 ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le_sub_right
      (Nat.le_succ n) _)⟩⟩

private lemma mycielski_step_ball_data {X : Type*} [MetricSpace X] (V : Set X) (hVo : IsOpen V)
    (hVne : V.Nonempty) (n : ℕ) :
    ∃ (c : X) (r : ℝ), 0 < r ∧ r ≤ (1 / 2 : ℝ) ^ (n + 1) ∧ Metric.closedBall c r ⊆ V := by
  obtain ⟨c, hcV⟩ := hVne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo c hcV
  let r : ℝ := min (δ / 2) ((1 / 2 : ℝ) ^ (n + 1))
  refine ⟨c, r, lt_min (half_pos hδ) (by positivity), min_le_right _ _, ?_⟩
  exact Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ)) |>.trans hball

private lemma exists_dense_uncountable_pairwise_of_isMeagre_metric {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [PerfectSpace X] [Nonempty X]
    {R : Set (X × X)} (hR : R ∈ residual (X × X)) :
    ∃ S : Set X, Dense S ∧ ¬ S.Countable ∧ S.Pairwise fun x y ↦ (x, y) ∈ R := by
  classical
  obtain ⟨S₀, hS₀o, hS₀d, hS₀ct, hS₀R⟩ := mem_residual_iff.mp hR
  have hW : ∃ W : ℕ → Set (X × X),
      (∀ m, IsOpen (W m)) ∧ (∀ m, Dense (W m)) ∧ (⋂ m, W m) ⊆ R := by
    rcases S₀.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, fun _ ↦ dense_univ, ?_⟩
      simpa using hS₀R
    · obtain ⟨f, hf⟩ := hS₀ct.exists_eq_range hne
      refine ⟨f, fun m ↦ hS₀o (f m) (hf ▸ Set.mem_range_self m),
        fun m ↦ hS₀d (f m) (hf ▸ Set.mem_range_self m), fun p hp ↦ hS₀R ?_⟩
      rw [hf]
      exact Set.mem_sInter.mpr fun t ⟨m, hm⟩ ↦ hm ▸ Set.mem_iInter.mp hp m
  obtain ⟨W_seq, hW_open, hW_dense, hW_sub⟩ := hW
  let W : ℕ → Set (X × X) := fun m ↦ match m with
    | 0 => {p : X × X | p.1 ≠ p.2}
    | m + 1 => W_seq m
  have hWo : ∀ m, IsOpen (W m) := fun m ↦ by cases m <;> simp [W, isOpen_ne_prod, hW_open]
  have hWd : ∀ m, Dense (W m) := fun m ↦ by cases m <;> simp [W, dense_ne_prod, hW_dense]
  obtain ⟨B, hB_cnt, hB_nempty, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  have hB_ne_coll : B.Nonempty := by
    by_contra hBempty
    rw [Set.not_nonempty_iff_eq_empty] at hBempty
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨t, htB, _, _⟩ := hB_basis.mem_nhds_iff.mp (isOpen_univ.mem_nhds (Set.mem_univ x₀))
    rw [hBempty] at htB
    exact htB
  obtain ⟨O, hO_range⟩ := hB_cnt.exists_eq_range hB_ne_coll
  have hOo : ∀ k, IsOpen (O k) := fun k ↦ hB_basis.isOpen (hO_range ▸ Set.mem_range_self k)
  have hOne : ∀ k, (O k).Nonempty := fun k ↦
    Set.ne_empty_iff_nonempty.mp fun h0 ↦ hB_nempty (h0 ▸ hO_range ▸ Set.mem_range_self k)
  let hball0 := mycielski_step_ball_data (O 0) (hOo 0) (hOne 0) 0
  let c₀ : X := Classical.choose hball0
  let r₀ : ℝ := Classical.choose (Classical.choose_spec hball0)
  have hr₀ : 0 < r₀ ∧ r₀ ≤ (1 / 2 : ℝ) ^ (0 + 1) ∧ Metric.closedBall c₀ r₀ ⊆ O 0 :=
    Classical.choose_spec (Classical.choose_spec hball0)
  let stage0 : MycielskiStage O W 0 :=
    { center := fun _ ↦ c₀
      radius := fun _ ↦ r₀
      radius_pos := fun _ ↦ hr₀.1
      radius_le := fun _ ↦ hr₀.2.1
      sub_basis := fun _ _ _ ↦ hr₀.2.2
      pairwise_mem := fun _ i j hij ↦ by
        exfalso
        apply hij
        rcases i with ⟨⟨k₁, hk₁⟩, σ₁⟩
        rcases j with ⟨⟨k₂, hk₂⟩, σ₂⟩
        have hk1 : k₁ = 0 := by omega
        have hk2 : k₂ = 0 := by omega
        subst hk1 hk2
        refine Sigma.ext rfl (heq_of_eq (funext fun t ↦ Fin.elim0 t)) }
  let stepPair (n : ℕ) (s : MycielskiStage O W n) :
      { s' : MycielskiStage O W (n + 1) //
        ∀ (j : Σ k : Fin (n + 2), Fin (n + 1 - k.val) → Bool) (hj : j.1.val < n + 1),
          Metric.closedBall (s'.center j) (s'.radius j) ⊆
            Metric.ball (s.center (mycielskiParent j hj)) (s.radius (mycielskiParent j hj)) } :=
    let ι := Σ k : Fin (n + 2), Fin (n + 1 - k.val) → Bool
    let U : ι → Set X := fun j ↦
      if hj : j.1.val < n + 1 then
        Metric.ball (s.center (mycielskiParent j hj)) (s.radius (mycielskiParent j hj))
      else O (n + 1)
    have hUo : ∀ j, IsOpen (U j) := fun j ↦ by
      dsimp only [U]
      split_ifs
      · exact Metric.isOpen_ball
      · exact hOo (n + 1)
    have hUne : ∀ j, (U j).Nonempty := fun j ↦ by
      dsimp only [U]
      split_ifs with hj
      · exact ⟨_, Metric.mem_ball_self (s.radius_pos _)⟩
      · exact hOne (n + 1)
    let hshrink := shrink_finset_open_dense (n + 2) (fun w : Fin (n + 2) ↦ W w.val)
      (fun w ↦ hWo w.val) (fun w ↦ hWd w.val) U hUo hUne
    let V : ι → Set X := Classical.choose hshrink
    have hV_spec : (∀ i, IsOpen (V i)) ∧ (∀ i, (V i).Nonempty) ∧
        (∀ i, V i ⊆ U i) ∧ ∀ k : Fin (n + 2), ∀ i j : ι, i ≠ j → V i ×ˢ V j ⊆ W k.val :=
      Classical.choose_spec hshrink
    let hball (j : ι) := mycielski_step_ball_data (V j) (hV_spec.1 j) (hV_spec.2.1 j) (n + 1)
    let c : ι → X := fun j ↦ Classical.choose (hball j)
    let r : ι → ℝ := fun j ↦ Classical.choose (Classical.choose_spec (hball j))
    have hcr (j : ι) :
        0 < r j ∧ r j ≤ (1 / 2 : ℝ) ^ (n + 2) ∧ Metric.closedBall (c j) (r j) ⊆ V j :=
      Classical.choose_spec (Classical.choose_spec (hball j))
    ⟨ { center := c
        radius := r
        radius_pos := fun j ↦ (hcr j).1
        radius_le := fun j ↦ (hcr j).2.1
        sub_basis := fun k σ hk ↦ by
          have hnlt : ¬ k.val < n + 1 := by omega
          have hsubU : U ⟨k, σ⟩ ⊆ O (n + 1) := by
            dsimp only [U]
            simp only [hnlt, ↓reduceDIte]
            exact Subset.rfl
          exact (hcr ⟨k, σ⟩).2.2.trans ((hV_spec.2.2.1 ⟨k, σ⟩).trans hsubU)
        pairwise_mem := fun w i j hij ↦ by
          refine Set.Subset.trans (Set.prod_mono ?_ ?_) (hV_spec.2.2.2 w i j hij)
          · exact Metric.ball_subset_closedBall.trans (hcr i).2.2
          · exact Metric.ball_subset_closedBall.trans (hcr j).2.2 },
      fun j hj ↦ by
        have hsubU : U j ⊆ Metric.ball (s.center (mycielskiParent j hj))
            (s.radius (mycielskiParent j hj)) := by
          dsimp only [U]
          simp only [hj, ↓reduceDIte]
          exact Subset.rfl
        exact (hcr j).2.2.trans ((hV_spec.2.2.1 j).trans hsubU) ⟩
  let stage : (n : ℕ) → MycielskiStage O W n :=
    Nat.rec stage0 fun n s ↦ (stepPair n s).val
  have hnested : ∀ (k m : ℕ) (f : ℕ → Bool),
      Metric.closedBall
        ((stage (k + m + 1)).center
          ⟨⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_add_right k m))⟩, fun t ↦ f t.val⟩)
        ((stage (k + m + 1)).radius
          ⟨⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_add_right k m))⟩,
            fun t ↦ f t.val⟩) ⊆
      Metric.ball
        ((stage (k + m)).center ⟨⟨k, Nat.lt_succ_of_le (Nat.le_add_right k m)⟩, fun t ↦ f t.val⟩)
        ((stage (k + m)).radius ⟨⟨k, Nat.lt_succ_of_le (Nat.le_add_right k m)⟩,
          fun t ↦ f t.val⟩) := fun k m f ↦
    (stepPair (k + m) (stage (k + m))).property
      ⟨⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_add_right k m))⟩, fun t ↦ f t.val⟩
      (Nat.lt_succ_of_le (Nat.le_add_right k m))
  let xSeq (k : ℕ) (f : ℕ → Bool) (m : ℕ) : X :=
    (stage (k + m)).center ⟨⟨k, Nat.lt_succ_of_le (Nat.le_add_right k m)⟩, fun t ↦ f t.val⟩
  let rSeq (k : ℕ) (f : ℕ → Bool) (m : ℕ) : ℝ :=
    (stage (k + m)).radius ⟨⟨k, Nat.lt_succ_of_le (Nat.le_add_right k m)⟩, fun t ↦ f t.val⟩
  have hr_pos : ∀ k f m, 0 < rSeq k f m := fun k f m ↦ (stage (k + m)).radius_pos _
  have hr_le : ∀ k f m, rSeq k f m ≤ (1 / 2 : ℝ) ^ m := fun k f m ↦
    ((stage (k + m)).radius_le _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_succ_of_le (Nat.le_add_left m k)))
  have hcauchy : ∀ k f, CauchySeq (xSeq k f) := fun k f ↦ by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun m ↦ ?_
    have hmem : xSeq k f (m + 1) ∈ Metric.ball (xSeq k f m) (rSeq k f m) :=
      hnested k m f (Metric.mem_closedBall_self (hr_pos k f (m + 1)).le)
    rw [Metric.mem_ball, dist_comm] at hmem
    simpa only [one_mul] using hmem.le.trans (hr_le k f m)
  let L (k : ℕ) (f : ℕ → Bool) : X := limUnder atTop (xSeq k f)
  have hL_lim : ∀ k f, Tendsto (xSeq k f) atTop (nhds (L k f)) := fun k f ↦
    (hcauchy k f).tendsto_limUnder
  have hsub_closed : ∀ k f m₀ m, m₀ + 1 ≤ m →
      Metric.closedBall (xSeq k f m) (rSeq k f m) ⊆
        Metric.closedBall (xSeq k f (m₀ + 1)) (rSeq k f (m₀ + 1)) := by
    intro k f m₀ m hm
    induction m, hm using Nat.le_induction with
    | base => exact Subset.rfl
    | succ m _ ih =>
      exact ((hnested k m f).trans Metric.ball_subset_closedBall).trans ih
  have hL_ball : ∀ k f m₀, L k f ∈ Metric.ball (xSeq k f m₀) (rSeq k f m₀) := by
    intro k f m₀
    have hmem_cb : L k f ∈ Metric.closedBall (xSeq k f (m₀ + 1)) (rSeq k f (m₀ + 1)) :=
      Metric.isClosed_closedBall.mem_of_tendsto (hL_lim k f)
        (Filter.eventually_atTop.mpr ⟨m₀ + 1, fun m hm ↦
          hsub_closed k f m₀ m hm (Metric.mem_closedBall_self (hr_pos k f m).le)⟩)
    exact hnested k m₀ f hmem_cb
  have hL_stage : ∀ (k M : ℕ) (hM : k ≤ M) (f : ℕ → Bool),
      L k f ∈ Metric.ball ((stage M).center ⟨⟨k, Nat.lt_succ_of_le hM⟩, fun t ↦ f t.val⟩)
        ((stage M).radius ⟨⟨k, Nat.lt_succ_of_le hM⟩, fun t ↦ f t.val⟩) := by
    intro k M hM f
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
    exact hL_ball k f d
  have hL_basis : ∀ k f, L k f ∈ O k := fun k f ↦ by
    have hb := Metric.ball_subset_closedBall (hL_ball k f 0)
    exact (stage k).sub_basis ⟨k, Nat.lt_succ_self k⟩ (fun t ↦ f t.val) rfl hb
  have hpair_W : ∀ (p₁ p₂ : ℕ × (ℕ → Bool)) (m : ℕ), p₁ ≠ p₂ →
      (L p₁.1 p₁.2, L p₂.1 p₂.2) ∈ W m := by
    intro ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ m hpne
    have hex_sep : ∃ (M : ℕ) (hk₁ : k₁ ≤ M) (hk₂ : k₂ ≤ M), m ≤ M ∧
        (⟨⟨k₁, Nat.lt_succ_of_le hk₁⟩, fun t ↦ f₁ t.val⟩ :
            Σ k : Fin (M + 1), Fin (M - k.val) → Bool) ≠
          ⟨⟨k₂, Nat.lt_succ_of_le hk₂⟩, fun t ↦ f₂ t.val⟩ := by
      by_cases hk : k₁ = k₂
      · subst hk
        have hf : f₁ ≠ f₂ := fun h ↦ hpne (by rw [h])
        have hex : ∃ d : ℕ, f₁ d ≠ f₂ d := by
          by_contra! hall
          exact hf (funext hall)
        obtain ⟨d, hd⟩ := hex
        let M := max (k₁ + d + 1) m
        refine ⟨M, by omega, by omega, le_max_right _ _, fun hsig ↦ hd ?_⟩
        have hsnd : (fun t : Fin (M - k₁) ↦ f₁ t.val) = (fun t : Fin (M - k₁) ↦ f₂ t.val) :=
          eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
        exact congrFun hsnd ⟨d, by omega⟩
      · let M := max (max k₁ k₂) m
        refine ⟨M, by omega, by omega, le_max_right _ _, fun hsig ↦ hk ?_⟩
        exact Fin.ext_iff.mp (Sigma.mk.inj_iff.mp hsig).1
    obtain ⟨M, hk₁M, hk₂M, hmM, hne_idx⟩ := hex_sep
    have h1 := hL_stage k₁ M hk₁M f₁
    have h2 := hL_stage k₂ M hk₂M f₂
    exact (stage M).pairwise_mem ⟨m, Nat.lt_succ_of_le hmM⟩ _ _ hne_idx (Set.mk_mem_prod h1 h2)
  let S : Set X := Set.range fun p : ℕ × (ℕ → Bool) ↦ L p.1 p.2
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [dense_iff_inter_open]
    intro U hUo ⟨x, hxU⟩
    obtain ⟨t, htB, _, htU⟩ := hB_basis.mem_nhds_iff.mp (hUo.mem_nhds hxU)
    obtain ⟨k, hkO⟩ := Set.mem_range.mp (hO_range ▸ htB)
    exact ⟨L k (fun _ ↦ false), htU (hkO ▸ hL_basis k (fun _ ↦ false)), ⟨(k, fun _ ↦ false), rfl⟩⟩
  · intro hS_cnt
    have hinj : Function.Injective (fun f : ℕ → Bool ↦ L 0 f) := by
      intro f₁ f₂ heq
      by_contra hne
      have hW0 := hpair_W (0, f₁) (0, f₂) 0 (fun h ↦ hne (congrArg Prod.snd h))
      exact hW0 heq
    have hsub : Set.range (fun f : ℕ → Bool ↦ L 0 f) ⊆ S := by
      rintro _ ⟨f, rfl⟩
      exact ⟨(0, f), rfl⟩
    have huniv : (Set.univ : Set (ℕ → Bool)).Countable := by
      simpa [Set.preimage_range] using (hS_cnt.mono hsub).preimage hinj
    exact not_countable_nat_bool huniv
  · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (by rw [h])
    refine hW_sub (Set.mem_iInter.mpr fun m ↦ ?_)
    exact hpair_W p₁ p₂ (m + 1) hpne

/-- **Baire--Mycielski Dense Uncountable Clique Theorem**: in a nonempty separable completely
metrizable perfect space $X$, every residual relation $R \in \mathrm{residual}(X \times X)$ admits a
dense uncountable subset $S \subseteq X$ such that $(x, y) \in R$ for all distinct $x, y \in S$. -/
theorem exists_dense_uncountable_pairwise_of_isMeagre {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [PerfectSpace X] [Nonempty X] {R : Set (X × X)} (hR : R ∈ residual (X × X)) :
    ∃ S : Set X, Dense S ∧ ¬ S.Countable ∧ S.Pairwise fun x y ↦ (x, y) ∈ R := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact exists_dense_uncountable_pairwise_of_isMeagre_metric hR

/-- On a separable Fr\'echet space $X$ over a nontrivially normed field $\mathbb{K}$, if the set of
irregular vectors of $T : X \to_L[\mathbb{K}] X$ is residual in $X$, then $T$ is densely Li--Yorke
chaotic (Bernardes--Bonilla--M\"uller--Peris 2015, Theorem 10). -/
theorem IsDenselyLiYorkeChaotic.of_residual_isIrregularVector [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {T : X →L[𝕜] X}
    (hres : {x : X | IsIrregularVector T x} ∈ residual X) :
    IsDenselyLiYorkeChaotic T := by
  have := hX.isUniformAddGroup
  have := hX.t2Space
  have := hX.firstCountableTopology
  have : ContinuousSMul 𝕜 X := (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul
  have : TopologicalSpace.IsCompletelyMetrizableSpace X := hX.isCompletelyMetrizableSpace
  have : BaireSpace X := hX.baireSpace
  have : Nonempty X := ⟨0⟩
  have hnt : Nontrivial X := by
    obtain ⟨x, hx⟩ := (dense_of_mem_residual hres).nonempty
    exact ⟨⟨x, 0, hx.ne_zero⟩⟩
  have : PerfectSpace X := perfectSpace_of_module 𝕜 X
  let R : Set (X × X) := {p : X × X | IsIrregularVector T (p.1 - p.2)}
  have hR_res : R ∈ residual (X × X) := by
    obtain ⟨t, htR, htGδ, htd⟩ := mem_residual.mp hres
    refine Filter.mem_of_superset (residual_of_dense_Gδ
      (htGδ.preimage (continuous_fst.sub continuous_snd)) ?_) fun p hp ↦ htR hp
    rw [dense_iff_inter_open]
    rintro O hO ⟨⟨a, b⟩, hab⟩
    obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := isOpen_prod_iff.mp hO a b hab
    have hsub_open : IsOpen (Homeomorph.subLeft a '' V) :=
      (Homeomorph.subLeft a).isOpen_image.mpr hVo
    have hsub_ne : (Homeomorph.subLeft a '' V).Nonempty := ⟨a - b, b, hbV, rfl⟩
    obtain ⟨z, ⟨v, hvV, hzv⟩, hzt⟩ := htd.inter_open_nonempty _ hsub_open hsub_ne
    refine ⟨(a, v), hUV ⟨haU, hvV⟩, ?_⟩
    change Homeomorph.subLeft a v ∈ t
    rw [hzv]
    exact hzt
  obtain ⟨S, hSd, hSunc, hSpw⟩ := exists_dense_uncountable_pairwise_of_isMeagre hR_res
  refine ⟨S, hSd, hSunc, fun x hx y hy hxy ↦ ?_⟩
  rw [isLiYorkePair_iff_sub_zero, ← isSemiIrregularVector_iff_isLiYorkePair_zero]
  exact (hSpw hx hy hxy).isSemiIrregularVector

/-- On a separable Fr\'echet space $X$ over a nontrivially normed field $\mathbb{K}$, if
$\mathrm{NS}(T)$ is dense in $X$ and $T$ admits an irregular vector, then $T$ is densely Li--Yorke
chaotic. -/
theorem IsDenselyLiYorkeChaotic.of_dense_nullOrbitSet_of_exists_isIrregularVector
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [IsFrechetSpace 𝕜 X] [TopologicalSpace.SeparableSpace X] {T : X →L[𝕜] X}
    (hNS : Dense (nullOrbitSet T)) (hy : ∃ y : X, IsIrregularVector T y) :
    IsDenselyLiYorkeChaotic T :=
  IsDenselyLiYorkeChaotic.of_residual_isIrregularVector
    (residual_isIrregularVector_of_exists hNS hy)

end DenseCriterionAndMycielski

section GenericNullOrbitAndWitnesses

/-- On a first-countable Baire $T_1$ topological additive group module, every generically
Li--Yorke chaotic operator $T$ satisfies $\mathrm{NS}(T) = X$
(Bernardes--Bonilla--M\"uller--Peris 2015, Theorem 34). -/
theorem IsGenericallyLiYorkeChaotic.nullOrbitSet_eq_univ {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [FirstCountableTopology X]
    [IsTopologicalAddGroup X] [BaireSpace X] {T : X →L[𝕜] X}
    (hT : IsGenericallyLiYorkeChaotic T) :
    nullOrbitSet T = Set.univ := by
  obtain ⟨S, hS_res, _, hS_pw⟩ := hT
  ext x
  simp only [Set.mem_univ, iff_true]
  by_cases hx0 : x = 0
  · subst hx0; exact zero_mem_nullOrbitSet T
  · let e := Homeomorph.subRight x
    have hS_shift : e ⁻¹' S ∈ residual X := by
      have hm : IsMeagre Sᶜ := by rwa [IsMeagre, compl_compl]
      have hm' : IsMeagre (e.symm '' Sᶜ) := e.symm.isInducing.isMeagre_image hm
      have heq : e.symm '' Sᶜ = (e ⁻¹' S)ᶜ := by
        ext z
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage]
        exact ⟨fun ⟨w, hw, hwz⟩ hmem ↦ hw (by simpa [← hwz] using hmem),
          fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩⟩
      have hm'' : IsMeagre (e ⁻¹' S)ᶜ := heq ▸ hm'
      rwa [IsMeagre, compl_compl] at hm''
    have hinter : S ∩ (e ⁻¹' S) ∈ residual X := Filter.inter_mem hS_res hS_shift
    have : Nonempty X := ⟨0⟩
    obtain ⟨y, hyS, hy_shift⟩ := (dense_of_mem_residual hinter).nonempty
    have hne : y ≠ e y := fun h ↦ by
      have he : y - x = y := by simpa [e] using h.symm
      exact hx0 (sub_eq_self.mp he)
    have hpair : IsLiYorkePair T y (y - x) := hS_pw hyS hy_shift hne
    rw [isLiYorkePair_iff_sub_zero, sub_sub_cancel,
      ← isSemiIrregularVector_iff_isLiYorkePair_zero] at hpair
    exact hpair.1

private def witnessShift : (ℕ → ℝ) →L[ℝ] (ℕ → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (k + 1)

private lemma witnessShift_pow_apply (n : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    (witnessShift ^ n) x k = x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
    simp [witnessShift, Nat.add_assoc]

private def witnessSpike (m : ℕ) : ℝ :=
  if ∃ k < m + 1, m = 2 ^ k then (Nat.log 2 m : ℝ) else 0

private lemma witnessSpike_two_pow (k : ℕ) : witnessSpike (2 ^ k) = (k : ℝ) := by
  have hex : ∃ r < 2 ^ k + 1, 2 ^ k = 2 ^ r := ⟨k, Nat.lt_succ_of_lt Nat.lt_two_pow_self, rfl⟩
  rw [witnessSpike]
  split_ifs
  rw [Nat.log_pow (by norm_num)]

private lemma witnessSpike_eq_zero_of_between {k m : ℕ} (h1 : 2 ^ k < m)
    (h2 : m < 2 ^ (k + 1)) : witnessSpike m = 0 := by
  have hno : ¬ ∃ r < m + 1, m = 2 ^ r := by
    rintro ⟨r, _, rfl⟩
    rcases le_or_gt r k with hr | hr
    · exact Nat.lt_irrefl _ (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by positivity) hr))
    · exact Nat.lt_irrefl _ (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by positivity) hr))
  rw [witnessSpike]
  split_ifs
  rfl

/-- Positive `[Nontrivial]` witness: the left shift on $\mathbb{R}^{\mathbb{N}}$ is densely
Li--Yorke chaotic. -/
theorem exists_nontrivial_isDenselyLiYorkeChaotic_clm :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsDenselyLiYorkeChaotic T := by
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have hfrechet : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi
  have hsep : TopologicalSpace.SeparableSpace (ℕ → ℝ) := inferInstance
  have hNS : Dense (nullOrbitSet witnessShift) := by
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨W, hWV, hWopen, hxW⟩ := mem_nhds_iff.mp hV
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hWopen x hxW
    let N := I.sup id + 1
    let z : ℕ → ℝ := fun k ↦ if k < N then x k else 0
    refine ⟨z, hWV (hsub fun k hk ↦ ?_), ?_⟩
    · have hkN : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      simpa [z, hkN] using (hu k hk).2
    · refine mem_nullOrbitSet_of_tendsto_zero (tendsto_atTop_of_eventually_const (i₀ := N) ?_)
      intro n hn
      ext k
      have hge : ¬ k + n < N := by omega
      simp [witnessShift_pow_apply, z, hge]
  have hirr : IsIrregularVector witnessShift witnessSpike := by
    refine ⟨?_, ?_⟩
    · refine mem_nullOrbitSet_iff_frequently (X := ℕ → ℝ) witnessShift witnessSpike |>.mpr ?_
      intro V hV
      rw [Filter.frequently_atTop]
      intro M
      obtain ⟨W, hWV, hWopen, h0W⟩ := mem_nhds_iff.mp hV
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hWopen 0 h0W
      let K := max (I.sup id + 2) M
      let n := 2 ^ K + 1
      have hnM : M ≤ n := le_trans (le_max_right _ _) ((Nat.lt_two_pow_self (n := K)).le.trans
        (Nat.le_succ _))
      refine ⟨n, hnM, hWV (hsub fun j hj ↦ ?_)⟩
      have hj_le : j ≤ I.sup id := Finset.le_sup (f := id) hj
      have hK_lt : K < 2 ^ K := Nat.lt_two_pow_self
      have hgt : 2 ^ K < j + n := by dsimp only [n]; omega
      have hlt : j + n < 2 ^ (K + 1) := by
        have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
        dsimp only [n, K] at hK_lt ⊢
        omega
      simpa [witnessShift_pow_apply, witnessSpike_eq_zero_of_between hgt hlt] using (hu j hj).2
    · intro hbdd
      let V : Set (ℕ → ℝ) := (fun z : ℕ → ℝ ↦ z 0) ⁻¹' Metric.ball (0 : ℝ) 1
      have hV : V ∈ nhds (0 : ℕ → ℝ) :=
        (continuous_apply 0).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds 0 one_pos)
      obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (hbdd hV)
      let c : ℝ := max r 1
      have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
      have hrc : r ≤ ‖c‖ := (le_max_left r 1).trans (le_abs_self c)
      obtain ⟨k, hk⟩ := exists_nat_gt c
      have hmem : (witnessShift ^ (2 ^ k)) witnessSpike ∈ c • V :=
        hr c hrc ⟨2 ^ k, rfl⟩
      rcases hmem with ⟨z, hzV, hcz⟩
      have hz0 : |z 0| < 1 := by simpa [V, Metric.mem_ball, Real.dist_eq] using hzV
      have hcoord : c * z 0 = (k : ℝ) := by
        have h0 := congrFun hcz 0
        dsimp only [Pi.smul_apply, smul_eq_mul] at h0
        rwa [witnessShift_pow_apply, zero_add, witnessSpike_two_pow] at h0
      have hle : (k : ℝ) < c := by
        calc (k : ℝ) = |c * z 0| := by rw [hcoord, abs_of_nonneg (Nat.cast_nonneg k)]
          _ = c * |z 0| := by rw [abs_mul, abs_of_pos hc_pos]
          _ < c * 1 := mul_lt_mul_of_pos_left hz0 hc_pos
          _ = c := mul_one c
      linarith
  exact ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, witnessShift,
    IsDenselyLiYorkeChaotic.of_dense_nullOrbitSet_of_exists_isIrregularVector hNS
      ⟨witnessSpike, hirr⟩⟩

/-- Negative `[Nontrivial]` witness: $x \mapsto 2 x$ on $\mathbb{R}$ is not Li--Yorke chaotic. -/
theorem exists_nontrivial_not_isLiYorkeChaotic_clm :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X),
      T ≠ 0 ∧ T ≠ ContinuousLinearMap.id ℝ X ∧ ¬ IsLiYorkeChaotic T := by
  let T : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hT_pow : ∀ (k : ℕ) (x : ℝ), (T ^ k) x = (2 : ℝ) ^ k * x := fun k x ↦ by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
      simp [T, pow_succ, mul_assoc]
  have hne0 : T ≠ 0 := fun h ↦ by have h1 := congrArg (· 1) h; simp [T] at h1
  have hne1 : T ≠ ContinuousLinearMap.id ℝ ℝ := fun h ↦ by
    have h1 := congrArg (· 1) h; simp [T] at h1
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, T, hne0, hne1, ?_⟩
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  rw [isLiYorkeChaotic_iff_exists_isSemiIrregularVector (𝕜 := ℝ) (X := ℝ)]
  rintro ⟨x, hx⟩
  have h0 := hx.ne_zero
  obtain ⟨φ, _, hlim⟩ := mem_nullOrbitSet_iff.mp hx.1
  have hbound : Tendsto (fun k : ℕ ↦ |(2 : ℝ) ^ φ k * x|) atTop (nhds 0) := by
    simpa only [hT_pow, Real.norm_eq_abs, norm_zero] using hlim.norm
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (hbound.eventually (Iio_mem_nhds (abs_pos.mpr h0)))
  have hK := hN N le_rfl
  have hge : |x| ≤ |(2 : ℝ) ^ φ N * x| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (φ N))]
    exact le_mul_of_one_le_left (abs_nonneg x) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  linarith

end GenericNullOrbitAndWitnesses

end Dynamics
