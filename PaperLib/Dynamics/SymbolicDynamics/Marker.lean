module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift
public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
public import PaperLib.Dynamics.Topological.SubsystemSpace

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Data.Int.Interval

/-!
# Rauzy-Graph Primitivity and Krieger's Clopen Marker Lemma

This module provides two core symbolic-dynamics tools for marker-based embeddings of aperiodic
subshifts into primitive two-sided topological Markov shifts:

1. **Markov subsystem / two-sided subshift bridges**: canonical translations
   `Dynamics.subshiftOfMarkovSubsystem` and `Dynamics.markovSubsystemOfSubshift` between
   `Dynamics.SubsystemSpace (Dynamics.twoSidedMarkovShift T)` and
   `SymbolicDynamics.FullShift.Subshift A ℤ`.
2. **Rauzy-graph primitivity for infinite totally transitive subsystems**: for any infinite
   totally transitive Markov subsystem `W ∈ infiniteTotallyTransitiveSubsystems
   (twoSidedMarkovShift T)` and word length `L₀ ≥ 2`, the length-`L₀` Rauzy overlap relation
   `Dynamics.rauzyOverlapRel L₀ ((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)` has a
   primitive indicator transition matrix and a nontrivial vertex set
   (`Dynamics.isPrimitive_rauzyRel_of_mem_infiniteTotallyTransitive`).
3. **Clopen coordinate radius and Krieger's clopen marker lemma**: every clopen subset of a
   two-sided subshift over a finite discrete alphabet depends on finitely many coordinates
   (`Dynamics.exists_radius_mem_clopen_subshift`), and every aperiodic two-sided subshift over a
   finite discrete alphabet admits, for every `N ≥ 1`, a clopen marker set `F : Set S` whose
   consecutive return gaps lie strictly in `[N, 2 * N - 1]`
   (`Dynamics.exists_clopen_marker_of_aperiodic`, `Dynamics.clopen_marker_return_gap`).

## Main declarations

- `Dynamics.subshiftOfMarkovSubsystem`, `Dynamics.markovSubsystemOfSubshift`: canonical bridges
  between Markov subsystems and two-sided subshifts.
- `Dynamics.rauzyOverlapRel`: length-`L₀` Rauzy overlap transition relation on a set of words.
- `Dynamics.isPrimitive_rauzyRel_of_mem_infiniteTotallyTransitive`: primitivity and nontriviality
  of the Rauzy overlap relation for infinite totally transitive Markov subsystems.
- `Dynamics.exists_radius_mem_clopen_subshift`: finite coordinate window for clopen sets in a
  compact two-sided subshift.
- `Dynamics.exists_clopen_marker_of_aperiodic`: Krieger's clopen marker lemma.
- `Dynamics.clopen_marker_return_gap`: consecutive return-time gap bounds in `[N, 2 * N - 1]`.
-/

@[expose] public section

open Filter Function Set SymbolicDynamics.FullShift Topology
open scoped Matrix Topology

namespace Dynamics

/-! ### 1. Bridges between Markov Subsystems and Two-Sided Subshifts -/

section SubshiftBridge

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

/-- Canonical two-sided subshift `Subshift A ℤ` associated with a subsystem of
`Dynamics.twoSidedMarkovShift T`. -/
def subshiftOfMarkovSubsystem {T : A → A → Prop}
    (Y : SubsystemSpace (twoSidedMarkovShift T)) : Subshift A ℤ where
  carrier := Subtype.val '' (Y : Set (TwoSidedMarkovSpace T))
  isClosed := (Y.isCompact.image continuous_subtypeVal).isClosed
  mapsTo g _ := by
    rintro ⟨ω, hω, rfl⟩
    refine ⟨(twoSidedMarkovShift T ^ g) ω, Y.mapsTo_zpow g hω, ?_⟩
    funext k
    rw [twoSidedMarkovShift_zpow_coe_apply, SymbolicDynamics.FullShift.shift_apply, add_comm]

lemma subshiftOfMarkovSubsystem_def {T : A → A → Prop}
    (Y : SubsystemSpace (twoSidedMarkovShift T)) :
    (subshiftOfMarkovSubsystem Y : Set (ℤ → A)) =
      Subtype.val '' (Y : Set (TwoSidedMarkovSpace T)) :=
  rfl

@[simp, norm_cast]
lemma coe_subshiftOfMarkovSubsystem {T : A → A → Prop}
    (Y : SubsystemSpace (twoSidedMarkovShift T)) :
    ((subshiftOfMarkovSubsystem Y : Subshift A ℤ) : Set (ℤ → A)) =
      Subtype.val '' (Y : Set (TwoSidedMarkovSpace T)) :=
  rfl

@[simp, grind =]
lemma mem_subshiftOfMarkovSubsystem_iff {T : A → A → Prop}
    {Y : SubsystemSpace (twoSidedMarkovShift T)} {x : ℤ → A} :
    x ∈ subshiftOfMarkovSubsystem Y ↔ ∃ ω ∈ Y, ω.val = x :=
  Iff.rfl

/-- Every `Dynamics.subshiftOfMarkovSubsystem Y` is nonempty. -/
theorem nonempty_subshiftOfMarkovSubsystem {T : A → A → Prop}
    (Y : SubsystemSpace (twoSidedMarkovShift T)) :
    (subshiftOfMarkovSubsystem Y : Set (ℤ → A)).Nonempty :=
  Y.nonempty.image Subtype.val

/-- Every `Dynamics.subshiftOfMarkovSubsystem Y` is contained in `Dynamics.twoSidedMarkovSet T`. -/
theorem subshiftOfMarkovSubsystem_subset_twoSidedMarkovSet {T : A → A → Prop}
    (Y : SubsystemSpace (twoSidedMarkovShift T)) :
    (subshiftOfMarkovSubsystem Y : Set (ℤ → A)) ⊆ twoSidedMarkovSet T := by
  rintro _ ⟨ω, -, rfl⟩
  exact ω.property

/-- Canonical subsystem of `Dynamics.twoSidedMarkovShift T` associated with a nonempty two-sided
subshift `Z ⊆ twoSidedMarkovSet T` over a finite discrete alphabet. -/
def markovSubsystemOfSubshift [Finite A] {T : A → A → Prop} (Z : Subshift A ℤ)
    (hZ_ne : (Z : Set (ℤ → A)).Nonempty)
    (hZ_sub : (Z : Set (ℤ → A)) ⊆ twoSidedMarkovSet T) :
    SubsystemSpace (twoSidedMarkovShift T) where
  carrier := Subtype.val ⁻¹' (Z : Set (ℤ → A))
  isCompact' := (Z.isClosed.preimage continuous_subtypeVal).isCompact
  nonempty' := let ⟨x, hx⟩ := hZ_ne; ⟨⟨x, hZ_sub hx⟩, hx⟩
  image_eq' := by
    ext ω
    constructor
    · rintro ⟨η, hη, rfl⟩
      change twoSidedShift A η.val ∈ Z
      have hfun : twoSidedShift A η.val = SymbolicDynamics.FullShift.shift (1 : ℤ) η.val :=
        funext fun k ↦ by simp [twoSidedShift_apply, add_comm]
      rw [hfun]
      exact Z.mapsTo 1 hη
    · intro hω
      refine ⟨(twoSidedMarkovShift T).symm ω, ?_, (twoSidedMarkovShift T).apply_symm_apply ω⟩
      change (twoSidedShift A).symm ω.val ∈ Z
      have hfun : (twoSidedShift A).symm ω.val = SymbolicDynamics.FullShift.shift (-1 : ℤ) ω.val :=
        funext fun k ↦ by simp [twoSidedShift_symm_apply, sub_eq_add_neg, add_comm]
      rw [hfun]
      exact Z.mapsTo (-1) hω

lemma markovSubsystemOfSubshift_def [Finite A] {T : A → A → Prop} (Z : Subshift A ℤ)
    (hZ_ne : (Z : Set (ℤ → A)).Nonempty)
    (hZ_sub : (Z : Set (ℤ → A)) ⊆ twoSidedMarkovSet T) :
    (markovSubsystemOfSubshift Z hZ_ne hZ_sub : Set (TwoSidedMarkovSpace T)) =
      Subtype.val ⁻¹' (Z : Set (ℤ → A)) :=
  rfl

@[simp, norm_cast]
lemma coe_markovSubsystemOfSubshift [Finite A] {T : A → A → Prop} (Z : Subshift A ℤ)
    (hZ_ne : (Z : Set (ℤ → A)).Nonempty)
    (hZ_sub : (Z : Set (ℤ → A)) ⊆ twoSidedMarkovSet T) :
    ((markovSubsystemOfSubshift Z hZ_ne hZ_sub : SubsystemSpace (twoSidedMarkovShift T)) :
      Set (TwoSidedMarkovSpace T)) = Subtype.val ⁻¹' (Z : Set (ℤ → A)) :=
  rfl

@[simp]
theorem subshiftOfMarkovSubsystem_markovSubsystemOfSubshift [Finite A] {T : A → A → Prop}
    (Z : Subshift A ℤ) (hZ_ne : (Z : Set (ℤ → A)).Nonempty)
    (hZ_sub : (Z : Set (ℤ → A)) ⊆ twoSidedMarkovSet T) :
    subshiftOfMarkovSubsystem (markovSubsystemOfSubshift Z hZ_ne hZ_sub) = Z := by
  ext x
  simp only [mem_subshiftOfMarkovSubsystem_iff]
  exact ⟨fun ⟨ω, hω, h⟩ ↦ h ▸ hω, fun hx ↦ ⟨⟨x, hZ_sub hx⟩, hx, rfl⟩⟩

end SubshiftBridge

/-! ### 2. Rauzy Overlap Relation and Primitivity -/

section RauzyPrimitivity

variable {A : Type*}

/-- The length-`L₀` Rauzy overlap transition relation on a set `V` of words: `u` transitions to `v`
when dropping the first letter of `u` equals the length-`(L₀ - 1)` prefix of `v`. -/
def rauzyOverlapRel (L₀ : ℕ) (V : Set (List A)) (u v : V) : Prop :=
  u.val.drop 1 = v.val.take (L₀ - 1)

lemma rauzyOverlapRel_def (L₀ : ℕ) (V : Set (List A)) (u v : V) :
    rauzyOverlapRel L₀ V u v = (u.val.drop 1 = v.val.take (L₀ - 1)) :=
  rfl

@[simp, grind =]
lemma rauzyOverlapRel_iff {L₀ : ℕ} {V : Set (List A)} {u v : V} :
    rauzyOverlapRel L₀ V u v ↔ u.val.drop 1 = v.val.take (L₀ - 1) :=
  Iff.rfl

private lemma isOpen_biSlice_cylinder_markov [TopologicalSpace A] [DiscreteTopology A]
    {T : A → A → Prop} (W : SubsystemSpace (twoSidedMarkovShift T)) (L₀ : ℕ) (w : List A) :
    IsOpen {ω : W | InfiniteWord.biSlice ω.val.val 0 L₀ = w} := by
  rw [isOpen_iff_forall_mem_open]
  intro ω hω
  let U : Set W :=
    Subtype.val ⁻¹' (Subtype.val ⁻¹' cylinder (Finset.Ico (0 : ℤ) (L₀ : ℤ)) ω.val.val)
  refine ⟨U, fun η hη ↦ ?_, (isOpen_cylinder _ _).preimage
    (continuous_subtypeVal.comp continuous_subtypeVal), fun _ _ ↦ rfl⟩
  rw [← hω]
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice, zero_add]
  have hk' : k < L₀ := by simpa [InfiniteWord.length_biSlice] using hk
  exact hη (k : ℤ) (Finset.mem_Ico.mpr ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr hk'⟩)

private lemma rauzyOverlapRel_biSlice_step [TopologicalSpace A] [DiscreteTopology A]
    {T : A → A → Prop} {W : SubsystemSpace (twoSidedMarkovShift T)} {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    (ω : W) (j : ℤ) :
    let V := (subshiftOfMarkovSubsystem W).biLanguageOfLength L₀
    rauzyOverlapRel L₀ V
      ⟨InfiniteWord.biSlice ω.val.val j L₀, ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩, j, rfl⟩⟩
      ⟨InfiniteWord.biSlice ω.val.val (j + 1) L₀, ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩, j +
          1, rfl⟩⟩ := by
  rw [rauzyOverlapRel_iff, InfiniteWord.biSlice_drop, InfiniteWord.biSlice_take,
    Nat.min_eq_left (by omega)]
  rfl

private lemma pow_transitionMatrix_rauzyOverlapRel_pos [TopologicalSpace A] [DiscreteTopology A]
    {T : A → A → Prop} {W : SubsystemSpace (twoSidedMarkovShift T)} {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    [Fintype ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)]
    [DecidableEq ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)]
    (ω : W) {k : ℕ} (hk : 1 ≤ k) :
    0 < ((Matrix.transitionMatrix ℝ
      (rauzyOverlapRel L₀ ((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀))) ^ k)
      ⟨InfiniteWord.biSlice ω.val.val 0 L₀, ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩, 0, rfl⟩⟩
      ⟨InfiniteWord.biSlice ω.val.val (k : ℤ) L₀, ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩,
          (k : ℤ), rfl⟩⟩ := by
  have hM_nn : ∀ u v : ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀),
      0 ≤ Matrix.transitionMatrix ℝ
        (rauzyOverlapRel L₀ ((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)) u v :=
    Matrix.transitionMatrix_nonneg ℝ _
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      rw [zero_add, pow_one, Matrix.transitionMatrix_pos_iff]
      simpa only [Nat.cast_one, zero_add] using rauzyOverlapRel_biSlice_step hL₀ ω 0
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      let mid : ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀) :=
        ⟨InfiniteWord.biSlice ω.val.val (m : ℤ) L₀, ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩,
            (m : ℤ), rfl⟩⟩
      let target : ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀) :=
        ⟨InfiniteWord.biSlice ω.val.val ((m + 1 : ℕ) : ℤ) L₀,
          ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩, ((m + 1 : ℕ) : ℤ), rfl⟩⟩
      have hmid_step : 0 < Matrix.transitionMatrix ℝ
          (rauzyOverlapRel L₀ ((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀))
          mid target := by
        rw [Matrix.transitionMatrix_pos_iff]
        dsimp only [mid, target]
        simpa only [Nat.cast_add, Nat.cast_one] using rauzyOverlapRel_biSlice_step hL₀ ω (m : ℤ)
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn m _ x) (hM_nn x _))
        ⟨mid, Finset.mem_univ mid, mul_pos (ih hm1) hmid_step⟩

/-- For any infinite totally transitive subsystem `W` of `Dynamics.twoSidedMarkovShift T` and any
word length `L₀ ≥ 2`, the length-`L₀` Rauzy overlap transition matrix is primitive and its vertex
set of `L₀`-words is nontrivial. -/
theorem isPrimitive_rauzyRel_of_mem_infiniteTotallyTransitive
    [TopologicalSpace A] [DiscreteTopology A] {T : A → A → Prop}
    {W : SubsystemSpace (twoSidedMarkovShift T)}
    (hW : W ∈ infiniteTotallyTransitiveSubsystems (twoSidedMarkovShift T))
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    [Fintype ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)]
    [DecidableEq ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)] :
    (Matrix.transitionMatrix ℝ
        (rauzyOverlapRel L₀ ((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀))).IsPrimitive ∧
      Nontrivial ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀) := by
  let M : Matrix ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)
      ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀) ℝ :=
    Matrix.transitionMatrix ℝ
      (rauzyOverlapRel L₀ ((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀))
  have hM_nn : ∀ u v, 0 ≤ M u v := Matrix.transitionMatrix_nonneg ℝ _
  have hW_tot : IsTotallyTransitive (⇑W.restrictHomeomorph) := hW.1
  have hW_inf : (W : Set (TwoSidedMarkovSpace T)).Infinite := hW.2
  have hnt : Nontrivial ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀) := by
    obtain ⟨ω₁, hω₁, ω₂, hω₂, hne⟩ := hW_inf.nontrivial
    have hfn : ω₁.val ≠ ω₂.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hfn
    refine ⟨⟨InfiniteWord.biSlice ω₁.val k L₀, ⟨ω₁.val, ⟨ω₁, hω₁, rfl⟩, k, rfl⟩⟩,
      ⟨InfiniteWord.biSlice ω₂.val k L₀, ⟨ω₂.val, ⟨ω₂, hω₂, rfl⟩, k, rfl⟩⟩, fun heq ↦ hk ?_⟩
    have hget := congrArg (fun l : ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀) ↦
      l.val[0]?) heq
    rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
      List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; omega),
      InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice, Nat.cast_zero, add_zero] at hget
    exact Option.some.inj hget
  have hcyl_ne : ∀ u : ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀),
      ({ω : W | InfiniteWord.biSlice ω.val.val 0 L₀ = u.val}).Nonempty := by
    intro u
    obtain ⟨_, ⟨ω, hω, rfl⟩, hslice⟩ := Subshift.mem_biLanguageOfLength_iff_zero.mp u.property
    exact ⟨⟨ω, hω⟩, hslice⟩
  have hpow_step : ∀ (u v : ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)) (m : ℕ),
      0 < m → ∃ k : ℕ, 1 ≤ k ∧ 0 < (M ^ (m * k)) u v := by
    intro u v m hm
    have htr_m : IsTopologicallyTransitive ⇑(W.restrictHomeomorph ^ m) := by
      have hfun : ⇑(W.restrictHomeomorph ^ m) = (⇑W.restrictHomeomorph)^[m] :=
        funext fun y ↦ homeomorph_pow_eq_iterate W.restrictHomeomorph m y
      rw [hfun]
      exact hW_tot m hm
    obtain ⟨k, hk_pos, _, ⟨ω, hωu, rfl⟩, hωv⟩ :=
      (isTopologicallyTransitive_iff_exists_pos.mp htr_m)
        {ω : W | InfiniteWord.biSlice ω.val.val 0 L₀ = u.val}
        {ω : W | InfiniteWord.biSlice ω.val.val 0 L₀ = v.val}
        (isOpen_biSlice_cylinder_markov W L₀ u.val) (hcyl_ne u)
        (isOpen_biSlice_cylinder_markov W L₀ v.val) (hcyl_ne v)
    have hmk_pos : 1 ≤ m * k := Nat.mul_pos hm hk_pos
    have hpos : 0 < (M ^ (m * k))
        ⟨InfiniteWord.biSlice ω.val.val 0 L₀, ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩, 0, rfl⟩⟩
        ⟨InfiniteWord.biSlice ω.val.val ((m * k : ℕ) : ℤ) L₀,
          ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩, ((m * k : ℕ) : ℤ), rfl⟩⟩ :=
      pow_transitionMatrix_rauzyOverlapRel_pos hL₀ ω hmk_pos
    have hu_eq : (⟨InfiniteWord.biSlice ω.val.val 0 L₀, ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩, 0,
        rfl⟩⟩ :
        ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)) = u :=
      Subtype.ext hωu
    have hv_eq :
        (⟨InfiniteWord.biSlice ω.val.val ((m * k : ℕ) : ℤ) L₀,
          ⟨ω.val.val, ⟨ω.val, ω.property, rfl⟩, ((m * k : ℕ) : ℤ), rfl⟩⟩ :
          ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)) = v := by
      apply Subtype.ext
      change InfiniteWord.biSlice ω.val.val ((m * k : ℕ) : ℤ) L₀ = v.val
      have hiter : ((⇑(W.restrictHomeomorph ^ m))^[k] ω : W) =
          (⇑W.restrictHomeomorph)^[m * k] ω := by
        have hfun : ⇑(W.restrictHomeomorph ^ m) = (⇑W.restrictHomeomorph)^[m] :=
          funext fun y ↦ homeomorph_pow_eq_iterate W.restrictHomeomorph m y
        rw [hfun, ← Function.iterate_mul, mul_comm]
      rw [hiter] at hωv
      change InfiniteWord.biSlice (((⇑W.restrictHomeomorph)^[m * k] ω : W) :
        TwoSidedMarkovSpace T).val 0 L₀ = v.val at hωv
      have hfun : (((⇑W.restrictHomeomorph)^[m * k] ω : W) : TwoSidedMarkovSpace T).val =
          fun j : ℤ ↦ ω.val.val (j + ((m * k : ℕ) : ℤ)) := funext fun j ↦ by
        rw [W.coe_restrictHomeomorph_iterate, twoSidedMarkovShift_iterate_coe_apply]
      rw [hfun, InfiniteWord.biSlice_shift, zero_add] at hωv
      exact hωv
    rw [hu_eq, hv_eq] at hpos
    exact ⟨k, hk_pos, hpos⟩
  have hirr : M.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hM_nn]
    intro u v
    obtain ⟨k, hk, hpos⟩ := hpow_step u v 1 Nat.one_pos
    exact ⟨k, hk, by simpa only [one_mul] using hpos⟩
  have hper : Matrix.matrixPeriod M = 1 := by
    obtain ⟨u⟩ : Nonempty ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀) := inferInstance
    obtain ⟨ω₀, hω₀⟩ := hcyl_ne u
    let v : ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀) :=
      ⟨InfiniteWord.biSlice ω₀.val.val 1 L₀, ⟨ω₀.val.val, ⟨ω₀.val, ω₀.property, rfl⟩, 1, rfl⟩⟩
    have huv1 : 0 < (M ^ 1) u v := by
      have h : 0 < (M ^ 1)
          ⟨InfiniteWord.biSlice ω₀.val.val 0 L₀, ⟨ω₀.val.val, ⟨ω₀.val, ω₀.property, rfl⟩, 0, rfl⟩⟩
          ⟨InfiniteWord.biSlice ω₀.val.val ((1 : ℕ) : ℤ) L₀,
            ⟨ω₀.val.val, ⟨ω₀.val, ω₀.property, rfl⟩, ((1 : ℕ) : ℤ), rfl⟩⟩ :=
        pow_transitionMatrix_rauzyOverlapRel_pos hL₀ ω₀ le_rfl
      have hu0 : (⟨InfiniteWord.biSlice ω₀.val.val 0 L₀,
          ⟨ω₀.val.val, ⟨ω₀.val, ω₀.property, rfl⟩, 0, rfl⟩⟩ :
          ↥((subshiftOfMarkovSubsystem W).biLanguageOfLength L₀)) = u := Subtype.ext hω₀
      simpa only [hu0, Nat.cast_one] using h
    obtain ⟨r, hr1, hvu⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hM_nn).mp hirr v u
    have h1r : 0 < (M ^ (1 + r)) u u := Matrix.pow_apply_add_pos_of_pos hM_nn huv1 hvu
    have hp_eq : Matrix.matrixPeriod M = Matrix.statePeriod M u :=
      Matrix.matrixPeriod_eq_statePeriod hirr u
    have hp_dvd_1r : Matrix.matrixPeriod M ∣ 1 + r := by
      rw [hp_eq]
      exact Matrix.statePeriod_dvd_of_pow_pos (by omega) h1r
    have hp_pos : 0 < Matrix.matrixPeriod M := Nat.pos_of_dvd_of_pos hp_dvd_1r (by omega)
    obtain ⟨k, hk1, huv_pk⟩ := hpow_step u v (Matrix.matrixPeriod M) hp_pos
    have hpk_r : 0 < (M ^ (Matrix.matrixPeriod M * k + r)) u u :=
      Matrix.pow_apply_add_pos_of_pos hM_nn huv_pk hvu
    have hp_dvd_pkr : Matrix.matrixPeriod M ∣ Matrix.matrixPeriod M * k + r := by
      have h1 : Matrix.statePeriod M u ∣ Matrix.matrixPeriod M * k + r :=
        Matrix.statePeriod_dvd_of_pow_pos (by omega) hpk_r
      rwa [← hp_eq] at h1
    have hp_dvd_r : Matrix.matrixPeriod M ∣ r :=
      (Nat.dvd_add_right (dvd_mul_right (Matrix.matrixPeriod M) k)).mp hp_dvd_pkr
    have hp_dvd_1 : Matrix.matrixPeriod M ∣ 1 := (Nat.dvd_add_left hp_dvd_r).mp hp_dvd_1r
    exact Nat.dvd_one.mp hp_dvd_1
  exact ⟨Matrix.isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one hirr hper, hnt⟩

end RauzyPrimitivity

/-! ### 3. Clopen Coordinate Radius and Krieger's Clopen Marker Lemma -/

section SubshiftHomeomorph

variable {B : Type*} [TopologicalSpace B]

/-- The unit left-shift homeomorphism `x ↦ S.restrictShift 1 x` on a two-sided subshift `S`. -/
def subshiftShiftHomeomorph (S : Subshift B ℤ) : S ≃ₜ S where
  toFun := S.restrictShift 1
  invFun := S.restrictShift (-1)
  left_inv x := by
    rw [← Subshift.restrictShift_add, add_neg_cancel, Subshift.restrictShift_zero]
  right_inv x := by
    rw [← Subshift.restrictShift_add, neg_add_cancel, Subshift.restrictShift_zero]
  continuous_toFun := S.continuous_restrictShift 1
  continuous_invFun := S.continuous_restrictShift (-1)

lemma subshiftShiftHomeomorph_def (S : Subshift B ℤ) :
    (subshiftShiftHomeomorph S : S → S) = S.restrictShift 1 :=
  rfl

@[simp, grind =]
lemma subshiftShiftHomeomorph_apply (S : Subshift B ℤ) (x : S) :
    subshiftShiftHomeomorph S x = S.restrictShift 1 x :=
  rfl

@[simp, grind =]
lemma subshiftShiftHomeomorph_symm_apply (S : Subshift B ℤ) (x : S) :
    (subshiftShiftHomeomorph S).symm x = S.restrictShift (-1) x :=
  rfl

@[simp, grind =]
lemma subshiftShiftHomeomorph_zpow_apply (S : Subshift B ℤ) (n : ℤ) (x : S) :
    (subshiftShiftHomeomorph S ^ n) x = S.restrictShift n x := by
  have hnat : ∀ k : ℕ, ((subshiftShiftHomeomorph S : S → S)^[k]) x = S.restrictShift (k : ℤ) x :=
    fun k ↦ S.restrictShift_iterate k x
  have hneg : ∀ k : ℕ, (((subshiftShiftHomeomorph S).symm : S → S)^[k]) x =
      S.restrictShift (-(k : ℤ)) x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, subshiftShiftHomeomorph_symm_apply,
        ← Subshift.restrictShift_add]
      congr 1; omega
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate]
    exact hnat k
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl, zpow_neg, ← inv_zpow,
      show (subshiftShiftHomeomorph S)⁻¹ = (subshiftShiftHomeomorph S).symm from rfl,
      homeomorph_zpow_natCast_eq_iterate]
    exact hneg (k + 1)

private lemma exists_cylinder_radius_mem_open {S : Subshift B ℤ} {U : Set S} (hU : IsOpen U)
    {x : S} (hx : x ∈ U) :
    ∃ r : ℕ, {y : S | ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ (r : ℤ) → y.val k = x.val k} ⊆ U := by
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  have hxV : x.val ∈ V := by rwa [← hVU] at hx
  obtain ⟨I, _, hI_open, hI_sub⟩ := isOpen_pi_iff.mp hV x.val hxV
  let r : ℕ := I.sup Int.natAbs
  refine ⟨r, fun y hy ↦ ?_⟩
  rw [← hVU]
  refine hI_sub fun k hk ↦ ?_
  have habs : k.natAbs ≤ r := Finset.le_sup (f := Int.natAbs) (Finset.mem_coe.mp hk)
  have heq : y.val k = x.val k := hy k (by omega) (by omega)
  exact heq.symm ▸ (hI_open k (Finset.mem_coe.mp hk)).2

/-- Given a clopen marker set `F : Set S` from `Dynamics.exists_clopen_marker_of_aperiodic`, every
point `x ∈ F` has a first positive return time `g` to `F` satisfying `N ≤ g ≤ 2 * N - 1`. -/
theorem clopen_marker_return_gap {S : Subshift B ℤ} {F : Set S} {N : ℕ} (hN : 1 ≤ N)
    (hsep : ∀ x ∈ F, ∀ k : ℕ, 1 ≤ k → k < N → (S.restrictShift (1 : ℤ))^[k] x ∉ F)
    (hfwd : ∀ x : S, ∃ k : ℕ, k ≤ 2 * N - 2 ∧ (S.restrictShift (1 : ℤ))^[k] x ∈ F)
    {x : S} (hx : x ∈ F) :
    ∃ g : ℕ, N ≤ g ∧ g ≤ 2 * N - 1 ∧ (S.restrictShift (1 : ℤ))^[g] x ∈ F ∧
      ∀ k : ℕ, 1 ≤ k → k < g → (S.restrictShift (1 : ℤ))^[k] x ∉ F := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (S.restrictShift (1 : ℤ))^[m] x ∈ F := by
    obtain ⟨k, hk, hmem⟩ := hfwd (S.restrictShift (1 : ℤ) x)
    refine ⟨k + 1, Nat.succ_pos k, ?_⟩
    simpa only [Function.iterate_succ_apply] using hmem
  let g : ℕ := Nat.find hex
  have hg_spec : 1 ≤ g ∧ (S.restrictShift (1 : ℤ))^[g] x ∈ F := Nat.find_spec hex
  have hg_min : ∀ k : ℕ, 1 ≤ k → k < g → (S.restrictShift (1 : ℤ))^[k] x ∉ F := fun k hk1 hkg h ↦
    Nat.find_min hex hkg ⟨hk1, h⟩
  have hg_ge : N ≤ g := by
    by_contra hlt
    exact hsep x hx g hg_spec.1 (not_le.mp hlt) hg_spec.2
  have hg_le : g ≤ 2 * N - 1 := by
    obtain ⟨k, hk, hmem⟩ := hfwd (S.restrictShift (1 : ℤ) x)
    have hle : g ≤ k + 1 :=
      Nat.find_min' hex ⟨Nat.succ_pos k, by simpa only [Function.iterate_succ_apply] using hmem⟩
    omega
  exact ⟨g, hg_ge, hg_le, hg_spec.2, hg_min⟩

end SubshiftHomeomorph

section ClopenMarker

variable {B : Type*} [TopologicalSpace B] [DiscreteTopology B]

private lemma isClopen_symmCylinder (S : Subshift B ℤ) (r : ℕ) (x : S) :
    IsClopen {y : S | ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ (r : ℤ) → y.val k = x.val k} := by
  have heq : {y : S | ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ (r : ℤ) → y.val k = x.val k} =
      ⋂ k ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (fun y : S ↦ y.val k) ⁻¹' {x.val k} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_Icc, mem_preimage, mem_singleton_iff]
    exact ⟨fun h k hk ↦ h k hk.1 hk.2, fun h k h1 h2 ↦ h k ⟨h1, h2⟩⟩
  rw [heq]
  exact (Finset.Icc (-(r : ℤ)) (r : ℤ)).finite_toSet.isClopen_biInter fun k _ ↦
    (isClopen_discrete _).preimage ((continuous_apply k).comp continuous_subtypeVal)

/-- Every clopen subset `F` of a two-sided subshift `S` over a finite discrete alphabet depends
only on a symmetric finite coordinate window `[-R, R]`. -/
theorem exists_radius_mem_clopen_subshift [Finite B] {S : Subshift B ℤ} {F : Set S}
    (hF : IsClopen F) :
    ∃ R : ℕ, ∀ x y : S,
      (∀ k : ℤ, -(R : ℤ) ≤ k → k ≤ (R : ℤ) → x.val k = y.val k) → (x ∈ F ↔ y ∈ F) := by
  have hcov : ∀ x : S, ∃ r : ℕ,
      (x ∈ F → {y : S | ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ (r : ℤ) → y.val k = x.val k} ⊆ F) ∧
      (x ∉ F → {y : S | ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ (r : ℤ) → y.val k = x.val k} ⊆ Fᶜ) := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨r, hr⟩ := exists_cylinder_radius_mem_open hF.isOpen hx
      exact ⟨r, fun _ ↦ hr, fun h ↦ absurd hx h⟩
    · obtain ⟨r, hr⟩ := exists_cylinder_radius_mem_open hF.isClosed.isOpen_compl hx
      exact ⟨r, fun h ↦ absurd h hx, fun _ ↦ hr⟩
  choose rad hrad using hcov
  let U : S → Set S := fun x ↦
    {y : S | ∀ k : ℤ, -(rad x : ℤ) ≤ k → k ≤ (rad x : ℤ) → y.val k = x.val k}
  have hU_open : ∀ x : S, IsOpen (U x) := fun x ↦ (isClopen_symmCylinder S (rad x) x).isOpen
  have hU_cov : (Set.univ : Set S) ⊆ ⋃ x : S, U x := fun x _ ↦
    mem_iUnion.mpr ⟨x, fun _ _ _ ↦ rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let R : ℕ := t.sup rad
  refine ⟨R, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz_t, hxz⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  have hrad_le : rad z ≤ R := Finset.le_sup (f := rad) hz_t
  have hyz : y ∈ U z := fun k hk1 hk2 ↦
    (hxy k (by omega) (by omega)).symm.trans (hxz k hk1 hk2)
  by_cases hzF : z ∈ F
  · exact iff_of_true ((hrad z).1 hzF hxz) ((hrad z).1 hzF hyz)
  · exact iff_of_false ((hrad z).2 hzF hxz) ((hrad z).2 hzF hyz)

/-- **Krieger's Clopen Marker Lemma**: for every aperiodic two-sided subshift `S` over a finite
discrete alphabet and every `N ≥ 1`, there exists a clopen marker set `F : Set S` such that:
- distinct visits to `F` along any orbit are separated by at least `N` steps;
- every point visits `F` within `[0, 2 * N - 2]` steps forward and within `[0, 2 * N - 2]` steps
  backward. -/
theorem exists_clopen_marker_of_aperiodic [Finite B] (S : Subshift B ℤ)
    (haper : ∀ x : S, ∀ q : ℕ, 0 < q → (S.restrictShift (1 : ℤ))^[q] x ≠ x)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ F : Set S, IsClopen F ∧
      (∀ x ∈ F, ∀ k : ℕ, 1 ≤ k → k < N → (S.restrictShift (1 : ℤ))^[k] x ∉ F) ∧
      (∀ x : S, ∃ k : ℕ, k ≤ 2 * N - 2 ∧ (S.restrictShift (1 : ℤ))^[k] x ∈ F) ∧
      (∀ x : S, ∃ k : ℕ, k ≤ 2 * N - 2 ∧ S.restrictShift (-(k : ℤ)) x ∈ F) := by
  let T := subshiftShiftHomeomorph S
  have hT_iter : ∀ (k : ℕ) (x : S), (T : S → S)^[k] x = (S.restrictShift (1 : ℤ))^[k] x :=
    fun _ _ ↦ rfl
  have hT_zpow : ∀ (n : ℤ) (x : S), (T ^ n) x = S.restrictShift n x :=
    subshiftShiftHomeomorph_zpow_apply S
  have hloc : ∀ x : S, ∃ U : Set S, IsClopen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ k : ℕ, 1 ≤ k → k < N → (T : S → S)^[k] y ∉ U := by
    intro x
    have hsep : ∀ k : ℕ, 1 ≤ k → k < N → ∃ r : ℕ,
        ∀ y : S, (∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) → y.val j = x.val j) →
          ¬ (∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) → ((T : S → S)^[k] y).val j = x.val j) := by
      intro k hk1 _
      have hne : (S.restrictShift (1 : ℤ))^[k] x ≠ x := haper x k hk1
      have hfn : (((S.restrictShift (1 : ℤ))^[k] x : S) : ℤ → B) ≠ x.val := fun h ↦
        hne (Subtype.ext h)
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hfn
      refine ⟨j₀.natAbs + k, fun y hy hTy ↦ hj₀ ?_⟩
      have h1 : y.val (j₀ + (k : ℤ)) = x.val (j₀ + (k : ℤ)) :=
          hy (j₀ + (k : ℤ)) (by omega) (by omega)
      have h2 : (((T : S → S)^[k] y : S) : ℤ → B) j₀ = x.val j₀ :=
        hTy j₀ (by omega) (by omega)
      rw [hT_iter, Subshift.coe_restrictShift_iterate, shift_apply, add_comm] at h2
      have h3 : (((S.restrictShift (1 : ℤ))^[k] x : S) : ℤ → B) j₀ = x.val (j₀ + (k : ℤ)) := by
        rw [Subshift.coe_restrictShift_iterate, shift_apply, add_comm]
      rw [h3, ← h1, h2]
    let radk : ℕ → ℕ := fun k ↦
      if h : 1 ≤ k ∧ k < N then (hsep k h.1 h.2).choose else 0
    let r : ℕ := (Finset.range N).sup radk
    refine ⟨{y : S | ∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) → y.val j = x.val j},
      isClopen_symmCylinder S r x, fun _ _ _ ↦ rfl, fun y hy k hk1 hkN hTy ↦ ?_⟩
    have hrk : radk k ≤ r := Finset.le_sup (f := radk) (Finset.mem_range.mpr hkN)
    have hrk_eq : radk k = (hsep k hk1 hkN).choose := dite_eq_left ⟨hk1, hkN⟩
    exact (hsep k hk1 hkN).choose_spec y
      (fun j hj1 hj2 ↦ hy j (by omega) (by omega))
      (fun j hj1 hj2 ↦ hTy j (by omega) (by omega))
  choose U hU_clopen hU_mem hU_sep using hloc
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover U (fun x ↦ (hU_clopen x).isOpen)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hU_mem x⟩)
  let xs : List S := t.toList
  have hxs_cov : ∀ x : S, ∃ i : Fin xs.length, x ∈ U xs[i] := by
    intro x
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hzt)
    exact ⟨⟨i, hi⟩, hxz⟩
  let bad : Set S → Set S := fun E ↦
    ⋃ j ∈ Finset.Icc (-((N - 1 : ℕ) : ℤ)) ((N - 1 : ℕ) : ℤ), (T ^ j) '' E
  let step : List S → Set S := fun l ↦
    l.foldl (fun E z ↦ E ∪ (U z \ bad E)) ∅
  have hstep_props : ∀ l : List S,
      IsClopen (step l) ∧
      (∀ y ∈ step l, ∀ k : ℕ, 1 ≤ k → k < N → (T : S → S)^[k] y ∉ step l) ∧
      (∀ z ∈ l, ∀ y ∈ U z, ∃ j : ℤ, -((N - 1 : ℕ) : ℤ) ≤ j ∧ j ≤ ((N - 1 : ℕ) : ℤ) ∧
        (T ^ j) y ∈ step l) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨isClopen_empty, fun _ h ↦ h.elim, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | append_singleton l z ih =>
      obtain ⟨hE_clopen, hE_sep, hE_cov⟩ := ih
      have hfold : step (l ++ [z]) = step l ∪ (U z \ bad (step l)) := by
        simp [step]
      rw [hfold]
      set E := step l
      have hbad_clopen : IsClopen (bad E) :=
        (Finset.Icc (-((N - 1 : ℕ) : ℤ)) ((N - 1 : ℕ) : ℤ)).finite_toSet.isClopen_biUnion
          fun j _ ↦ ⟨(T ^ j).isClosed_image.mpr hE_clopen.isClosed,
            (T ^ j).isOpen_image.mpr hE_clopen.isOpen⟩
      refine ⟨hE_clopen.union ((hU_clopen z).diff hbad_clopen), ?_, ?_⟩
      · intro y hy k hk1 hkN hTy
        rcases hy with hyE | ⟨hyU, hyNB⟩
        · rcases hTy with hTyE | ⟨_, hTyNB⟩
          · exact hE_sep y hyE k hk1 hkN hTyE
          · refine hTyNB (mem_iUnion₂.mpr ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              y, hyE, ?_⟩)
            rw [homeomorph_zpow_natCast_eq_iterate]
        · rcases hTy with hTyE | ⟨hTyU, _⟩
          · refine hyNB (mem_iUnion₂.mpr ⟨-(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              (T : S → S)^[k] y, hTyE, ?_⟩)
            rw [← homeomorph_zpow_natCast_eq_iterate T k y, ← Homeomorph.mul_apply, ← zpow_add,
              neg_add_cancel, zpow_zero, Homeomorph.one_apply]
          · exact hU_sep z y hyU k hk1 hkN hTyU
      · intro w hw y hyU
        rcases List.mem_append.mp hw with hwl | hwz
        · obtain ⟨j, hj1, hj2, hmem⟩ := hE_cov w hwl y hyU
          exact ⟨j, hj1, hj2, Or.inl hmem⟩
        · obtain rfl : w = z := List.mem_singleton.mp hwz
          by_cases hyb : y ∈ bad E
          · obtain ⟨j, hjI, u, huE, huj⟩ := mem_iUnion₂.mp hyb
            obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hjI
            refine ⟨-j, by omega, by omega, Or.inl ?_⟩
            rw [← huj, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
              Homeomorph.one_apply]
            exact huE
          · exact ⟨0, by omega, by omega, Or.inr ⟨hyU, hyb⟩⟩
  obtain ⟨hF_clopen, hF_sep, hF_cov_list⟩ := hstep_props xs
  let F : Set S := step xs
  have hF_symm : ∀ x : S, ∃ j : ℤ, -((N - 1 : ℕ) : ℤ) ≤ j ∧ j ≤ ((N - 1 : ℕ) : ℤ) ∧
      (T ^ j) x ∈ F := fun x ↦ by
    obtain ⟨i, hi⟩ := hxs_cov x
    exact hF_cov_list xs[i] (List.getElem_mem i.isLt) x hi
  refine ⟨F, hF_clopen, hF_sep, ?_, ?_⟩
  · intro x
    obtain ⟨j, hj1, hj2, hmem⟩ := hF_symm ((T ^ ((N - 1 : ℕ) : ℤ)) x)
    have hnn : 0 ≤ j + ((N - 1 : ℕ) : ℤ) := by omega
    refine ⟨(j + ((N - 1 : ℕ) : ℤ)).toNat, by omega, ?_⟩
    rw [← hT_iter, ← homeomorph_zpow_natCast_eq_iterate, Int.toNat_of_nonneg hnn]
    simpa only [← Homeomorph.mul_apply, ← zpow_add] using hmem
  · intro x
    obtain ⟨j, hj1, hj2, hmem⟩ := hF_symm ((T ^ (-((N - 1 : ℕ) : ℤ))) x)
    have hnn : 0 ≤ ((N - 1 : ℕ) : ℤ) - j := by omega
    refine ⟨(((N - 1 : ℕ) : ℤ) - j).toNat, by omega, ?_⟩
    rw [← hT_zpow, Int.toNat_of_nonneg hnn]
    have hexp : -(((N - 1 : ℕ) : ℤ) - j) = j + -((N - 1 : ℕ) : ℤ) := by omega
    rw [hexp]
    simpa only [← Homeomorph.mul_apply, ← zpow_add] using hmem

end ClopenMarker

end Dynamics
