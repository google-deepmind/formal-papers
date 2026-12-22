module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Two-Sided Subshifts: Language, Minimality, Oxtoby Unique Ergodicity, and Morse–Hedlund

Connects two-sided symbolic dynamics (`SymbolicDynamics.FullShift.Subshift α ℤ`), bi-infinite word
combinatorics (`InfiniteWord`), minimality (`Dynamics.IsMinimalSubset`), and unique/strict
ergodicity (`MeasureTheory.IsUniquelyErgodic`, `MeasureTheory.IsStrictlyErgodic`):
two-sided languages/complexity and compactness extension (`Subshift.ofBiFactors`),
minimality–uniform recurrence equivalences, Oxtoby's combinatorial criterion for unique/strict
ergodicity, two-sided Morse–Hedlund finiteness and sublinear sharpness, and `Bool` witnesses.

## Main declarations

* `mem_hull_singleton_iff`, `mem_hull_singleton_iff_biLanguage_subset`,
  `Subshift.biLanguageOfLength`, `Subshift.biLanguage`, `Subshift.biComplexity`,
  `Subshift.ofBiFactors`, `Subshift.nonempty_ofBiFactors`,
  `Subshift.exists_mem_ofBiFactors_biSlice_zero`, `Subshift.biLanguage_ofBiFactors`.
* `Subshift.isMinimalSubset_restrictShift_iff_forall_subshift`,
  `Subshift.isMinimalSubset_restrictShift_iff_biLanguage_eq`,
  `Subshift.isMinimalSubset_restrictShift_iff_forall_exists_infix`,
  `Subshift.isMinimalSubset_restrictShift_iff_forall_isUniformlyRecurrent`,
  `isUniformlyRecurrentBiInfinite_iff_isMinimalSubset_hull`.
* `Subshift.isUniquelyErgodic_restrictShift_iff_uniform_wordFrequency`,
  `Subshift.isUniquelyErgodic_restrictShift_iff_forall_eps`,
  `isUniquelyErgodic_hull_singleton_iff_uniform_wordFrequency`,
  `isUniquelyErgodic_hull_singleton_iff_forall_eps`, `Subshift.isStrictlyErgodic_restrictShift_iff`.
* `Subshift.biComplexity_eq_of_succ_eq`, `Subshift.finite_of_biComplexity_le`,
  `Subshift.bddAbove_range_biComplexity_of_le`,
  `not_asymptoticEquiv_biComplexity_of_sublinear_unbounded`.
* `isStrictlyErgodic_hull_const_false`, `not_isMinimalSubset_twoConstSubshift`,
  `not_isUniquelyErgodic_twoConstSubshift`.

## References

* Thomas Garrity, Otto Vaughn Osterman, *On the Factor Complexity Associated with a Family of
  Multidimensional Continued Fraction Algorithms*, arXiv:2410.02032 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Function TopologicalSpace
open scoped Topology

namespace SymbolicDynamics.FullShift

/-! ### 1. Shift Iterates, Metrizability, Two-Sided Language, Complexity, and `ofBiFactors` -/

section BasicShift
variable {α : Type*}

/-- Shifting a bi-infinite word by `shift s` translates `InfiniteWord.biSlice` by `+ s`. -/
theorem biSlice_shift_int (w : ℤ → α) (s i : ℤ) (n : ℕ) :
    InfiniteWord.biSlice (shift s w) i n = InfiniteWord.biSlice w (i + s) n := by
  have hfun : shift s w = fun k ↦ w (k + s) := funext fun k ↦ by simp only [shift_apply, add_comm]
  rw [hfun, InfiniteWord.biSlice_shift]

/-- Iterating the unit restricted shift `n` times on `X` equals `restrictShift n`. -/
theorem Subshift.restrictShift_iterate [TopologicalSpace α] (X : Subshift α ℤ) (n : ℕ) (x : X) :
    (X.restrictShift (1 : ℤ))^[n] x = X.restrictShift (n : ℤ) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← Subshift.restrictShift_add]; congr 1

/-- Underlying configuration of the `n`-th iterate of the unit restricted shift on `X`. -/
@[simp] theorem Subshift.coe_restrictShift_iterate [TopologicalSpace α] (X : Subshift α ℤ) (n : ℕ)
    (x : X) : (((X.restrictShift (1 : ℤ))^[n] x : X) : ℤ → α) = shift (n : ℤ) x.val := by
  rw [Subshift.restrictShift_iterate, Subshift.coe_restrictShift]

/-- Every subshift over a metrizable alphabet and countable additive monoid is metrizable. -/
instance Subshift.instMetrizableSpace {G : Type*} [TopologicalSpace α]
    [TopologicalSpace.MetrizableSpace α] [Countable G] [AddMonoid G] (X : Subshift α G) :
    TopologicalSpace.MetrizableSpace X := by
  let _ : UniformSpace α := TopologicalSpace.pseudoMetrizableSpaceUniformity α
  have _ : Filter.IsCountablyGenerated (uniformity α) :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated α
  have _ : TopologicalSpace.PseudoMetrizableSpace (G → α) := UniformSpace.pseudoMetrizableSpace
  have _ : TopologicalSpace.MetrizableSpace (G → α) :=
    TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace

end BasicShift

section HullCharacterization
variable {α : Type*}

private lemma biSlice_eq_of_mem_cylinder_Ico {x y : ℤ → α} {a : ℤ} {n : ℕ}
    (h : y ∈ cylinder (Finset.Ico a (a + (n : ℤ))) x) :
    InfiniteWord.biSlice y a n = InfiniteWord.biSlice x a n :=
  List.ext_getElem (by simp) fun k hk _ ↦ by
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
    rw [InfiniteWord.length_biSlice] at hk
    exact h (a + (k : ℤ)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private lemma exists_cylinder_subset_of_isOpen [TopologicalSpace α] {V : Set (ℤ → α)}
    (hV : IsOpen V) {x : ℤ → α} (hx : x ∈ V) : ∃ U : Finset ℤ, cylinder U x ⊆ V :=
  let ⟨U, _, hu, hpi⟩ := isOpen_pi_iff.mp hV x hx
  ⟨U, fun _ hy ↦ hpi fun i hi ↦
    (hy i (Finset.mem_coe.mp hi)).symm ▸ (hu i (Finset.mem_coe.mp hi)).2⟩

private lemma shift_mem_cylinder_of_biSlice_eq {x y : ℤ → α} {U : Finset ℤ} (hUne : U.Nonempty)
    {i : ℤ} (hi : InfiniteWord.biSlice y i (U.max' hUne - U.min' hUne + 1).toNat =
      InfiniteWord.biSlice x (U.min' hUne) (U.max' hUne - U.min' hUne + 1).toNat) :
    shift (i - U.min' hUne) y ∈ cylinder U x := by
  let a : ℤ := U.min' hUne; let b : ℤ := U.max' hUne; let n : ℕ := (b - a + 1).toNat
  intro u hu; have ha := Finset.min'_le U u hu; have hb := Finset.le_max' U u hu
  let k : ℕ := (u - a).toNat
  have hk₁ : k < (InfiniteWord.biSlice y i n).length := by rw [InfiniteWord.length_biSlice]; omega
  have hk₂ : k < (InfiniteWord.biSlice x a n).length := by rw [InfiniteWord.length_biSlice]; omega
  have hget := congrArg (·[k]?) hi
  rw [List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
    InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hget
  rw [shift_apply, show i - a + u = i + (k : ℤ) by omega, Option.some.inj hget,
    show a + (k : ℤ) = u by omega]

variable [TopologicalSpace α] [DiscreteTopology α]

/-- A configuration `x` belongs to `Subshift.hull {w}` iff every finite slice of `x` occurs in `w`.
-/
theorem mem_hull_singleton_iff (w x : ℤ → α) :
    x ∈ Subshift.hull ({w} : Set (ℤ → α)) ↔
      ∀ (a : ℤ) (n : ℕ), InfiniteWord.biSlice x a n ∈ InfiniteWord.biLanguageOfLength w n := by
  rw [Subshift.mem_hull_iff, mem_closure_iff]
  refine ⟨fun hx a n ↦ ?_, fun hx V hVo hxV ↦ ?_⟩
  · obtain ⟨y, hy_cyl, hy_orb⟩ := hx _ (isOpen_cylinder (Finset.Ico a (a + (n : ℤ))) x)
      (fun _ _ ↦ rfl)
    rcases mem_iUnion.mp hy_orb with ⟨s, z, hz, rfl⟩
    have hzw : z = w := mem_singleton_iff.mp hz; subst hzw
    exact ⟨a + s, by rw [← biSlice_shift_int z s a n]; exact biSlice_eq_of_mem_cylinder_Ico hy_cyl⟩
  · obtain ⟨U, hU⟩ := exists_cylinder_subset_of_isOpen hVo hxV
    by_cases hUne : U.Nonempty
    · obtain ⟨i, hi⟩ := hx (U.min' hUne) (U.max' hUne - U.min' hUne + 1).toNat
      exact ⟨shift (i - U.min' hUne) w, hU (shift_mem_cylinder_of_biSlice_eq hUne hi),
        mem_iUnion.mpr ⟨i - U.min' hUne, w, rfl, rfl⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne; subst hUne
      exact ⟨shift 0 w, hU fun _ h ↦ (Finset.notMem_empty _ h).elim,
        mem_iUnion.mpr ⟨0, w, rfl, rfl⟩⟩

/-- A configuration `x` lies in `Subshift.hull {w}` iff `biLanguage x ⊆ biLanguage w`. -/
theorem mem_hull_singleton_iff_biLanguage_subset (w x : ℤ → α) :
    x ∈ Subshift.hull ({w} : Set (ℤ → α)) ↔
      InfiniteWord.biLanguage x ⊆ InfiniteWord.biLanguage w := by
  rw [mem_hull_singleton_iff]
  refine ⟨fun hx u ⟨a, ha⟩ ↦ by simpa [ha] using hx a u.length, fun h a n ↦ ?_⟩
  simpa [InfiniteWord.mem_biLanguage_iff] using
    h (show InfiniteWord.biSlice x a n ∈ InfiniteWord.biLanguage x from
      ⟨a, by rw [InfiniteWord.length_biSlice]⟩)
end HullCharacterization

section SubshiftLanguage
variable {α : Type*} [TopologicalSpace α]

/-- The set of length-`n` contiguous factors of configurations in `X : Subshift α ℤ`. -/
def Subshift.biLanguageOfLength (X : Subshift α ℤ) (n : ℕ) : Set (List α) :=
  {u | ∃ x ∈ X, ∃ i : ℤ, InfiniteWord.biSlice x i n = u}

theorem Subshift.biLanguageOfLength_def (X : Subshift α ℤ) (n : ℕ) :
    X.biLanguageOfLength n = {u | ∃ x ∈ X, ∃ i : ℤ, InfiniteWord.biSlice x i n = u} := rfl

@[simp, grind =] theorem Subshift.mem_biLanguageOfLength_iff {X : Subshift α ℤ} {n : ℕ}
    {u : List α} : u ∈ X.biLanguageOfLength n ↔
      ∃ x ∈ X, ∃ i : ℤ, InfiniteWord.biSlice x i n = u := Iff.rfl

/-- By shift invariance of `X`, `u ∈ X.biLanguageOfLength n` iff `u` occurs at `0` in some `x ∈ X`.
-/
theorem Subshift.mem_biLanguageOfLength_iff_zero {X : Subshift α ℤ} {n : ℕ} {u : List α} :
    u ∈ X.biLanguageOfLength n ↔ ∃ x ∈ X, InfiniteWord.biSlice x 0 n = u :=
  ⟨fun ⟨x, hx, i, hi⟩ ↦ ⟨shift i x, X.mapsTo i hx, by rw [biSlice_shift_int, zero_add, hi]⟩,
    fun ⟨x, hx, hx0⟩ ↦ ⟨x, hx, 0, hx0⟩⟩

/-- Every word in `X.biLanguageOfLength n` has length `n`. -/
theorem Subshift.length_eq_of_mem_biLanguageOfLength {X : Subshift α ℤ} {n : ℕ} {u : List α}
    (hu : u ∈ X.biLanguageOfLength n) : u.length = n := by
  obtain ⟨x, _, i, rfl⟩ := hu; exact InfiniteWord.length_biSlice x i n

/-- For a nonempty subshift `X`, the length-`0` factor language is `{[]}`. -/
theorem Subshift.biLanguageOfLength_zero {X : Subshift α ℤ} (hX : (X : Set (ℤ → α)).Nonempty) :
    X.biLanguageOfLength 0 = {[]} := by
  obtain ⟨x₀, hx₀⟩ := hX; ext u
  simp only [Subshift.mem_biLanguageOfLength_iff_zero, InfiniteWord.biSlice_zero,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x₀, hx₀, h.symm⟩⟩

/-- Over a finite alphabet, `X.biLanguageOfLength n` is finite for every `n`. -/
theorem Subshift.biLanguageOfLength_finite [Finite α] (X : Subshift α ℤ) (n : ℕ) :
    (X.biLanguageOfLength n).Finite :=
  (Set.finite_range (List.ofFn : (Fin n → α) → List α)).subset fun _ ⟨x, _, i, hi⟩ ↦
    ⟨fun k : Fin n ↦ x (i + (k : ℤ)), hi⟩

/-- The set of all finite contiguous factors occurring in configurations of `X : Subshift α ℤ`. -/
def Subshift.biLanguage (X : Subshift α ℤ) : Set (List α) :=
  {u | ∃ x ∈ X, u ∈ InfiniteWord.biLanguage x}

theorem Subshift.biLanguage_def (X : Subshift α ℤ) :
    X.biLanguage = {u | ∃ x ∈ X, u ∈ InfiniteWord.biLanguage x} := rfl

@[simp, grind =] theorem Subshift.mem_biLanguage_iff {X : Subshift α ℤ} {u : List α} :
    u ∈ X.biLanguage ↔ ∃ x ∈ X, u ∈ InfiniteWord.biLanguage x := Iff.rfl

/-- Membership in `X.biLanguage` coincides with membership in `X.biLanguageOfLength u.length`. -/
theorem Subshift.mem_biLanguage_iff_mem_biLanguageOfLength {X : Subshift α ℤ} {u : List α} :
    u ∈ X.biLanguage ↔ u ∈ X.biLanguageOfLength u.length := Iff.rfl

/-- A word belongs to `X.biLanguage` iff it occurs at coordinate `0` in some `x ∈ X`. -/
theorem Subshift.mem_biLanguage_iff_zero {X : Subshift α ℤ} {u : List α} :
    u ∈ X.biLanguage ↔ ∃ x ∈ X, InfiniteWord.biSlice x 0 u.length = u :=
  Subshift.mem_biLanguageOfLength_iff_zero

/-- The factor complexity `p_X(n) = |X.biLanguageOfLength n|` of a two-sided subshift. -/
noncomputable def Subshift.biComplexity (X : Subshift α ℤ) (n : ℕ) : ℕ :=
  (X.biLanguageOfLength n).ncard

theorem Subshift.biComplexity_def (X : Subshift α ℤ) (n : ℕ) :
    X.biComplexity n = (X.biLanguageOfLength n).ncard := rfl

/-- The length-`n` factor language of `Subshift.hull {w}` equals `biLanguageOfLength w n`. -/
theorem Subshift.biLanguageOfLength_hull_singleton [DiscreteTopology α] (w : ℤ → α) (n : ℕ) :
    (Subshift.hull ({w} : Set (ℤ → α))).biLanguageOfLength n =
      InfiniteWord.biLanguageOfLength w n :=
  Set.ext fun _ ↦ ⟨fun ⟨x, hx, i, hi⟩ ↦ hi ▸ (mem_hull_singleton_iff w x).mp hx i n,
    fun ⟨i, hi⟩ ↦ ⟨w, Subshift.subset_hull ({w} : Set (ℤ → α)) rfl, i, hi⟩⟩

/-- The factor language of `Subshift.hull {w}` equals `InfiniteWord.biLanguage w`. -/
theorem Subshift.biLanguage_hull_singleton [DiscreteTopology α] (w : ℤ → α) :
    (Subshift.hull ({w} : Set (ℤ → α))).biLanguage = InfiniteWord.biLanguage w := by
  ext u
  rw [Subshift.mem_biLanguage_iff_mem_biLanguageOfLength,
    Subshift.biLanguageOfLength_hull_singleton, InfiniteWord.mem_biLanguageOfLength_iff,
    InfiniteWord.mem_biLanguage_iff]

/-- The complexity of `Subshift.hull {w}` equals `InfiniteWord.biComplexity w`. -/
theorem Subshift.biComplexity_hull_singleton [DiscreteTopology α] (w : ℤ → α) (n : ℕ) :
    (Subshift.hull ({w} : Set (ℤ → α))).biComplexity n = InfiniteWord.biComplexity w n := by
  rw [Subshift.biComplexity_def, InfiniteWord.biComplexity_def,
    Subshift.biLanguageOfLength_hull_singleton]

/-- Complexity at length `0` of any nonempty two-sided subshift is `1`. -/
theorem Subshift.biComplexity_zero {X : Subshift α ℤ} (hX : (X : Set (ℤ → α)).Nonempty) :
    X.biComplexity 0 = 1 := by
  rw [Subshift.biComplexity_def, Subshift.biLanguageOfLength_zero hX, Set.ncard_singleton]

/-- Complexity of a nonempty two-sided subshift over a finite alphabet is strictly positive. -/
theorem Subshift.biComplexity_pos [Finite α] {X : Subshift α ℤ} (hX : (X : Set (ℤ → α)).Nonempty)
    (n : ℕ) : 0 < X.biComplexity n :=
  let ⟨x, hx⟩ := hX; (Set.ncard_pos (X.biLanguageOfLength_finite n)).2 ⟨_, x, hx, 0, rfl⟩

private lemma take_image_subshift_biLanguageOfLength (X : Subshift α ℤ) {m n : ℕ} (hmn : m ≤ n) :
    List.take m '' X.biLanguageOfLength n = X.biLanguageOfLength m :=
  Set.ext fun _ ↦
    ⟨fun ⟨_, ⟨x, hx, i, hi⟩, h⟩ ↦ ⟨x, hx, i, by
      rw [← h, ← hi, InfiniteWord.biSlice_take, Nat.min_eq_left hmn]⟩,
      fun ⟨x, hx, i, hi⟩ ↦ ⟨InfiniteWord.biSlice x i n, ⟨x, hx, i, rfl⟩, by
        rw [InfiniteWord.biSlice_take, Nat.min_eq_left hmn, hi]⟩⟩

private lemma drop_one_image_subshift_biLanguageOfLength (X : Subshift α ℤ) (n : ℕ) :
    List.drop 1 '' X.biLanguageOfLength (n + 1) = X.biLanguageOfLength n :=
  Set.ext fun _ ↦
    ⟨fun ⟨_, ⟨x, hx, i, hi⟩, h⟩ ↦ ⟨x, hx, i + 1, by
      rw [← h, ← hi, InfiniteWord.biSlice_drop, Nat.cast_one, Nat.add_sub_cancel]⟩,
      fun ⟨x, hx, i, hi⟩ ↦ ⟨InfiniteWord.biSlice x (i - 1) (n + 1), ⟨x, hx, i - 1, rfl⟩, by
        rw [InfiniteWord.biSlice_drop, Nat.cast_one, sub_add_cancel, Nat.add_sub_cancel, hi]⟩⟩

/-- Factor complexity of a two-sided subshift over a finite alphabet is monotone. -/
theorem Subshift.biComplexity_mono [Finite α] (X : Subshift α ℤ) : Monotone X.biComplexity :=
  fun _ n hmn ↦ by
    rw [Subshift.biComplexity_def, Subshift.biComplexity_def,
      ← take_image_subshift_biLanguageOfLength X hmn]
    exact Set.ncard_image_le (X.biLanguageOfLength_finite n)

/-- Submultiplicativity of factor complexity for a two-sided subshift over a finite alphabet. -/
theorem Subshift.biComplexity_add_le [Finite α] (X : Subshift α ℤ) (m n : ℕ) :
    X.biComplexity (m + n) ≤ X.biComplexity m * X.biComplexity n := by
  have hm := X.biLanguageOfLength_finite m; have hn := X.biLanguageOfLength_finite n
  have hsub : X.biLanguageOfLength (m + n) ⊆
      (fun p : List α × List α ↦ p.1 ++ p.2) ''
        (X.biLanguageOfLength m ×ˢ X.biLanguageOfLength n) := fun _ ⟨x, hx, i, hi⟩ ↦
    ⟨(InfiniteWord.biSlice x i m, InfiniteWord.biSlice x (i + (m : ℤ)) n),
      ⟨⟨x, hx, i, rfl⟩, ⟨x, hx, i + (m : ℤ), rfl⟩⟩, hi ▸ (InfiniteWord.biSlice_add x i m n).symm⟩
  exact ((Set.ncard_le_ncard hsub ((hm.prod hn).image _)).trans
    (Set.ncard_image_le (hm.prod hn))).trans_eq Set.ncard_prod

/-- Factor complexity at length `n` is bounded by `|α| ^ n`. -/
theorem Subshift.biComplexity_le_card_pow [Fintype α] (X : Subshift α ℤ) (n : ℕ) :
    X.biComplexity n ≤ Fintype.card α ^ n := by
  have hsub : X.biLanguageOfLength n ⊆ Set.range (List.ofFn : (Fin n → α) → List α) :=
    fun _ ⟨x, _, i, hi⟩ ↦ ⟨fun k : Fin n ↦ x (i + (k : ℤ)), hi⟩
  refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans_eq (by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin])
end SubshiftLanguage

section OfBiFactors
variable {α : Type*}

private lemma biSlice_isInfix_of_le (x : ℤ → α) {a i : ℤ} {m n : ℕ} (hle : a ≤ i)
    (hge : i + (n : ℤ) ≤ a + (m : ℤ)) :
    InfiniteWord.biSlice x i n <:+: InfiniteWord.biSlice x a m := by
  let d : ℕ := (i - a).toNat; let r : ℕ := m - (d + n); have hd : a + (d : ℤ) = i := by omega
  refine ⟨InfiniteWord.biSlice x a d, InfiniteWord.biSlice x (i + (n : ℤ)) r, ?_⟩
  conv_rhs => rw [show m = d + n + r by omega]
  rw [InfiniteWord.biSlice_add, InfiniteWord.biSlice_add, hd, Nat.cast_add, ← add_assoc, hd]

private lemma exists_config_biSlice_eq {a : ℤ} {v : List α} (hv : v ≠ []) :
    ∃ x : ℤ → α, InfiniteWord.biSlice x a v.length = v := by
  classical
  have hpos : 0 < v.length := List.length_pos_of_ne_nil hv
  refine ⟨fun j ↦ if h : a ≤ j ∧ j < a + (v.length : ℤ) then
      v[(j - a).toNat]'(by omega) else v[0], List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
  rw [InfiniteWord.getElem_biSlice]; rw [InfiniteWord.length_biSlice] at hk
  have hcond : a ≤ a + (k : ℤ) ∧ a + (k : ℤ) < a + (v.length : ℤ) := ⟨by omega, by omega⟩
  simp only [hcond, and_self, ↓reduceDIte]; congr 1; omega

variable [TopologicalSpace α] [DiscreteTopology α]

private lemma isClosed_biSlice_mem (i : ℤ) (n : ℕ) (L : Set (List α)) :
    IsClosed {x : ℤ → α | InfiniteWord.biSlice x i n ∈ L} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  exact fun x hx ↦ ⟨cylinder (Finset.Ico i (i + (n : ℤ))) x, fun y hy ↦ by
    change InfiniteWord.biSlice y i n ∉ L; rwa [biSlice_eq_of_mem_cylinder_Ico hy],
    isOpen_cylinder _ _, fun _ _ ↦ rfl⟩

/-- The two-sided subshift of configurations whose contiguous finite factors all belong to `L`. -/
def Subshift.ofBiFactors (L : Set (List α)) : Subshift α ℤ where
  carrier := {x : ℤ → α | ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ L}
  isClosed := by
    rw [show {x : ℤ → α | ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ L} =
      ⋂ (i : ℤ) (n : ℕ), {x : ℤ → α | InfiniteWord.biSlice x i n ∈ L} by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun n ↦ isClosed_biSlice_mem i n L
  mapsTo g x hx i n := by rw [biSlice_shift_int]; exact hx (i + g) n

theorem Subshift.ofBiFactors_def (L : Set (List α)) :
    (Subshift.ofBiFactors L : Set (ℤ → α)) =
      {x : ℤ → α | ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ L} := rfl

@[simp, norm_cast] theorem Subshift.coe_ofBiFactors (L : Set (List α)) :
    ((Subshift.ofBiFactors L : Subshift α ℤ) : Set (ℤ → α)) =
      {x : ℤ → α | ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ L} := rfl

@[simp, grind =] theorem Subshift.mem_ofBiFactors_iff {L : Set (List α)} {x : ℤ → α} :
    x ∈ Subshift.ofBiFactors L ↔ ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ L := Iff.rfl

/-- Every two-sided subshift over a discrete alphabet equals `Subshift.ofBiFactors X.biLanguage`.
-/
theorem Subshift.ofBiFactors_biLanguage (X : Subshift α ℤ) :
    Subshift.ofBiFactors X.biLanguage = X := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx i n ↦ ⟨x, hx, i, by simp⟩⟩
  rw [← Subshift.mem_carrier, ← X.isClosed.closure_eq, mem_closure_iff]
  intro V hVo hxV; obtain ⟨U, hU⟩ := exists_cylinder_subset_of_isOpen hVo hxV
  by_cases hUne : U.Nonempty
  · obtain ⟨y, hyX, i, hi⟩ := hx (U.min' hUne) (U.max' hUne - U.min' hUne + 1).toNat
    rw [InfiniteWord.length_biSlice] at hi
    exact ⟨shift (i - U.min' hUne) y, hU (shift_mem_cylinder_of_biSlice_eq hUne hi),
      X.mapsTo (i - U.min' hUne) hyX⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hUne; subst hUne
    obtain ⟨y, hyX, _, _⟩ := hx 0 0
    exact ⟨y, hU fun _ h ↦ (Finset.notMem_empty _ h).elim, hyX⟩

/-- **Compactness extension theorem**: if `L ⊆ List α` over a finite discrete alphabet is factorial
and contains arbitrarily long words, then `Subshift.ofBiFactors L` is nonempty. -/
theorem Subshift.nonempty_ofBiFactors [Finite α] {L : Set (List α)}
    (hfac : ∀ u ∈ L, ∀ v : List α, v <:+: u → v ∈ L) (hlong : ∀ N : ℕ, ∃ u ∈ L, N ≤ u.length) :
    (Subshift.ofBiFactors L : Set (ℤ → α)).Nonempty := by
  let K : ℕ → Set (ℤ → α) := fun k ↦
    {x : ℤ → α | InfiniteWord.biSlice x (-(k : ℤ)) (2 * k + 1) ∈ L}
  have hK_cl : ∀ k : ℕ, IsClosed (K k) := fun k ↦ isClosed_biSlice_mem _ _ L
  have hK_ne : ∀ k : ℕ, (K k).Nonempty := fun k ↦ by
    obtain ⟨u, huL, hulen⟩ := hlong (2 * k + 1)
    let v : List α := u.take (2 * k + 1)
    have hv_len : v.length = 2 * k + 1 := List.length_take_of_le hulen
    obtain ⟨x, hx⟩ := exists_config_biSlice_eq (a := -(k : ℤ))
      (List.ne_nil_of_length_pos (by omega : 0 < v.length))
    rw [hv_len] at hx
    exact ⟨x, by
      change InfiniteWord.biSlice x _ _ ∈ L; rw [hx]
      exact hfac u huL v (List.take_prefix (2 * k + 1) u).isInfix⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun k x hx ↦ hfac _ hx _ (biSlice_isInfix_of_le x (by omega) (by omega)))
    hK_ne (hK_cl 0).isCompact hK_cl
  exact ⟨x, fun i n ↦ hfac _ ((mem_iInter.mp hx) (i.natAbs + n)) _
    (biSlice_isInfix_of_le x (by omega) (by omega))⟩

/-- **Pointed compactness extension theorem**: if `L ⊆ List α` over a finite discrete alphabet is
factorial and every word in `L` extends on both sides within `L`, then every `u ∈ L` occurs at
coordinate `0` of some configuration `x ∈ Subshift.ofBiFactors L`. -/
theorem Subshift.exists_mem_ofBiFactors_biSlice_zero [Finite α] {L : Set (List α)}
    (hfac : ∀ u ∈ L, ∀ v : List α, v <:+: u → v ∈ L)
    (hext : ∀ w ∈ L, ∃ a b : α, [a] ++ w ++ [b] ∈ L) {u : List α} (hu : u ∈ L) :
    ∃ x ∈ Subshift.ofBiFactors L, InfiniteWord.biSlice x 0 u.length = u := by
  have hext_k : ∀ k : ℕ, ∃ p s : List α, p.length = k ∧ s.length = k ∧ p ++ u ++ s ∈ L := fun k ↦ by
    induction k with
    | zero => exact ⟨[], [], rfl, rfl, by simpa using hu⟩
    | succ k ih =>
      obtain ⟨p, s, hp, hs, hmem⟩ := ih; obtain ⟨a, b, hab⟩ := hext (p ++ u ++ s) hmem
      exact ⟨[a] ++ p, s ++ [b], by simp [hp], by simp [hs], by simpa [List.append_assoc] using hab⟩
  let K : ℕ → Set (ℤ → α) := fun k ↦
    {x : ℤ → α | InfiniteWord.biSlice x (-((k + 1 : ℕ) : ℤ)) ((k + 1) + u.length + (k + 1)) ∈ L ∧
      InfiniteWord.biSlice x 0 u.length = u}
  have hK_cl : ∀ k : ℕ, IsClosed (K k) := fun k ↦
    (isClosed_biSlice_mem _ _ L).inter (isClosed_biSlice_mem 0 u.length {u})
  have hK_ne : ∀ k : ℕ, (K k).Nonempty := fun k ↦ by
    obtain ⟨p, s, hp, hs, hmem⟩ := hext_k (k + 1)
    let w : List α := p ++ u ++ s
    have hw_len : w.length = (k + 1) + u.length + (k + 1) := by simp [w, hp, hs]; omega
    obtain ⟨x, hx⟩ := exists_config_biSlice_eq (a := -((k + 1 : ℕ) : ℤ))
      (List.ne_nil_of_length_pos (by omega : 0 < w.length))
    rw [hw_len] at hx; refine ⟨x, by rwa [hx], ?_⟩
    have hdrop : (InfiniteWord.biSlice x (-((k + 1 : ℕ) : ℤ))
        ((k + 1) + u.length + (k + 1))).drop (k + 1) = u ++ s := by
      rw [hx, show w = p ++ (u ++ s) by simp [w, List.append_assoc],
        List.drop_append_of_le_length (le_of_eq hp.symm), ← hp, List.drop_length, List.nil_append]
    rw [InfiniteWord.biSlice_drop, show -((k + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = 0 by omega,
      show (k + 1) + u.length + (k + 1) - (k + 1) = u.length + (k + 1) by omega] at hdrop
    have htake := congrArg (List.take u.length) hdrop
    rwa [InfiniteWord.biSlice_take, Nat.min_eq_left (by omega),
      List.take_append_of_le_length le_rfl, List.take_length] at htake
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun k x hx ↦ ⟨hfac _ hx.1 _ (biSlice_isInfix_of_le x (by omega) (by omega)), hx.2⟩)
    hK_ne (hK_cl 0).isCompact hK_cl
  exact ⟨x, fun i n ↦ hfac _ ((mem_iInter.mp hx) (i.natAbs + n)).1 _
    (biSlice_isInfix_of_le x (by omega) (by omega)), ((mem_iInter.mp hx) 0).2⟩

/-- For any factorial bi-extendable language `L`, `(Subshift.ofBiFactors L).biLanguage = L`. -/
theorem Subshift.biLanguage_ofBiFactors [Finite α] {L : Set (List α)}
    (hfac : ∀ u ∈ L, ∀ v : List α, v <:+: u → v ∈ L)
    (hext : ∀ w ∈ L, ∃ a b : α, [a] ++ w ++ [b] ∈ L) :
    (Subshift.ofBiFactors L).biLanguage = L :=
  Set.ext fun u ↦ ⟨fun ⟨_, hx, i, hi⟩ ↦ hi ▸ hx i u.length, fun hu ↦
    let ⟨x, hx, hx0⟩ := Subshift.exists_mem_ofBiFactors_biSlice_zero hfac hext hu; ⟨x, hx, 0, hx0⟩⟩

/-- Length-`n` specialization of `Subshift.biLanguage_ofBiFactors`. -/
theorem Subshift.biLanguageOfLength_ofBiFactors [Finite α] {L : Set (List α)}
    (hfac : ∀ u ∈ L, ∀ v : List α, v <:+: u → v ∈ L)
    (hext : ∀ w ∈ L, ∃ a b : α, [a] ++ w ++ [b] ∈ L) (n : ℕ) :
    (Subshift.ofBiFactors L).biLanguageOfLength n = {u ∈ L | u.length = n} :=
  Set.ext fun u ↦
    ⟨fun hu ↦ ⟨by
      rw [← Subshift.biLanguage_ofBiFactors hfac hext,
        Subshift.mem_biLanguage_iff_mem_biLanguageOfLength,
        Subshift.length_eq_of_mem_biLanguageOfLength hu]; exact hu,
      Subshift.length_eq_of_mem_biLanguageOfLength hu⟩,
      fun ⟨huL, hlen⟩ ↦ by
        rw [← hlen, ← Subshift.mem_biLanguage_iff_mem_biLanguageOfLength,
          Subshift.biLanguage_ofBiFactors hfac hext]; exact huL⟩
end OfBiFactors

/-! ### 2. Minimality and Uniform Recurrence -/

section Minimality
variable {α : Type*}

private lemma infix_biSlice_iff {w : ℤ → α} {u : List α} {j : ℤ} {R : ℕ} :
    u <:+: InfiniteWord.biSlice w j R ↔
      ∃ i : ℤ, j ≤ i ∧ i + (u.length : ℤ) ≤ j + (R : ℤ) ∧
        InfiniteWord.biSlice w i u.length = u := by
  refine ⟨fun ⟨s, t, hst⟩ ↦ ?_, fun ⟨i, hji, hiR, hi⟩ ↦ hi ▸ biSlice_isInfix_of_le w hji hiR⟩
  have hlen : s.length + u.length + t.length = R := by
    have h := congrArg List.length hst
    simp only [List.length_append, InfiniteWord.length_biSlice] at h; omega
  refine ⟨j + (s.length : ℤ), by omega, by omega, ?_⟩
  have hdrop := congrArg (List.drop s.length) hst
  rw [List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
    InfiniteWord.biSlice_drop] at hdrop
  have htake := congrArg (List.take u.length) hdrop
  rw [List.take_append_of_le_length le_rfl, List.take_length, InfiniteWord.biSlice_take,
    Nat.min_eq_left (by omega)] at htake
  exact htake.symm

variable [TopologicalSpace α] [DiscreteTopology α] [Finite α]

/-- On a two-sided subshift over a finite discrete alphabet, forward-shift minimality
`Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ` is equivalent to two-sided subshift
minimality: `X` is nonempty and contains no proper nonempty subshift. -/
theorem Subshift.isMinimalSubset_restrictShift_iff_forall_subshift (X : Subshift α ℤ) :
    Dynamics.IsMinimalSubset (X.restrictShift (1 : ℤ)) Set.univ ↔
      (X : Set (ℤ → α)).Nonempty ∧
        ∀ Y : Subshift α ℤ, (Y : Set (ℤ → α)).Nonempty → Y ≤ X → Y = X := by
  refine ⟨fun hmin ↦ ⟨let ⟨x, _⟩ := hmin.nonempty; ⟨x.val, x.property⟩, fun Y ⟨y, hyY⟩ hYX ↦ ?_⟩,
    fun ⟨⟨x₀, hx₀⟩, hsub⟩ ↦ ?_⟩
  · have hKuniv : Subtype.val ⁻¹' (Y : Set (ℤ → α)) = (Set.univ : Set X) :=
      hmin.eq_of_subset (subset_univ _) ⟨⟨y, hYX hyY⟩, hyY⟩
        (Y.isClosed.preimage continuous_subtypeVal) (fun _ hx ↦ Y.mapsTo 1 hx)
    exact le_antisymm hYX fun x hxX ↦
      show (⟨x, hxX⟩ : X) ∈ Subtype.val ⁻¹' (Y : Set (ℤ → α)) from hKuniv.symm ▸ mem_univ _
  · refine ⟨⟨⟨x₀, hx₀⟩, mem_univ _⟩, isClosed_univ, mapsTo_univ _ _, fun K _ hKne hKcl hKinv ↦ ?_⟩
    obtain ⟨M, hMK, hM⟩ := Dynamics.exists_isMinimalSubset_of_isCompact_isClosed
      hKcl.isCompact hKcl hKne hKinv
    have hMimg : (X.restrictShift (1 : ℤ)) '' M = M :=
      hM.image_eq_of_isCompact (X.continuous_restrictShift 1) hM.isClosed.isCompact
    have hMinv_neg : MapsTo (X.restrictShift (-1 : ℤ)) M M := fun y hyM ↦ by
      rw [← hMimg] at hyM; obtain ⟨x, hxM, rfl⟩ := hyM
      rwa [← Subshift.restrictShift_add, add_neg_cancel, Subshift.restrictShift_zero]
    have hMinv_all : ∀ g : ℤ, MapsTo (X.restrictShift g) M M := fun g ↦ by
      induction g using Int.induction_on with
      | zero => intro x hx; simpa using hx
      | succ n ih => intro x hx; rw [Subshift.restrictShift_add]; exact hM.mapsTo (ih hx)
      | pred n ih =>
        intro x hx; rw [sub_eq_add_neg, Subshift.restrictShift_add]; exact hMinv_neg (ih hx)
    let Y : Subshift α ℤ :=
      { carrier := Subtype.val '' M
        isClosed := (hM.isClosed.isCompact.image continuous_subtypeVal).isClosed
        mapsTo := fun g _ ⟨x, hxM, h⟩ ↦ h ▸ ⟨X.restrictShift g x, hMinv_all g hxM, rfl⟩ }
    have hYeq : Y = X :=
      hsub Y (hM.nonempty.image Subtype.val) (Subtype.coe_image_subset (X : Set (ℤ → α)) M)
    refine eq_univ_of_forall fun x ↦ hMK ?_
    obtain ⟨y, hyM, hyx⟩ : x.val ∈ (Y : Set (ℤ → α)) := hYeq.symm ▸ x.property
    exact Subtype.ext hyx ▸ hyM

/-- A two-sided subshift over a finite discrete alphabet is minimal iff it is nonempty and every
point in `X` has the same factor language as `X`. -/
theorem Subshift.isMinimalSubset_restrictShift_iff_biLanguage_eq (X : Subshift α ℤ) :
    Dynamics.IsMinimalSubset (X.restrictShift (1 : ℤ)) Set.univ ↔
      (X : Set (ℤ → α)).Nonempty ∧ ∀ x ∈ X, InfiniteWord.biLanguage x = X.biLanguage := by
  rw [Subshift.isMinimalSubset_restrictShift_iff_forall_subshift]
  refine and_congr_right fun _ ↦ ⟨fun hmin x hx ↦ ?_, fun hlang Y ⟨x, hxY⟩ hYX ↦ ?_⟩
  · rw [← Subshift.biLanguage_hull_singleton x, hmin _ ⟨x, Subshift.subset_hull _ rfl⟩
      (Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr hx))]
  · refine le_antisymm hYX fun y hyX ↦ (Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr hxY)) ?_
    rw [mem_hull_singleton_iff_biLanguage_subset, hlang x (hYX hxY)]
    exact fun u hu ↦ ⟨y, hyX, hu⟩

/-- **Syndetic-window characterization of minimality**: `X` is minimal iff `X` is nonempty and every
factor `u ∈ X.biLanguage` occurs as an infix of every word in `X.biLanguageOfLength R` for some `R`.
-/
theorem Subshift.isMinimalSubset_restrictShift_iff_forall_exists_infix (X : Subshift α ℤ) :
    Dynamics.IsMinimalSubset (X.restrictShift (1 : ℤ)) Set.univ ↔
      (X : Set (ℤ → α)).Nonempty ∧
        ∀ u ∈ X.biLanguage, ∃ R : ℕ, ∀ v ∈ X.biLanguageOfLength R, u <:+: v := by
  refine ⟨fun hmin ↦ ⟨let ⟨x, _⟩ := hmin.nonempty; ⟨x.val, x.property⟩, fun u hu ↦ ?_⟩,
    fun ⟨hXne, hwin⟩ ↦ ?_⟩
  · let T := X.restrictShift (1 : ℤ)
    let U : Set X := {x : X | InfiniteWord.biSlice x.val 0 u.length = u}
    have hUo : IsOpen U := by
      rw [show U = (Subtype.val ⁻¹'
          {x : ℤ → α | InfiniteWord.biSlice x 0 u.length ∈ ({u} : Set (List α))ᶜ})ᶜ by
        ext; simp [U]]
      exact ((isClosed_biSlice_mem 0 u.length ({u}ᶜ)).preimage continuous_subtypeVal).isOpen_compl
    obtain ⟨x₀, hx₀, hx₀0⟩ := Subshift.mem_biLanguage_iff_zero.mp hu
    have hcover : (Set.univ : Set X) ⊆ ⋃ n : ℕ, T^[n] ⁻¹' U := fun x _ ↦ by
      obtain ⟨_, hmemU, ⟨n, rfl⟩⟩ :=
        (((Dynamics.isMinimalSubset_univ_iff (X.continuous_restrictShift 1)).mp hmin).2
          x).inter_open_nonempty U hUo ⟨⟨x₀, hx₀⟩, hx₀0⟩
      exact mem_iUnion.mpr ⟨n, hmemU⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun n : ℕ ↦ T^[n] ⁻¹' U)
      (fun n ↦ hUo.preimage ((X.continuous_restrictShift 1).iterate n)) hcover
    refine ⟨F.sup id + u.length, fun v hv ↦ ?_⟩
    obtain ⟨x, hxX, rfl⟩ := Subshift.mem_biLanguageOfLength_iff_zero.mp hv
    obtain ⟨n, hnF, hnx⟩ := mem_iUnion₂.mp (hF (mem_univ (⟨x, hxX⟩ : X)))
    have hnle : n ≤ F.sup id := Finset.le_sup (f := id) hnF
    have hslice : InfiniteWord.biSlice x (n : ℤ) u.length = u := by
      simpa only [mem_preimage, U, T, Set.mem_ofPred_eq, Subshift.coe_restrictShift_iterate,
        biSlice_shift_int, zero_add] using hnx
    have hinfix : InfiniteWord.biSlice x (n : ℤ) u.length <:+:
        InfiniteWord.biSlice x 0 (F.sup id + u.length) :=
      biSlice_isInfix_of_le x (by omega) (by omega)
    rwa [hslice] at hinfix
  · rw [Subshift.isMinimalSubset_restrictShift_iff_biLanguage_eq]
    refine ⟨hXne, fun x hx ↦ Subset.antisymm (fun u hu ↦ ⟨x, hx, hu⟩) fun u hu ↦ ?_⟩
    obtain ⟨R, hR⟩ := hwin u hu
    obtain ⟨i, _, _, hi⟩ := infix_biSlice_iff.mp (hR (InfiniteWord.biSlice x 0 R) ⟨x, hx, 0, rfl⟩)
    exact ⟨i, hi⟩

/-- A bi-infinite word `w : ℤ → α` over a finite discrete alphabet is uniformly recurrent iff its
orbit closure `Subshift.hull {w}` is a minimal subshift. -/
theorem isUniformlyRecurrentBiInfinite_iff_isMinimalSubset_hull (w : ℤ → α) :
    InfiniteWord.IsUniformlyRecurrentBiInfinite w ↔
      Dynamics.IsMinimalSubset ((Subshift.hull ({w} : Set (ℤ → α))).restrictShift (1 : ℤ))
        Set.univ := by
  rw [Subshift.isMinimalSubset_restrictShift_iff_forall_exists_infix,
    Subshift.biLanguage_hull_singleton]
  have hne : (Subshift.hull ({w} : Set (ℤ → α)) : Set (ℤ → α)).Nonempty :=
    ⟨w, Subshift.subset_hull _ rfl⟩
  simp only [hne, true_and, InfiniteWord.isUniformlyRecurrentBiInfinite_iff]
  refine forall₂_congr fun u _ ↦ exists_congr fun R ↦ ?_
  rw [Subshift.biLanguageOfLength_hull_singleton]
  exact ⟨fun h v ⟨j, hj⟩ ↦ hj ▸ infix_biSlice_iff.mpr (h j),
    fun h j ↦ infix_biSlice_iff.mp (h (InfiniteWord.biSlice w j R) ⟨j, rfl⟩)⟩

/-- A two-sided subshift `X` over a finite discrete alphabet is minimal iff `X` is nonempty and
every `x ∈ X` is uniformly recurrent with factor language equal to `X.biLanguage`. -/
theorem Subshift.isMinimalSubset_restrictShift_iff_forall_isUniformlyRecurrent (X : Subshift α ℤ) :
    Dynamics.IsMinimalSubset (X.restrictShift (1 : ℤ)) Set.univ ↔
      (X : Set (ℤ → α)).Nonempty ∧
        ∀ x ∈ X, InfiniteWord.IsUniformlyRecurrentBiInfinite x ∧
          InfiniteWord.biLanguage x = X.biLanguage := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hXne, h⟩ ↦
    (Subshift.isMinimalSubset_restrictShift_iff_biLanguage_eq X).mpr ⟨hXne, fun x hx ↦ (h x hx).2⟩⟩
  obtain ⟨hXne, hlang⟩ := (Subshift.isMinimalSubset_restrictShift_iff_biLanguage_eq X).mp hmin
  refine ⟨hXne, fun x hx ↦ ⟨?_, hlang x hx⟩⟩
  rw [isUniformlyRecurrentBiInfinite_iff_isMinimalSubset_hull]
  have hhull_eq : Subshift.hull ({x} : Set (ℤ → α)) = X :=
    ((Subshift.isMinimalSubset_restrictShift_iff_forall_subshift X).mp hmin).2 _
      ⟨x, Subshift.subset_hull _ rfl⟩ (Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr hx))
  exact hhull_eq ▸ hmin

end Minimality

/-! ### 3. Oxtoby's Combinatorial Criterion for Unique and Strict Ergodicity -/

section OxtobyHelpers
variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] [DecidableEq α]

private def cylIndicator (X : Subshift α ℤ) (a : ℤ) (u : List α) : C(X, ℝ) where
  toFun x := if InfiniteWord.biSlice x.val a u.length = u then (1 : ℝ) else 0
  continuous_toFun := IsLocallyConstant.continuous <|
    (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
      Filter.mem_of_superset
        (((isOpen_cylinder (Finset.Ico a (a + (u.length : ℤ))) x.val).preimage
          continuous_subtypeVal).mem_nhds fun _ _ ↦ rfl)
        fun y hy ↦ by
          change (if InfiniteWord.biSlice y.val a u.length = u then (1 : ℝ) else 0) =
            if InfiniteWord.biSlice x.val a u.length = u then (1 : ℝ) else 0
          rw [biSlice_eq_of_mem_cylinder_Ico hy]

private lemma cylIndicator_apply (X : Subshift α ℤ) (a : ℤ) (u : List α) (x : X) :
    cylIndicator X a u x = if InfiniteWord.biSlice x.val a u.length = u then (1 : ℝ) else 0 := rfl

private lemma cylIndicator_nil (X : Subshift α ℤ) (a : ℤ) : cylIndicator X a [] = 1 := by
  ext x; simp [cylIndicator_apply]

private lemma birkhoffSum_cylIndicator_bounds (X : Subshift α ℤ) (u : List α) (n : ℕ) (x : X) :
    (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x.val 0 n) : ℝ) ≤
      birkhoffSum (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x ∧
    birkhoffSum (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x ≤
      (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x.val 0 n) : ℝ) +
          (u.length : ℝ) := by
  let S : Finset ℕ :=
      (Finset.range n).filter fun k ↦ InfiniteWord.biSlice x.val (k : ℤ) u.length = u
  let A : Finset ℕ := (Finset.range n).filter fun k ↦
    k + u.length ≤ n ∧ ((InfiniteWord.biSlice x.val 0 n).drop k).take u.length = u
  have hsum : birkhoffSum (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x = (S.card : ℝ) := by
    rw [birkhoffSum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cylIndicator_apply, Subshift.coe_restrictShift_iterate, biSlice_shift_int, zero_add]
    split_ifs <;> simp
  have hocc : (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x.val 0 n) : ℝ) =
      (A.card : ℝ) := by rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.length_biSlice]
  have hAS : A ⊆ S := fun k hk ↦ by
    simp only [A, S, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hk.1, by have h := hk.2.2; rwa [InfiniteWord.biSlice_drop, zero_add,
      InfiniteWord.biSlice_take, Nat.min_eq_left (by omega)] at h⟩
  have hSsub : S ⊆ A ∪ Finset.Ico (n - u.length) n := fun k hk ↦ by
    simp only [S, A, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
    by_cases hfit : k + u.length ≤ n
    · exact Or.inl ⟨hk.1, hfit, by rw [InfiniteWord.biSlice_drop, zero_add,
        InfiniteWord.biSlice_take, Nat.min_eq_left (by omega)]; exact hk.2⟩
    · exact Or.inr ⟨by omega, hk.1⟩
  have hcard_ge : S.card ≤ A.card + u.length :=
    (Finset.card_le_card hSsub).trans <| (Finset.card_union_le _ _).trans <| by
      simp only [Nat.card_Ico]; omega
  rw [hsum, hocc]; exact ⟨Nat.cast_le.mpr (Finset.card_le_card hAS), by exact_mod_cast hcard_ge⟩

private lemma abs_birkhoffAverage_cylIndicator_sub_wordFrequency (X : Subshift α ℤ) (u : List α)
    (n : ℕ) (x : X) :
    |birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x -
        InfiniteWord.wordFrequency u (InfiniteWord.biSlice x.val 0 n)| ≤
      (u.length : ℝ) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [birkhoffAverage, birkhoffSum, InfiniteWord.wordFrequency_def]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨hle, hge⟩ := birkhoffSum_cylIndicator_bounds X u n x
    rw [show birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x =
        birkhoffSum (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x / (n : ℝ) by
          rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div],
      show InfiniteWord.wordFrequency u (InfiniteWord.biSlice x.val 0 n) =
        (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice x.val 0 n) : ℝ) / (n : ℝ) by
          rw [InfiniteWord.wordFrequency_def, InfiniteWord.length_biSlice],
      ← sub_div, abs_of_nonneg (div_nonneg (by linarith) hn_pos.le)]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

private lemma tendstoUniformly_birkhoffAverage_cylIndicator_iff (X : Subshift α ℤ) (u : List α)
    (L : ℝ) :
    TendstoUniformly (fun (n : ℕ) (x : X) ↦
        birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x) (fun _ ↦ L) atTop ↔
      TendstoUniformly (fun (n : ℕ) (x : X) ↦
        InfiniteWord.wordFrequency u (InfiniteWord.biSlice x.val 0 n)) (fun _ ↦ L) atTop := by
  have hzero : Tendsto (fun n : ℕ ↦ (u.length : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (u.length : ℝ)
  simp only [Metric.tendstoUniformly_iff, Real.dist_eq, Filter.eventually_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩ <;>
    (obtain ⟨N₁, hN₁⟩ := h (ε / 2) (half_pos hε)
     obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hzero.eventually (gt_mem_nhds (half_pos hε)))
     refine ⟨max N₁ N₂, fun n hn x ↦ ?_⟩
     have h1 := hN₁ n ((le_max_left _ _).trans hn) x
     have h2 := abs_birkhoffAverage_cylIndicator_sub_wordFrequency X u n x
     have h3 := hN₂ n ((le_max_right _ _).trans hn))
  · have := abs_sub_le L (birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x)
      (InfiniteWord.wordFrequency u (InfiniteWord.biSlice x.val 0 n)); linarith
  · have := abs_sub_le L (InfiniteWord.wordFrequency u (InfiniteWord.biSlice x.val 0 n))
      (birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x)
    rw [abs_sub_comm (InfiniteWord.wordFrequency u _)] at this; linarith

private lemma birkhoffAverage_cylIndicator_shift (X : Subshift α ℤ) (a : ℤ) (u : List α)
    (n : ℕ) (x : X) :
    birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) (cylIndicator X a u) n x =
      birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n
        (X.restrictShift a x) := by
  simp only [birkhoffAverage, birkhoffSum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [cylIndicator_apply, Subshift.coe_restrictShift_iterate, Subshift.coe_restrictShift,
    biSlice_shift_int, zero_add]; rw [add_comm a (k : ℤ)]

private lemma cylIndicator_mul_mem_span [Finite α] (X : Subshift α ℤ) (a b : ℤ) (u v : List α) :
    cylIndicator X a u * cylIndicator X b v ∈
      Submodule.span ℝ {f : C(X, ℝ) | ∃ (c : ℤ) (w : List α), f = cylIndicator X c w} := by
  have : Fintype α := Fintype.ofFinite α
  let m : ℤ := min a b; let M : ℤ := max (a + (u.length : ℤ)) (b + (v.length : ℤ))
  let L : ℕ := (M - m).toNat; let da : ℕ := (a - m).toNat; let db : ℕ := (b - m).toNat
  have hda : m + (da : ℤ) = a := by omega
  have hdb : m + (db : ℤ) = b := by omega
  let S : Finset (Fin L → α) := Finset.univ.filter fun w ↦
    ((List.ofFn w).drop da).take u.length = u ∧ ((List.ofFn w).drop db).take v.length = v
  have hsum : cylIndicator X a u * cylIndicator X b v =
      ∑ w ∈ S, cylIndicator X m (List.ofFn w) := by
    ext x; simp only [mul_apply, FunLike.coe_sum, Finset.sum_apply,
      cylIndicator_apply, List.length_ofFn]
    let wx : Fin L → α := fun k ↦ x.val (m + (k : ℤ))
    have hwx : InfiniteWord.biSlice x.val m L = List.ofFn wx := rfl
    have hsa : ((List.ofFn wx).drop da).take u.length = InfiniteWord.biSlice x.val a u.length := by
      rw [← hwx, InfiniteWord.biSlice_drop, hda, InfiniteWord.biSlice_take,
        Nat.min_eq_left (by omega)]
    have hsb : ((List.ofFn wx).drop db).take v.length = InfiniteWord.biSlice x.val b v.length := by
      rw [← hwx, InfiniteWord.biSlice_drop, hdb, InfiniteWord.biSlice_take,
        Nat.min_eq_left (by omega)]
    simp_rw [show ∀ w : Fin L → α, (InfiniteWord.biSlice x.val m L = List.ofFn w) ↔ w = wx from
      fun w ↦ by rw [hwx, List.ofFn_inj]; exact eq_comm]
    have hmemS : wx ∈ S ↔
        InfiniteWord.biSlice x.val a u.length = u ∧ InfiniteWord.biSlice x.val b v.length = v := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hsa, hsb]
    rw [Finset.sum_ite_eq' S wx]
    by_cases ha : InfiniteWord.biSlice x.val a u.length = u <;>
      by_cases hb : InfiniteWord.biSlice x.val b v.length = v <;>
      simp [ha, hb, hmemS]
  rw [hsum]; exact Submodule.sum_mem _ fun w _ ↦ Submodule.subset_span ⟨m, List.ofFn w, rfl⟩
end OxtobyHelpers

section OxtobyCriterion
variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] [Finite α] [DecidableEq α]

private def cylSubalgebra (X : Subshift α ℤ) : Subalgebra ℝ C(X, ℝ) :=
  let V : Submodule ℝ C(X, ℝ) :=
    Submodule.span ℝ {f : C(X, ℝ) | ∃ (a : ℤ) (u : List α), f = cylIndicator X a u}
  { V with
    one_mem' := by rw [← cylIndicator_nil X 0]; exact Submodule.subset_span ⟨0, [], rfl⟩
    mul_mem' := fun {f g} hf hg ↦ by
      refine Submodule.span_induction (p := fun f _ ↦ ∀ g ∈ V, f * g ∈ V) ?_
        (fun g _ ↦ by simp [V.zero_mem])
        (fun _ _ _ _ h₁ h₂ g hg ↦ by rw [add_mul]; exact V.add_mem (h₁ g hg) (h₂ g hg))
        (fun r _ _ h₁ g hg ↦ by rw [smul_mul_assoc]; exact V.smul_mem r (h₁ g hg)) hf g hg
      rintro _ ⟨a, u, rfl⟩ g hg
      refine Submodule.span_induction (p := fun g _ ↦ cylIndicator X a u * g ∈ V) ?_
        (by simp [V.zero_mem])
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact V.add_mem h₁ h₂)
        (fun r _ _ h₁ ↦ by rw [mul_smul_comm]; exact V.smul_mem r h₁) hg
      rintro _ ⟨b, v, rfl⟩; exact cylIndicator_mul_mem_span X a b u v
    algebraMap_mem' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, ← cylIndicator_nil X 0]
      exact V.smul_mem r (Submodule.subset_span ⟨0, [], rfl⟩) }

private lemma dense_cylSubalgebra (X : Subshift α ℤ) : Dense (cylSubalgebra X : Set C(X, ℝ)) := by
  have hsep : (cylSubalgebra X).SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨a, ha⟩ : ∃ a : ℤ, x.val a ≠ y.val a := by
      by_contra h; push Not at h; exact hxy (Subtype.ext (funext h))
    refine ⟨cylIndicator X a [x.val a],
      ⟨cylIndicator X a [x.val a], Submodule.subset_span ⟨a, [x.val a], rfl⟩, rfl⟩, ?_⟩
    simp only [cylIndicator_apply, List.length_singleton, InfiniteWord.biSlice_one,
      List.cons.injEq, and_true, ↓reduceIte, ite_eq_right ha.symm]
    exact one_ne_zero
  exact fun f ↦ ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    (cylSubalgebra X) hsep f

omit [Finite α] in
private lemma birkhoffAverage_linear_tendsto {X : Subshift α ℤ}
    (hgen : ∀ (u : List α), ∃ L : ℝ, ∀ x : X,
      Tendsto (fun n ↦ birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) (cylIndicator X 0 u) n x)
        atTop (𝓝 L)) :
    ∀ g ∈ Submodule.span ℝ {f : C(X, ℝ) | ∃ (a : ℤ) (u : List α), f = cylIndicator X a u},
      ∃ c : ℝ, ∀ x : X,
        Tendsto (fun n ↦ birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) g n x) atTop (𝓝 c) := by
  intro g hg
  refine Submodule.span_induction
    (p := fun (f : C(X, ℝ)) _ ↦ ∃ c : ℝ, ∀ x : X,
      Tendsto (fun n ↦ birkhoffAverage ℝ (X.restrictShift (1 : ℤ)) f n x) atTop (𝓝 c))
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, u, rfl⟩; obtain ⟨L, hL⟩ := hgen u
    exact ⟨L, fun x ↦ (hL (X.restrictShift a x)).congr fun n ↦
      (birkhoffAverage_cylIndicator_shift X a u n x).symm⟩
  · exact ⟨0, fun x ↦ tendsto_const_nhds.congr fun n ↦ by
      simp only [birkhoffAverage, birkhoffSum, FunLike.coe_zero, Pi.zero_apply,
        Finset.sum_const_zero, smul_zero]⟩
  · rintro f₁ f₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, fun x ↦ ((hc₁ x).add (hc₂ x)).congr fun n ↦ by
      simp only [birkhoffAverage, birkhoffSum, FunLike.coe_add, Pi.add_apply,
        Finset.sum_add_distrib, smul_add]⟩
  · rintro r f _ ⟨c, hc⟩
    exact ⟨r * c, fun x ↦ ((hc x).const_mul r).congr fun n ↦ by
      simp only [birkhoffAverage, birkhoffSum, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum]; ring⟩

/-- **Oxtoby's combinatorial criterion for unique ergodicity** (uniform convergence form): a
nonempty two-sided subshift `X` over a finite discrete alphabet is uniquely ergodic iff for every
finite word `u`, `wordFrequency u (biSlice x 0 n)` converges uniformly over `x ∈ X`. -/
theorem Subshift.isUniquelyErgodic_restrictShift_iff_uniform_wordFrequency (X : Subshift α ℤ)
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] :
    MeasureTheory.IsUniquelyErgodic (X.restrictShift (1 : ℤ)) ↔
      ∀ u : List α, ∃ L : ℝ,
        TendstoUniformly
          (fun (n : ℕ) (x : X) ↦ InfiniteWord.wordFrequency u (InfiniteWord.biSlice x.val 0 n))
          (fun _ ↦ L) atTop := by
  have hcont : Continuous (X.restrictShift (1 : ℤ)) := X.continuous_restrictShift 1
  refine ⟨fun hue u ↦ ?_, fun hfreq ↦ ?_⟩
  · obtain ⟨L, hL⟩ :=
      (MeasureTheory.isUniquelyErgodic_iff_forall_tendstoUniformly_birkhoffAverage hcont).mp hue
        (cylIndicator X 0 u)
    exact ⟨L, (tendstoUniformly_birkhoffAverage_cylIndicator_iff X u L).mp hL⟩
  · rw [MeasureTheory.isUniquelyErgodic_iff_exists_dense_tendsto_birkhoffAverage hcont]
    refine ⟨(cylSubalgebra X : Set C(X, ℝ)), dense_cylSubalgebra X,
      birkhoffAverage_linear_tendsto fun u ↦ let ⟨L, hL⟩ := hfreq u;
        ⟨L, fun x ↦
          ((tendstoUniformly_birkhoffAverage_cylIndicator_iff X u L).mpr hL).tendsto_at x⟩⟩

/-- **Oxtoby's combinatorial criterion for unique ergodicity** (`ε–N₀` language form): a nonempty
two-sided subshift `X` over a finite discrete alphabet is uniquely ergodic iff every finite word
`u` has a uniform asymptotic frequency across `X.biLanguageOfLength N` as `N → ∞`. -/
theorem Subshift.isUniquelyErgodic_restrictShift_iff_forall_eps (X : Subshift α ℤ)
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] :
    MeasureTheory.IsUniquelyErgodic (X.restrictShift (1 : ℤ)) ↔
      ∀ u : List α, ∃ L : ℝ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ v ∈ X.biLanguageOfLength N,
        |InfiniteWord.wordFrequency u v - L| < ε := by
  rw [Subshift.isUniquelyErgodic_restrictShift_iff_uniform_wordFrequency]
  refine forall_congr' fun u ↦ exists_congr fun L ↦ ?_
  rw [Metric.tendstoUniformly_iff]; refine forall₂_congr fun ε _ ↦ ?_
  rw [Filter.eventually_atTop]
  refine exists_congr fun N₀ ↦ forall₂_congr fun N _ ↦ ⟨fun h v hv ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Subshift.mem_biLanguageOfLength_iff_zero.mp hv
    simpa only [Real.dist_eq, abs_sub_comm] using h ⟨x, hx⟩
  · simpa only [Real.dist_eq, abs_sub_comm] using
      h (InfiniteWord.biSlice x.val 0 N) ⟨x.val, x.property, 0, rfl⟩

/-- **Oxtoby's criterion for an orbit closure** (`ε–N₀` form): `Subshift.hull {w}` is uniquely
ergodic iff for every `u`, the frequency of `u` in `biSlice w i N` converges uniformly in `i : ℤ`.
-/
theorem isUniquelyErgodic_hull_singleton_iff_forall_eps [MeasurableSpace α] [BorelSpace α]
    (w : ℤ → α) :
    MeasureTheory.IsUniquelyErgodic ((Subshift.hull ({w} : Set (ℤ → α))).restrictShift (1 : ℤ)) ↔
      ∀ u : List α, ∃ L : ℝ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ℤ,
        |InfiniteWord.wordFrequency u (InfiniteWord.biSlice w i N) - L| < ε := by
  have : Nonempty (Subshift.hull ({w} : Set (ℤ → α))) := ⟨⟨w, Subshift.subset_hull _ rfl⟩⟩
  rw [Subshift.isUniquelyErgodic_restrictShift_iff_forall_eps]
  refine forall_congr' fun u ↦ exists_congr fun L ↦ forall₂_congr fun ε _ ↦
    exists_congr fun N₀ ↦ forall₂_congr fun N _ ↦ ?_
  rw [Subshift.biLanguageOfLength_hull_singleton]
  exact ⟨fun h i ↦ h (InfiniteWord.biSlice w i N) ⟨i, rfl⟩, fun h v ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- **Oxtoby's criterion for an orbit closure** (`TendstoUniformly` form): `Subshift.hull {w}` is
uniquely ergodic iff `wordFrequency u (biSlice w i n)` converges uniformly over `i : ℤ`. -/
theorem isUniquelyErgodic_hull_singleton_iff_uniform_wordFrequency [MeasurableSpace α]
    [BorelSpace α] (w : ℤ → α) :
    MeasureTheory.IsUniquelyErgodic ((Subshift.hull ({w} : Set (ℤ → α))).restrictShift (1 : ℤ)) ↔
      ∀ u : List α, ∃ L : ℝ, TendstoUniformly (fun (n : ℕ) (i : ℤ) ↦
        InfiniteWord.wordFrequency u (InfiniteWord.biSlice w i n)) (fun _ ↦ L) atTop := by
  rw [isUniquelyErgodic_hull_singleton_iff_forall_eps]
  refine forall_congr' fun u ↦ exists_congr fun L ↦ ?_
  rw [Metric.tendstoUniformly_iff]; refine forall₂_congr fun ε _ ↦ ?_
  rw [Filter.eventually_atTop]; simp only [Real.dist_eq, abs_sub_comm]

/-- **Combinatorial characterization of strict ergodicity**: `X` is strictly ergodic iff it is
minimal and every finite word `u` has a uniform asymptotic frequency across
`X.biLanguageOfLength N`. -/
theorem Subshift.isStrictlyErgodic_restrictShift_iff (X : Subshift α ℤ)
    [MeasurableSpace X] [BorelSpace X] :
    MeasureTheory.IsStrictlyErgodic (X.restrictShift (1 : ℤ)) ↔
      Dynamics.IsMinimalSubset (X.restrictShift (1 : ℤ)) Set.univ ∧
        ∀ u : List α, ∃ L : ℝ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ v ∈ X.biLanguageOfLength N,
          |InfiniteWord.wordFrequency u v - L| < ε := by
  rw [MeasureTheory.isStrictlyErgodic_iff]
  refine ⟨fun ⟨_, hmin, hue⟩ ↦ ?_, fun ⟨hmin, hfreq⟩ ↦ ?_⟩
  · have : Nonempty X := nonempty_iff_univ_nonempty.mpr hmin.nonempty
    exact ⟨hmin, (Subshift.isUniquelyErgodic_restrictShift_iff_forall_eps X).mp hue⟩
  · have : Nonempty X := nonempty_iff_univ_nonempty.mpr hmin.nonempty
    exact ⟨X.continuous_restrictShift 1, hmin,
      (Subshift.isUniquelyErgodic_restrictShift_iff_forall_eps X).mpr hfreq⟩
end OxtobyCriterion

/-! ### 4. Morse–Hedlund Dichotomy and Sharpness for Two-Sided Subshifts -/

section MorseHedlund
variable {α : Type*} [TopologicalSpace α] [Finite α]

private lemma subshift_right_det (X : Subshift α ℤ) {m : ℕ}
    (h : X.biComplexity (m + 1) = X.biComplexity m) {x y : ℤ → α} (hx : x ∈ X) (hy : y ∈ X)
    {i j : ℤ} (hij : InfiniteWord.biSlice x i m = InfiniteWord.biSlice y j m) :
    InfiniteWord.biSlice x i (m + 1) = InfiniteWord.biSlice y j (m + 1) :=
  (Set.injOn_of_ncard_image_eq
    (by rw [take_image_subshift_biLanguageOfLength X (Nat.le_succ m)]; exact h.symm)
    (X.biLanguageOfLength_finite (m + 1))) ⟨x, hx, i, rfl⟩ ⟨y, hy, j, rfl⟩ (by
      rw [InfiniteWord.biSlice_take, InfiniteWord.biSlice_take,
        Nat.min_eq_left (Nat.le_succ m), hij])

private lemma subshift_left_det (X : Subshift α ℤ) {m : ℕ}
    (h : X.biComplexity (m + 1) = X.biComplexity m) {x y : ℤ → α} (hx : x ∈ X) (hy : y ∈ X)
    {i j : ℤ} (hij : InfiniteWord.biSlice x i m = InfiniteWord.biSlice y j m) :
    InfiniteWord.biSlice x (i - 1) (m + 1) = InfiniteWord.biSlice y (j - 1) (m + 1) :=
  (Set.injOn_of_ncard_image_eq
    (by rw [drop_one_image_subshift_biLanguageOfLength X m]; exact h.symm)
    (X.biLanguageOfLength_finite (m + 1))) ⟨x, hx, i - 1, rfl⟩ ⟨y, hy, j - 1, rfl⟩ (by
      rw [InfiniteWord.biSlice_drop, InfiniteWord.biSlice_drop, Nat.cast_one, sub_add_cancel,
        sub_add_cancel, Nat.add_sub_cancel, hij])

private lemma subshift_eq_all_of_det (X : Subshift α ℤ) {m : ℕ}
    (h : X.biComplexity (m + 1) = X.biComplexity m) {x y : ℤ → α} (hx : x ∈ X) (hy : y ∈ X)
    {i j : ℤ} (hij : InfiniteWord.biSlice x i m = InfiniteWord.biSlice y j m) :
    ∀ k : ℤ, x (i + k) = y (j + k) := by
  have hfwd : ∀ d : ℕ, InfiniteWord.biSlice x (i + (d : ℤ)) m =
      InfiniteWord.biSlice y (j + (d : ℤ)) m := fun d ↦ by
    induction d with
    | zero => simpa using hij
    | succ d ih =>
      simpa only [InfiniteWord.biSlice_drop, Nat.cast_one, Nat.add_sub_cancel, Nat.cast_add,
        add_assoc] using congrArg (List.drop 1) (subshift_right_det X h hx hy ih)
  have hbwd : ∀ d : ℕ, InfiniteWord.biSlice x (i - (d : ℤ)) m =
      InfiniteWord.biSlice y (j - (d : ℤ)) m := fun d ↦ by
    induction d with
    | zero => simpa using hij
    | succ d ih =>
      have h2 := congrArg (List.take m) (subshift_left_det X h hx hy ih)
      rw [InfiniteWord.biSlice_take, InfiniteWord.biSlice_take,
        Nat.min_eq_left (Nat.le_succ m)] at h2
      simpa only [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub] using h2
  have hhead : ∀ a b : ℤ, InfiniteWord.biSlice x a m = InfiniteWord.biSlice y b m → x a = y b :=
    fun a b hab ↦ by
      have hget := congrArg (·[0]?) (subshift_right_det X h hx hy hab)
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
        InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hget
      simpa only [Nat.cast_zero, add_zero] using Option.some.inj hget
  intro k; rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk; exact hhead _ _ (hfwd k)
  · have hm : 0 ≤ -k := by omega
    lift -k to ℕ using hm with d hd
    rw [show k = -(d : ℤ) by omega, ← sub_eq_add_neg, ← sub_eq_add_neg]; exact hhead _ _ (hbwd d)

private lemma exists_biComplexity_succ_eq_of_le {X : Subshift α ℤ}
    (hX : (X : Set (ℤ → α)).Nonempty) {k : ℕ} (hk : X.biComplexity k ≤ k) :
    ∃ m < k, X.biComplexity (m + 1) = X.biComplexity m := by
  by_contra! hne
  have hgrow : ∀ m ≤ k, m + 1 ≤ X.biComplexity m := fun m ↦ by
    induction m with
    | zero => intro _; rw [Subshift.biComplexity_zero hX]
    | succ m ih =>
      intro hm; have := ih (by omega); have := X.biComplexity_mono (show m ≤ m + 1 by omega)
      have := hne m (by omega); omega
  have := hgrow k le_rfl; omega

/-- If `X.biComplexity (m + 1) = X.biComplexity m`, then `X.biComplexity` is constant for `n ≥ m`.
-/
theorem Subshift.biComplexity_eq_of_succ_eq (X : Subshift α ℤ) {m : ℕ}
    (h : X.biComplexity (m + 1) = X.biComplexity m) :
    ∀ n ≥ m, X.biComplexity n = X.biComplexity m := fun n hn ↦ by
  have hinj : (X.biLanguageOfLength n).InjOn (List.take m) := by
    rintro _ ⟨x, hx, i, rfl⟩ _ ⟨y, hy, j, rfl⟩ htake
    rw [InfiniteWord.biSlice_take, InfiniteWord.biSlice_take, Nat.min_eq_left hn] at htake
    exact List.ext_getElem (by simp) fun k _ _ ↦ by
      rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
      exact subshift_eq_all_of_det X h hx hy htake (k : ℤ)
  rw [Subshift.biComplexity_def, Subshift.biComplexity_def,
    ← take_image_subshift_biLanguageOfLength X hn, hinj.ncard_image]

/-- **Two-sided Morse–Hedlund finiteness**: if a nonempty two-sided subshift `X` over a finite
alphabet satisfies `X.biComplexity k ≤ k`, then `X` has only finitely many configurations. -/
theorem Subshift.finite_of_biComplexity_le {X : Subshift α ℤ} (hX : (X : Set (ℤ → α)).Nonempty)
    {k : ℕ} (hk : X.biComplexity k ≤ k) : (X : Set (ℤ → α)).Finite := by
  obtain ⟨m, _, hm⟩ := exists_biComplexity_succ_eq_of_le hX hk
  refine Set.Finite.of_finite_image (f := fun x : ℤ → α ↦ InfiniteWord.biSlice x 0 m)
    ((X.biLanguageOfLength_finite m).subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, 0, rfl⟩))
    fun x hx y hy hxy ↦ funext fun t ↦ by
      simpa only [zero_add] using subshift_eq_all_of_det X hm hx hy hxy t

/-- **Two-sided Morse–Hedlund boundedness dichotomy**: if a nonempty two-sided subshift `X` over a
finite alphabet satisfies `X.biComplexity k ≤ k`, then `X.biComplexity` is bounded above. -/
theorem Subshift.bddAbove_range_biComplexity_of_le {X : Subshift α ℤ}
    (hX : (X : Set (ℤ → α)).Nonempty) {k : ℕ} (hk : X.biComplexity k ≤ k) :
    BddAbove (Set.range X.biComplexity) := by
  obtain ⟨m, _, hm⟩ := exists_biComplexity_succ_eq_of_le hX hk
  refine ⟨X.biComplexity m, ?_⟩; rintro _ ⟨n, rfl⟩
  by_cases hnm : n ≤ m
  · exact X.biComplexity_mono hnm
  · exact (X.biComplexity_eq_of_succ_eq hm n (by omega)).le

/-- **Sharpness of linear complexity growth**: no nonempty two-sided subshift over a finite
alphabet can have complexity asymptotically equivalent to an unbounded function with `f(n)/n → 0`.
-/
theorem not_asymptoticEquiv_biComplexity_of_sublinear_unbounded {f : ℕ → ℕ}
    (hunb : ¬ BddAbove (Set.range f))
    (hsub : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (X : Subshift α ℤ) (hX : (X : Set (ℤ → α)).Nonempty) :
    ¬ InfiniteWord.AsymptoticEquiv X.biComplexity f := by
  rintro ⟨⟨C₁, D₁, hC₁, hD₁, hdom₁⟩, ⟨C₂, D₂, _, _, hdom₂⟩⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hdom₁
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hdom₂
  have hmul_top : Tendsto (fun n : ℕ ↦ D₁ * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_left n hD₁)⟩
  have hcomp : Tendsto (fun n : ℕ ↦ (C₁ * D₁ : ℝ) * ((f (D₁ * n) : ℝ) / ((D₁ * n : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hsub.comp hmul_top).const_mul (C₁ * D₁ : ℝ)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hcomp.eventually (gt_mem_nhds zero_lt_one))
  let n : ℕ := max (max N₁ N₃) 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD₁_ne : (D₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁.ne'
  have hlt_one := hN₃ n ((le_max_right N₁ N₃).trans (le_max_left _ _))
  rw [show (C₁ * D₁ : ℝ) * ((f (D₁ * n) : ℝ) / ((D₁ * n : ℕ) : ℝ)) =
      ((C₁ * f (D₁ * n) : ℕ) : ℝ) / (n : ℝ) by push_cast; field_simp [hD₁_ne, hn_pos.ne'],
    div_lt_one hn_pos] at hlt_one
  have hle_n : X.biComplexity n ≤ n := by
    have h1 := hN₁ n ((le_max_left N₁ N₃).trans (le_max_left _ _))
    have h2 : C₁ * f (D₁ * n) < n := by exact_mod_cast hlt_one
    omega
  obtain ⟨B, hB⟩ := X.bddAbove_range_biComplexity_of_le hX hle_n
  apply hunb; refine ⟨max (C₂ * B) ((Finset.range N₂).sup f), ?_⟩
  rintro _ ⟨m, rfl⟩; by_cases hm : N₂ ≤ m
  · exact ((hN₂ m hm).trans (Nat.mul_le_mul_left C₂ (hB ⟨D₂ * m, rfl⟩))).trans (le_max_left _ _)
  · exact (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
end MorseHedlund

/-! ### 5. Nontrivial Separation Witnesses over `Bool` -/

section Witnesses

private def constFalse : ℤ → Bool := fun _ ↦ false

private def constTrue : ℤ → Bool := fun _ ↦ true

private lemma hull_constFalse_eq :
    (Subshift.hull ({constFalse} : Set (ℤ → Bool)) : Set (ℤ → Bool)) = {constFalse} :=
  Subset.antisymm (Subshift.hull_le_iff (X := ⟨{constFalse}, isClosed_singleton,
    fun _ _ hx ↦ by rcases hx with rfl; rfl⟩).mpr Subset.rfl) (Subshift.subset_hull _)

/-- The constant subshift `Subshift.hull {fun _ : ℤ ↦ false}` over `Bool` is strictly ergodic. -/
theorem isStrictlyErgodic_hull_const_false :
    MeasureTheory.IsStrictlyErgodic
      ((Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool))).restrictShift (1 : ℤ)) := by
  let X := Subshift.hull ({constFalse} : Set (ℤ → Bool))
  have hsub : Subsingleton X := ⟨fun x y ↦ Subtype.ext <| by
    have hx : x.val ∈ ({constFalse} : Set (ℤ → Bool)) := hull_constFalse_eq ▸ x.property
    have hy : y.val ∈ ({constFalse} : Set (ℤ → Bool)) := hull_constFalse_eq ▸ y.property
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm⟩
  let x₀ : X := ⟨constFalse, Subshift.subset_hull _ rfl⟩
  have hmin : Dynamics.IsMinimalSubset (X.restrictShift (1 : ℤ)) Set.univ :=
    ⟨⟨x₀, mem_univ _⟩, isClosed_univ, mapsTo_univ _ _, fun _ _ ⟨y, hy⟩ _ _ ↦
      eq_univ_of_forall fun z ↦ Subsingleton.elim y z ▸ hy⟩
  have hT_meas : Measurable (X.restrictShift (1 : ℤ)) := (X.continuous_restrictShift 1).measurable
  have hue : MeasureTheory.IsUniquelyErgodic (X.restrictShift (1 : ℤ)) := by
    refine ⟨MeasureTheory.Measure.dirac x₀, ⟨⟨hT_meas, by
      rw [MeasureTheory.Measure.map_dirac' hT_meas, Subsingleton.elim (X.restrictShift 1 x₀) x₀]⟩,
      inferInstance⟩, fun μ ⟨_, hprob⟩ ↦ ?_⟩
    have : MeasureTheory.IsProbabilityMeasure μ := hprob; ext s _
    by_cases hx₀ : x₀ ∈ s
    · rw [show s = Set.univ from eq_univ_of_forall fun z ↦ Subsingleton.elim x₀ z ▸ hx₀,
        MeasureTheory.measure_univ, MeasureTheory.measure_univ]
    · rw [show s = ∅ from eq_empty_of_forall_notMem fun z hz ↦ hx₀ (Subsingleton.elim z x₀ ▸ hz),
        MeasureTheory.measure_empty, MeasureTheory.measure_empty]
  exact ⟨X.continuous_restrictShift 1, hmin, hue⟩

/-- The two-point constant subshift `{fun _ ↦ false, fun _ ↦ true}` over `Bool` is not minimal. -/
theorem not_isMinimalSubset_twoConstSubshift :
    ¬ Dynamics.IsMinimalSubset
      ((Subshift.hull ({fun _ : ℤ ↦ false, fun _ : ℤ ↦ true} : Set (ℤ → Bool))).restrictShift
        (1 : ℤ)) Set.univ := by
  let X := Subshift.hull ({constFalse, constTrue} : Set (ℤ → Bool))
  rw [Subshift.isMinimalSubset_restrictShift_iff_forall_subshift]; rintro ⟨_, hsub⟩
  have heq := hsub (Subshift.hull ({constFalse} : Set (ℤ → Bool)))
    ⟨constFalse, Subshift.subset_hull _ rfl⟩
    (Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr (Subshift.subset_hull _ (Or.inl rfl))))
  have hmem : constTrue ∈ ({constFalse} : Set (ℤ → Bool)) :=
    hull_constFalse_eq ▸ (heq.symm ▸ Subshift.subset_hull _ (Or.inr rfl))
  have h0 := congrFun (mem_singleton_iff.mp hmem) 0; simp [constTrue, constFalse] at h0

/-- The two-point constant subshift `{fun _ ↦ false, fun _ ↦ true}` is not uniquely ergodic. -/
theorem not_isUniquelyErgodic_twoConstSubshift :
    ¬ MeasureTheory.IsUniquelyErgodic
      ((Subshift.hull ({fun _ : ℤ ↦ false, fun _ : ℤ ↦ true} : Set (ℤ → Bool))).restrictShift
        (1 : ℤ)) := by
  let X := Subshift.hull ({constFalse, constTrue} : Set (ℤ → Bool)); intro hue
  let x₀ : X := ⟨constFalse, Subshift.subset_hull _ (Or.inl rfl)⟩
  let x₁ : X := ⟨constTrue, Subshift.subset_hull _ (Or.inr rfl)⟩
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun z : X ↦ z.val 0) h; simp [x₀, x₁, constFalse, constTrue] at h0
  have hT_meas : Measurable (X.restrictShift (1 : ℤ)) := (X.continuous_restrictShift 1).measurable
  have hmp : ∀ x : X, X.restrictShift (1 : ℤ) x = x →
      MeasureTheory.MeasurePreserving (X.restrictShift (1 : ℤ))
        (MeasureTheory.Measure.dirac x) (MeasureTheory.Measure.dirac x) := fun x hx ↦
    ⟨hT_meas, by rw [MeasureTheory.Measure.map_dirac' hT_meas, hx]⟩
  have hval := congrArg (fun μ : MeasureTheory.Measure X ↦ μ {x₀})
    (hue.measure_eq (hmp x₀ rfl) (MeasureTheory.Measure.dirac.isProbabilityMeasure)
      (hmp x₁ rfl) (MeasureTheory.Measure.dirac.isProbabilityMeasure))
  simp [MeasureTheory.Measure.dirac_apply' _ isClosed_singleton.measurableSet, hne.symm] at hval
end Witnesses
end SymbolicDynamics.FullShift
