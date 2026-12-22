module

public import PaperLib.Topology.Homotopy.HomotopyLimit
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Category

import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere
import TauCeti.Topology.MappingSpace.Fibration

/-!
# Schwarz Sectional Category and Farber Topological Complexity

This module develops Schwarz's *sectional category* (`TauCeti.sectionalCategoryCount`,
`TauCeti.sectionalCategory`) of a continuous map $p \colon E \to B$ and Farber's *topological
complexity* (`TauCeti.topologicalComplexityCount`, `TauCeti.topologicalComplexity`) of a topological
space $X$, building on `TauCeti.lsCategoryCount`, `TauCeti.normalizedLSCategory`, Hurewicz
fibrations (`TauCeti.IsHurewiczFibration`), and topological homotopy pullbacks (`HomotopyPullback`).

## Main declarations

- `ContinuousMap.HasHomotopySectionOn`, `TauCeti.SectionalCover`,
  `TauCeti.sectionalCategoryCount`, `TauCeti.sectionalCategory`: local homotopy sections, finite
  open sectional covers, and unnormalized/normalized Schwarz sectional category.
- `TauCeti.sectionalCategoryCount_mono`, `TauCeti.sectionalCategoryCount_union_le`,
  `TauCeti.sectionalCategoryCount_homotopyPullback_le`,
  `TauCeti.sectionalCategoryCount_le_comp_right`,
  `TauCeti.sectionalCategoryCount_univ_eq_of_homotopyEquiv`,
  `TauCeti.IsHurewiczFibration.hasHomotopySectionOn_iff`,
  `TauCeti.IsHurewiczFibration.sectionalCategoryCount_pullback_le`: calculus of sectional category,
  homotopy-pullback base change, homotopy invariance, and Hurewicz fibration strictification.
- `TauCeti.sectionalCategoryCount_le_lsCategoryCount`,
  `TauCeti.lsCategoryCount_le_sectionalCategoryCount`,
  `TauCeti.sectionalCategoryCount_eq_lsCategoryCount`,
  `TauCeti.sectionalCategory_const_false_bool`: Lusternik--Schnirelmann category comparison bounds,
  exact equality for path-connected base and nonempty contractible total space, and the disconnected
  two-point sharpness counterexample.
- `TauCeti.freePathEndpoints`, `TauCeti.isHurewiczFibration_freePathEndpoints`,
  `TauCeti.topologicalComplexityCount`, `TauCeti.topologicalComplexity`,
  `ContinuousMap.HomotopyEquiv.topologicalComplexity_eq`,
  `TauCeti.normalizedLSCategory_le_topologicalComplexity`,
  `TauCeti.topologicalComplexity_le_normalizedLSCategory_prod`,
  `TauCeti.topologicalComplexity_eq_zero_iff`,
  `TauCeti.topologicalComplexity_eq_normalizedLSCategory_of_isTopologicalGroup`,
  `TauCeti.topologicalComplexity_real`, `TauCeti.topologicalComplexity_circle`: Farber topological
  complexity, Hurewicz fibration of free-path endpoints, sandwich bounds, contractibility criterion,
  Farber--Lupton--Scherer theorem for path-connected topological groups, and explicit values
  $\mathrm{TC}(\mathbb{R}) = 0$ and $\mathrm{TC}(S^1) = 1$.

## References

* Seyed Abolfazl Aghili, Hanieh Mirebrahimi, Ameneh Babaee, *On the Targeted Complexity of a
  Map*, arXiv:2209.06494 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set ContinuousMap TopologicalSpace Topology
open scoped unitInterval

/-! ### 1. Homotopy Sections, Sectional Covers, and Schwarz Sectional Category -/

namespace ContinuousMap
section HomotopySection
variable {E E' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]

/-- A subset `U ⊆ B` admits a homotopy section of `p : C(E, B)` if there exists `s : C(U, E)` such
that `p.comp s` is homotopic to `ContinuousMap.subtypeVal U`. -/
def HasHomotopySectionOn (p : C(E, B)) (U : Set B) : Prop :=
  ∃ s : C(U, E), (p.comp s).Homotopic (subtypeVal U)

/-- Unfolding characterization of `HasHomotopySectionOn p U`. -/
@[simp, grind =] theorem hasHomotopySectionOn_iff (p : C(E, B)) (U : Set B) :
    p.HasHomotopySectionOn U ↔ ∃ s : C(U, E), (p.comp s).Homotopic (subtypeVal U) := Iff.rfl

/-- Every strict continuous section `s : C(U, E)` with `p.comp s = subtypeVal U` is a homotopy
section. -/
theorem HasHomotopySectionOn.of_comp_eq {p : C(E, B)} {U : Set B} (s : C(U, E))
    (hs : p.comp s = subtypeVal U) : p.HasHomotopySectionOn U := ⟨s, hs ▸ Homotopic.refl _⟩

/-- Restriction of a homotopy section to a smaller subset `V ⊆ U`. -/
theorem HasHomotopySectionOn.mono {p : C(E, B)} {U V : Set B} (h : p.HasHomotopySectionOn U)
    (hVU : V ⊆ U) : p.HasHomotopySectionOn V := by
  obtain ⟨s, hs⟩ := h
  let incl : C(V, U) := ⟨Set.inclusion hVU, continuous_inclusion hVU⟩
  refine ⟨s.comp incl, ?_⟩
  have hcomp : p.comp (s.comp incl) = (p.comp s).comp incl := rfl
  have hval : (subtypeVal U).comp incl = subtypeVal V := rfl
  rw [hcomp, ← hval]
  exact hs.comp (Homotopic.refl incl)

/-- The empty subset `∅ ⊆ B` always admits a homotopy section of any `p : C(E, B)`. -/
theorem hasHomotopySectionOn_empty (p : C(E, B)) : p.HasHomotopySectionOn (∅ : Set B) := by
  let s : C((∅ : Set B), E) := ⟨fun x ↦ False.elim x.property, continuous_of_discreteTopology⟩
  exact HasHomotopySectionOn.of_comp_eq s (ContinuousMap.ext fun x ↦ False.elim x.property)

/-- Factoring the total space `E' → E → B`: any homotopy section of `p.comp g` pushes forward to a
homotopy section of `p`. -/
theorem HasHomotopySectionOn.of_comp_right {p : C(E, B)} (g : C(E', E)) {U : Set B}
    (h : (p.comp g).HasHomotopySectionOn U) : p.HasHomotopySectionOn U :=
  let ⟨s, hs⟩ := h; ⟨g.comp s, hs⟩

/-- Non-vacuity witness: the identity map on `[Nontrivial]` `ℝ` admits a homotopy section on
`univ`. -/
theorem exists_nontrivial_hasHomotopySectionOn :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : C(E, B)) (U : Set B),
      Nontrivial E ∧ Nontrivial B ∧ U.Nonempty ∧ p.HasHomotopySectionOn U :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, ContinuousMap.id ℝ, univ, inferInstance, inferInstance,
    univ_nonempty, ⟨subtypeVal univ, Homotopic.refl _⟩⟩

/-- Non-tautology witness: the constant map `x ↦ 0` on discrete `ℤ` admits no homotopy section on
`univ`. -/
theorem exists_nontrivial_not_hasHomotopySectionOn :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : C(E, B)) (U : Set B),
      Nontrivial E ∧ Nontrivial B ∧ U.Nonempty ∧ ¬ p.HasHomotopySectionOn U := by
  refine ⟨ℤ, ℤ, inferInstance, inferInstance, ContinuousMap.const ℤ 0, univ,
    inferInstance, inferInstance, univ_nonempty, ?_⟩
  rintro ⟨_, ⟨H⟩⟩
  let γ : I → ℤ := fun t ↦ H (t, ⟨1, trivial⟩)
  have hconst : γ 0 = γ 1 :=
    (H.continuous.comp
      (continuous_id.prodMk continuous_const)).isConst_of_preconnectedSpace 0 1
  have h0 : γ 0 = 0 := H.apply_zero ⟨1, trivial⟩
  have h1 : γ 1 = 1 := H.apply_one ⟨1, trivial⟩
  rw [h0, h1] at hconst
  exact zero_ne_one hconst
end HomotopySection
end ContinuousMap

namespace TauCeti

/-- A *sectional cover* of `A ⊆ B` for `p : C(E, B)` of size `n`: `n` open subsets of `B` covering
`A`, each of which admits a homotopy section of `p`. -/
@[ext]
structure SectionalCover {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (A : Set B) (n : ℕ) where
  /-- Open sets of the sectional cover. -/
  opens : Fin n → Opens B
  /-- The union of `opens` contains `A`. -/
  subset_iUnion : A ⊆ ⋃ i, (opens i : Set B)
  /-- Each open set admits a homotopy section of `p`. -/
  hasHomotopySection : ∀ i, p.HasHomotopySectionOn (opens i : Set B)

namespace SectionalCover
variable {E E' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  {p : C(E, B)} {A A₁ A₂ : Set B} {m n : ℕ}

/-- Restricting a sectional cover of `A₂` to a subset `A₁ ⊆ A₂`. -/
def mono (c : SectionalCover p A₂ n) (h : A₁ ⊆ A₂) : SectionalCover p A₁ n :=
  ⟨c.opens, h.trans c.subset_iUnion, c.hasHomotopySection⟩

/-- Restriction preserves the open sets of a sectional cover. -/
@[simp, grind =] theorem mono_opens (c : SectionalCover p A₂ n) (h : A₁ ⊆ A₂) :
    (c.mono h).opens = c.opens := rfl

/-- The empty sectional cover of `∅` of size `0`. -/
def empty (p : C(E, B)) : SectionalCover p ∅ 0 := ⟨Fin.elim0, empty_subset _, fun i ↦ i.elim0⟩

/-- A subset `A ⊆ B` admits a sectional cover of size `0` if and only if `A = ∅`. -/
theorem nonempty_zero_iff : Nonempty (SectionalCover p A 0) ↔ A = ∅ := by
  refine ⟨fun ⟨c⟩ ↦ ?_, fun h ↦ h ▸ ⟨empty p⟩⟩
  simpa using c.subset_iUnion

/-- Singleton sectional cover of `A ⊆ U` from a single open `U` admitting a homotopy section. -/
def single {p : C(E, B)} (U : Opens B) (hA : A ⊆ U) (hU : p.HasHomotopySectionOn U) :
    SectionalCover p A 1 := ⟨fun _ ↦ U, subset_iUnion_of_subset 0 hA, fun _ ↦ hU⟩

/-- The unique open set of a singleton sectional cover is `U`. -/
@[simp, grind =] theorem single_opens {p : C(E, B)} (U : Opens B) (hA : A ⊆ U)
    (hU : p.HasHomotopySectionOn U) (i : Fin 1) : (single U hA hU).opens i = U := rfl

/-- Concatenating sectional covers of `A₁` and `A₂` into a sectional cover of `A₁ ∪ A₂`. -/
def append (c₁ : SectionalCover p A₁ m) (c₂ : SectionalCover p A₂ n) :
    SectionalCover p (A₁ ∪ A₂) (m + n) where
  opens := Fin.append c₁.opens c₂.opens
  subset_iUnion := by
    refine union_subset (c₁.subset_iUnion.trans <| iUnion_subset fun i ↦ ?_)
      (c₂.subset_iUnion.trans <| iUnion_subset fun i ↦ ?_)
    · exact subset_iUnion_of_subset (Fin.castAdd n i) (by simp)
    · exact subset_iUnion_of_subset (Fin.natAdd m i) (by simp)
  hasHomotopySection :=
    Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact c₁.hasHomotopySection i)
      (fun i ↦ by rw [Fin.append_right]; exact c₂.hasHomotopySection i)

/-- The open sets of `c₁.append c₂` are `Fin.append c₁.opens c₂.opens`. -/
@[simp, grind =] theorem append_opens (c₁ : SectionalCover p A₁ m) (c₂ : SectionalCover p A₂ n) :
    (c₁.append c₂).opens = Fin.append c₁.opens c₂.opens := rfl

/-- Enlarging a sectional cover from size `m` to `n ≥ m` by padding with empty opens `⊥`. -/
def pad (c : SectionalCover p A m) (h : m ≤ n) : SectionalCover p A n where
  opens i := if hi : (i : ℕ) < m then c.opens ⟨i, hi⟩ else ⊥
  subset_iUnion := c.subset_iUnion.trans <| iUnion_subset fun i ↦
    subset_iUnion_of_subset (Fin.castLE h i) (by simp)
  hasHomotopySection i := by
    have key (U : Opens B) (hU : U = ⊥ ∨ ∃ j, U = c.opens j) :
        p.HasHomotopySectionOn (U : Set B) := by
      rcases hU with rfl | ⟨j, rfl⟩
      · exact p.hasHomotopySectionOn_empty
      · exact c.hasHomotopySection j
    apply key
    split_ifs
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

/-- Pushing a sectional cover of `p.comp g` forward along `g : C(E', E)` to a sectional cover of
`p`. -/
def ofCompRight {p : C(E, B)} {g : C(E', E)} (c : SectionalCover (p.comp g) A n) :
    SectionalCover p A n :=
  ⟨c.opens, c.subset_iUnion, fun i ↦ (c.hasHomotopySection i).of_comp_right g⟩
end SectionalCover

section SectionalCategoryDefs
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- Unnormalized Schwarz sectional category count `secat_0(p, A) ∈ ℕ∞`: the least size `n : ℕ` of a
sectional cover of `A` for `p`, or `⊤` if none exists. -/
noncomputable def sectionalCategoryCount (p : C(E, B)) (A : Set B) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (SectionalCover p A n)), (n : ℕ∞)

/-- Any `SectionalCover p A n` bounds `sectionalCategoryCount p A` by `n`. -/
theorem SectionalCover.sectionalCategoryCount_le {p : C(E, B)} {A : Set B} {n : ℕ}
    (c : SectionalCover p A n) : sectionalCategoryCount p A ≤ n := iInf₂_le n ⟨c⟩

/-- Every finite `sectionalCategoryCount p A = n` is attained by a `SectionalCover p A n`. -/
theorem nonempty_sectionalCover_of_sectionalCategoryCount_eq {p : C(E, B)} {A : Set B} {n : ℕ}
    (h : sectionalCategoryCount p A = n) : Nonempty (SectionalCover p A n) := by
  rw [sectionalCategoryCount, iInf_subtype'] at h
  cases isEmpty_or_nonempty {k : ℕ // Nonempty (SectionalCover p A k)} with
  | inl _ => simp at h
  | inr _ =>
    obtain ⟨⟨k, hk⟩, hk'⟩ :=
      ENat.exists_eq_iInf fun k : {k // Nonempty (SectionalCover p A k)} ↦ (k.val : ℕ∞)
    rwa [← Nat.cast_inj.mp (hk'.trans h)]

/-- `sectionalCategoryCount p A ≤ n` holds if and only if `A` admits a sectional cover of
size `n`. -/
theorem nonempty_sectionalCover_iff {p : C(E, B)} {A : Set B} {n : ℕ} :
    Nonempty (SectionalCover p A n) ↔ sectionalCategoryCount p A ≤ n := by
  refine ⟨fun ⟨c⟩ ↦ c.sectionalCategoryCount_le, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (h.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨c⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq hm.symm
  exact ⟨c.pad (by exact_mod_cast hm ▸ h)⟩

/-- `sectionalCategoryCount p A ≤ n` holds if and only if `A` admits a sectional cover of size
at most `n`. -/
theorem sectionalCategoryCount_le_iff {p : C(E, B)} {A : Set B} {n : ℕ} :
    sectionalCategoryCount p A ≤ n ↔ ∃ m ≤ n, Nonempty (SectionalCover p A m) :=
  ⟨fun h ↦ ⟨n, le_rfl, nonempty_sectionalCover_iff.mpr h⟩,
    fun ⟨_, hm, ⟨c⟩⟩ ↦ c.sectionalCategoryCount_le.trans (by exact_mod_cast hm)⟩

/-- The unnormalized sectional category count of the empty set is `0`. -/
@[simp, grind =] theorem sectionalCategoryCount_empty (p : C(E, B)) :
    sectionalCategoryCount p ∅ = 0 := by
  simpa using (SectionalCover.empty p).sectionalCategoryCount_le

/-- `sectionalCategoryCount p A = 0` holds if and only if `A = ∅`. -/
@[simp, grind =] theorem sectionalCategoryCount_eq_zero_iff {p : C(E, B)} {A : Set B} :
    sectionalCategoryCount p A = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ SectionalCover.nonempty_zero_iff (p := p).mp ?_,
    fun h ↦ h ▸ sectionalCategoryCount_empty p⟩
  exact nonempty_sectionalCover_of_sectionalCategoryCount_eq (p := p) (n := 0) (by simpa using h)

/-- `sectionalCategoryCount p A` is strictly positive if and only if `A` is nonempty. -/
theorem sectionalCategoryCount_pos_iff {p : C(E, B)} {A : Set B} :
    0 < sectionalCategoryCount p A ↔ A.Nonempty := by
  exact pos_iff_ne_zero.trans (sectionalCategoryCount_eq_zero_iff.not.trans ne_empty_iff_nonempty)

/-- `sectionalCategoryCount p A = ⊤` holds if and only if `A` admits no finite sectional cover. -/
theorem sectionalCategoryCount_eq_top_iff {p : C(E, B)} {A : Set B} :
    sectionalCategoryCount p A = ⊤ ↔ ∀ n : ℕ, IsEmpty (SectionalCover p A n) := by
  refine ⟨fun h n ↦ ⟨fun c ↦ ?_⟩, fun h ↦ ?_⟩
  · have hle := c.sectionalCategoryCount_le
    rw [h] at hle
    exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top n)
  · rw [sectionalCategoryCount]
    simp [not_nonempty_iff.mpr (h _)]

/-- Normalized Schwarz sectional category `secat(p) := secat_0(p, univ) - 1 ∈ ℕ∞`. -/
noncomputable def sectionalCategory (p : C(E, B)) : ℕ∞ := sectionalCategoryCount p univ - 1

/-- Definitional unfolding of `sectionalCategory p`. -/
theorem sectionalCategory_def (p : C(E, B)) :
    sectionalCategory p = sectionalCategoryCount p univ - 1 := rfl

/-- On a nonempty base `B`, `sectionalCategoryCount p univ = sectionalCategory p + 1`. -/
theorem sectionalCategoryCount_univ_eq_sectionalCategory_add_one [Nonempty B] (p : C(E, B)) :
    sectionalCategoryCount p univ = sectionalCategory p + 1 := by
  have hpos : 1 ≤ sectionalCategoryCount p univ :=
    Order.one_le_iff_pos.mpr (sectionalCategoryCount_pos_iff.mpr univ_nonempty)
  exact (tsub_add_cancel_of_le hpos).symm

/-- On an empty base `B`, the normalized sectional category vanishes: `sectionalCategory p = 0`. -/
@[simp, grind =] theorem sectionalCategory_of_isEmpty [IsEmpty B] (p : C(E, B)) :
    sectionalCategory p = 0 := by
  rw [sectionalCategory_def, (univ : Set B).eq_empty_of_isEmpty, sectionalCategoryCount_empty,
    zero_tsub]

/-- Inequality characterization of normalized `sectionalCategory p ≤ n`. -/
theorem sectionalCategory_le_iff {p : C(E, B)} {n : ℕ∞} :
    sectionalCategory p ≤ n ↔ sectionalCategoryCount p univ ≤ n + 1 := tsub_le_iff_right

/-- Normalized `sectionalCategory p = ⊤` holds if and only if `sectionalCategoryCount p univ = ⊤`.
-/
@[simp, grind =] theorem sectionalCategory_eq_top_iff {p : C(E, B)} :
    sectionalCategory p = ⊤ ↔ sectionalCategoryCount p univ = ⊤ := by simp [sectionalCategory_def]

/-- For every continuous map `p : C(E, B)` (including over an empty base `B`),
`sectionalCategory p = 0` holds if and only if `p` admits a global homotopy section `s : C(B, E)`
with `p.comp s` homotopic to `ContinuousMap.id B`. -/
theorem sectionalCategory_eq_zero_iff {p : C(E, B)} :
    sectionalCategory p = 0 ↔ ∃ s : C(B, E), (p.comp s).Homotopic (ContinuousMap.id B) := by
  rw [← nonpos_iff_eq_zero, sectionalCategory_le_iff, zero_add]
  have h1 : ((1 : ℕ) : ℕ∞) = 1 := rfl
  rw [← h1, ← nonempty_sectionalCover_iff]
  refine ⟨fun ⟨c⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hU : ∀ b : B, b ∈ (c.opens 0 : Set B) := fun b ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ b))
      simpa only [Fin.eq_zero i] using hi
    obtain ⟨sU, hsU⟩ := c.hasHomotopySection 0
    let toU : C(B, c.opens 0) := ⟨fun b ↦ ⟨b, hU b⟩, continuous_id.subtype_mk _⟩
    have hhom : ((p.comp sU).comp toU).Homotopic ((subtypeVal (c.opens 0 : Set B)).comp toU) :=
      hsU.comp (Homotopic.refl toU)
    have hcomp : (p.comp sU).comp toU = p.comp (sU.comp toU) := rfl
    have hid : (subtypeVal (c.opens 0 : Set B)).comp toU = ContinuousMap.id B := by ext; rfl
    rw [hcomp, hid] at hhom
    exact ⟨sU.comp toU, hhom⟩
  · let toB : C((⊤ : Opens B), B) := subtypeVal (⊤ : Set B)
    have hhom : ((p.comp s).comp toB).Homotopic ((ContinuousMap.id B).comp toB) :=
      hs.comp (Homotopic.refl toB)
    have hcomp : (p.comp s).comp toB = p.comp (s.comp toB) := rfl
    have hid : (ContinuousMap.id B).comp toB = subtypeVal (⊤ : Set B) := by ext; rfl
    rw [hcomp, hid] at hhom
    exact ⟨SectionalCover.single ⊤ (subset_univ _) ⟨s.comp toB, hhom⟩⟩
end SectionalCategoryDefs

/-! ### 2. Sectional Category Calculus, Fibration Strictification, and LS Comparison -/

section Calculus
variable {E E' B B' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] [TopologicalSpace B']

/-- Monotonicity of `sectionalCategoryCount` in the subset `A ⊆ B`. -/
theorem sectionalCategoryCount_mono {p : C(E, B)} {A₁ A₂ : Set B} (h : A₁ ⊆ A₂) :
    sectionalCategoryCount p A₁ ≤ sectionalCategoryCount p A₂ :=
  le_iInf₂ fun _ ⟨c⟩ ↦ (c.mono h).sectionalCategoryCount_le

/-- Finite union subadditivity of `sectionalCategoryCount`. -/
theorem sectionalCategoryCount_union_le (p : C(E, B)) (A₁ A₂ : Set B) :
    sectionalCategoryCount p (A₁ ∪ A₂) ≤
      sectionalCategoryCount p A₁ + sectionalCategoryCount p A₂ := by
  cases ha : sectionalCategoryCount p A₁ with
  | top => simp
  | coe m =>
    cases hb : sectionalCategoryCount p A₂ with
    | top => simp
    | coe n =>
      obtain ⟨c₁⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq ha
      obtain ⟨c₂⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq hb
      simpa using (c₁.append c₂).sectionalCategoryCount_le

/-- Total-space factorization bound: `secat_0(p, A) ≤ secat_0(p ∘ g, A)`. -/
theorem sectionalCategoryCount_le_comp_right (p : C(E, B)) (g : C(E', E)) (A : Set B) :
    sectionalCategoryCount p A ≤ sectionalCategoryCount (p.comp g) A :=
  le_iInf₂ fun _ ⟨c⟩ ↦ c.ofCompRight.sectionalCategoryCount_le

/-- Total-space factorization bound for normalized sectional category: `secat(p) ≤ secat(p ∘ g)`. -/
theorem sectionalCategory_le_comp_right (p : C(E, B)) (g : C(E', E)) :
    sectionalCategory p ≤ sectionalCategory (p.comp g) :=
  tsub_le_tsub_right (sectionalCategoryCount_le_comp_right p g univ) 1

/-- Homotopy-pullback base-change inequality: for any `f : C(B', B)` and `p : C(E, B)`, the
canonical homotopy pullback projection `HomotopyPullback.fst f p : HomotopyPullback f p → B'`
satisfies `secat_0(HomotopyPullback.fst f p, f⁻¹(A)) ≤ secat_0(p, A)`. -/
theorem sectionalCategoryCount_homotopyPullback_le (f : C(B', B)) (p : C(E, B)) (A : Set B) :
    sectionalCategoryCount (HomotopyPullback.fst f p) (f ⁻¹' A) ≤ sectionalCategoryCount p A := by
  refine le_iInf₂ fun n ⟨c⟩ ↦ SectionalCover.sectionalCategoryCount_le
    { opens := fun i ↦ Opens.comap f (c.opens i)
      subset_iUnion := fun b' hb' ↦ by simpa using c.subset_iUnion hb'
      hasHomotopySection := fun i ↦ ?_ }
  obtain ⟨s, ⟨H⟩⟩ := c.hasHomotopySection i
  let fU : C(Opens.comap f (c.opens i), c.opens i) := ⟨fun v ↦ ⟨f v.val, v.property⟩, by fun_prop⟩
  exact ContinuousMap.HasHomotopySectionOn.of_comp_eq
    (HomotopyPullback.lift (subtypeVal (Opens.comap f (c.opens i) : Set B')) (s.comp fU)
      (H.symm.compContinuousMap fU))
    (HomotopyPullback.fst_comp_lift _ _ _)

/-- Normalized homotopy-pullback base-change inequality:
`secat(HomotopyPullback.fst f p) ≤ secat(p)`. -/
theorem sectionalCategory_homotopyPullback_le (f : C(B', B)) (p : C(E, B)) :
    sectionalCategory (HomotopyPullback.fst f p) ≤ sectionalCategory p := by
  have h := sectionalCategoryCount_homotopyPullback_le f p univ
  rw [preimage_univ] at h
  exact tsub_le_tsub_right h 1

private lemma sectionalCategoryCount_univ_le_of_homotopyEquiv {p : C(E, B)} {p' : C(E', B')}
    (eE : E ≃ₕ E') (eB : B ≃ₕ B') (hsq : (eB.toFun.comp p).Homotopic (p'.comp eE.toFun)) :
    sectionalCategoryCount p univ ≤ sectionalCategoryCount p' univ := by
  refine le_iInf₂ fun n ⟨c'⟩ ↦ SectionalCover.sectionalCategoryCount_le
    { opens := fun i ↦ Opens.comap eB.toFun (c'.opens i)
      subset_iUnion := fun b _ ↦ by simpa using c'.subset_iUnion (mem_univ (eB.toFun b))
      hasHomotopySection := fun i ↦ ?_ }
  obtain ⟨s', hs'⟩ := c'.hasHomotopySection i
  let fU : C(Opens.comap eB.toFun (c'.opens i), c'.opens i) :=
    ⟨fun u ↦ ⟨eB.toFun u.val, u.property⟩, by fun_prop⟩
  let s : C(Opens.comap eB.toFun (c'.opens i), E) := eE.invFun.comp (s'.comp fU)
  refine ⟨s, ?_⟩
  have h1 : (p.comp s).Homotopic ((eB.invFun.comp eB.toFun).comp (p.comp s)) := by
    simpa [ContinuousMap.id_comp] using eB.left_inv.symm.comp (Homotopic.refl (p.comp s))
  have h2 : ((eB.invFun.comp eB.toFun).comp (p.comp s)).Homotopic
      (eB.invFun.comp (p'.comp ((eE.toFun.comp eE.invFun).comp (s'.comp fU)))) := by
    have hassoc1 : (eB.invFun.comp eB.toFun).comp (p.comp s) =
        eB.invFun.comp ((eB.toFun.comp p).comp s) := rfl
    have hassoc2 : eB.invFun.comp (p'.comp ((eE.toFun.comp eE.invFun).comp (s'.comp fU))) =
        eB.invFun.comp ((p'.comp eE.toFun).comp s) := rfl
    rw [hassoc1, hassoc2]
    exact (Homotopic.refl eB.invFun).comp (hsq.comp (Homotopic.refl s))
  have h3 : (eB.invFun.comp (p'.comp ((eE.toFun.comp eE.invFun).comp (s'.comp fU)))).Homotopic
      (eB.invFun.comp ((p'.comp s').comp fU)) := by
    have hinner : ((eE.toFun.comp eE.invFun).comp (s'.comp fU)).Homotopic (s'.comp fU) := by
      simpa [ContinuousMap.id_comp] using eE.right_inv.comp (Homotopic.refl (s'.comp fU))
    exact (Homotopic.refl eB.invFun).comp ((Homotopic.refl p').comp hinner)
  have h4 : (eB.invFun.comp ((p'.comp s').comp fU)).Homotopic
      ((eB.invFun.comp eB.toFun).comp
        (subtypeVal (Opens.comap eB.toFun (c'.opens i) : Set B))) := by
    have heq : (eB.invFun.comp eB.toFun).comp
        (subtypeVal (Opens.comap eB.toFun (c'.opens i) : Set B)) =
        eB.invFun.comp ((subtypeVal (c'.opens i : Set B')).comp fU) := rfl
    rw [heq]
    exact (Homotopic.refl eB.invFun).comp (hs'.comp (Homotopic.refl fU))
  have h5 :
      ((eB.invFun.comp eB.toFun).comp
        (subtypeVal (Opens.comap eB.toFun (c'.opens i) : Set B))).Homotopic
        (subtypeVal (Opens.comap eB.toFun (c'.opens i) : Set B)) := by
    have hcomp :=
      eB.left_inv.comp (Homotopic.refl (subtypeVal (Opens.comap eB.toFun (c'.opens i) : Set B)))
    have hid : (ContinuousMap.id B).comp
        (subtypeVal (Opens.comap eB.toFun (c'.opens i) : Set B)) =
        subtypeVal (Opens.comap eB.toFun (c'.opens i) : Set B) := by ext; rfl
    rwa [hid] at hcomp
  exact (((h1.trans h2).trans h3).trans h4).trans h5

/-- Homotopy-equivalence invariance of `sectionalCategoryCount p univ`. -/
theorem sectionalCategoryCount_univ_eq_of_homotopyEquiv {p : C(E, B)} {p' : C(E', B')}
    (eE : E ≃ₕ E') (eB : B ≃ₕ B') (hsq : (eB.toFun.comp p).Homotopic (p'.comp eE.toFun)) :
    sectionalCategoryCount p univ = sectionalCategoryCount p' univ := by
  refine le_antisymm (sectionalCategoryCount_univ_le_of_homotopyEquiv eE eB hsq) ?_
  refine sectionalCategoryCount_univ_le_of_homotopyEquiv eE.symm eB.symm ?_
  have h1 : (eB.invFun.comp p').Homotopic
      ((eB.invFun.comp p').comp (eE.toFun.comp eE.invFun)) := by
    simpa [ContinuousMap.comp_id] using (Homotopic.refl (eB.invFun.comp p')).comp eE.right_inv.symm
  have h2 : ((eB.invFun.comp p').comp (eE.toFun.comp eE.invFun)).Homotopic
      ((eB.invFun.comp eB.toFun).comp (p.comp eE.invFun)) := by
    have ha : (eB.invFun.comp p').comp (eE.toFun.comp eE.invFun) =
        eB.invFun.comp ((p'.comp eE.toFun).comp eE.invFun) := rfl
    have hb : (eB.invFun.comp eB.toFun).comp (p.comp eE.invFun) =
        eB.invFun.comp ((eB.toFun.comp p).comp eE.invFun) := rfl
    rw [ha, hb]
    exact (Homotopic.refl eB.invFun).comp (hsq.symm.comp (Homotopic.refl eE.invFun))
  have h3 : ((eB.invFun.comp eB.toFun).comp (p.comp eE.invFun)).Homotopic (p.comp eE.invFun) := by
    simpa [ContinuousMap.id_comp] using eB.left_inv.comp (Homotopic.refl (p.comp eE.invFun))
  exact (h1.trans h2).trans h3

/-- Homotopy-equivalence invariance of normalized `sectionalCategory`. -/
theorem sectionalCategory_eq_of_homotopyEquiv {p : C(E, B)} {p' : C(E', B')}
    (eE : E ≃ₕ E') (eB : B ≃ₕ B') (hsq : (eB.toFun.comp p).Homotopic (p'.comp eE.toFun)) :
    sectionalCategory p = sectionalCategory p' := by
  rw [sectionalCategory_def, sectionalCategory_def,
    sectionalCategoryCount_univ_eq_of_homotopyEquiv eE eB hsq]
end Calculus

section FibrationAndLSComparison
universe u v u'
variable {E : Type u} {B : Type v} {B' : Type u'}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']

/-- **Hurewicz fibration strictification**: if `p : C(E, B)` is a Hurewicz fibration, a subset
`U : Set B` admits a homotopy section of `p` if and only if it admits a strict continuous section
`s : C(U, E)` satisfying `p.comp s = subtypeVal U`. -/
theorem IsHurewiczFibration.hasHomotopySectionOn_iff {p : C(E, B)} (hp : IsHurewiczFibration.{v} p)
    (U : Set B) : p.HasHomotopySectionOn U ↔ ∃ s : C(U, E), p.comp s = subtypeVal U := by
  refine ⟨fun ⟨s₀, ⟨H⟩⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ContinuousMap.HasHomotopySectionOn.of_comp_eq s hs⟩
  obtain ⟨G, hG, -⟩ := hp.hasHomotopyLiftingProperty U s₀ H.toContinuousMap H.apply_zero
  refine ⟨⟨fun u ↦ G (1, u), G.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  ext u
  exact (congrFun hG (1, u)).trans (H.apply_one u)

/-- Strict pullback base-change inequality for a Hurewicz fibration `p : C(E, B)` along any
continuous map `f : C(B', B)`. -/
theorem IsHurewiczFibration.sectionalCategoryCount_pullback_le {p : C(E, B)}
    (hp : IsHurewiczFibration.{v} p) (f : C(B', B)) (A : Set B) :
    sectionalCategoryCount
        (⟨fun q : {q : B' × E // f q.1 = p q.2} ↦ q.val.1,
          continuous_fst.comp continuous_subtypeVal⟩)
        (f ⁻¹' A) ≤
      sectionalCategoryCount p A := by
  let pr₁ : C({q : B' × E // f q.1 = p q.2}, B') :=
    ⟨fun q ↦ q.val.1, continuous_fst.comp continuous_subtypeVal⟩
  refine le_iInf₂ fun n ⟨c⟩ ↦ SectionalCover.sectionalCategoryCount_le
    { opens := fun i ↦ Opens.comap f (c.opens i)
      subset_iUnion := fun b' hb' ↦ by simpa using c.subset_iUnion hb'
      hasHomotopySection := fun i ↦ ?_ }
  obtain ⟨s, hs⟩ := (hp.hasHomotopySectionOn_iff (c.opens i : Set B)).mp (c.hasHomotopySection i)
  let secMap : C(Opens.comap f (c.opens i), {q : B' × E // f q.1 = p q.2}) :=
    ⟨fun v ↦ ⟨(v.val, s ⟨f v.val, v.property⟩),
        (ContinuousMap.congr_fun hs ⟨f v.val, v.property⟩).symm⟩, by fun_prop⟩
  exact ContinuousMap.HasHomotopySectionOn.of_comp_eq (p := pr₁) secMap
    (ContinuousMap.ext fun _ ↦ rfl)

/-- Normalized strict pullback base-change inequality for a Hurewicz fibration `p : C(E, B)`. -/
theorem IsHurewiczFibration.sectionalCategory_pullback_le {p : C(E, B)}
    (hp : IsHurewiczFibration.{v} p) (f : C(B', B)) :
    sectionalCategory
        (⟨fun q : {q : B' × E // f q.1 = p q.2} ↦ q.val.1,
          continuous_fst.comp continuous_subtypeVal⟩) ≤
      sectionalCategory p := by
  have h := hp.sectionalCategoryCount_pullback_le f univ
  rw [preimage_univ] at h
  exact tsub_le_tsub_right h 1

/-- **LS upper bound on sectional category**: if every `b ∈ A` is joined by a path in `B` to `p e`
for some `e : E`, then `sectionalCategoryCount p A ≤ lsCategoryCount B A`. -/
theorem sectionalCategoryCount_le_lsCategoryCount (p : C(E, B)) {A : Set B}
    (hjoin : ∀ b ∈ A, ∃ e : E, Joined (p e) b) :
    sectionalCategoryCount p A ≤ lsCategoryCount B A := by
  cases hcat : lsCategoryCount B A with
  | top => exact le_top
  | coe n =>
  obtain ⟨c⟩ := nonempty_lsCategoricalCover_of_lsCategoryCount_eq hcat
  classical
  let V : Fin n → Opens B := fun i ↦ if ((c.opens i : Set B) ∩ A).Nonempty then c.opens i else ⊥
  refine SectionalCover.sectionalCategoryCount_le (p := p) (A := A) (n := n)
    { opens := V
      subset_iUnion := fun a ha ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion ha)
        have hne : ((c.opens i : Set B) ∩ A).Nonempty := ⟨a, hi, ha⟩
        exact mem_iUnion.mpr ⟨i, by simpa [V, hne] using hi⟩
      hasHomotopySection := fun i ↦ ?_ }
  by_cases hne : ((c.opens i : Set B) ∩ A).Nonempty
  · have hVi : V i = c.opens i := by simp [V, hne]
    rw [hVi]
    obtain ⟨a, haU, haA⟩ := hne
    obtain ⟨b₀, ⟨H⟩⟩ := c.nullhomotopic i
    obtain ⟨e₀, ⟨γ₁⟩⟩ := hjoin a haA
    let γ : Path (p e₀) b₀ := γ₁.trans (H.evalAt ⟨a, haU⟩)
    have hconst : (p.comp (ContinuousMap.const (c.opens i) e₀)).Homotopic
        (ContinuousMap.const (c.opens i) b₀) := ⟨γ.toHomotopyConst⟩
    exact ⟨ContinuousMap.const (c.opens i) e₀, hconst.trans ⟨H.symm⟩⟩
  · have hVi : V i = ⊥ := by simp [V, hne]
    rw [hVi]
    exact p.hasHomotopySectionOn_empty

/-- Normalized LS upper bound: if every `b : B` lies in the path component of some `p e`, then
`sectionalCategory p ≤ normalizedLSCategory B`. -/
theorem sectionalCategory_le_normalizedLSCategory (p : C(E, B))
    (hjoin : ∀ b : B, ∃ e : E, Joined (p e) b) :
    sectionalCategory p ≤ normalizedLSCategory B := by
  rw [sectionalCategory_def, normalizedLSCategory_def]
  exact tsub_le_tsub_right (sectionalCategoryCount_le_lsCategoryCount p fun b _ ↦ hjoin b) 1

/-- **LS lower bound on sectional category**: if `E` is contractible, then
`lsCategoryCount B A ≤ sectionalCategoryCount p A` for every `A ⊆ B`. -/
theorem lsCategoryCount_le_sectionalCategoryCount [ContractibleSpace E] (p : C(E, B))
    (A : Set B) : lsCategoryCount B A ≤ sectionalCategoryCount p A := by
  refine le_iInf₂ fun n ⟨c⟩ ↦ LSCategoricalCover.lsCategoryCount_le
    { opens := c.opens
      subset_iUnion := c.subset_iUnion
      nullhomotopic := fun i ↦ ?_ }
  obtain ⟨s, hs⟩ := c.hasHomotopySection i
  obtain ⟨e₀, he₀⟩ := (id_nullhomotopic E).comp_left s
  rw [ContinuousMap.id_comp] at he₀
  exact ⟨p e₀, hs.symm.trans ((Homotopic.refl p).comp he₀)⟩

/-- Normalized LS lower bound when `E` is contractible:
`normalizedLSCategory B ≤ sectionalCategory p`. -/
theorem normalizedLSCategory_le_sectionalCategory [ContractibleSpace E] (p : C(E, B)) :
    normalizedLSCategory B ≤ sectionalCategory p := by
  rw [normalizedLSCategory_def, sectionalCategory_def]
  exact tsub_le_tsub_right (lsCategoryCount_le_sectionalCategoryCount p univ) 1

/-- **Exact LS equality**: when `E` is nonempty and contractible and `B` is path-connected,
`sectionalCategoryCount p A = lsCategoryCount B A` for every `A ⊆ B`. -/
theorem sectionalCategoryCount_eq_lsCategoryCount [ContractibleSpace E] [Nonempty E]
    [PathConnectedSpace B] (p : C(E, B)) (A : Set B) :
    sectionalCategoryCount p A = lsCategoryCount B A :=
  le_antisymm
    (sectionalCategoryCount_le_lsCategoryCount p fun b _ ↦
      ⟨Classical.arbitrary E, PathConnectedSpace.joined (p (Classical.arbitrary E)) b⟩)
    (lsCategoryCount_le_sectionalCategoryCount p A)

/-- Normalized exact LS equality when `E` is nonempty and contractible and `B` is path-connected:
`sectionalCategory p = normalizedLSCategory B`. -/
theorem sectionalCategory_eq_normalizedLSCategory [ContractibleSpace E] [Nonempty E]
    [PathConnectedSpace B] (p : C(E, B)) :
    sectionalCategory p = normalizedLSCategory B := by
  rw [sectionalCategory_def, normalizedLSCategory_def, sectionalCategoryCount_eq_lsCategoryCount]

/-- On the discrete two-point space `Bool`, `normalizedLSCategory Bool = 1`. -/
theorem normalizedLSCategory_bool : normalizedLSCategory Bool = 1 := by
  rw [normalizedLSCategory_of_discreteTopology]
  have huniv : (univ : Set Bool) = {false, true} := by ext b; cases b <;> simp
  rw [huniv, Set.encard_pair Bool.false_ne_true]
  rfl

/-- Sharpness witness for path-connectedness in `sectionalCategory_eq_normalizedLSCategory`: for
`const Unit false : C(Unit, Bool)`, `Unit` is nonempty and contractible and
`normalizedLSCategory Bool = 1`, whereas `sectionalCategory (const Unit false) = ⊤`. -/
theorem sectionalCategory_const_false_bool :
    sectionalCategory (ContinuousMap.const Unit false : C(Unit, Bool)) = ⊤ := by
  rw [sectionalCategory_eq_top_iff, sectionalCategoryCount_eq_top_iff]
  refine fun n ↦ ⟨fun c ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ true))
  obtain ⟨_, ⟨H⟩⟩ := c.hasHomotopySection i
  let γ : I → Bool := fun t ↦ H (t, ⟨true, hi⟩)
  have hconst : γ 0 = γ 1 :=
    (H.continuous.comp
      (continuous_id.prodMk continuous_const)).isConst_of_preconnectedSpace 0 1
  have h0 : γ 0 = false := H.apply_zero ⟨true, hi⟩
  have h1 : γ 1 = true := H.apply_one ⟨true, hi⟩
  rw [h0, h1] at hconst
  exact Bool.false_ne_true hconst
end FibrationAndLSComparison

/-! ### 3. Farber Topological Complexity, Sandwich Bounds, and Topological Groups -/

section TopologicalComplexity
universe w u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- Free-path endpoint map `π_X : C(I, X) → X × X` sending `γ ↦ (γ 0, γ 1)`. -/
def freePathEndpoints : C(C(I, X), X × X) where
  toFun γ := (γ 0, γ 1)
  continuous_toFun := (continuous_eval_const 0).prodMk (continuous_eval_const 1)

/-- Evaluation of `freePathEndpoints X γ` equals `(γ 0, γ 1)`. -/
@[simp, grind =] theorem freePathEndpoints_apply (γ : C(I, X)) :
    freePathEndpoints X γ = (γ 0, γ 1) := rfl

private noncomputable def boundaryUnitIntervalMap (q : X × X) : C(({0, 1} : Set I), X) :=
  have : DiscreteTopology ({0, 1} : Set I) := Finite.instDiscreteTopology
  ⟨fun t ↦ if (t : I) = 0 then q.1 else q.2, continuous_of_discreteTopology⟩

variable (X) in
private noncomputable def boundaryUnitIntervalHomeomorphProd :
    C(({0, 1} : Set I), X) ≃ₜ X × X where
  toFun f := (f ⟨0, Or.inl rfl⟩, f ⟨1, Or.inr rfl⟩)
  invFun := boundaryUnitIntervalMap
  left_inv f := by
    ext ⟨t, ht⟩
    rcases ht with rfl | rfl
    · simp [boundaryUnitIntervalMap]
    · simp [boundaryUnitIntervalMap, zero_ne_one.symm]
  right_inv q := by
    ext <;> simp [boundaryUnitIntervalMap, zero_ne_one.symm]
  continuous_toFun :=
    let t₀ : ({0, 1} : Set I) := ⟨0, Or.inl rfl⟩
    let t₁ : ({0, 1} : Set I) := ⟨1, Or.inr rfl⟩
    (continuous_eval_const t₀).prodMk (continuous_eval_const t₁)
  continuous_invFun := by
    have : DiscreteTopology ({0, 1} : Set I) := Finite.instDiscreteTopology
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    rw [continuous_iff_continuousAt]
    intro p₀
    let S : Set ((X × X) × ({0, 1} : Set I)) :=
      (univ : Set (X × X)) ×ˢ ({p₀.2} : Set ({0, 1} : Set I))
    have hopen : IsOpen S := isOpen_univ.prod (isOpen_discrete _)
    have hp₀S : p₀ ∈ S := Set.mk_mem_prod (mem_univ p₀.1) (mem_singleton p₀.2)
    have hmem : S ∈ 𝓝 p₀ := hopen.mem_nhds hp₀S
    by_cases ht₀ : (p₀.2 : I) = 0
    · refine (continuous_fst.comp continuous_fst).continuousAt.congr
        (Filter.eventuallyEq_of_mem hmem fun p hp ↦ ?_)
      have hteq : p.2 = p₀.2 := hp.2
      simp [Function.uncurry, boundaryUnitIntervalMap, hteq, ht₀]
    · refine (continuous_snd.comp continuous_fst).continuousAt.congr
        (Filter.eventuallyEq_of_mem hmem fun p hp ↦ ?_)
      have hteq : p.2 = p₀.2 := hp.2
      simp [Function.uncurry, boundaryUnitIntervalMap, hteq, ht₀]

variable (X) in
/-- **Free-path endpoint Hurewicz fibration**: `freePathEndpoints X : C(C(I, X), X × X)` is a
Hurewicz fibration for every topological space `X` without any separation or compactness
assumptions. -/
theorem isHurewiczFibration_freePathEndpoints :
    IsHurewiczFibration.{w} (freePathEndpoints X) := by
  have hρ : IsHurewiczFibration.{w} (fun f : C(I, X) ↦ f.restrict ({0, 1} : Set I)) :=
    hasHomotopyExtensionProperty_zero_one.isHurewiczFibration_restrict (Set.toFinite _).isClosed
  have hcomp := (boundaryUnitIntervalHomeomorphProd X).isHurewiczFibration.comp hρ
  have hfun : ⇑(freePathEndpoints X) =
      ⇑(boundaryUnitIntervalHomeomorphProd X) ∘ fun f : C(I, X) ↦ f.restrict ({0, 1} : Set I) :=
    rfl
  rwa [← hfun] at hcomp

/-- Because `freePathEndpoints X` is a Hurewicz fibration, a subset `U : Set (X × X)` admits a
homotopy section of `freePathEndpoints X` if and only if it admits a strict continuous motion
planner `s : C(U, C(I, X))` satisfying `s q 0 = q.1.1` and `s q 1 = q.1.2`. -/
theorem hasHomotopySectionOn_freePathEndpoints_iff {U : Set (X × X)} :
    (freePathEndpoints X).HasHomotopySectionOn U ↔
      ∃ s : C(U, C(I, X)), ∀ q : U, s q 0 = q.val.1 ∧ s q 1 = q.val.2 := by
  rw [(isHurewiczFibration_freePathEndpoints.{u} X).hasHomotopySectionOn_iff U]
  refine exists_congr fun s ↦ ⟨fun hs q ↦ ?_, fun hs ↦ ?_⟩
  · have hq := ContinuousMap.congr_fun hs q
    exact ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩
  · ext q <;> [exact (hs q).1; exact (hs q).2]

variable (X) in
/-- Unnormalized Farber topological complexity count
`TC_0(X) := secat_0(freePathEndpoints X, univ)`. -/
noncomputable def topologicalComplexityCount : ℕ∞ :=
  sectionalCategoryCount (freePathEndpoints X) univ

variable (X) in
/-- Definitional unfolding of `topologicalComplexityCount X`. -/
theorem topologicalComplexityCount_def :
    topologicalComplexityCount X = sectionalCategoryCount (freePathEndpoints X) univ := rfl

variable (X) in
/-- Normalized Farber topological complexity `TC(X) := secat(freePathEndpoints X)`. -/
noncomputable def topologicalComplexity : ℕ∞ :=
  sectionalCategory (freePathEndpoints X)

variable (X) in
/-- Definitional unfolding of `topologicalComplexity X`. -/
theorem topologicalComplexity_def :
    topologicalComplexity X = sectionalCategory (freePathEndpoints X) := rfl

/-- On a nonempty space `X`, `topologicalComplexityCount X = topologicalComplexity X + 1`. -/
theorem topologicalComplexityCount_eq_topologicalComplexity_add_one [Nonempty X] :
    topologicalComplexityCount X = topologicalComplexity X + 1 :=
  sectionalCategoryCount_univ_eq_sectionalCategory_add_one (freePathEndpoints X)

/-- On an empty space `X`, the normalized topological complexity vanishes:
`topologicalComplexity X = 0`. -/
@[simp, grind =] theorem topologicalComplexity_of_isEmpty [IsEmpty X] :
    topologicalComplexity X = 0 :=
  sectionalCategory_of_isEmpty (freePathEndpoints X)

private def pathSpaceHomotopyPostcomp {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {f g : C(Z, W)} (H : f.Homotopy g) :
    (⟨fun γ : C(I, Z) ↦ f.comp γ, continuous_postcomp f⟩ : C(C(I, Z), C(I, W))).Homotopy
      ⟨fun γ : C(I, Z) ↦ g.comp γ, continuous_postcomp g⟩ where
  toContinuousMap :=
    (H.toContinuousMap.comp
      ⟨fun p : (I × C(I, Z)) × I ↦ (p.1.1, p.1.2 p.2),
        (continuous_fst.comp continuous_fst).prodMk
          (continuous_eval.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩).curry
  map_zero_left γ := by ext t; exact H.apply_zero (γ t)
  map_one_left γ := by ext t; exact H.apply_one (γ t)

private def pathSpaceHomotopyEquiv (e : X ≃ₕ Y) : C(I, X) ≃ₕ C(I, Y) where
  toFun := ⟨fun γ ↦ e.toFun.comp γ, continuous_postcomp e.toFun⟩
  invFun := ⟨fun δ ↦ e.invFun.comp δ, continuous_postcomp e.invFun⟩
  left_inv := let ⟨H⟩ := e.left_inv; ⟨pathSpaceHomotopyPostcomp H⟩
  right_inv := let ⟨H⟩ := e.right_inv; ⟨pathSpaceHomotopyPostcomp H⟩

/-- **Homotopy invariance of unnormalized Farber topological complexity**: `X ≃ₕ Y` implies
`topologicalComplexityCount X = topologicalComplexityCount Y`. -/
theorem _root_.ContinuousMap.HomotopyEquiv.topologicalComplexityCount_eq (e : X ≃ₕ Y) :
    topologicalComplexityCount X = topologicalComplexityCount Y := by
  refine sectionalCategoryCount_univ_eq_of_homotopyEquiv (pathSpaceHomotopyEquiv e)
    (e.prodCongr e) ?_
  have heq : (e.prodCongr e).toFun.comp (freePathEndpoints X) =
      (freePathEndpoints Y).comp (pathSpaceHomotopyEquiv e).toFun := by
    ext γ <;> rfl
  exact heq ▸ Homotopic.refl _

/-- **Homotopy invariance of normalized Farber topological complexity**: `X ≃ₕ Y` implies
`topologicalComplexity X = topologicalComplexity Y`. -/
theorem _root_.ContinuousMap.HomotopyEquiv.topologicalComplexity_eq (e : X ≃ₕ Y) :
    topologicalComplexity X = topologicalComplexity Y := by
  rw [topologicalComplexity_def, topologicalComplexity_def, sectionalCategory_def,
    sectionalCategory_def, ← topologicalComplexityCount_def, ← topologicalComplexityCount_def,
    e.topologicalComplexityCount_eq]

variable (X) in
/-- **Farber lower bound (unnormalized)**: `lsCategoryCount X univ ≤ topologicalComplexityCount X`
for every topological space `X`. -/
theorem lsCategoryCount_univ_le_topologicalComplexityCount :
    lsCategoryCount X univ ≤ topologicalComplexityCount X := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [(univ : Set X).eq_empty_of_isEmpty]
  · refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
    let ins₀ : C(X, X × X) := (ContinuousMap.id X).prodMk (ContinuousMap.const X x₀)
    refine LSCategoricalCover.lsCategoryCount_le
      { opens := fun i ↦ Opens.comap ins₀ (c.opens i)
        subset_iUnion := fun x _ ↦ by simpa using c.subset_iUnion (mem_univ (ins₀ x))
        nullhomotopic := fun i ↦ ?_ }
    obtain ⟨s, hs⟩ := hasHomotopySectionOn_freePathEndpoints_iff.mp (c.hasHomotopySection i)
    let V := Opens.comap ins₀ (c.opens i)
    let insV : C(V, c.opens i) := ⟨fun v ↦ ⟨(v.val, x₀), v.property⟩, by fun_prop⟩
    refine ⟨x₀, ⟨{
      toFun := fun p ↦ s (insV p.2) p.1
      continuous_toFun :=
        continuous_eval.comp ((s.comp insV).continuous.comp continuous_snd |>.prodMk continuous_fst)
      map_zero_left := fun v ↦ (hs (insV v)).1
      map_one_left := fun v ↦ (hs (insV v)).2 }⟩⟩

variable (X) in
/-- **Farber lower bound (normalized)**: `normalizedLSCategory X ≤ topologicalComplexity X` for
every topological space `X`. -/
theorem normalizedLSCategory_le_topologicalComplexity :
    normalizedLSCategory X ≤ topologicalComplexity X := by
  rw [normalizedLSCategory_def, topologicalComplexity_def, sectionalCategory_def,
    ← topologicalComplexityCount_def]
  exact tsub_le_tsub_right (lsCategoryCount_univ_le_topologicalComplexityCount X) 1

variable (X) in
/-- **Farber upper bound (unnormalized)**: on a path-connected space `X`,
`topologicalComplexityCount X ≤ lsCategoryCount (X × X) univ`. -/
theorem topologicalComplexityCount_le_lsCategoryCount_prod [PathConnectedSpace X] :
    topologicalComplexityCount X ≤ lsCategoryCount (X × X) univ := by
  refine sectionalCategoryCount_le_lsCategoryCount (freePathEndpoints X) fun q _ ↦ ?_
  let γ : Path q.1 q.2 := PathConnectedSpace.somePath q.1 q.2
  refine ⟨γ.toContinuousMap, ?_⟩
  have hγ : freePathEndpoints X γ.toContinuousMap = q := Prod.ext γ.source γ.target
  rw [hγ]

variable (X) in
/-- **Farber upper bound (normalized)**: on a path-connected space `X`,
`topologicalComplexity X ≤ normalizedLSCategory (X × X)`. -/
theorem topologicalComplexity_le_normalizedLSCategory_prod [PathConnectedSpace X] :
    topologicalComplexity X ≤ normalizedLSCategory (X × X) := by
  rw [topologicalComplexity_def, sectionalCategory_def, ← topologicalComplexityCount_def,
    normalizedLSCategory_def]
  exact tsub_le_tsub_right (topologicalComplexityCount_le_lsCategoryCount_prod X) 1

/-- **Contractibility criterion**: on a nonempty space `X`, `topologicalComplexity X = 0` holds if
and only if `X` is contractible. -/
@[simp, grind =] theorem topologicalComplexity_eq_zero_iff [Nonempty X] :
    topologicalComplexity X = 0 ↔ ContractibleSpace X := by
  refine ⟨fun h0 ↦ ?_, fun hcontr ↦ ?_⟩
  · have hcat : normalizedLSCategory X ≤ 0 :=
      h0 ▸ normalizedLSCategory_le_topologicalComplexity X
    exact normalizedLSCategory_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hcat)
  · have : PathConnectedSpace X := inferInstance
    have : ContractibleSpace (X × X) := inferInstance
    have hle := topologicalComplexity_le_normalizedLSCategory_prod X
    rw [normalizedLSCategory_of_contractibleSpace] at hle
    exact nonpos_iff_eq_zero.mp hle

/-- **Farber--Lupton--Scherer theorem (unnormalized)**: for a path-connected topological group `G`,
`topologicalComplexityCount G = lsCategoryCount G univ`. -/
theorem topologicalComplexityCount_eq_lsCategoryCount_of_isTopologicalGroup (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G] :
    topologicalComplexityCount G = lsCategoryCount G univ := by
  refine le_antisymm ?_ (lsCategoryCount_univ_le_topologicalComplexityCount G)
  cases hcat : lsCategoryCount G univ with
  | top => exact le_top
  | coe n =>
  obtain ⟨c⟩ := nonempty_lsCategoricalCover_of_lsCategoryCount_eq hcat
  let μ : C(G × G, G) := ⟨fun q ↦ q.1⁻¹ * q.2, continuous_fst.inv.mul continuous_snd⟩
  refine SectionalCover.sectionalCategoryCount_le
    { opens := fun i ↦ Opens.comap μ (c.opens i)
      subset_iUnion := fun q _ ↦ by simpa using c.subset_iUnion (mem_univ (μ q))
      hasHomotopySection := fun i ↦ ?_ }
  rw [hasHomotopySectionOn_freePathEndpoints_iff]
  obtain ⟨g₀, ⟨H⟩⟩ := c.nullhomotopic i
  let α : Path g₀ (1 : G) := PathConnectedSpace.somePath g₀ 1
  let W := Opens.comap μ (c.opens i)
  let μW : C(W, c.opens i) := ⟨fun w ↦ ⟨w.val.1⁻¹ * w.val.2, w.property⟩, by fun_prop⟩
  let Fhom := (H.compContinuousMap μW).trans α.toHomotopyConst
  let rawSec : C(W × I, G) :=
    ⟨fun p ↦ p.1.val.1 * Fhom (unitInterval.symm p.2, p.1),
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).mul
        (Fhom.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst))⟩
  refine ⟨rawSec.curry, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [ContinuousMap.curry_apply]
    change w.val.1 * Fhom (unitInterval.symm 0, w) = w.val.1
    rw [unitInterval.symm_zero, Fhom.apply_one]
    exact mul_one w.val.1
  · rw [ContinuousMap.curry_apply]
    change w.val.1 * Fhom (unitInterval.symm 1, w) = w.val.2
    rw [unitInterval.symm_one, Fhom.apply_zero]
    exact mul_inv_cancel_left w.val.1 w.val.2

/-- **Farber--Lupton--Scherer theorem (normalized)**: for a path-connected topological group `G`,
`topologicalComplexity G = normalizedLSCategory G`. -/
theorem topologicalComplexity_eq_normalizedLSCategory_of_isTopologicalGroup (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G] :
    topologicalComplexity G = normalizedLSCategory G := by
  rw [topologicalComplexity_def, sectionalCategory_def, normalizedLSCategory_def,
    ← topologicalComplexityCount_def,
    topologicalComplexityCount_eq_lsCategoryCount_of_isTopologicalGroup G]

/-- Explicit value on Euclidean line: `topologicalComplexity ℝ = 0`. -/
@[simp, grind =] theorem topologicalComplexity_real : topologicalComplexity ℝ = 0 :=
  topologicalComplexity_eq_zero_iff.mpr inferInstance

/-- Explicit value on the unit circle: `topologicalComplexity Circle = 1`. -/
@[simp, grind =] theorem topologicalComplexity_circle : topologicalComplexity Circle = 1 := by
  rw [topologicalComplexity_eq_normalizedLSCategory_of_isTopologicalGroup Circle]
  exact normalizedLSCategory_sphere (E := ℂ)
end TopologicalComplexity
end TauCeti
