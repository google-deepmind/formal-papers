module

public import PaperLib.Topology.Homotopy.SectionalCategory
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Relative Topological Complexity and Strict Sectional Category

Strict and closed sectional covers, open-neighborhood homotopy-retraction transfer for local
homotopy sections, relative topological complexity $\mathrm{TC}(X, Y)$, and compact-open supremum
metric metrizability of $C(\alpha, \beta)$ and the relative path space $P(X, Y)$.

## Main declarations

- `ContinuousMap.HasStrictSectionOn`, `TauCeti.StrictSectionalCover`,
  `TauCeti.strictSectionalCategoryCount`, `TauCeti.strictSectionalCategory`,
  `TauCeti.IsHurewiczFibration.strictSectionalCategoryCount_eq`,
  `TauCeti.IsHurewiczFibration.strictSectionalCategory_eq`: strict sections and Hurewicz equality.
- `ContinuousMap.HasHomotopySectionOn.of_retraction`, `TauCeti.ClosedSectionalCover`,
  `TauCeti.closedSectionalCategoryCount`, `TauCeti.closedSectionalCategory`,
  `TauCeti.SectionalCover.ofNeighborhoodRetractions`,
  `TauCeti.sectionalCategoryCount_le_of_neighborhoodRetractions`,
  `TauCeti.sectionalCategory_le_of_neighborhoodRetractions`: closed covers and retraction transfer.
- `TauCeti.RelativePathSpace`, `TauCeti.relativePathEndpoints`,
  `TauCeti.isHurewiczFibration_relativePathEndpoints`, `TauCeti.relativeDiag`,
  `TauCeti.constRelativePath`, `TauCeti.terminalRelativePath`,
  `TauCeti.relativePathHomotopyEquiv`, `TauCeti.relativeTopologicalComplexityCount`,
  `TauCeti.relativeTopologicalComplexity`,
  `TauCeti.relativeTopologicalComplexity_eq_strictSectionalCategory`,
  `TauCeti.relativeTopologicalComplexity_eq_sectionalCategory_relativeDiag`,
  `TauCeti.relativeTopologicalComplexity_univ_eq`,
  `TauCeti.relativeTopologicalComplexity_eq_zero_iff`,
  `TauCeti.relativeTopologicalComplexity_singleton_eq_normalizedLSCategory`: relative path space,
  endpoint fibration, four-way characterization, and explicit values on $\mathbb{R}$ and $S^1$.
- `ContinuousMap.compactOpen_eq_supMetric`, `TauCeti.relativePathSpace_dist_eq_iSup`,
  `TauCeti.relativePathSpace_dist_le_iff`, `TauCeti.relativePathSpace_dist_lt_iff`,
  `TauCeti.relativePathSpace_metrizableSpace`: compact-open supremum metric metrizability.

## References

* Ameneh Babaee, Hanieh Mirebrahimi, Hamid Torabi, Soheila Fahimi, *On Targeted Complexity of
  Discrete Motion*, arXiv:2508.07052 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set ContinuousMap TopologicalSpace Topology
open scoped unitInterval

/-! ### 1. Strict Sections and Strict Sectional Category -/

namespace ContinuousMap
section StrictSection
variable {E E' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]

/-- A subset `U ⊆ B` admits a strict continuous section of `p : C(E, B)` if there exists
`s : C(U, E)` satisfying `p.comp s = subtypeVal U`. -/
def HasStrictSectionOn (p : C(E, B)) (U : Set B) : Prop :=
  ∃ s : C(U, E), p.comp s = subtypeVal U

@[simp, grind =] theorem hasStrictSectionOn_iff (p : C(E, B)) (U : Set B) :
    p.HasStrictSectionOn U ↔ ∃ s : C(U, E), p.comp s = subtypeVal U := Iff.rfl

/-- Every strict section on `U` is a homotopy section on `U`. -/
theorem HasStrictSectionOn.hasHomotopySectionOn {p : C(E, B)} {U : Set B}
    (h : p.HasStrictSectionOn U) : p.HasHomotopySectionOn U :=
  let ⟨s, hs⟩ := h; HasHomotopySectionOn.of_comp_eq s hs

/-- Restriction of a strict section to a smaller subset `V ⊆ U`. -/
theorem HasStrictSectionOn.mono {p : C(E, B)} {U V : Set B} (h : p.HasStrictSectionOn U)
    (hVU : V ⊆ U) : p.HasStrictSectionOn V := by
  obtain ⟨s, hs⟩ := h
  let incl : C(V, U) := ⟨Set.inclusion hVU, continuous_inclusion hVU⟩
  exact ⟨s.comp incl, ContinuousMap.ext fun v ↦ ContinuousMap.congr_fun hs (incl v)⟩

/-- The empty subset `∅ ⊆ B` always admits a strict section of any `p : C(E, B)`. -/
theorem hasStrictSectionOn_empty (p : C(E, B)) : p.HasStrictSectionOn (∅ : Set B) :=
  ⟨⟨fun x ↦ False.elim x.property, continuous_of_discreteTopology⟩,
    ContinuousMap.ext fun x ↦ False.elim x.property⟩

/-- Factoring the total space `E' → E → B`: any strict section of `p.comp g` pushes forward to
`p`. -/
theorem HasStrictSectionOn.of_comp_right {p : C(E, B)} (g : C(E', E)) {U : Set B}
    (h : (p.comp g).HasStrictSectionOn U) : p.HasStrictSectionOn U :=
  let ⟨s, hs⟩ := h; ⟨g.comp s, hs⟩

/-- Extending a local homotopy section across a homotopy retraction: if `r : C(U, A)` satisfies
`(subtypeVal A).comp r ≃ subtypeVal U` and `A` admits a homotopy section of `p`, then so does
`U`. -/
theorem HasHomotopySectionOn.of_retraction {p : C(E, B)} {A U : Set B}
    (hA : p.HasHomotopySectionOn A) (r : C(U, A))
    (hr : ((subtypeVal A).comp r).Homotopic (subtypeVal U)) : p.HasHomotopySectionOn U := by
  obtain ⟨s, hs⟩ := hA
  refine ⟨s.comp r, ?_⟩
  have hcomp : p.comp (s.comp r) = (p.comp s).comp r := rfl
  rw [hcomp]
  exact (hs.comp (Homotopic.refl r)).trans hr

/-- Non-vacuity witness: `id ℝ` admits a strict section on `univ`. -/
theorem exists_nontrivial_hasStrictSectionOn :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : C(E, B)) (U : Set B),
      Nontrivial E ∧ Nontrivial B ∧ U.Nonempty ∧ p.HasStrictSectionOn U :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, ContinuousMap.id ℝ, univ, inferInstance, inferInstance,
    univ_nonempty, ⟨subtypeVal univ, rfl⟩⟩

/-- Non-tautology witness: the constant map `x ↦ 0` on discrete `ℤ` admits no strict section on
`univ`. -/
theorem exists_nontrivial_not_hasStrictSectionOn :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : C(E, B)) (U : Set B),
      Nontrivial E ∧ Nontrivial B ∧ U.Nonempty ∧ ¬ p.HasStrictSectionOn U := by
  refine ⟨ℤ, ℤ, inferInstance, inferInstance, ContinuousMap.const ℤ 0, univ,
    inferInstance, inferInstance, univ_nonempty, ?_⟩
  rintro ⟨_, hs⟩
  exact zero_ne_one (ContinuousMap.congr_fun hs ⟨1, trivial⟩)

/-- Separating witness on a non-fibration: `const ℝ 0` on contractible `ℝ` admits a homotopy
section on `univ` but no strict section on `univ`. -/
theorem exists_nontrivial_hasHomotopySectionOn_not_hasStrictSectionOn :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : C(E, B)) (U : Set B),
      Nontrivial E ∧ Nontrivial B ∧ U.Nonempty ∧
        p.HasHomotopySectionOn U ∧ ¬ p.HasStrictSectionOn U := by
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, ContinuousMap.const ℝ (0 : ℝ), univ,
    inferInstance, inferInstance, univ_nonempty, ?_, ?_⟩
  · refine ⟨ContinuousMap.const (univ : Set ℝ) (0 : ℝ), ⟨{
      toFun := fun q ↦ (q.1 : ℝ) * q.2.val
      continuous_toFun :=
        (continuous_subtypeVal.comp continuous_fst).mul
          (continuous_subtypeVal.comp continuous_snd)
      map_zero_left := fun _ ↦ by simp
      map_one_left := fun _ ↦ by simp }⟩⟩
  · rintro ⟨_, hs⟩
    exact zero_ne_one (ContinuousMap.congr_fun hs ⟨1, trivial⟩)
end StrictSection
end ContinuousMap

namespace TauCeti

private lemma enat_iInf_attained {P : ℕ → Prop} {n : ℕ}
    (h : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = n) : P n := by
  rw [iInf_subtype'] at h
  cases isEmpty_or_nonempty {k : ℕ // P k} with
  | inl _ => simp at h
  | inr _ =>
    obtain ⟨⟨k, hk⟩, hk'⟩ := ENat.exists_eq_iInf fun k : {k // P k} ↦ (k.val : ℕ∞)
    rwa [← Nat.cast_inj.mp (hk'.trans h)]

/-- On a Hurewicz fibration `p : C(E, B)`, admitting a homotopy section on `U : Set B` is
equivalent to admitting a strict continuous section on `U`. -/
theorem IsHurewiczFibration.hasHomotopySectionOn_iff_hasStrictSectionOn.{u, v}
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
    (hp : IsHurewiczFibration.{v} p) (U : Set B) :
    p.HasHomotopySectionOn U ↔ p.HasStrictSectionOn U :=
  hp.hasHomotopySectionOn_iff U

/-- A *strict sectional cover* of `A ⊆ B` for `p : C(E, B)` of size `n`: `n` open subsets of `B`
covering `A`, each of which admits a strict continuous section of `p`. -/
@[ext]
structure StrictSectionalCover {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (A : Set B) (n : ℕ) where
  /-- Open sets of the strict sectional cover. -/
  opens : Fin n → Opens B
  /-- The union of `opens` contains `A`. -/
  subset_iUnion : A ⊆ ⋃ i, (opens i : Set B)
  /-- Each open set admits a strict continuous section of `p`. -/
  hasStrictSection : ∀ i, p.HasStrictSectionOn (opens i : Set B)

namespace StrictSectionalCover
variable {E E' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  {p : C(E, B)} {A A₁ A₂ : Set B} {m n : ℕ}

/-- Every strict sectional cover induces a homotopy sectional cover with the same open sets. -/
def toSectionalCover (c : StrictSectionalCover p A n) : SectionalCover p A n :=
  ⟨c.opens, c.subset_iUnion, fun i ↦ (c.hasStrictSection i).hasHomotopySectionOn⟩

@[simp, grind =] theorem toSectionalCover_opens (c : StrictSectionalCover p A n) :
    c.toSectionalCover.opens = c.opens := rfl

/-- Restricting a strict sectional cover of `A₂` to a subset `A₁ ⊆ A₂`. -/
def mono (c : StrictSectionalCover p A₂ n) (h : A₁ ⊆ A₂) : StrictSectionalCover p A₁ n :=
  ⟨c.opens, h.trans c.subset_iUnion, c.hasStrictSection⟩

@[simp, grind =] theorem mono_opens (c : StrictSectionalCover p A₂ n) (h : A₁ ⊆ A₂) :
    (c.mono h).opens = c.opens := rfl

/-- The empty strict sectional cover of `∅` of size `0`. -/
def empty (p : C(E, B)) : StrictSectionalCover p ∅ 0 :=
  ⟨Fin.elim0, empty_subset _, fun i ↦ i.elim0⟩

theorem nonempty_zero_iff : Nonempty (StrictSectionalCover p A 0) ↔ A = ∅ :=
  ⟨fun ⟨c⟩ ↦ by simpa using c.subset_iUnion, fun h ↦ h ▸ ⟨empty p⟩⟩

/-- Singleton strict sectional cover of `A ⊆ U` from an open `U` admitting a strict section. -/
def single {p : C(E, B)} (U : Opens B) (hA : A ⊆ U) (hU : p.HasStrictSectionOn U) :
    StrictSectionalCover p A 1 := ⟨fun _ ↦ U, subset_iUnion_of_subset 0 hA, fun _ ↦ hU⟩

@[simp, grind =] theorem single_opens {p : C(E, B)} (U : Opens B) (hA : A ⊆ U)
    (hU : p.HasStrictSectionOn U) (i : Fin 1) : (single U hA hU).opens i = U := rfl

/-- Concatenating strict sectional covers of `A₁` and `A₂` into one of `A₁ ∪ A₂`. -/
def append (c₁ : StrictSectionalCover p A₁ m) (c₂ : StrictSectionalCover p A₂ n) :
    StrictSectionalCover p (A₁ ∪ A₂) (m + n) where
  opens := Fin.append c₁.opens c₂.opens
  subset_iUnion := union_subset
    (c₁.subset_iUnion.trans <| iUnion_subset fun i ↦
      subset_iUnion_of_subset (Fin.castAdd n i) (by simp))
    (c₂.subset_iUnion.trans <| iUnion_subset fun i ↦
      subset_iUnion_of_subset (Fin.natAdd m i) (by simp))
  hasStrictSection :=
    Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact c₁.hasStrictSection i)
      (fun i ↦ by rw [Fin.append_right]; exact c₂.hasStrictSection i)

@[simp, grind =] theorem append_opens (c₁ : StrictSectionalCover p A₁ m)
    (c₂ : StrictSectionalCover p A₂ n) :
    (c₁.append c₂).opens = Fin.append c₁.opens c₂.opens := rfl

/-- Enlarging a strict sectional cover from size `m` to `n ≥ m` by padding with `⊥`. -/
def pad (c : StrictSectionalCover p A m) (h : m ≤ n) : StrictSectionalCover p A n where
  opens i := if hi : (i : ℕ) < m then c.opens ⟨i, hi⟩ else ⊥
  subset_iUnion := c.subset_iUnion.trans <| iUnion_subset fun i ↦
    subset_iUnion_of_subset (Fin.castLE h i) (by simp)
  hasStrictSection i := by
    by_cases hi : (i : ℕ) < m
    · simpa [hi] using c.hasStrictSection ⟨i, hi⟩
    · simpa [hi] using p.hasStrictSectionOn_empty

/-- Pushing a strict sectional cover of `p.comp g` forward along `g : C(E', E)`. -/
def ofCompRight {p : C(E, B)} {g : C(E', E)} (c : StrictSectionalCover (p.comp g) A n) :
    StrictSectionalCover p A n :=
  ⟨c.opens, c.subset_iUnion, fun i ↦ (c.hasStrictSection i).of_comp_right g⟩

@[simp, grind =] theorem ofCompRight_opens {p : C(E, B)} {g : C(E', E)}
    (c : StrictSectionalCover (p.comp g) A n) : c.ofCompRight.opens = c.opens := rfl
end StrictSectionalCover

section StrictSectionalCategory
universe u v
variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- Unnormalized strict sectional category count: the least size `n : ℕ` of a strict open
sectional cover of `A` for `p`, or `⊤` if none exists. -/
noncomputable def strictSectionalCategoryCount (p : C(E, B)) (A : Set B) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (StrictSectionalCover p A n)), (n : ℕ∞)

theorem strictSectionalCategoryCount_def (p : C(E, B)) (A : Set B) :
    strictSectionalCategoryCount p A =
      ⨅ (n : ℕ) (_ : Nonempty (StrictSectionalCover p A n)), (n : ℕ∞) := rfl

/-- Any `StrictSectionalCover p A n` bounds `strictSectionalCategoryCount p A` by `n`. -/
theorem StrictSectionalCover.strictSectionalCategoryCount_le {p : C(E, B)} {A : Set B} {n : ℕ}
    (c : StrictSectionalCover p A n) : strictSectionalCategoryCount p A ≤ n := iInf₂_le n ⟨c⟩

/-- Every finite `strictSectionalCategoryCount p A = n` is attained by a cover of size `n`. -/
theorem nonempty_strictSectionalCover_of_strictSectionalCategoryCount_eq {p : C(E, B)} {A : Set B}
    {n : ℕ} (h : strictSectionalCategoryCount p A = n) :
    Nonempty (StrictSectionalCover p A n) := enat_iInf_attained h

theorem nonempty_strictSectionalCover_iff {p : C(E, B)} {A : Set B} {n : ℕ} :
    Nonempty (StrictSectionalCover p A n) ↔ strictSectionalCategoryCount p A ≤ n := by
  refine ⟨fun ⟨c⟩ ↦ c.strictSectionalCategoryCount_le, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (h.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨c⟩ := nonempty_strictSectionalCover_of_strictSectionalCategoryCount_eq hm.symm
  exact ⟨c.pad (by exact_mod_cast hm ▸ h)⟩

theorem strictSectionalCategoryCount_le_iff {p : C(E, B)} {A : Set B} {n : ℕ} :
    strictSectionalCategoryCount p A ≤ n ↔ ∃ m ≤ n, Nonempty (StrictSectionalCover p A m) :=
  ⟨fun h ↦ ⟨n, le_rfl, nonempty_strictSectionalCover_iff.mpr h⟩,
    fun ⟨_, hm, ⟨c⟩⟩ ↦ c.strictSectionalCategoryCount_le.trans (by exact_mod_cast hm)⟩

@[simp, grind =] theorem strictSectionalCategoryCount_empty (p : C(E, B)) :
    strictSectionalCategoryCount p ∅ = 0 := by
  simpa using (StrictSectionalCover.empty p).strictSectionalCategoryCount_le

@[simp, grind =] theorem strictSectionalCategoryCount_eq_zero_iff {p : C(E, B)} {A : Set B} :
    strictSectionalCategoryCount p A = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ StrictSectionalCover.nonempty_zero_iff (p := p).mp ?_,
    fun h ↦ h ▸ strictSectionalCategoryCount_empty p⟩
  exact nonempty_strictSectionalCover_of_strictSectionalCategoryCount_eq (p := p) (n := 0)
    (by simpa using h)

theorem strictSectionalCategoryCount_pos_iff {p : C(E, B)} {A : Set B} :
    0 < strictSectionalCategoryCount p A ↔ A.Nonempty := by
  rw [pos_iff_ne_zero, Ne, strictSectionalCategoryCount_eq_zero_iff, ← ne_empty_iff_nonempty]

theorem strictSectionalCategoryCount_eq_top_iff {p : C(E, B)} {A : Set B} :
    strictSectionalCategoryCount p A = ⊤ ↔ ∀ n : ℕ, IsEmpty (StrictSectionalCover p A n) := by
  refine ⟨fun h n ↦ ⟨fun c ↦ ?_⟩, fun h ↦ ?_⟩
  · exact absurd (top_le_iff.mp (h ▸ c.strictSectionalCategoryCount_le)) (ENat.natCast_ne_top n)
  · rw [strictSectionalCategoryCount_def]; simp [not_nonempty_iff.mpr (h _)]

/-- Normalized strict sectional category `strictSectionalCategoryCount p univ - 1`. -/
noncomputable def strictSectionalCategory (p : C(E, B)) : ℕ∞ :=
  strictSectionalCategoryCount p univ - 1

theorem strictSectionalCategory_def (p : C(E, B)) :
    strictSectionalCategory p = strictSectionalCategoryCount p univ - 1 := rfl

/-- On a nonempty base `B`, `strictSectionalCategoryCount p univ = strictSectionalCategory p + 1`.
-/
theorem strictSectionalCategoryCount_univ_eq_strictSectionalCategory_add_one [Nonempty B]
    (p : C(E, B)) : strictSectionalCategoryCount p univ = strictSectionalCategory p + 1 :=
  (tsub_add_cancel_of_le (Order.one_le_iff_pos.mpr
    (strictSectionalCategoryCount_pos_iff.mpr univ_nonempty))).symm

@[simp, grind =] theorem strictSectionalCategory_of_isEmpty [IsEmpty B] (p : C(E, B)) :
    strictSectionalCategory p = 0 := by
  rw [strictSectionalCategory_def, (univ : Set B).eq_empty_of_isEmpty,
    strictSectionalCategoryCount_empty, zero_tsub]

theorem strictSectionalCategory_le_iff {p : C(E, B)} {n : ℕ∞} :
    strictSectionalCategory p ≤ n ↔ strictSectionalCategoryCount p univ ≤ n + 1 := tsub_le_iff_right

@[simp, grind =] theorem strictSectionalCategory_eq_top_iff {p : C(E, B)} :
    strictSectionalCategory p = ⊤ ↔ strictSectionalCategoryCount p univ = ⊤ := by
  simp [strictSectionalCategory_def]

/-- `strictSectionalCategory p = 0` holds if and only if `p` admits a strict global continuous
section `s : C(B, E)` with `p.comp s = ContinuousMap.id B`. -/
theorem strictSectionalCategory_eq_zero_iff {p : C(E, B)} :
    strictSectionalCategory p = 0 ↔ ∃ s : C(B, E), p.comp s = ContinuousMap.id B := by
  rw [← nonpos_iff_eq_zero, strictSectionalCategory_le_iff, zero_add]
  have h1 : ((1 : ℕ) : ℕ∞) = 1 := rfl
  rw [← h1, ← nonempty_strictSectionalCover_iff]
  refine ⟨fun ⟨c⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hU : ∀ b : B, b ∈ (c.opens 0 : Set B) := fun b ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ b))
      simpa only [Fin.eq_zero i] using hi
    obtain ⟨sU, hsU⟩ := c.hasStrictSection 0
    let toU : C(B, c.opens 0) := ⟨fun b ↦ ⟨b, hU b⟩, continuous_id.subtype_mk _⟩
    exact ⟨sU.comp toU, ContinuousMap.ext fun b ↦ ContinuousMap.congr_fun hsU (toU b)⟩
  · let toB : C((⊤ : Opens B), B) := subtypeVal (⊤ : Set B)
    exact ⟨StrictSectionalCover.single ⊤ (subset_univ _)
      ⟨s.comp toB, ContinuousMap.ext fun b ↦ ContinuousMap.congr_fun hs b.val⟩⟩

/-- Homotopy sectional category count is bounded above by strict sectional category count. -/
theorem sectionalCategoryCount_le_strictSectionalCategoryCount (p : C(E, B)) (A : Set B) :
    sectionalCategoryCount p A ≤ strictSectionalCategoryCount p A :=
  le_iInf₂ fun _ ⟨c⟩ ↦ c.toSectionalCover.sectionalCategoryCount_le

/-- Normalized homotopy sectional category is bounded above by strict sectional category. -/
theorem sectionalCategory_le_strictSectionalCategory (p : C(E, B)) :
    sectionalCategory p ≤ strictSectionalCategory p :=
  tsub_le_tsub_right (sectionalCategoryCount_le_strictSectionalCategoryCount p univ) 1

/-- **Hurewicz fibration equality (unnormalized)**: for a Hurewicz fibration `p : C(E, B)`,
strict and homotopy sectional category counts agree on every subset `A : Set B`. -/
theorem IsHurewiczFibration.strictSectionalCategoryCount_eq {p : C(E, B)}
    (hp : IsHurewiczFibration.{v} p) (A : Set B) :
    strictSectionalCategoryCount p A = sectionalCategoryCount p A := by
  refine le_antisymm ?_ (sectionalCategoryCount_le_strictSectionalCategoryCount p A)
  refine le_iInf₂ fun _ ⟨c⟩ ↦ StrictSectionalCover.strictSectionalCategoryCount_le
    ⟨c.opens, c.subset_iUnion, fun i ↦
      (hp.hasHomotopySectionOn_iff_hasStrictSectionOn _).mp (c.hasHomotopySection i)⟩

/-- **Hurewicz fibration equality (normalized)**: for a Hurewicz fibration `p : C(E, B)`,
`strictSectionalCategory p = sectionalCategory p`. -/
theorem IsHurewiczFibration.strictSectionalCategory_eq {p : C(E, B)}
    (hp : IsHurewiczFibration.{v} p) : strictSectionalCategory p = sectionalCategory p := by
  rw [strictSectionalCategory_def, sectionalCategory_def, hp.strictSectionalCategoryCount_eq]
end StrictSectionalCategory

/-! ### 2. Closed Sectional Covers and Neighborhood Retraction Transfer -/

/-- A *closed sectional cover* of `A ⊆ B` for `p : C(E, B)` of size `n`: `n` closed subsets of `B`
covering `A`, each of which admits a homotopy section of `p`. -/
@[ext]
structure ClosedSectionalCover {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (A : Set B) (n : ℕ) where
  /-- Closed subsets forming the cover. -/
  sets : Fin n → Set B
  /-- Each subset in the cover is closed in `B`. -/
  isClosed : ∀ i, IsClosed (sets i)
  /-- The union of `sets` contains `A`. -/
  subset_iUnion : A ⊆ ⋃ i, sets i
  /-- Each closed subset admits a homotopy section of `p`. -/
  hasHomotopySection : ∀ i, p.HasHomotopySectionOn (sets i)

namespace ClosedSectionalCover
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
  {p : C(E, B)} {A A₁ A₂ : Set B} {m n : ℕ}

/-- Restricting a closed sectional cover of `A₂` to a subset `A₁ ⊆ A₂`. -/
def mono (c : ClosedSectionalCover p A₂ n) (h : A₁ ⊆ A₂) : ClosedSectionalCover p A₁ n :=
  ⟨c.sets, c.isClosed, h.trans c.subset_iUnion, c.hasHomotopySection⟩

@[simp, grind =] theorem mono_sets (c : ClosedSectionalCover p A₂ n) (h : A₁ ⊆ A₂) :
    (c.mono h).sets = c.sets := rfl

/-- The empty closed sectional cover of `∅` of size `0`. -/
def empty (p : C(E, B)) : ClosedSectionalCover p ∅ 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, empty_subset _, fun i ↦ i.elim0⟩

/-- Singleton closed sectional cover of `A ⊆ F` from a closed set `F` with a homotopy section. -/
def single {p : C(E, B)} (F : Set B) (hF : IsClosed F) (hA : A ⊆ F)
    (hsec : p.HasHomotopySectionOn F) : ClosedSectionalCover p A 1 :=
  ⟨fun _ ↦ F, fun _ ↦ hF, subset_iUnion_of_subset 0 hA, fun _ ↦ hsec⟩

/-- Enlarging a closed sectional cover from size `m` to `n ≥ m` by padding with `∅`. -/
def pad (c : ClosedSectionalCover p A m) (h : m ≤ n) : ClosedSectionalCover p A n where
  sets i := if hi : (i : ℕ) < m then c.sets ⟨i, hi⟩ else ∅
  isClosed i := by
    split_ifs with hi
    · exact c.isClosed ⟨i, hi⟩
    · exact isClosed_empty
  subset_iUnion := c.subset_iUnion.trans <| iUnion_subset fun i ↦
    subset_iUnion_of_subset (Fin.castLE h i) (by simp)
  hasHomotopySection i := by
    by_cases hi : (i : ℕ) < m
    · simpa [hi] using c.hasHomotopySection ⟨i, hi⟩
    · simpa [hi] using p.hasHomotopySectionOn_empty
end ClosedSectionalCover

section ClosedAndRetractionTransfer
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- Unnormalized closed sectional category count: the least size `n : ℕ` of a closed sectional
cover of `A` for `p`, or `⊤` if none exists. -/
noncomputable def closedSectionalCategoryCount (p : C(E, B)) (A : Set B) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (ClosedSectionalCover p A n)), (n : ℕ∞)

theorem closedSectionalCategoryCount_def (p : C(E, B)) (A : Set B) :
    closedSectionalCategoryCount p A =
      ⨅ (n : ℕ) (_ : Nonempty (ClosedSectionalCover p A n)), (n : ℕ∞) := rfl

/-- Any `ClosedSectionalCover p A n` bounds `closedSectionalCategoryCount p A` by `n`. -/
theorem ClosedSectionalCover.closedSectionalCategoryCount_le {p : C(E, B)} {A : Set B} {n : ℕ}
    (c : ClosedSectionalCover p A n) : closedSectionalCategoryCount p A ≤ n := iInf₂_le n ⟨c⟩

/-- Every finite `closedSectionalCategoryCount p A = n` is attained by a closed cover of size
`n`. -/
theorem nonempty_closedSectionalCover_of_closedSectionalCategoryCount_eq {p : C(E, B)} {A : Set B}
    {n : ℕ} (h : closedSectionalCategoryCount p A = n) :
    Nonempty (ClosedSectionalCover p A n) := enat_iInf_attained h

theorem nonempty_closedSectionalCover_iff {p : C(E, B)} {A : Set B} {n : ℕ} :
    Nonempty (ClosedSectionalCover p A n) ↔ closedSectionalCategoryCount p A ≤ n := by
  refine ⟨fun ⟨c⟩ ↦ c.closedSectionalCategoryCount_le, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (h.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨c⟩ := nonempty_closedSectionalCover_of_closedSectionalCategoryCount_eq hm.symm
  exact ⟨c.pad (by exact_mod_cast hm ▸ h)⟩

/-- Normalized closed sectional category `closedSectionalCategoryCount p univ - 1`. -/
noncomputable def closedSectionalCategory (p : C(E, B)) : ℕ∞ :=
  closedSectionalCategoryCount p univ - 1

theorem closedSectionalCategory_def (p : C(E, B)) :
    closedSectionalCategory p = closedSectionalCategoryCount p univ - 1 := rfl

theorem closedSectionalCategory_le_iff {p : C(E, B)} {n : ℕ∞} :
    closedSectionalCategory p ≤ n ↔ closedSectionalCategoryCount p univ ≤ n + 1 := tsub_le_iff_right

/-- **Open-neighborhood homotopy-retraction transfer**: if `A ⊆ ⋃ i, F i` where each `F i` admits
a homotopy section of `p` and sits inside an open neighborhood `U i` admitting a continuous map
`r i : C(U i, F i)` with `(subtypeVal (F i)).comp (r i) ≃ subtypeVal (U i)`, then `U` forms an
open `SectionalCover p A n`. -/
def SectionalCover.ofNeighborhoodRetractions {p : C(E, B)} {A : Set B} {n : ℕ}
    (F : Fin n → Set B) (hA : A ⊆ ⋃ i, F i) (hsec : ∀ i, p.HasHomotopySectionOn (F i))
    (U : Fin n → Opens B) (hFU : ∀ i, F i ⊆ (U i : Set B)) (r : ∀ i, C(U i, F i))
    (hr : ∀ i, ((subtypeVal (F i)).comp (r i)).Homotopic (subtypeVal (U i : Set B))) :
    SectionalCover p A n where
  opens := U
  subset_iUnion := hA.trans (iUnion_mono hFU)
  hasHomotopySection i := (hsec i).of_retraction (r i) (hr i)

@[simp, grind =] theorem SectionalCover.ofNeighborhoodRetractions_opens {p : C(E, B)} {A : Set B}
    {n : ℕ} (F : Fin n → Set B) (hA : A ⊆ ⋃ i, F i) (hsec : ∀ i, p.HasHomotopySectionOn (F i))
    (U : Fin n → Opens B) (hFU : ∀ i, F i ⊆ (U i : Set B)) (r : ∀ i, C(U i, F i))
    (hr : ∀ i, ((subtypeVal (F i)).comp (r i)).Homotopic (subtypeVal (U i : Set B))) :
    (SectionalCover.ofNeighborhoodRetractions F hA hsec U hFU r hr).opens = U := rfl

/-- Converting a `ClosedSectionalCover p A n` into an open `SectionalCover p A n` via open
neighborhoods admitting homotopy retractions onto the closed cover pieces. -/
def ClosedSectionalCover.toSectionalCoverOfNeighborhoodRetractions {p : C(E, B)} {A : Set B}
    {n : ℕ} (c : ClosedSectionalCover p A n) (U : Fin n → Opens B)
    (hFU : ∀ i, c.sets i ⊆ (U i : Set B)) (r : ∀ i, C(U i, c.sets i))
    (hr : ∀ i, ((subtypeVal (c.sets i)).comp (r i)).Homotopic (subtypeVal (U i : Set B))) :
    SectionalCover p A n :=
  SectionalCover.ofNeighborhoodRetractions c.sets c.subset_iUnion c.hasHomotopySection U hFU r hr

/-- Open-neighborhood homotopy-retraction bound on `sectionalCategoryCount p A`. -/
theorem sectionalCategoryCount_le_of_neighborhoodRetractions {p : C(E, B)} {A : Set B} {n : ℕ}
    (F : Fin n → Set B) (hA : A ⊆ ⋃ i, F i) (hsec : ∀ i, p.HasHomotopySectionOn (F i))
    (U : Fin n → Opens B) (hFU : ∀ i, F i ⊆ (U i : Set B)) (r : ∀ i, C(U i, F i))
    (hr : ∀ i, ((subtypeVal (F i)).comp (r i)).Homotopic (subtypeVal (U i : Set B))) :
    sectionalCategoryCount p A ≤ n :=
  (SectionalCover.ofNeighborhoodRetractions F hA hsec U hFU r hr).sectionalCategoryCount_le

/-- Open-neighborhood homotopy-retraction bound on normalized `sectionalCategory p`. -/
theorem sectionalCategory_le_of_neighborhoodRetractions {p : C(E, B)} {n : ℕ}
    (F : Fin n → Set B) (hUcov : (univ : Set B) ⊆ ⋃ i, F i)
    (hsec : ∀ i, p.HasHomotopySectionOn (F i)) (U : Fin n → Opens B)
    (hFU : ∀ i, F i ⊆ (U i : Set B)) (r : ∀ i, C(U i, F i))
    (hr : ∀ i, ((subtypeVal (F i)).comp (r i)).Homotopic (subtypeVal (U i : Set B))) :
    sectionalCategory p ≤ (n : ℕ∞) - 1 :=
  tsub_le_tsub_right
    (sectionalCategoryCount_le_of_neighborhoodRetractions F hUcov hsec U hFU r hr) 1
end ClosedAndRetractionTransfer

/-! ### 3. Relative Path Space and Relative Topological Complexity -/

section RelativeTopologicalComplexity
universe w u

/-- The relative path space `P(X, Y) := {γ ∈ C(I, X) | γ 1 ∈ Y}`, equipped with the subspace
topology inherited from the compact-open topology on `C(I, X)`. -/
abbrev RelativePathSpace (X : Type u) [TopologicalSpace X] (Y : Set X) : Type u :=
  {γ : C(I, X) // γ 1 ∈ Y}

variable {X : Type u} [TopologicalSpace X]

variable (X) in
/-- Relative path endpoint map `π_{X, Y} : P(X, Y) → X × Y` sending `γ ↦ (γ 0, γ 1)`. -/
def relativePathEndpoints (Y : Set X) : C(RelativePathSpace X Y, X × Y) where
  toFun γ := (γ.val 0, ⟨γ.val 1, γ.property⟩)
  continuous_toFun :=
    ((continuous_eval_const 0).comp continuous_subtypeVal).prodMk
      (((continuous_eval_const 1).comp continuous_subtypeVal).subtype_mk _)

@[simp, grind =] theorem relativePathEndpoints_apply (Y : Set X) (γ : RelativePathSpace X Y) :
    relativePathEndpoints X Y γ = (γ.val 0, ⟨γ.val 1, γ.property⟩) := rfl

variable (X) in
private def relativeProdIncl (Y : Set X) : C(X × Y, X × X) :=
  ⟨fun p ↦ (p.1, p.2.val), continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)⟩

variable (X) in
private def relativePathPullbackHomeomorph (Y : Set X) :
    RelativePathSpace X Y ≃ₜ
      {q : (X × Y) × C(I, X) // relativeProdIncl X Y q.1 = freePathEndpoints X q.2} where
  toFun γ := ⟨((γ.val 0, ⟨γ.val 1, γ.property⟩), γ.val), rfl⟩
  invFun q := ⟨q.val.2, by
    have h1 : q.val.1.2.val = q.val.2 1 := congrArg Prod.snd q.property
    exact h1 ▸ q.val.1.2.property⟩
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨⟨⟨_, ⟨_, _⟩⟩, _⟩, hq⟩
    exact Subtype.ext (Prod.ext
      (Prod.ext (congrArg Prod.fst hq).symm (Subtype.ext (congrArg Prod.snd hq).symm)) rfl)
  continuous_toFun :=
    ((relativePathEndpoints X Y).continuous.prodMk continuous_subtypeVal).subtype_mk fun _ ↦ rfl
  continuous_invFun := (continuous_snd.comp continuous_subtypeVal).subtype_mk fun q ↦ by
    have h1 : q.val.1.2.val = q.val.2 1 := congrArg Prod.snd q.property
    exact h1 ▸ q.val.1.2.property

variable (X) in
/-- **Relative path endpoint Hurewicz fibration**: `relativePathEndpoints X Y` is a Hurewicz
fibration for every topological space `X` and arbitrary subset `Y : Set X`. -/
theorem isHurewiczFibration_relativePathEndpoints (Y : Set X) :
    IsHurewiczFibration.{w} (relativePathEndpoints X Y) :=
  ((isHurewiczFibration_freePathEndpoints.{w} X).pullback (relativeProdIncl X Y)).comp_homeomorph
    (relativePathPullbackHomeomorph X Y)

/-- Because `relativePathEndpoints X Y` is a Hurewicz fibration, a subset `U : Set (X × Y)` admits
a homotopy section if and only if it admits a strict continuous relative motion planner. -/
theorem hasHomotopySectionOn_relativePathEndpoints_iff {Y : Set X} {U : Set (X × Y)} :
    (relativePathEndpoints X Y).HasHomotopySectionOn U ↔
      ∃ s : C(U, RelativePathSpace X Y),
        ∀ q : U, (s q).val 0 = q.val.1 ∧ (s q).val 1 = q.val.2.val := by
  rw [(isHurewiczFibration_relativePathEndpoints.{u} X Y).hasHomotopySectionOn_iff U]
  refine exists_congr fun s ↦ ⟨fun hs q ↦ ?_, fun hs ↦ ?_⟩
  · have hq := ContinuousMap.congr_fun hs q
    exact ⟨congrArg Prod.fst hq, congrArg (fun p : X × Y ↦ p.2.val) hq⟩
  · exact ContinuousMap.ext fun q ↦ Prod.ext (hs q).1 (Subtype.ext (hs q).2)

variable (X) in
/-- Relative diagonal embedding `Δ_Y : Y → X × Y` sending `y ↦ (y, y)`. -/
def relativeDiag (Y : Set X) : C(Y, X × Y) where
  toFun y := (y.val, y)
  continuous_toFun := continuous_subtypeVal.prodMk continuous_id

@[simp, grind =] theorem relativeDiag_apply (Y : Set X) (y : Y) :
    relativeDiag X Y y = (y.val, y) := rfl

variable (X) in
/-- Constant relative path map `Y → P(X, Y)` sending `y` to the constant path at `y`. -/
def constRelativePath (Y : Set X) : C(Y, RelativePathSpace X Y) where
  toFun y := ⟨ContinuousMap.const I y.val, y.property⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (ContinuousMap.continuous_of_continuous_uncurry
        (fun y : Y ↦ ContinuousMap.const I y.val) (continuous_subtypeVal.comp continuous_fst))
      fun y ↦ y.property

@[simp, grind =] theorem constRelativePath_apply (Y : Set X) (y : Y) (t : I) :
    (constRelativePath X Y y).val t = y.val := rfl

variable (X) in
/-- Terminal endpoint map `P(X, Y) → Y` sending `γ ↦ γ 1`. -/
def terminalRelativePath (Y : Set X) : C(RelativePathSpace X Y, Y) where
  toFun γ := ⟨γ.val 1, γ.property⟩
  continuous_toFun := ((continuous_eval_const 1).comp continuous_subtypeVal).subtype_mk _

@[simp, grind =] theorem terminalRelativePath_apply (Y : Set X) (γ : RelativePathSpace X Y) :
    (terminalRelativePath X Y γ : X) = γ.val 1 := rfl

private def relativePathReparam (t s : I) : I :=
  ⟨(t : ℝ) * (s : ℝ) + (1 - (t : ℝ)), by
    have ht0 : (0 : ℝ) ≤ t := t.property.1; have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have hs0 : (0 : ℝ) ≤ s := s.property.1; have hs1 : (s : ℝ) ≤ 1 := s.property.2
    exact ⟨by linarith [mul_nonneg ht0 hs0], by nlinarith⟩⟩

variable (X) in
/-- Canonical homotopy equivalence `Y ≃ₕ P(X, Y)` via constant paths and terminal evaluation,
using linear reparameterization toward `s = 1`. -/
def relativePathHomotopyEquiv (Y : Set X) : Y ≃ₕ RelativePathSpace X Y where
  toFun := constRelativePath X Y
  invFun := terminalRelativePath X Y
  left_inv := by
    have hcomp : (terminalRelativePath X Y).comp (constRelativePath X Y) = ContinuousMap.id Y :=
      ContinuousMap.ext fun _ ↦ rfl
    exact hcomp ▸ Homotopic.refl _
  right_inv := by
    have hreparam : Continuous (fun p : (I × RelativePathSpace X Y) × I ↦
        relativePathReparam p.1.1 p.2) :=
      (((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_subtypeVal.comp continuous_snd)).add
        (continuous_const.sub (continuous_subtypeVal.comp
          (continuous_fst.comp continuous_fst)))).subtype_mk _
    let raw : I × RelativePathSpace X Y → C(I, X) := fun p ↦
      ⟨fun s ↦ p.2.val (relativePathReparam p.1 s),
        p.2.val.continuous.comp (hreparam.comp (continuous_const.prodMk continuous_id))⟩
    have hraw : Continuous raw := ContinuousMap.continuous_of_continuous_uncurry raw
      (continuous_eval.comp
        ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk hreparam))
    have hmem : ∀ p : I × RelativePathSpace X Y, raw p 1 ∈ Y := fun p ↦ by
      have h1 : relativePathReparam p.1 1 = 1 := Subtype.ext (by simp [relativePathReparam])
      simpa [raw, h1] using p.2.property
    refine ⟨{
      toFun := fun p ↦ ⟨raw p, hmem p⟩
      continuous_toFun := hraw.subtype_mk hmem
      map_zero_left := fun γ ↦ Subtype.ext <| ContinuousMap.ext fun s ↦ by
        have h0 : relativePathReparam 0 s = 1 := Subtype.ext (by simp [relativePathReparam])
        simp [raw, h0]
      map_one_left := fun γ ↦ Subtype.ext <| ContinuousMap.ext fun s ↦ by
        have h1 : relativePathReparam 1 s = s := Subtype.ext (by simp [relativePathReparam])
        simp [raw, h1] }⟩

@[simp, grind =] theorem relativePathHomotopyEquiv_toFun (Y : Set X) :
    (relativePathHomotopyEquiv X Y).toFun = constRelativePath X Y := rfl

@[simp, grind =] theorem relativePathHomotopyEquiv_invFun (Y : Set X) :
    (relativePathHomotopyEquiv X Y).invFun = terminalRelativePath X Y := rfl

variable (X) in
/-- Unnormalized relative topological complexity count `TC_0(X, Y) := secat_0(π_{X, Y}, univ)`. -/
noncomputable def relativeTopologicalComplexityCount (Y : Set X) : ℕ∞ :=
  sectionalCategoryCount (relativePathEndpoints X Y) univ

variable (X) in
theorem relativeTopologicalComplexityCount_def (Y : Set X) :
    relativeTopologicalComplexityCount X Y =
      sectionalCategoryCount (relativePathEndpoints X Y) univ := rfl

variable (X) in
/-- Normalized relative topological complexity `TC(X, Y) := secat(π_{X, Y})`. -/
noncomputable def relativeTopologicalComplexity (Y : Set X) : ℕ∞ :=
  sectionalCategory (relativePathEndpoints X Y)

variable (X) in
theorem relativeTopologicalComplexity_def (Y : Set X) :
    relativeTopologicalComplexity X Y = sectionalCategory (relativePathEndpoints X Y) := rfl

/-- For nonempty `Y`, `TC_0(X, Y) = TC(X, Y) + 1`. -/
theorem relativeTopologicalComplexityCount_eq_add_one {Y : Set X} [Nonempty Y] :
    relativeTopologicalComplexityCount X Y = relativeTopologicalComplexity X Y + 1 := by
  have : Nonempty (X × Y) := ⟨(Classical.arbitrary Y).val, Classical.arbitrary Y⟩
  exact sectionalCategoryCount_univ_eq_sectionalCategory_add_one (relativePathEndpoints X Y)

@[simp, grind =] theorem relativeTopologicalComplexity_of_isEmpty {Y : Set X} [IsEmpty Y] :
    relativeTopologicalComplexity X Y = 0 :=
  sectionalCategory_of_isEmpty (relativePathEndpoints X Y)

variable (X) in
/-- Relative topological complexity into the empty subset vanishes. -/
theorem relativeTopologicalComplexity_empty :
    relativeTopologicalComplexity X ∅ = 0 := relativeTopologicalComplexity_of_isEmpty

theorem relativeTopologicalComplexity_le_iff {Y : Set X} {n : ℕ∞} :
    relativeTopologicalComplexity X Y ≤ n ↔ relativeTopologicalComplexityCount X Y ≤ n + 1 :=
  sectionalCategory_le_iff

variable (X) in
/-- **Four-way characterization (strict unnormalized)**: `TC_0(X, Y)` coincides with the strict
sectional category count of `relativePathEndpoints X Y`. -/
theorem relativeTopologicalComplexityCount_eq_strictSectionalCategoryCount (Y : Set X) :
    relativeTopologicalComplexityCount X Y =
      strictSectionalCategoryCount (relativePathEndpoints X Y) univ :=
  ((isHurewiczFibration_relativePathEndpoints.{u} X Y).strictSectionalCategoryCount_eq univ).symm

variable (X) in
/-- **Four-way characterization (strict normalized)**: `TC(X, Y)` coincides with the strict
sectional category of `relativePathEndpoints X Y`. -/
theorem relativeTopologicalComplexity_eq_strictSectionalCategory (Y : Set X) :
    relativeTopologicalComplexity X Y = strictSectionalCategory (relativePathEndpoints X Y) :=
  ((isHurewiczFibration_relativePathEndpoints.{u} X Y).strictSectionalCategory_eq).symm

variable (X) in
/-- **Four-way characterization (relative diagonal, unnormalized)**:
`TC_0(X, Y) = secat_0(relativeDiag X Y, univ)`. -/
theorem relativeTopologicalComplexityCount_eq_sectionalCategoryCount_relativeDiag (Y : Set X) :
    relativeTopologicalComplexityCount X Y = sectionalCategoryCount (relativeDiag X Y) univ := by
  symm
  refine sectionalCategoryCount_univ_eq_of_homotopyEquiv (relativePathHomotopyEquiv X Y)
    (HomotopyEquiv.refl (X × Y)) ?_
  have hsq : (HomotopyEquiv.refl (X × Y)).toFun.comp (relativeDiag X Y) =
      (relativePathEndpoints X Y).comp (relativePathHomotopyEquiv X Y).toFun :=
    ContinuousMap.ext fun _ ↦ rfl
  exact hsq ▸ Homotopic.refl _

variable (X) in
/-- **Four-way characterization (relative diagonal, normalized)**:
`TC(X, Y) = secat(relativeDiag X Y)`. -/
theorem relativeTopologicalComplexity_eq_sectionalCategory_relativeDiag (Y : Set X) :
    relativeTopologicalComplexity X Y = sectionalCategory (relativeDiag X Y) := by
  rw [relativeTopologicalComplexity_def, sectionalCategory_def, sectionalCategory_def,
    ← relativeTopologicalComplexityCount_def,
    relativeTopologicalComplexityCount_eq_sectionalCategoryCount_relativeDiag]

variable (X) in
/-- Specialization to `Y = univ` recovers unnormalized Farber topological complexity. -/
theorem relativeTopologicalComplexityCount_univ_eq :
    relativeTopologicalComplexityCount X univ = topologicalComplexityCount X := by
  let eE : RelativePathSpace X univ ≃ₜ C(I, X) := Homeomorph.Set.univ C(I, X)
  let eB : X × (univ : Set X) ≃ₜ X × X :=
    (Homeomorph.refl X).prodCongr (Homeomorph.Set.univ X)
  refine sectionalCategoryCount_univ_eq_of_homotopyEquiv eE.toHomotopyEquiv eB.toHomotopyEquiv ?_
  have hsq : eB.toHomotopyEquiv.toFun.comp (relativePathEndpoints X univ) =
      (freePathEndpoints X).comp eE.toHomotopyEquiv.toFun := ContinuousMap.ext fun _ ↦ rfl
  exact hsq ▸ Homotopic.refl _

variable (X) in
/-- Specialization to `Y = univ` recovers normalized Farber topological complexity. -/
@[simp, grind =] theorem relativeTopologicalComplexity_univ_eq :
    relativeTopologicalComplexity X univ = topologicalComplexity X := by
  rw [relativeTopologicalComplexity_def, topologicalComplexity_def, sectionalCategory_def,
    sectionalCategory_def, ← relativeTopologicalComplexityCount_def,
    ← topologicalComplexityCount_def, relativeTopologicalComplexityCount_univ_eq]

/-- On a contractible space `X`, `TC(X, Y) = 0` for every subset `Y : Set X`. -/
theorem relativeTopologicalComplexity_of_contractibleSpace [ContractibleSpace X] (Y : Set X) :
    relativeTopologicalComplexity X Y = 0 := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  let H₁ : (ContinuousMap.fst : C(X × Y, X)).Homotopy (ContinuousMap.const (X × Y) x₀) :=
    H.compContinuousMap ContinuousMap.fst
  let H₂ : (ContinuousMap.const (X × Y) x₀).Homotopy ((subtypeVal Y).comp ContinuousMap.snd) :=
    (H.compContinuousMap ((subtypeVal Y).comp ContinuousMap.snd)).symm
  let F := H₁.trans H₂
  let raw : C((X × Y) × I, X) :=
    F.toContinuousMap.comp ⟨fun p : (X × Y) × I ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
  have hmem : ∀ q : X × Y, raw.curry q 1 ∈ Y := fun q ↦ by
    have h1 : raw.curry q 1 = q.2.val := F.apply_one q
    exact h1 ▸ q.2.property
  let s : C(X × Y, RelativePathSpace X Y) :=
    ⟨fun q ↦ ⟨raw.curry q, hmem q⟩, raw.curry.continuous.subtype_mk hmem⟩
  rw [relativeTopologicalComplexity_eq_strictSectionalCategory, strictSectionalCategory_eq_zero_iff]
  exact ⟨s, ContinuousMap.ext fun q ↦ Prod.ext (F.apply_zero q) (Subtype.ext (F.apply_one q))⟩

/-- **Contractibility criterion**: for any nonempty subset `Y : Set X`, `TC(X, Y) = 0` holds if
and only if `X` is contractible. -/
@[simp, grind =] theorem relativeTopologicalComplexity_eq_zero_iff {Y : Set X} [Nonempty Y] :
    relativeTopologicalComplexity X Y = 0 ↔ ContractibleSpace X := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ relativeTopologicalComplexity_of_contractibleSpace Y⟩
  rw [relativeTopologicalComplexity_eq_strictSectionalCategory,
    strictSectionalCategory_eq_zero_iff] at h0
  obtain ⟨s, hs⟩ := h0
  let y₀ : Y := Classical.arbitrary Y
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨y₀.val, ⟨{
    toFun := fun p ↦ (s (p.2, y₀)).val p.1
    continuous_toFun :=
      continuous_eval.comp
        ((continuous_subtypeVal.comp
          (s.continuous.comp (continuous_snd.prodMk continuous_const))).prodMk continuous_fst)
    map_zero_left := fun x ↦ congrArg Prod.fst (ContinuousMap.congr_fun hs (x, y₀))
    map_one_left := fun x ↦
      congrArg (fun q : X × Y ↦ q.2.val) (ContinuousMap.congr_fun hs (x, y₀)) }⟩⟩

/-- **Singleton reduction to Lusternik--Schnirelmann category**: on a path-connected space `X`,
`TC(X, {x₀}) = cat(X)` for every point `x₀ : X`. -/
theorem relativeTopologicalComplexity_singleton_eq_normalizedLSCategory [PathConnectedSpace X]
    (x₀ : X) : relativeTopologicalComplexity X ({x₀} : Set X) = normalizedLSCategory X := by
  let _ : Unique ({x₀} : Set X) :=
    { default := ⟨x₀, mem_singleton x₀⟩, uniq := fun ⟨_, hx⟩ ↦ Subtype.ext hx }
  rw [relativeTopologicalComplexity_eq_sectionalCategory_relativeDiag,
    sectionalCategory_eq_normalizedLSCategory]
  exact (Homeomorph.prodUnique X ({x₀} : Set X)).normalizedLSCategory_eq

/-- Explicit value on the real line with full target: `TC(ℝ, univ) = 0`. -/
theorem relativeTopologicalComplexity_real_univ :
    relativeTopologicalComplexity ℝ (univ : Set ℝ) = 0 := by
  rw [relativeTopologicalComplexity_univ_eq, topologicalComplexity_real]

/-- Explicit value on the unit circle with full target: `TC(S¹, univ) = 1`. -/
theorem relativeTopologicalComplexity_circle_univ :
    relativeTopologicalComplexity Circle (univ : Set Circle) = 1 := by
  rw [relativeTopologicalComplexity_univ_eq, topologicalComplexity_circle]

/-- Witness on a proper nonempty disconnected subset of `ℝ`: `TC(ℝ, {0, 1}) = 0`. -/
theorem relativeTopologicalComplexity_real_pair :
    relativeTopologicalComplexity ℝ ({0, 1} : Set ℝ) = 0 :=
  relativeTopologicalComplexity_of_contractibleSpace _

/-- Witness on a proper nonempty subset of `Circle`: `TC(S¹, {1}) = 1`. -/
theorem relativeTopologicalComplexity_circle_singleton :
    relativeTopologicalComplexity Circle ({1} : Set Circle) = 1 := by
  rw [relativeTopologicalComplexity_singleton_eq_normalizedLSCategory,
    ← topologicalComplexity_eq_normalizedLSCategory_of_isTopologicalGroup Circle,
    topologicalComplexity_circle]
end RelativeTopologicalComplexity
end TauCeti

/-! ### 4. Compact-Open Supremum Metric Characterization -/

namespace ContinuousMap
/-- On a compact space `α` and metric space `β`, the compact-open topology on `C(α, β)` coincides
with the topology induced by the supremum metric `d(f, g) = ⨆ x, dist (f x) (g x)`, and open sets
are characterized by uniform `ε`-neighborhoods. -/
theorem compactOpen_eq_supMetric {α β : Type*} [TopologicalSpace α] [CompactSpace α]
    [MetricSpace β] :
    (ContinuousMap.compactOpen : TopologicalSpace C(α, β)) =
      (ContinuousMap.instMetricSpace (β := β) α).toUniformSpace.toTopologicalSpace ∧
    (∀ f g : C(α, β), dist f g = ⨆ x : α, dist (f x) (g x)) ∧
    (∀ s : Set C(α, β), IsOpen s ↔
      ∀ f ∈ s, ∃ ε > 0, ∀ g : C(α, β), (∀ x : α, dist (f x) (g x) < ε) → g ∈ s) := by
  refine ⟨rfl, fun _ _ ↦ ContinuousMap.dist_eq_iSup, fun s ↦ ?_⟩
  rw [Metric.isOpen_iff]
  refine forall₂_congr fun f _ ↦ exists_congr fun ε ↦ and_congr_right fun hε ↦ ?_
  refine ⟨fun h g hg ↦ h ((ContinuousMap.dist_lt_iff hε).mpr fun x ↦ by
      rw [dist_comm]; exact hg x),
    fun h g hg ↦ h g fun x ↦ by
      rw [dist_comm]; exact ((ContinuousMap.dist_lt_iff hε).mp hg) x⟩
end ContinuousMap

namespace TauCeti
section RelativePathMetric
universe u
variable {X : Type u} [MetricSpace X]

/-- Pointwise supremum formula for the metric on `RelativePathSpace X Y`. -/
theorem relativePathSpace_dist_eq_iSup {Y : Set X} (γ₁ γ₂ : RelativePathSpace X Y) :
    dist γ₁ γ₂ = ⨆ t : I, dist (γ₁.val t) (γ₂.val t) := ContinuousMap.dist_eq_iSup

/-- Supremum upper-bound characterization of distances in `RelativePathSpace X Y`. -/
theorem relativePathSpace_dist_le_iff {Y : Set X} {γ₁ γ₂ : RelativePathSpace X Y} {C : ℝ} :
    dist γ₁ γ₂ ≤ C ↔ ∀ t : I, dist (γ₁.val t) (γ₂.val t) ≤ C :=
  ContinuousMap.dist_le_iff_of_nonempty

/-- Strict supremum upper-bound characterization of distances in `RelativePathSpace X Y`. -/
theorem relativePathSpace_dist_lt_iff {Y : Set X} {γ₁ γ₂ : RelativePathSpace X Y} {C : ℝ} :
    dist γ₁ γ₂ < C ↔ ∀ t : I, dist (γ₁.val t) (γ₂.val t) < C :=
  ContinuousMap.dist_lt_iff_of_nonempty

variable (X) in
/-- **Compact-open metrizability of `RelativePathSpace X Y`**: when `X` is a metric space,
`RelativePathSpace X Y` is metrizable, its subspace topology from the compact-open topology on
`C(I, X)` equals the topology induced by the supremum metric, and open subsets are characterized
by uniform `ε`-tubes around paths. -/
theorem relativePathSpace_metrizableSpace (Y : Set X) :
    MetrizableSpace (RelativePathSpace X Y) ∧
    (inferInstance : MetricSpace (RelativePathSpace X Y)).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (RelativePathSpace X Y)) ∧
    (∀ s : Set (RelativePathSpace X Y), IsOpen s ↔
      ∀ γ ∈ s, ∃ ε > 0, ∀ δ : RelativePathSpace X Y,
        (∀ t : I, dist (γ.val t) (δ.val t) < ε) → δ ∈ s) := by
  refine ⟨inferInstance, rfl, fun s ↦ ?_⟩
  rw [Metric.isOpen_iff]
  refine forall₂_congr fun γ _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h δ hδ ↦ h (relativePathSpace_dist_lt_iff.mpr fun t ↦ by
      rw [dist_comm]; exact hδ t),
    fun h δ hδ ↦ h δ fun t ↦ by
      rw [dist_comm]; exact (relativePathSpace_dist_lt_iff.mp hδ) t⟩
end RelativePathMetric
end TauCeti
