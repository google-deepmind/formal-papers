module

public import PaperLib.Topology.Homotopy.SectionalCategory

import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere

/-!
# Higher Homotopic Distance

This module develops Macías-Virgós and Mosquera-Lois's *homotopic distance* between pairs of
continuous maps and Borat and Vergili's *higher homotopic distance*
(`TauCeti.homotopicDistanceCount`, `TauCeti.homotopicDistance`) for arbitrary indexed families
$f \colon \iota \to C(X, Y)$, unifying Lusternik--Schnirelmann category (`TauCeti.lsCategoryCount`,
`TauCeti.normalizedLSCategory`) and Farber's topological complexity
(`TauCeti.topologicalComplexityCount`, `TauCeti.topologicalComplexity`).

## Main declarations

- `TauCeti.HigherHomotopicCover`, `TauCeti.homotopicDistanceCount`, `TauCeti.homotopicDistance`:
  finite open covers on which all maps in a family are pairwise homotopic, and the unnormalized
  and normalized higher homotopic distances.
- `TauCeti.binaryHomotopicDistanceCount`, `TauCeti.binaryHomotopicDistance`,
  `TauCeti.binaryHomotopicDistanceCount_symm`, `TauCeti.binaryHomotopicDistance_symm`,
  `TauCeti.binaryHomotopicDistance_eq_zero_iff_homotopic`: binary homotopic distance for pairs of
  continuous maps, symmetry, homotopy invariance, and homotopy detection.
- `TauCeti.BinaryPathPullback`, `TauCeti.BinaryPathPullback.isHurewiczFibration_proj`,
  `TauCeti.binaryHomotopicDistanceCount_eq_sectionalCategoryCount`,
  `TauCeti.MultiPathSpace`, `TauCeti.multiPathEndpoints`,
  `TauCeti.isHurewiczFibration_multiPathEndpoints`, `TauCeti.MultiPathPullback`,
  `TauCeti.MultiPathPullback.isHurewiczFibration_proj`,
  `TauCeti.homotopicDistanceCount_eq_sectionalCategoryCount`: Hurewicz fibration models and exact
  identification with Schwarz sectional category (`TauCeti.sectionalCategoryCount`).
- `TauCeti.homotopicDistanceCount_congr`, `TauCeti.homotopicDistanceCount_comp_right_le`,
  `TauCeti.homotopicDistanceCount_comp_left_le`,
  `TauCeti.homotopicDistanceCount_comp_left_eq_of_left_inv`,
  `TauCeti.homotopicDistanceCount_comp_right_eq_of_right_inv`,
  `TauCeti.homotopicDistanceCount_eq_of_homotopyEquiv`,
  `TauCeti.homotopicDistanceCount_reparam_le`, `TauCeti.homotopicDistanceCount_le_lsCategoryCount`,
  `TauCeti.binaryHomotopicDistanceCount_comp_le`, `TauCeti.homotopicDistanceCount_prodMap_le`:
  homotopy invariance, composition and reparametrization inequalities, Lusternik--Schnirelmann
  upper bound, and normal-space composition and product subadditivity.
- `TauCeti.homotopicDistance_real`, `TauCeti.binaryHomotopicDistance_id_const_bool`,
  `TauCeti.binaryHomotopicDistanceCount_id_const_circle`,
  `TauCeti.binaryHomotopicDistance_id_const_circle`: concrete values and sharpness witnesses on
  $\mathbb{R}$, $\mathrm{Bool}$, and $S^1$.

## References

* Melih Is, Ismet Karaca, *Higher Topological Complexity For Fibrations*, arXiv:2107.04465
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set ContinuousMap TopologicalSpace Topology Function
open scoped unitInterval

namespace TauCeti

/-! ### 1. Higher Homotopic Covers and Homotopic Distance -/

/-- A *higher homotopic cover* of `A ⊆ X` for a family `f : ι → C(X, Y)` of size `n`: `n` open
subsets of `X` covering `A` on each of which all maps `f i` are pairwise homotopic. -/
@[ext]
structure HigherHomotopicCover {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ι → C(X, Y)) (A : Set X) (n : ℕ) where
  /-- Open sets of the higher homotopic cover. -/
  opens : Fin n → Opens X
  /-- The union of `opens` contains `A`. -/
  subset_iUnion : A ⊆ ⋃ j, (opens j : Set X)
  /-- On each open set, all restrictions `f i|_{opens j}` are pairwise homotopic. -/
  pairwise_homotopic : ∀ (j : Fin n) (i₁ i₂ : ι),
    ((f i₁).comp (subtypeVal (opens j : Set X))).Homotopic
      ((f i₂).comp (subtypeVal (opens j : Set X)))

namespace HigherHomotopicCover
variable {ι ι' X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] {f : ι → C(X, Y)} {A A₁ A₂ : Set X} {m n : ℕ}

/-- Restricting a higher homotopic cover of `A₂` to a subset `A₁ ⊆ A₂`. -/
def mono (c : HigherHomotopicCover f A₂ n) (h : A₁ ⊆ A₂) : HigherHomotopicCover f A₁ n :=
  ⟨c.opens, h.trans c.subset_iUnion, c.pairwise_homotopic⟩

/-- Restriction preserves the open sets of a higher homotopic cover. -/
@[simp, grind =] theorem mono_opens (c : HigherHomotopicCover f A₂ n) (h : A₁ ⊆ A₂) :
    (c.mono h).opens = c.opens := rfl

/-- The empty higher homotopic cover of `∅` of size `0`. -/
def empty (f : ι → C(X, Y)) : HigherHomotopicCover f ∅ 0 :=
  ⟨Fin.elim0, empty_subset _, fun j ↦ j.elim0⟩

/-- A subset `A ⊆ X` admits a higher homotopic cover of size `0` if and only if `A = ∅`. -/
theorem nonempty_zero_iff : Nonempty (HigherHomotopicCover f A 0) ↔ A = ∅ :=
  ⟨fun ⟨c⟩ ↦ by simpa using c.subset_iUnion, fun h ↦ h ▸ ⟨empty f⟩⟩

/-- Singleton higher homotopic cover of `A ⊆ U` from a single open `U` on which all `f i` are
pairwise homotopic. -/
def single {f : ι → C(X, Y)} (U : Opens X) (hA : A ⊆ U)
    (hU : ∀ i₁ i₂ : ι,
      ((f i₁).comp (subtypeVal (U : Set X))).Homotopic
        ((f i₂).comp (subtypeVal (U : Set X)))) :
    HigherHomotopicCover f A 1 :=
  ⟨fun _ ↦ U, subset_iUnion_of_subset 0 hA, fun _ ↦ hU⟩

/-- The unique open set of a singleton higher homotopic cover is `U`. -/
@[simp, grind =] theorem single_opens {f : ι → C(X, Y)} (U : Opens X) (hA : A ⊆ U)
    (hU : ∀ i₁ i₂ : ι,
      ((f i₁).comp (subtypeVal (U : Set X))).Homotopic
        ((f i₂).comp (subtypeVal (U : Set X)))) (j : Fin 1) :
    (single U hA hU).opens j = U := rfl

/-- Concatenating higher homotopic covers of `A₁` and `A₂` into one of `A₁ ∪ A₂`. -/
def append (c₁ : HigherHomotopicCover f A₁ m) (c₂ : HigherHomotopicCover f A₂ n) :
    HigherHomotopicCover f (A₁ ∪ A₂) (m + n) where
  opens := Fin.append c₁.opens c₂.opens
  subset_iUnion := by
    refine union_subset (c₁.subset_iUnion.trans <| iUnion_subset fun j ↦ ?_)
      (c₂.subset_iUnion.trans <| iUnion_subset fun j ↦ ?_)
    · exact subset_iUnion_of_subset (Fin.castAdd n j) (by simp)
    · exact subset_iUnion_of_subset (Fin.natAdd m j) (by simp)
  pairwise_homotopic :=
    Fin.addCases (fun j ↦ by rw [Fin.append_left]; exact c₁.pairwise_homotopic j)
      (fun j ↦ by rw [Fin.append_right]; exact c₂.pairwise_homotopic j)

/-- The open sets of `c₁.append c₂` are `Fin.append c₁.opens c₂.opens`. -/
@[simp, grind =] theorem append_opens (c₁ : HigherHomotopicCover f A₁ m)
    (c₂ : HigherHomotopicCover f A₂ n) :
    (c₁.append c₂).opens = Fin.append c₁.opens c₂.opens := rfl

/-- Enlarging a higher homotopic cover from size `m` to `n ≥ m` by padding with empty opens `⊥`. -/
def pad (c : HigherHomotopicCover f A m) (h : m ≤ n) : HigherHomotopicCover f A n where
  opens j := if hj : (j : ℕ) < m then c.opens ⟨j, hj⟩ else ⊥
  subset_iUnion := c.subset_iUnion.trans <| iUnion_subset fun j ↦
    subset_iUnion_of_subset (Fin.castLE h j) (by simp)
  pairwise_homotopic j i₁ i₂ := by
    have key (U : Opens X) (hU : U = ⊥ ∨ ∃ j', U = c.opens j') :
        ((f i₁).comp (subtypeVal (U : Set X))).Homotopic
          ((f i₂).comp (subtypeVal (U : Set X))) := by
      rcases hU with rfl | ⟨j', rfl⟩
      · have heq : ((f i₁).comp (subtypeVal (⊥ : Set X))) =
            ((f i₂).comp (subtypeVal (⊥ : Set X))) :=
          ContinuousMap.ext fun x ↦ False.elim x.property
        exact heq ▸ Homotopic.refl _
      · exact c.pairwise_homotopic j' i₁ i₂
    apply key
    split_ifs
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

/-- Pulling back a higher homotopic cover along a continuous map `k : C(X', X)`. -/
def ofCompRight (c : HigherHomotopicCover f A n) (k : C(X', X)) :
    HigherHomotopicCover (fun i ↦ (f i).comp k) (k ⁻¹' A) n where
  opens j := Opens.comap k (c.opens j)
  subset_iUnion x' hx' := by simpa using c.subset_iUnion hx'
  pairwise_homotopic j i₁ i₂ := by
    let kU : C(Opens.comap k (c.opens j), c.opens j) := ⟨fun u ↦ ⟨k u.val, u.property⟩, by fun_prop⟩
    exact (c.pairwise_homotopic j i₁ i₂).comp (Homotopic.refl kU)

/-- The open sets of `c.ofCompRight k` are `Opens.comap k (c.opens j)`. -/
@[simp, grind =] theorem ofCompRight_opens (c : HigherHomotopicCover f A n) (k : C(X', X))
    (j : Fin n) : (c.ofCompRight k).opens j = Opens.comap k (c.opens j) := rfl

/-- Postcomposing a higher homotopic cover with a continuous map `g : C(Y, Y')`. -/
def ofCompLeft (c : HigherHomotopicCover f A n) (g : C(Y, Y')) :
    HigherHomotopicCover (fun i ↦ g.comp (f i)) A n where
  opens := c.opens
  subset_iUnion := c.subset_iUnion
  pairwise_homotopic j i₁ i₂ := (Homotopic.refl g).comp (c.pairwise_homotopic j i₁ i₂)

/-- Postcomposition preserves the open sets of a higher homotopic cover. -/
@[simp, grind =] theorem ofCompLeft_opens (c : HigherHomotopicCover f A n) (g : C(Y, Y')) :
    (c.ofCompLeft g).opens = c.opens := rfl

/-- Replacing each map `f i` by a homotopic map `f' i` preserves higher homotopic covers. -/
def congrHomotopic (c : HigherHomotopicCover f A n) {f' : ι → C(X, Y)}
    (h : ∀ i, (f i).Homotopic (f' i)) : HigherHomotopicCover f' A n where
  opens := c.opens
  subset_iUnion := c.subset_iUnion
  pairwise_homotopic j i₁ i₂ :=
    ((h i₁).symm.comp (Homotopic.refl _)).trans
      ((c.pairwise_homotopic j i₁ i₂).trans ((h i₂).comp (Homotopic.refl _)))

/-- Homotopy replacement preserves the open sets of a higher homotopic cover. -/
@[simp, grind =] theorem congrHomotopic_opens (c : HigherHomotopicCover f A n)
    {f' : ι → C(X, Y)} (h : ∀ i, (f i).Homotopic (f' i)) :
    (c.congrHomotopic h).opens = c.opens := rfl

/-- Any family indexed by a subsingleton admits the trivial cover `{⊤}` of size `1`. -/
def ofSubsingletonIndex [Subsingleton ι] (f : ι → C(X, Y)) (A : Set X) :
    HigherHomotopicCover f A 1 where
  opens _ := ⊤
  subset_iUnion x _ := mem_iUnion.mpr ⟨0, trivial⟩
  pairwise_homotopic _ i₁ i₂ := by rw [Subsingleton.elim i₁ i₂]

/-- The unique open set of `ofSubsingletonIndex f A` is `⊤`. -/
@[simp, grind =] theorem ofSubsingletonIndex_opens [Subsingleton ι] (f : ι → C(X, Y)) (A : Set X)
    (j : Fin 1) : (ofSubsingletonIndex f A).opens j = ⊤ := rfl

/-- Reindexing a family `f : ι → C(X, Y)` along `τ : ι' → ι` preserves higher homotopic covers. -/
def reparamIndex (c : HigherHomotopicCover f A n) (τ : ι' → ι) :
    HigherHomotopicCover (f ∘ τ) A n where
  opens := c.opens
  subset_iUnion := c.subset_iUnion
  pairwise_homotopic j i₁ i₂ := c.pairwise_homotopic j (τ i₁) (τ i₂)

/-- Reindexing preserves the open sets of a higher homotopic cover. -/
@[simp, grind =] theorem reparamIndex_opens (c : HigherHomotopicCover f A n) (τ : ι' → ι) :
    (c.reparamIndex τ).opens = c.opens := rfl
end HigherHomotopicCover

section HomotopicDistanceDefs
variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unnormalized higher homotopic distance count `D_0(f, A) ∈ ℕ∞`: the least size `n : ℕ` of a
higher homotopic cover of `A` for `f : ι → C(X, Y)`, or `⊤` if none exists. -/
noncomputable def homotopicDistanceCount (f : ι → C(X, Y)) (A : Set X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (HigherHomotopicCover f A n)), (n : ℕ∞)

/-- Definitional unfolding of `homotopicDistanceCount f A`. -/
theorem homotopicDistanceCount_def (f : ι → C(X, Y)) (A : Set X) :
    homotopicDistanceCount f A =
      ⨅ (n : ℕ) (_ : Nonempty (HigherHomotopicCover f A n)), (n : ℕ∞) := rfl

/-- Any `HigherHomotopicCover f A n` bounds `homotopicDistanceCount f A` by `n`. -/
theorem HigherHomotopicCover.homotopicDistanceCount_le {f : ι → C(X, Y)} {A : Set X} {n : ℕ}
    (c : HigherHomotopicCover f A n) : homotopicDistanceCount f A ≤ n := iInf₂_le n ⟨c⟩

/-- Every finite `homotopicDistanceCount f A = n` is attained by a `HigherHomotopicCover f A n`. -/
theorem nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq {f : ι → C(X, Y)} {A : Set X}
    {n : ℕ} (h : homotopicDistanceCount f A = n) : Nonempty (HigherHomotopicCover f A n) := by
  rw [homotopicDistanceCount, iInf_subtype'] at h
  cases isEmpty_or_nonempty {k : ℕ // Nonempty (HigherHomotopicCover f A k)} with
  | inl _ => simp at h
  | inr _ =>
    obtain ⟨⟨k, hk⟩, hk'⟩ :=
      ENat.exists_eq_iInf fun k : {k // Nonempty (HigherHomotopicCover f A k)} ↦ (k.val : ℕ∞)
    rwa [← Nat.cast_inj.mp (hk'.trans h)]

/-- `homotopicDistanceCount f A ≤ n` holds if and only if `A` admits a higher homotopic cover of
size `n`. -/
theorem nonempty_higherHomotopicCover_iff {f : ι → C(X, Y)} {A : Set X} {n : ℕ} :
    Nonempty (HigherHomotopicCover f A n) ↔ homotopicDistanceCount f A ≤ n := by
  refine ⟨fun ⟨c⟩ ↦ c.homotopicDistanceCount_le, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (h.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨c⟩ := nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq hm.symm
  exact ⟨c.pad (by exact_mod_cast hm ▸ h)⟩

/-- `homotopicDistanceCount f A ≤ n` holds if and only if `A` admits a higher homotopic cover of
size at most `n`. -/
theorem homotopicDistanceCount_le_iff {f : ι → C(X, Y)} {A : Set X} {n : ℕ} :
    homotopicDistanceCount f A ≤ n ↔ ∃ m ≤ n, Nonempty (HigherHomotopicCover f A m) :=
  ⟨fun h ↦ ⟨n, le_rfl, nonempty_higherHomotopicCover_iff.mpr h⟩,
    fun ⟨_, hm, ⟨c⟩⟩ ↦ c.homotopicDistanceCount_le.trans (by exact_mod_cast hm)⟩

/-- The unnormalized higher homotopic distance count of the empty set is `0`. -/
@[simp, grind =] theorem homotopicDistanceCount_empty (f : ι → C(X, Y)) :
    homotopicDistanceCount f ∅ = 0 := by
  simpa using (HigherHomotopicCover.empty f).homotopicDistanceCount_le

/-- `homotopicDistanceCount f A = 0` holds if and only if `A = ∅`. -/
@[simp, grind =] theorem homotopicDistanceCount_eq_zero_iff {f : ι → C(X, Y)} {A : Set X} :
    homotopicDistanceCount f A = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ HigherHomotopicCover.nonempty_zero_iff (f := f).mp ?_,
    fun h ↦ h ▸ homotopicDistanceCount_empty f⟩
  exact nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq
    (f := f) (n := 0) (by simpa using h)

/-- `homotopicDistanceCount f A` is strictly positive if and only if `A` is nonempty. -/
theorem homotopicDistanceCount_pos_iff {f : ι → C(X, Y)} {A : Set X} :
    0 < homotopicDistanceCount f A ↔ A.Nonempty := by
  rw [pos_iff_ne_zero, Ne, homotopicDistanceCount_eq_zero_iff, ← ne_empty_iff_nonempty]

/-- `homotopicDistanceCount f A = ⊤` holds if and only if `A` admits no finite higher homotopic
cover. -/
theorem homotopicDistanceCount_eq_top_iff {f : ι → C(X, Y)} {A : Set X} :
    homotopicDistanceCount f A = ⊤ ↔ ∀ n : ℕ, IsEmpty (HigherHomotopicCover f A n) := by
  refine ⟨fun h n ↦ ⟨fun c ↦ ?_⟩, fun h ↦ ?_⟩
  · have hle := c.homotopicDistanceCount_le
    rw [h] at hle
    exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top n)
  · rw [homotopicDistanceCount]
    simp [not_nonempty_iff.mpr (h _)]

/-- Monotonicity of `homotopicDistanceCount` in the subset `A ⊆ X`. -/
theorem homotopicDistanceCount_mono {f : ι → C(X, Y)} {A₁ A₂ : Set X} (h : A₁ ⊆ A₂) :
    homotopicDistanceCount f A₁ ≤ homotopicDistanceCount f A₂ :=
  le_iInf₂ fun _ ⟨c⟩ ↦ (c.mono h).homotopicDistanceCount_le

/-- Finite union subadditivity of `homotopicDistanceCount`. -/
theorem homotopicDistanceCount_union_le (f : ι → C(X, Y)) (A₁ A₂ : Set X) :
    homotopicDistanceCount f (A₁ ∪ A₂) ≤
      homotopicDistanceCount f A₁ + homotopicDistanceCount f A₂ := by
  cases ha : homotopicDistanceCount f A₁ with
  | top => simp
  | coe m =>
    cases hb : homotopicDistanceCount f A₂ with
    | top => simp
    | coe n =>
      obtain ⟨c₁⟩ := nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq ha
      obtain ⟨c₂⟩ := nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq hb
      simpa using (c₁.append c₂).homotopicDistanceCount_le

/-- For a subsingleton index type `ι`, `homotopicDistanceCount f A ≤ 1`. -/
theorem homotopicDistanceCount_le_one_of_subsingleton [Subsingleton ι] (f : ι → C(X, Y))
    (A : Set X) : homotopicDistanceCount f A ≤ 1 := by
  simpa using (HigherHomotopicCover.ofSubsingletonIndex f A).homotopicDistanceCount_le

/-- For a subsingleton index type `ι` and nonempty `A`, `homotopicDistanceCount f A = 1`. -/
theorem homotopicDistanceCount_eq_one_of_subsingleton [Subsingleton ι] (f : ι → C(X, Y))
    {A : Set X} (hA : A.Nonempty) : homotopicDistanceCount f A = 1 :=
  le_antisymm (homotopicDistanceCount_le_one_of_subsingleton f A)
    (Order.one_le_iff_pos.mpr (homotopicDistanceCount_pos_iff.mpr hA))

/-- `homotopicDistanceCount f A ≤ 1` holds if and only if `A` is contained in an open set `U` on
which all maps `f i` are pairwise homotopic. -/
theorem homotopicDistanceCount_le_one_iff {f : ι → C(X, Y)} {A : Set X} :
    homotopicDistanceCount f A ≤ 1 ↔
      ∃ U : Opens X, A ⊆ U ∧ ∀ i₁ i₂ : ι,
        ((f i₁).comp (subtypeVal (U : Set X))).Homotopic
          ((f i₂).comp (subtypeVal (U : Set X))) := by
  have h1 : ((1 : ℕ) : ℕ∞) = 1 := rfl
  rw [← h1, ← nonempty_higherHomotopicCover_iff]
  refine ⟨fun ⟨c⟩ ↦ ⟨c.opens 0, ?_, c.pairwise_homotopic 0⟩,
    fun ⟨U, hA, hU⟩ ↦ ⟨HigherHomotopicCover.single U hA hU⟩⟩
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (c.subset_iUnion hx)
  simpa only [Fin.eq_zero j] using hj

/-- On `univ`, `homotopicDistanceCount f univ ≤ 1` holds if and only if all maps `f i` are
globally pairwise homotopic. -/
theorem homotopicDistanceCount_univ_le_one_iff {f : ι → C(X, Y)} :
    homotopicDistanceCount f univ ≤ 1 ↔ ∀ i₁ i₂ : ι, (f i₁).Homotopic (f i₂) := by
  rw [homotopicDistanceCount_le_one_iff]
  refine ⟨fun ⟨U, hU, hhom⟩ i₁ i₂ ↦ ?_, fun hhom ↦ ⟨⊤, subset_univ _, fun i₁ i₂ ↦
    (hhom i₁ i₂).comp (Homotopic.refl _)⟩⟩
  let toU : C(X, U) := ⟨fun x ↦ ⟨x, hU (mem_univ x)⟩, continuous_id.subtype_mk _⟩
  have hid : (subtypeVal (U : Set X)).comp toU = ContinuousMap.id X := by ext; rfl
  have h1 : ((f i₁).comp (subtypeVal (U : Set X))).comp toU = f i₁ := by
    rw [ContinuousMap.comp_assoc, hid, ContinuousMap.comp_id]
  have h2 : ((f i₂).comp (subtypeVal (U : Set X))).comp toU = f i₂ := by
    rw [ContinuousMap.comp_assoc, hid, ContinuousMap.comp_id]
  rw [← h1, ← h2]
  exact (hhom i₁ i₂).comp (Homotopic.refl toU)

/-- Normalized higher homotopic distance `D(f) := D_0(f, univ) - 1 ∈ ℕ∞`. -/
noncomputable def homotopicDistance (f : ι → C(X, Y)) : ℕ∞ :=
  homotopicDistanceCount f univ - 1

/-- Definitional unfolding of `homotopicDistance f`. -/
theorem homotopicDistance_def (f : ι → C(X, Y)) :
    homotopicDistance f = homotopicDistanceCount f univ - 1 := rfl

/-- On a nonempty domain `X`, `homotopicDistanceCount f univ = homotopicDistance f + 1`. -/
theorem homotopicDistance_univ_eq_add_one [Nonempty X] (f : ι → C(X, Y)) :
    homotopicDistanceCount f univ = homotopicDistance f + 1 := by
  have hpos : 1 ≤ homotopicDistanceCount f univ :=
    Order.one_le_iff_pos.mpr (homotopicDistanceCount_pos_iff.mpr univ_nonempty)
  exact (tsub_add_cancel_of_le hpos).symm

/-- On an empty domain `X`, normalized homotopic distance vanishes: `homotopicDistance f = 0`. -/
@[simp, grind =] theorem homotopicDistance_of_isEmpty [IsEmpty X] (f : ι → C(X, Y)) :
    homotopicDistance f = 0 := by
  rw [homotopicDistance_def, (univ : Set X).eq_empty_of_isEmpty, homotopicDistanceCount_empty,
    zero_tsub]

/-- Inequality characterization of normalized `homotopicDistance f ≤ n`. -/
theorem homotopicDistance_le_iff {f : ι → C(X, Y)} {n : ℕ∞} :
    homotopicDistance f ≤ n ↔ homotopicDistanceCount f univ ≤ n + 1 := tsub_le_iff_right

/-- Normalized `homotopicDistance f = ⊤` holds if and only if
`homotopicDistanceCount f univ = ⊤`. -/
@[simp, grind =] theorem homotopicDistance_eq_top_iff {f : ι → C(X, Y)} :
    homotopicDistance f = ⊤ ↔ homotopicDistanceCount f univ = ⊤ := by simp [homotopicDistance_def]

/-- `homotopicDistance f = 0` holds if and only if all maps `f i` are pairwise homotopic. -/
@[simp, grind =] theorem homotopicDistance_eq_zero_iff {f : ι → C(X, Y)} :
    homotopicDistance f = 0 ↔ ∀ i₁ i₂ : ι, (f i₁).Homotopic (f i₂) := by
  rw [← nonpos_iff_eq_zero, homotopicDistance_le_iff, zero_add,
    homotopicDistanceCount_univ_le_one_iff]

/-- For a subsingleton index type `ι`, the normalized homotopic distance vanishes. -/
@[simp, grind =] theorem homotopicDistance_eq_zero_of_subsingleton [Subsingleton ι]
    (f : ι → C(X, Y)) : homotopicDistance f = 0 :=
  homotopicDistance_eq_zero_iff.mpr fun i₁ i₂ ↦ by rw [Subsingleton.elim i₁ i₂]
end HomotopicDistanceDefs

/-! ### 2. Binary Homotopic Distance Shorthand -/

section BinaryHomotopicDistance
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unnormalized binary homotopic distance count `D_0(f, g; A) ∈ ℕ∞` of a pair `f, g : C(X, Y)` on
`A ⊆ X`. -/
noncomputable def binaryHomotopicDistanceCount (f g : C(X, Y)) (A : Set X) : ℕ∞ :=
  homotopicDistanceCount (fun b : Bool ↦ cond b g f) A

/-- Definitional unfolding of `binaryHomotopicDistanceCount f g A`. -/
theorem binaryHomotopicDistanceCount_def (f g : C(X, Y)) (A : Set X) :
    binaryHomotopicDistanceCount f g A = homotopicDistanceCount (fun b : Bool ↦ cond b g f) A :=
  rfl

/-- Normalized binary homotopic distance `D(f, g) := D_0(f, g; univ) - 1 ∈ ℕ∞`. -/
noncomputable def binaryHomotopicDistance (f g : C(X, Y)) : ℕ∞ :=
  binaryHomotopicDistanceCount f g univ - 1

/-- Definitional unfolding of `binaryHomotopicDistance f g`. -/
theorem binaryHomotopicDistance_def (f g : C(X, Y)) :
    binaryHomotopicDistance f g = binaryHomotopicDistanceCount f g univ - 1 := rfl

/-- On a nonempty domain `X`,
`binaryHomotopicDistanceCount f g univ = binaryHomotopicDistance f g + 1`. -/
theorem binaryHomotopicDistance_univ_eq_add_one [Nonempty X] (f g : C(X, Y)) :
    binaryHomotopicDistanceCount f g univ = binaryHomotopicDistance f g + 1 :=
  homotopicDistance_univ_eq_add_one (fun b : Bool ↦ cond b g f)

/-- On an empty domain `X`, `binaryHomotopicDistance f g = 0`. -/
@[simp, grind =] theorem binaryHomotopicDistance_of_isEmpty [IsEmpty X] (f g : C(X, Y)) :
    binaryHomotopicDistance f g = 0 :=
  homotopicDistance_of_isEmpty (fun b : Bool ↦ cond b g f)

/-- Symmetry of unnormalized `binaryHomotopicDistanceCount` in `f` and `g`. -/
theorem binaryHomotopicDistanceCount_symm (f g : C(X, Y)) (A : Set X) :
    binaryHomotopicDistanceCount f g A = binaryHomotopicDistanceCount g f A := by
  have h1 : (fun b : Bool ↦ cond b g f) = (fun b : Bool ↦ cond b f g) ∘ Bool.not := by
    funext b; cases b <;> rfl
  have h2 : (fun b : Bool ↦ cond b f g) = (fun b : Bool ↦ cond b g f) ∘ Bool.not := by
    funext b; cases b <;> rfl
  refine le_antisymm ?_ ?_
  · rw [binaryHomotopicDistanceCount_def, h1]
    exact le_iInf₂ fun n ⟨c⟩ ↦ (c.reparamIndex Bool.not).homotopicDistanceCount_le
  · rw [binaryHomotopicDistanceCount_def, h2]
    exact le_iInf₂ fun n ⟨c⟩ ↦ (c.reparamIndex Bool.not).homotopicDistanceCount_le

/-- Symmetry of normalized `binaryHomotopicDistance` in `f` and `g`. -/
theorem binaryHomotopicDistance_symm (f g : C(X, Y)) :
    binaryHomotopicDistance f g = binaryHomotopicDistance g f := by
  rw [binaryHomotopicDistance_def, binaryHomotopicDistance_def,
    binaryHomotopicDistanceCount_symm]

/-- On a nonempty domain `X`, `binaryHomotopicDistanceCount f f univ = 1`. -/
@[simp, grind =] theorem binaryHomotopicDistanceCount_self [Nonempty X] (f : C(X, Y)) :
    binaryHomotopicDistanceCount f f univ = 1 := by
  have hconst : (fun b : Bool ↦ cond b f f) = fun _ : Bool ↦ f := by
    funext b; cases b <;> rfl
  rw [binaryHomotopicDistanceCount_def, hconst]
  exact le_antisymm
    (homotopicDistanceCount_univ_le_one_iff.mpr fun _ _ ↦ Homotopic.refl f)
    (Order.one_le_iff_pos.mpr (homotopicDistanceCount_pos_iff.mpr univ_nonempty))

/-- The normalized binary homotopic distance of a map to itself vanishes:
`binaryHomotopicDistance f f = 0`. -/
@[simp, grind =] theorem binaryHomotopicDistance_self (f : C(X, Y)) :
    binaryHomotopicDistance f f = 0 := by
  rw [binaryHomotopicDistance_def, binaryHomotopicDistanceCount_def,
    ← homotopicDistance_def, homotopicDistance_eq_zero_iff]
  intro b₁ b₂
  cases b₁ <;> cases b₂ <;> exact Homotopic.refl f

/-- On a nonempty domain `X`, `binaryHomotopicDistanceCount f g univ = 1` holds if and only if
`f` and `g` are homotopic. -/
theorem binaryHomotopicDistanceCount_eq_one_iff_homotopic [Nonempty X] (f g : C(X, Y)) :
    binaryHomotopicDistanceCount f g univ = 1 ↔ f.Homotopic g := by
  rw [binaryHomotopicDistanceCount_def]
  refine ⟨fun h ↦ (homotopicDistanceCount_univ_le_one_iff.mp h.le) false true, fun h ↦ ?_⟩
  refine le_antisymm (homotopicDistanceCount_univ_le_one_iff.mpr fun b₁ b₂ ↦ ?_)
    (Order.one_le_iff_pos.mpr (homotopicDistanceCount_pos_iff.mpr univ_nonempty))
  cases b₁ <;> cases b₂
  · exact Homotopic.refl f
  · exact h
  · exact h.symm
  · exact Homotopic.refl g

/-- Normalized `binaryHomotopicDistance f g = 0` holds if and only if `f` and `g` are homotopic. -/
@[simp, grind =] theorem binaryHomotopicDistance_eq_zero_iff_homotopic (f g : C(X, Y)) :
    binaryHomotopicDistance f g = 0 ↔ f.Homotopic g := by
  rw [binaryHomotopicDistance_def, binaryHomotopicDistanceCount_def, ← homotopicDistance_def,
    homotopicDistance_eq_zero_iff]
  refine ⟨fun h ↦ h false true, fun h b₁ b₂ ↦ ?_⟩
  cases b₁ <;> cases b₂
  · exact Homotopic.refl f
  · exact h
  · exact h.symm
  · exact Homotopic.refl g

/-- Homotopy invariance of `binaryHomotopicDistanceCount` in both arguments. -/
theorem binaryHomotopicDistanceCount_congr {f f' g g' : C(X, Y)} (hf : f.Homotopic f')
    (hg : g.Homotopic g') (A : Set X) :
    binaryHomotopicDistanceCount f g A = binaryHomotopicDistanceCount f' g' A := by
  have hhom : ∀ b : Bool, (cond b g f).Homotopic (cond b g' f') := by
    intro b; cases b <;> assumption
  refine le_antisymm
    (le_iInf₂ fun n ⟨c⟩ ↦
      (HigherHomotopicCover.congrHomotopic (f := fun b : Bool ↦ cond b g' f') c
        fun b ↦ (hhom b).symm).homotopicDistanceCount_le)
    (le_iInf₂ fun n ⟨c⟩ ↦
      (HigherHomotopicCover.congrHomotopic (f := fun b : Bool ↦ cond b g f) c
        hhom).homotopicDistanceCount_le)

/-- Homotopy invariance of normalized `binaryHomotopicDistance` in both arguments. -/
theorem binaryHomotopicDistance_congr {f f' g g' : C(X, Y)} (hf : f.Homotopic f')
    (hg : g.Homotopic g') : binaryHomotopicDistance f g = binaryHomotopicDistance f' g' := by
  rw [binaryHomotopicDistance_def, binaryHomotopicDistance_def,
    binaryHomotopicDistanceCount_congr hf hg univ]
end BinaryHomotopicDistance

/-! ### 3. Pullback Fibrations and Sectional Category Characterizations -/

section PullbackCharacterization
universe w u v z

/-- The binary path-pullback space `{(x, γ) ∈ X × C(I, Y) | γ 0 = f x ∧ γ 1 = g x}` of two
continuous maps `f, g : C(X, Y)`. -/
abbrev BinaryPathPullback {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) : Type (max u v) :=
  {p : X × C(I, Y) // p.2 0 = f p.1 ∧ p.2 1 = g p.1}

namespace BinaryPathPullback
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}

/-- Extensionality for points of `BinaryPathPullback f g`. -/
@[ext] theorem ext {p q : BinaryPathPullback f g} (h₁ : p.val.1 = q.val.1) (h₂ : p.val.2 =
    q.val.2) :
    p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

variable (f g)

/-- Canonical projection `BinaryPathPullback f g → X` sending `(x, γ) ↦ x`. -/
def proj : C(BinaryPathPullback f g, X) :=
  ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtypeVal⟩

/-- Evaluation of `BinaryPathPullback.proj f g`. -/
@[simp, grind =] theorem proj_apply (p : BinaryPathPullback f g) : proj f g p = p.val.1 := rfl

private def homeomorphEndpointPullback :
    BinaryPathPullback f g ≃ₜ
      {q : X × C(I, Y) // (f.prodMk g) q.1 = freePathEndpoints Y q.2} where
  toFun p := ⟨p.val, Prod.ext p.property.1.symm p.property.2.symm⟩
  invFun q := ⟨q.val, (congrArg Prod.fst q.property).symm, (congrArg Prod.snd q.property).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- **Macías-Virgós--Mosquera-Lois fibration theorem**: the projection
`BinaryPathPullback.proj f g : BinaryPathPullback f g → X` is a Hurewicz fibration for every pair
of continuous maps `f, g : C(X, Y)`. -/
theorem isHurewiczFibration_proj : IsHurewiczFibration.{w} (proj f g) := by
  have hpb := (isHurewiczFibration_freePathEndpoints.{w} Y).pullback (f.prodMk g)
  have hcomp := hpb.comp_homeomorph (homeomorphEndpointPullback f g)
  have hfun : ⇑(proj f g) =
      (fun q : {q : X × C(I, Y) // (f.prodMk g) q.1 = freePathEndpoints Y q.2} ↦ q.val.1) ∘
        ⇑(homeomorphEndpointPullback f g) := funext fun _ ↦ rfl
  rwa [← hfun] at hcomp
end BinaryPathPullback

section BinaryCharacterization
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `U : Set X` admits a homotopy section of `BinaryPathPullback.proj f g` if and only if
`f` and `g` are homotopic on `U`. -/
theorem hasHomotopySectionOn_binaryPathPullback_iff (f g : C(X, Y)) (U : Set X) :
    (BinaryPathPullback.proj f g).HasHomotopySectionOn U ↔
      ((f.comp (subtypeVal U)).Homotopic (g.comp (subtypeVal U))) := by
  rw [(BinaryPathPullback.isHurewiczFibration_proj.{u} f g).hasHomotopySectionOn_iff U]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨{
    toFun := fun q : I × U ↦ (s q.2).val.2 q.1
    continuous_toFun :=
      continuous_eval.comp
        (((continuous_snd.comp continuous_subtypeVal).comp
          (s.continuous.comp continuous_snd)).prodMk continuous_fst)
    map_zero_left := fun u ↦ by
      rw [(s u).property.1]
      exact congrArg f (ContinuousMap.congr_fun hs u)
    map_one_left := fun u ↦ by
      rw [(s u).property.2]
      exact congrArg g (ContinuousMap.congr_fun hs u) }⟩, fun ⟨H⟩ ↦ ?_⟩
  let s : C(U, BinaryPathPullback f g) :=
    ⟨fun u ↦ ⟨(u.val, (H.toContinuousMap.comp ContinuousMap.prodSwap).curry u),
      H.apply_zero u, H.apply_one u⟩,
      (continuous_subtypeVal.prodMk
        (H.toContinuousMap.comp ContinuousMap.prodSwap).curry.continuous).subtype_mk _⟩
  exact ⟨s, ContinuousMap.ext fun _ ↦ rfl⟩

/-- **Sectional category characterization of binary homotopic distance**: for every pair of
continuous maps `f, g : C(X, Y)` and subset `A ⊆ X`,
`binaryHomotopicDistanceCount f g A = sectionalCategoryCount (BinaryPathPullback.proj f g) A`. -/
theorem binaryHomotopicDistanceCount_eq_sectionalCategoryCount (f g : C(X, Y)) (A : Set X) :
    binaryHomotopicDistanceCount f g A =
      sectionalCategoryCount (BinaryPathPullback.proj f g) A := by
  refine le_antisymm (le_iInf₂ fun n ⟨c⟩ ↦ ?_) (le_iInf₂ fun n ⟨c⟩ ↦ ?_)
  · refine HigherHomotopicCover.homotopicDistanceCount_le
      { opens := c.opens
        subset_iUnion := c.subset_iUnion
        pairwise_homotopic := fun j b₁ b₂ ↦ ?_ }
    have hfg := (hasHomotopySectionOn_binaryPathPullback_iff f g (c.opens j : Set X)).mp
      (c.hasHomotopySection j)
    cases b₁ <;> cases b₂
    · exact Homotopic.refl _
    · exact hfg
    · exact hfg.symm
    · exact Homotopic.refl _
  · refine SectionalCover.sectionalCategoryCount_le
      { opens := c.opens
        subset_iUnion := c.subset_iUnion
        hasHomotopySection := fun j ↦
          (hasHomotopySectionOn_binaryPathPullback_iff f g (c.opens j : Set X)).mpr
            (c.pairwise_homotopic j false true) }

/-- Normalized sectional category characterization of binary homotopic distance:
`binaryHomotopicDistance f g = sectionalCategory (BinaryPathPullback.proj f g)`. -/
theorem binaryHomotopicDistance_eq_sectionalCategory (f g : C(X, Y)) :
    binaryHomotopicDistance f g = sectionalCategory (BinaryPathPullback.proj f g) := by
  rw [binaryHomotopicDistance_def, sectionalCategory_def,
    binaryHomotopicDistanceCount_eq_sectionalCategoryCount]
end BinaryCharacterization

/-- The *multi-path space* `P_ι(Y) := {β : ι → C(I, Y) | ∀ i j, β i 0 = β j 0}` of `ι`-indexed
families of paths in `Y` sharing a common initial point. -/
abbrev MultiPathSpace (Y : Type v) [TopologicalSpace Y] (ι : Type z) : Type (max v z) :=
  {β : ι → C(I, Y) // ∀ i j, β i 0 = β j 0}

/-- Extensionality for points of `MultiPathSpace Y ι`. -/
@[ext] theorem MultiPathSpace.ext {Y : Type v} [TopologicalSpace Y] {ι : Type z}
    {β₁ β₂ : MultiPathSpace Y ι} (h : ∀ i, β₁.val i = β₂.val i) : β₁ = β₂ :=
  Subtype.ext (funext h)

variable (Y : Type v) [TopologicalSpace Y] (ι : Type z) in
/-- Terminal endpoint evaluation `multiPathEndpoints Y ι : MultiPathSpace Y ι → (ι → Y)` sending
`β ↦ fun i ↦ β.1 i 1`. -/
def multiPathEndpoints : C(MultiPathSpace Y ι, ι → Y) where
  toFun β i := β.val i 1
  continuous_toFun :=
    continuous_pi fun i ↦ (continuous_eval_const 1).comp ((continuous_apply i).comp
      continuous_subtypeVal)

/-- Evaluation of `multiPathEndpoints Y ι β`. -/
@[simp, grind =] theorem multiPathEndpoints_apply {Y : Type v} [TopologicalSpace Y] {ι : Type z}
    (β : MultiPathSpace Y ι) : multiPathEndpoints Y ι β = fun i ↦ β.val i 1 := rfl

private def diagIdProdMap (Y : Type v) [TopologicalSpace Y] (ι : Type z) :
    C(Y × (ι → Y), (ι → Y) × (ι → Y)) :=
  (⟨fun y _ ↦ y, continuous_pi fun _ ↦ continuous_id⟩ : C(Y, ι → Y)).comp ContinuousMap.fst
    |>.prodMk ContinuousMap.snd

private def multiPathSpaceHomeomorphPullback (Y : Type v) [TopologicalSpace Y] (ι : Type z)
    (i₀ : ι) :
    MultiPathSpace Y ι ≃ₜ
      {q : (Y × (ι → Y)) × C(I, ι → Y) //
        diagIdProdMap Y ι q.1 = freePathEndpoints (ι → Y) q.2} where
  toFun β :=
    ⟨((β.val i₀ 0, fun i ↦ β.val i 1),
      ⟨fun t i ↦ β.val i t, continuous_pi fun i ↦ (β.val i).continuous⟩),
      Prod.ext (funext fun i ↦ (β.property i i₀).symm) rfl⟩
  invFun q :=
    ⟨fun i ↦ (ContinuousMap.eval i).comp q.val.2, fun i j ↦ by
      have hi : q.val.1.1 = q.val.2 0 i := congrFun (congrArg Prod.fst q.property) i
      have hj : q.val.1.1 = q.val.2 0 j := congrFun (congrArg Prod.fst q.property) j
      exact hi.symm.trans hj⟩
  left_inv β := MultiPathSpace.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ ?_) (ContinuousMap.ext fun _ ↦ funext fun _ ↦ rfl)
    · exact (congrFun (congrArg Prod.fst q.property) i₀).symm
    · funext i
      exact (congrFun (congrArg Prod.snd q.property) i).symm
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact ((continuous_eval_const 0).comp
        ((continuous_apply i₀).comp continuous_subtypeVal)).prodMk
        (continuous_pi fun i ↦ (continuous_eval_const 1).comp
          ((continuous_apply i).comp continuous_subtypeVal))
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun p : MultiPathSpace Y ι × I ↦ fun i : ι ↦ p.1.val i p.2
      refine continuous_pi fun i ↦ ?_
      exact continuous_eval.comp (((continuous_apply i).comp
        (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_postcomp (ContinuousMap.eval i)).comp
      (continuous_snd.comp continuous_subtypeVal)

variable (Y : Type v) [TopologicalSpace Y] (ι : Type z) in
/-- **Multi-path endpoint Hurewicz fibration**:
`multiPathEndpoints Y ι : MultiPathSpace Y ι → (ι → Y)` is a Hurewicz fibration for every space
`Y` and index type `ι`. -/
theorem isHurewiczFibration_multiPathEndpoints :
    IsHurewiczFibration.{w} (multiPathEndpoints Y ι) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact isHurewiczFibration_of_subsingleton
  · have hfree := isHurewiczFibration_freePathEndpoints.{w} (ι → Y)
    have hpb := hfree.pullback (diagIdProdMap Y ι)
    have hsnd : IsHurewiczFibration.{w} (Prod.snd : Y × (ι → Y) → (ι → Y)) :=
      (isHurewiczFibration_fst.{w} Y).comp_homeomorph (Homeomorph.prodComm Y (ι → Y))
    have hcomp := (hsnd.comp hpb).comp_homeomorph (multiPathSpaceHomeomorphPullback Y ι i₀)
    have hfun : ⇑(multiPathEndpoints Y ι) =
        (Prod.snd ∘ fun q : {q : (Y × (ι → Y)) × C(I, ι → Y) //
          diagIdProdMap Y ι q.1 = freePathEndpoints (ι → Y) q.2} ↦ q.val.1) ∘
          ⇑(multiPathSpaceHomeomorphPullback Y ι i₀) := funext fun _ ↦ rfl
    rwa [← hfun] at hcomp

/-- The higher path-pullback space `{(x, β) ∈ X × MultiPathSpace Y ι | ∀ i, β.1 i 1 = f i x}` of a
family `f : ι → C(X, Y)`. -/
abbrev MultiPathPullback {ι : Type z} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : ι → C(X, Y)) : Type (max u v z) :=
  {p : X × MultiPathSpace Y ι // ∀ i, p.2.val i 1 = f i p.1}

namespace MultiPathPullback
variable {ι : Type z} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {f : ι → C(X, Y)}

/-- Extensionality for points of `MultiPathPullback f`. -/
@[ext] theorem ext {p q : MultiPathPullback f} (h₁ : p.val.1 = q.val.1) (h₂ : p.val.2 = q.val.2) :
    p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

variable (f)

/-- Canonical projection `MultiPathPullback f → X` sending `(x, β) ↦ x`. -/
def proj : C(MultiPathPullback f, X) :=
  ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtypeVal⟩

/-- Evaluation of `MultiPathPullback.proj f`. -/
@[simp, grind =] theorem proj_apply (p : MultiPathPullback f) : proj f p = p.val.1 := rfl

private def tupleMap : C(X, ι → Y) :=
  ⟨fun x i ↦ f i x, continuous_pi fun i ↦ (f i).continuous⟩

private def homeomorphEndpointPullback :
    MultiPathPullback f ≃ₜ
      {q : X × MultiPathSpace Y ι // tupleMap f q.1 = multiPathEndpoints Y ι q.2} where
  toFun p := ⟨p.val, funext fun i ↦ (p.property i).symm⟩
  invFun q := ⟨q.val, fun i ↦ (congrFun q.property i).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- **Higher pullback Hurewicz fibration**: `MultiPathPullback.proj f : MultiPathPullback f → X` is
a Hurewicz fibration for every family `f : ι → C(X, Y)`. -/
theorem isHurewiczFibration_proj : IsHurewiczFibration.{w} (proj f) := by
  have hpb := (isHurewiczFibration_multiPathEndpoints.{w} Y ι).pullback (tupleMap f)
  have hcomp := hpb.comp_homeomorph (homeomorphEndpointPullback f)
  have hfun : ⇑(proj f) =
      (fun q : {q : X × MultiPathSpace Y ι // tupleMap f q.1 = multiPathEndpoints Y ι q.2} ↦
        q.val.1) ∘ ⇑(homeomorphEndpointPullback f) := funext fun _ ↦ rfl
  rwa [← hfun] at hcomp
end MultiPathPullback

section HigherCharacterization
variable {ι : Type z} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `U : Set X` admits a homotopy section of `MultiPathPullback.proj f` if and only if
all maps `f i` are pairwise homotopic on `U`. -/
theorem hasHomotopySectionOn_multiPathPullback_iff (f : ι → C(X, Y)) (U : Set X) :
    (MultiPathPullback.proj f).HasHomotopySectionOn U ↔
      ∀ i₁ i₂ : ι,
        ((f i₁).comp (subtypeVal U)).Homotopic ((f i₂).comp (subtypeVal U)) := by
  rw [(MultiPathPullback.isHurewiczFibration_proj.{u} f).hasHomotopySectionOn_iff U]
  refine ⟨fun ⟨s, hs⟩ i₁ i₂ ↦ ?_, fun hhom ↦ ?_⟩
  · let g₀ : C(U, Y) :=
      ⟨fun u ↦ (s u).val.2.val i₁ 0,
        (continuous_eval_const 0).comp
          ((continuous_apply i₁).comp
            (continuous_subtypeVal.comp (continuous_snd.comp
              (continuous_subtypeVal.comp s.continuous))))⟩
    have h1 : g₀.Homotopic ((f i₁).comp (subtypeVal U)) := ⟨{
      toFun := fun q : I × U ↦ (s q.2).val.2.val i₁ q.1
      continuous_toFun :=
        continuous_eval.comp (((continuous_apply i₁).comp
          (continuous_subtypeVal.comp (continuous_snd.comp
            (continuous_subtypeVal.comp (s.continuous.comp continuous_snd))))).prodMk
          continuous_fst)
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun u ↦ by
        rw [(s u).property i₁]
        exact congrArg (f i₁) (ContinuousMap.congr_fun hs u) }⟩
    have h2 : g₀.Homotopic ((f i₂).comp (subtypeVal U)) := ⟨{
      toFun := fun q : I × U ↦ (s q.2).val.2.val i₂ q.1
      continuous_toFun :=
        continuous_eval.comp (((continuous_apply i₂).comp
          (continuous_subtypeVal.comp (continuous_snd.comp
            (continuous_subtypeVal.comp (s.continuous.comp continuous_snd))))).prodMk
          continuous_fst)
      map_zero_left := fun u ↦ ((s u).val.2.property i₁ i₂).symm
      map_one_left := fun u ↦ by
        rw [(s u).property i₂]
        exact congrArg (f i₂) (ContinuousMap.congr_fun hs u) }⟩
    exact h1.symm.trans h2
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · let s : C(U, MultiPathPullback f) :=
        ⟨fun u ↦ ⟨(u.val, ⟨fun i ↦ IsEmpty.elim hι i, fun i ↦ IsEmpty.elim hι i⟩),
          fun i ↦ IsEmpty.elim hι i⟩,
          (continuous_subtypeVal.prodMk
            ((continuous_pi fun i ↦ IsEmpty.elim hι i).subtype_mk _)).subtype_mk _⟩
      exact ⟨s, ContinuousMap.ext fun _ ↦ rfl⟩
    · let H : ∀ i : ι, ((f i₀).comp (subtypeVal U)).Homotopy ((f i).comp (subtypeVal U)) :=
        fun i ↦ Classical.choice (hhom i₀ i)
      let s : C(U, MultiPathPullback f) :=
        ⟨fun u ↦
          ⟨(u.val, ⟨fun i ↦ ((H i).toContinuousMap.comp ContinuousMap.prodSwap).curry u,
            fun i j ↦ ((H i).apply_zero u).trans ((H j).apply_zero u).symm⟩),
            fun i ↦ (H i).apply_one u⟩,
          (continuous_subtypeVal.prodMk
            ((continuous_pi fun i ↦
              ((H i).toContinuousMap.comp ContinuousMap.prodSwap).curry.continuous).subtype_mk
              _)).subtype_mk _⟩
      exact ⟨s, ContinuousMap.ext fun _ ↦ rfl⟩

/-- **Sectional category characterization of higher homotopic distance**: for every family
`f : ι → C(X, Y)` and subset `A ⊆ X`,
`homotopicDistanceCount f A = sectionalCategoryCount (MultiPathPullback.proj f) A`. -/
theorem homotopicDistanceCount_eq_sectionalCategoryCount (f : ι → C(X, Y)) (A : Set X) :
    homotopicDistanceCount f A = sectionalCategoryCount (MultiPathPullback.proj f) A := by
  refine le_antisymm (le_iInf₂ fun n ⟨c⟩ ↦ ?_) (le_iInf₂ fun n ⟨c⟩ ↦ ?_)
  · exact HigherHomotopicCover.homotopicDistanceCount_le
      { opens := c.opens
        subset_iUnion := c.subset_iUnion
        pairwise_homotopic := fun j ↦
          (hasHomotopySectionOn_multiPathPullback_iff f (c.opens j : Set X)).mp
            (c.hasHomotopySection j) }
  · exact SectionalCover.sectionalCategoryCount_le
      { opens := c.opens
        subset_iUnion := c.subset_iUnion
        hasHomotopySection := fun j ↦
          (hasHomotopySectionOn_multiPathPullback_iff f (c.opens j : Set X)).mpr
            (c.pairwise_homotopic j) }

/-- Normalized sectional category characterization of higher homotopic distance:
`homotopicDistance f = sectionalCategory (MultiPathPullback.proj f)`. -/
theorem homotopicDistance_eq_sectionalCategory (f : ι → C(X, Y)) :
    homotopicDistance f = sectionalCategory (MultiPathPullback.proj f) := by
  rw [homotopicDistance_def, sectionalCategory_def,
    homotopicDistanceCount_eq_sectionalCategoryCount]
end HigherCharacterization
end PullbackCharacterization

/-! ### 4. Homotopy, Composition, Reparametrization, and Subadditivity Calculus -/

section Calculus
variable {ι ι' X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y']

/-- Pointwise homotopic families have equal `homotopicDistanceCount`. -/
theorem homotopicDistanceCount_congr {f f' : ι → C(X, Y)} (h : ∀ i, (f i).Homotopic (f' i))
    (A : Set X) : homotopicDistanceCount f A = homotopicDistanceCount f' A :=
  le_antisymm
    (le_iInf₂ fun _ ⟨c⟩ ↦
      (HigherHomotopicCover.congrHomotopic (f := f') c
        fun i ↦ (h i).symm).homotopicDistanceCount_le)
    (le_iInf₂ fun _ ⟨c⟩ ↦
      (HigherHomotopicCover.congrHomotopic (f := f) c h).homotopicDistanceCount_le)

/-- Pointwise homotopic families have equal normalized `homotopicDistance`. -/
theorem homotopicDistance_congr {f f' : ι → C(X, Y)} (h : ∀ i, (f i).Homotopic (f' i)) :
    homotopicDistance f = homotopicDistance f' := by
  rw [homotopicDistance_def, homotopicDistance_def, homotopicDistanceCount_congr h univ]

/-- Precomposition inequality: `D_0(f_i ∘ k, k⁻¹(A)) ≤ D_0(f_i, A)`. -/
theorem homotopicDistanceCount_comp_right_le (f : ι → C(X, Y)) (k : C(X', X)) (A : Set X) :
    homotopicDistanceCount (fun i ↦ (f i).comp k) (k ⁻¹' A) ≤ homotopicDistanceCount f A :=
  le_iInf₂ fun _ ⟨c⟩ ↦ (c.ofCompRight k).homotopicDistanceCount_le

/-- Normalized precomposition inequality: `D(f_i ∘ k) ≤ D(f_i)`. -/
theorem homotopicDistance_comp_right_le (f : ι → C(X, Y)) (k : C(X', X)) :
    homotopicDistance (fun i ↦ (f i).comp k) ≤ homotopicDistance f := by
  have h := homotopicDistanceCount_comp_right_le f k univ
  rw [preimage_univ] at h
  exact tsub_le_tsub_right h 1

/-- Postcomposition inequality when all `g_i` are homotopic to a fixed `g₀`:
`D_0(g_i ∘ f_i, A) ≤ D_0(f_i, A)`. -/
theorem homotopicDistanceCount_comp_left_le (f : ι → C(X, Y)) {g : ι → C(Y, Y')}
    (g₀ : C(Y, Y')) (hg : ∀ i, (g i).Homotopic g₀) (A : Set X) :
    homotopicDistanceCount (fun i ↦ (g i).comp (f i)) A ≤ homotopicDistanceCount f A := by
  rw [homotopicDistanceCount_congr (fun i ↦ (hg i).comp (Homotopic.refl (f i))) A]
  exact le_iInf₂ fun _ ⟨c⟩ ↦ (c.ofCompLeft g₀).homotopicDistanceCount_le

/-- Normalized postcomposition inequality when all `g_i` are homotopic to a fixed `g₀`:
`D(g_i ∘ f_i) ≤ D(f_i)`. -/
theorem homotopicDistance_comp_left_le (f : ι → C(X, Y)) {g : ι → C(Y, Y')}
    (g₀ : C(Y, Y')) (hg : ∀ i, (g i).Homotopic g₀) :
    homotopicDistance (fun i ↦ (g i).comp (f i)) ≤ homotopicDistance f :=
  tsub_le_tsub_right (homotopicDistanceCount_comp_left_le f g₀ hg univ) 1

/-- Left-invertible postcomposition invariance: if `k' ∘ k ≃ id`, then
`D_0(k ∘ f_i, A) = D_0(f_i, A)`. -/
theorem homotopicDistanceCount_comp_left_eq_of_left_inv (f : ι → C(X, Y)) {k : C(Y, Y')}
    {k' : C(Y', Y)} (hk : (k'.comp k).Homotopic (ContinuousMap.id Y)) (A : Set X) :
    homotopicDistanceCount (fun i ↦ k.comp (f i)) A = homotopicDistanceCount f A := by
  refine le_antisymm (homotopicDistanceCount_comp_left_le f k (fun _ ↦ Homotopic.refl k) A) ?_
  have hhom : ∀ i, (f i).Homotopic (k'.comp (k.comp (f i))) := fun i ↦ by
    have h1 : ((ContinuousMap.id Y).comp (f i)).Homotopic ((k'.comp k).comp (f i)) :=
      hk.symm.comp (Homotopic.refl (f i))
    simpa [ContinuousMap.id_comp, ContinuousMap.comp_assoc] using h1
  rw [homotopicDistanceCount_congr hhom A]
  exact homotopicDistanceCount_comp_left_le (fun i ↦ k.comp (f i)) k'
    (fun _ ↦ Homotopic.refl k') A

/-- Normalized left-invertible postcomposition invariance: if `k' ∘ k ≃ id`, then
`D(k ∘ f_i) = D(f_i)`. -/
theorem homotopicDistance_comp_left_eq_of_left_inv (f : ι → C(X, Y)) {k : C(Y, Y')}
    {k' : C(Y', Y)} (hk : (k'.comp k).Homotopic (ContinuousMap.id Y)) :
    homotopicDistance (fun i ↦ k.comp (f i)) = homotopicDistance f := by
  rw [homotopicDistance_def, homotopicDistance_def,
    homotopicDistanceCount_comp_left_eq_of_left_inv f hk univ]

/-- Right-invertible precomposition invariance: if `k ∘ k' ≃ id`, then
`D_0(f_i ∘ k, univ) = D_0(f_i, univ)`. -/
theorem homotopicDistanceCount_comp_right_eq_of_right_inv (f : ι → C(X, Y)) {k : C(X', X)}
    {k' : C(X, X')} (hk : (k.comp k').Homotopic (ContinuousMap.id X)) :
    homotopicDistanceCount (fun i ↦ (f i).comp k) univ = homotopicDistanceCount f univ := by
  refine le_antisymm ?_ ?_
  · simpa using homotopicDistanceCount_comp_right_le f k univ
  · have hhom : ∀ i, (f i).Homotopic (((f i).comp k).comp k') := fun i ↦ by
      have h1 : ((f i).comp (ContinuousMap.id X)).Homotopic ((f i).comp (k.comp k')) :=
        (Homotopic.refl (f i)).comp hk.symm
      simpa [ContinuousMap.comp_id, ContinuousMap.comp_assoc] using h1
    rw [homotopicDistanceCount_congr hhom univ]
    simpa using homotopicDistanceCount_comp_right_le (fun i ↦ (f i).comp k) k' univ

/-- Normalized right-invertible precomposition invariance: if `k ∘ k' ≃ id`, then
`D(f_i ∘ k) = D(f_i)`. -/
theorem homotopicDistance_comp_right_eq_of_right_inv (f : ι → C(X, Y)) {k : C(X', X)}
    {k' : C(X, X')} (hk : (k.comp k').Homotopic (ContinuousMap.id X)) :
    homotopicDistance (fun i ↦ (f i).comp k) = homotopicDistance f := by
  rw [homotopicDistance_def, homotopicDistance_def,
    homotopicDistanceCount_comp_right_eq_of_right_inv f hk]

/-- **Diagram homotopy invariance**: given homotopy equivalences `α : Y ≃ₕ Y'` and `β : X' ≃ₕ X`
such that `α ∘ f_i ∘ β ≃ f'_i` for all `i`,
`homotopicDistanceCount f univ = homotopicDistanceCount f' univ`. -/
theorem homotopicDistanceCount_eq_of_homotopyEquiv {f : ι → C(X, Y)} {f' : ι → C(X', Y')}
    (α : Y ≃ₕ Y') (β : X' ≃ₕ X)
    (hsq : ∀ i, (α.toFun.comp ((f i).comp β.toFun)).Homotopic (f' i)) :
    homotopicDistanceCount f univ = homotopicDistanceCount f' univ := by
  rw [← homotopicDistanceCount_congr hsq univ,
    homotopicDistanceCount_comp_left_eq_of_left_inv _ α.left_inv,
    homotopicDistanceCount_comp_right_eq_of_right_inv _ β.right_inv]

/-- Normalized diagram homotopy invariance: given `α : Y ≃ₕ Y'`, `β : X' ≃ₕ X`, and
`α ∘ f_i ∘ β ≃ f'_i` for all `i`, `homotopicDistance f = homotopicDistance f'`. -/
theorem homotopicDistance_eq_of_homotopyEquiv {f : ι → C(X, Y)} {f' : ι → C(X', Y')}
    (α : Y ≃ₕ Y') (β : X' ≃ₕ X)
    (hsq : ∀ i, (α.toFun.comp ((f i).comp β.toFun)).Homotopic (f' i)) :
    homotopicDistance f = homotopicDistance f' := by
  rw [homotopicDistance_def, homotopicDistance_def,
    homotopicDistanceCount_eq_of_homotopyEquiv α β hsq]

/-- Index-reparametrization inequality: for any `τ : ι' → ι`,
`homotopicDistanceCount (f ∘ τ) A ≤ homotopicDistanceCount f A`. -/
theorem homotopicDistanceCount_reparam_le (f : ι → C(X, Y)) (τ : ι' → ι) (A : Set X) :
    homotopicDistanceCount (f ∘ τ) A ≤ homotopicDistanceCount f A :=
  le_iInf₂ fun _ ⟨c⟩ ↦ (c.reparamIndex τ).homotopicDistanceCount_le

/-- Normalized index-reparametrization inequality:
`homotopicDistance (f ∘ τ) ≤ homotopicDistance f`. -/
theorem homotopicDistance_reparam_le (f : ι → C(X, Y)) (τ : ι' → ι) :
    homotopicDistance (f ∘ τ) ≤ homotopicDistance f :=
  tsub_le_tsub_right (homotopicDistanceCount_reparam_le f τ univ) 1

/-- Monotonicity in finite tuple arity: for `l ≤ k` and `f : Fin k → C(X, Y)`,
`homotopicDistanceCount (f ∘ Fin.castLE hlk) A ≤ homotopicDistanceCount f A`. -/
theorem homotopicDistanceCount_comp_finCastLE_le {l k : ℕ} (hlk : l ≤ k)
    (f : Fin k → C(X, Y)) (A : Set X) :
    homotopicDistanceCount (f ∘ Fin.castLE hlk) A ≤ homotopicDistanceCount f A :=
  homotopicDistanceCount_reparam_le f (Fin.castLE hlk) A

/-- **Lusternik--Schnirelmann upper bound (unnormalized)**: whenever `Y` is path-connected,
`homotopicDistanceCount f A ≤ lsCategoryCount X A` for every `f : ι → C(X, Y)` and `A ⊆ X`. -/
theorem homotopicDistanceCount_le_lsCategoryCount [PathConnectedSpace Y] (f : ι → C(X, Y))
    (A : Set X) : homotopicDistanceCount f A ≤ lsCategoryCount X A := by
  cases hcat : lsCategoryCount X A with
  | top => exact le_top
  | coe n =>
  obtain ⟨c⟩ := nonempty_lsCategoricalCover_of_lsCategoryCount_eq hcat
  refine HigherHomotopicCover.homotopicDistanceCount_le
    { opens := c.opens
      subset_iUnion := c.subset_iUnion
      pairwise_homotopic := fun j i₁ i₂ ↦ ?_ }
  obtain ⟨x₀, ⟨H⟩⟩ := c.nullhomotopic j
  let γ : Path (f i₁ x₀) (f i₂ x₀) := PathConnectedSpace.somePath (f i₁ x₀) (f i₂ x₀)
  have h1 : ((f i₁).comp (subtypeVal (c.opens j : Set X))).Homotopic
      (ContinuousMap.const (c.opens j) (f i₁ x₀)) :=
    ⟨(ContinuousMap.Homotopy.refl (f i₁)).comp H⟩
  have h2 : (ContinuousMap.const (c.opens j) (f i₁ x₀)).Homotopic
      (ContinuousMap.const (c.opens j) (f i₂ x₀)) := ⟨γ.toHomotopyConst⟩
  have h3 : ((f i₂).comp (subtypeVal (c.opens j : Set X))).Homotopic
      (ContinuousMap.const (c.opens j) (f i₂ x₀)) :=
    ⟨(ContinuousMap.Homotopy.refl (f i₂)).comp H⟩
  exact (h1.trans h2).trans h3.symm

/-- **Lusternik--Schnirelmann upper bound (normalized)**: whenever `Y` is path-connected,
`homotopicDistance f ≤ normalizedLSCategory X` for every `f : ι → C(X, Y)`. -/
theorem homotopicDistance_le_normalizedLSCategory [PathConnectedSpace Y] (f : ι → C(X, Y)) :
    homotopicDistance f ≤ normalizedLSCategory X := by
  rw [homotopicDistance_def, normalizedLSCategory_def]
  exact tsub_le_tsub_right (homotopicDistanceCount_le_lsCategoryCount f univ) 1

private theorem exists_normal_bipartite_level_cover {Z : Type*} [TopologicalSpace Z]
    [NormalSpace Z] {m n : ℕ} (U : Fin m → Opens Z) (V : Fin n → Opens Z)
    (hU : univ ⊆ ⋃ i, (U i : Set Z)) (hV : univ ⊆ ⋃ j, (V j : Set Z)) :
    ∃ (W : Fin (m + n) → Opens Z)
      (P : Fin (m + n) → Type)
      (Wpiece : ∀ k : Fin (m + n), P k → Opens Z)
      (idxL : ∀ k : Fin (m + n), P k → Fin m)
      (idxR : ∀ k : Fin (m + n), P k → Fin n),
      (univ ⊆ ⋃ k, (W k : Set Z)) ∧
      (∀ k : Fin (m + n), (W k : Set Z) = ⋃ p : P k, (Wpiece k p : Set Z)) ∧
      (∀ k : Fin (m + n), Pairwise (Disjoint on fun p : P k ↦ (Wpiece k p : Set Z))) ∧
      (∀ (k : Fin (m + n)) (p : P k),
        (Wpiece k p : Set Z) ⊆ (U (idxL k p) : Set Z) ∩ (V (idxR k p) : Set Z)) := by
  classical
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · refine ⟨fun _ ↦ ⊥, fun _ ↦ Empty, fun _ p ↦ p.elim, fun _ p ↦ p.elim, fun _ p ↦ p.elim,
      fun z _ ↦ False.elim (hZ.false z), fun _ ↦ by simp, fun _ p ↦ p.elim, fun _ p ↦ p.elim⟩
  have hm_pos : 0 < m := by
    obtain ⟨i, _⟩ := mem_iUnion.mp (hU (mem_univ z₀))
    exact Fin.pos i
  have hn_pos : 0 < n := by
    obtain ⟨j, _⟩ := mem_iUnion.mp (hV (mem_univ z₀))
    exact Fin.pos j
  obtain ⟨U', hU'cov, _, hU'cl⟩ :=
    exists_iUnion_eq_closure_subset (fun i ↦ (U i).isOpen) (fun _ ↦ Set.toFinite _)
      (univ_subset_iff.mp hU)
  obtain ⟨V', hV'cov, _, hV'cl⟩ :=
    exists_iUnion_eq_closure_subset (fun j ↦ (V j).isOpen) (fun _ ↦ Set.toFinite _)
      (univ_subset_iff.mp hV)
  choose φ hφ0 hφ1 _ using fun i : Fin m ↦
    exists_continuous_zero_one_of_isClosed isClosed_closure (U i).isOpen.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (hU'cl i))
  choose ψ hψ0 hψ1 _ using fun j : Fin n ↦
    exists_continuous_zero_one_of_isClosed isClosed_closure (V j).isOpen.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (hV'cl j))
  let θ : Fin m ⊕ Fin n → C(Z, ℝ) := Sum.elim φ ψ
  let P : Fin (m + n) → Type := fun k ↦
    {R : Finset (Fin m ⊕ Fin n) //
      R.card = (k : ℕ) + 1 ∧ (∃ i : Fin m, Sum.inl i ∈ R) ∧ (∃ j : Fin n, Sum.inr j ∈ R)}
  let pieceSet : ∀ (k : Fin (m + n)), P k → Set Z := fun _ R ↦
    (⋂ a ∈ R.val, {z : Z | θ a z < 1}) ∩
      (⋂ a ∈ R.val, ⋂ b ∈ (Finset.univ \ R.val), {z : Z | θ a z < θ b z})
  have hpieceOpen : ∀ (k : Fin (m + n)) (R : P k), IsOpen (pieceSet k R) := fun _ R ↦
    (isOpen_biInter_finset fun a _ ↦ isOpen_lt (θ a).continuous continuous_const).inter
      (isOpen_biInter_finset fun a _ ↦ isOpen_biInter_finset fun b _ ↦
        isOpen_lt (θ a).continuous (θ b).continuous)
  let Wpiece : ∀ k : Fin (m + n), P k → Opens Z := fun k R ↦ ⟨pieceSet k R, hpieceOpen k R⟩
  let W : Fin (m + n) → Opens Z := fun k ↦ ⟨⋃ R : P k, pieceSet k R, isOpen_iUnion (hpieceOpen k)⟩
  let idxL : ∀ k : Fin (m + n), P k → Fin m := fun _ R ↦ Classical.choose R.property.2.1
  let idxR : ∀ k : Fin (m + n), P k → Fin n := fun _ R ↦ Classical.choose R.property.2.2
  refine ⟨W, P, Wpiece, idxL, idxR, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · intro z _
    let Rz : Finset (Fin m ⊕ Fin n) := Finset.univ.filter fun a ↦ θ a z < 1
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hU'cov.symm ▸ mem_univ z)
    have hφi₀ : φ i₀ z < 1 := by
      have h0 : φ i₀ z = 0 := hφ0 i₀ (subset_closure hi₀)
      linarith
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (hV'cov.symm ▸ mem_univ z)
    have hψj₀ : ψ j₀ z < 1 := by
      have h0 : ψ j₀ z = 0 := hψ0 j₀ (subset_closure hj₀)
      linarith
    have hinl : Sum.inl i₀ ∈ Rz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφi₀⟩
    have hinr : Sum.inr j₀ ∈ Rz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψj₀⟩
    have hcard_pos : 0 < Rz.card := Finset.card_pos.mpr ⟨Sum.inl i₀, hinl⟩
    have hcard_le : Rz.card ≤ m + n :=
      (Finset.card_le_univ Rz).trans (by simp [Fintype.card_sum])
    let k : Fin (m + n) := ⟨Rz.card - 1, Nat.sub_lt_left_of_lt_add hcard_pos (by omega)⟩
    have hcard_eq : Rz.card = (k : ℕ) + 1 := (Nat.sub_add_cancel hcard_pos).symm
    let Rk : P k := ⟨Rz, hcard_eq, ⟨i₀, hinl⟩, ⟨j₀, hinr⟩⟩
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Rk, ?_⟩⟩
    refine ⟨mem_iInter₂.mpr fun a ha ↦ (Finset.mem_filter.mp ha).2,
      mem_iInter₂.mpr fun a ha ↦ mem_iInter₂.mpr fun b hb ↦ ?_⟩
    change θ a z < θ b z
    have ha1 : θ a z < 1 := (Finset.mem_filter.mp ha).2
    have hb1 : ¬ (θ b z < 1) := fun hlt ↦
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    linarith
  · intro k R₁ R₂ hne
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have hcard : R₁.val.card = R₂.val.card := R₁.property.1.trans R₂.property.1.symm
    have hsub : ¬ (R₁.val ⊆ R₂.val) := fun hsub ↦
      hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.ge))
    obtain ⟨a₁, ha₁R₁, ha₁R₂⟩ := Finset.not_subset.mp hsub
    have hsub' : ¬ (R₂.val ⊆ R₁.val) := fun hsub' ↦
      hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub' hcard.le)).symm
    obtain ⟨a₂, ha₂R₂, ha₂R₁⟩ := Finset.not_subset.mp hsub'
    have hlt1 : θ a₁ z < θ a₂ z :=
      mem_iInter₂.mp (mem_iInter₂.mp hz₁.2 a₁ ha₁R₁) a₂
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha₂R₁⟩)
    have hlt2 : θ a₂ z < θ a₁ z :=
      mem_iInter₂.mp (mem_iInter₂.mp hz₂.2 a₂ ha₂R₂) a₁
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha₁R₂⟩)
    exact lt_asymm hlt1 hlt2
  · intro k R z hz
    have hiL : Sum.inl (idxL k R) ∈ R.val := Classical.choose_spec R.property.2.1
    have hjR : Sum.inr (idxR k R) ∈ R.val := Classical.choose_spec R.property.2.2
    have hφlt : φ (idxL k R) z < 1 := mem_iInter₂.mp hz.1 (Sum.inl (idxL k R)) hiL
    have hψlt : ψ (idxR k R) z < 1 := mem_iInter₂.mp hz.1 (Sum.inr (idxR k R)) hjR
    refine ⟨?_, ?_⟩
    · by_contra hzU
      have h1 : φ (idxL k R) z = 1 := hφ1 (idxL k R) hzU
      linarith
    · by_contra hzV
      have h1 : ψ (idxR k R) z = 1 := hψ1 (idxR k R) hzV
      linarith

private lemma homotopic_of_pairwise_disjoint_open_cover {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] {ι : Type*} (O : ι → Opens Z) (hOcov : univ ⊆ ⋃ i, (O i : Set Z))
    (hOdisj : Pairwise (Disjoint on fun i ↦ (O i : Set Z))) {F₀ F₁ : C(Z, W)}
    (hhom : ∀ i : ι, (F₀.comp (subtypeVal (O i : Set Z))).Homotopic
      (F₁.comp (subtypeVal (O i : Set Z)))) : F₀.Homotopic F₁ := by
  classical
  have hex : ∀ z : Z, ∃ i : ι, z ∈ (O i : Set Z) := fun z ↦
    mem_iUnion.mp (hOcov (mem_univ z))
  let idx : Z → ι := fun z ↦ Classical.choose (hex z)
  have hidx : ∀ z : Z, z ∈ (O (idx z) : Set Z) := fun z ↦ Classical.choose_spec (hex z)
  have hidx_eq : ∀ {z : Z} {i : ι}, z ∈ (O i : Set Z) → idx z = i := fun {z i} hz ↦ by
    by_contra hne
    exact disjoint_left.mp (hOdisj hne) (hidx z) hz
  let H : ∀ i : ι, (F₀.comp (subtypeVal (O i : Set Z))).Homotopy
      (F₁.comp (subtypeVal (O i : Set Z))) := fun i ↦ Classical.choice (hhom i)
  refine ⟨{
    toFun := fun p : I × Z ↦ H (idx p.2) (p.1, ⟨p.2, hidx p.2⟩)
    continuous_toFun := by
      rw [continuous_iff_continuousAt]
      intro p₀
      let i₀ := idx p₀.2
      let S : Set (I × Z) := (univ : Set I) ×ˢ (O i₀ : Set Z)
      have hSopen : IsOpen S := isOpen_univ.prod (O i₀).isOpen
      have hp₀S : p₀ ∈ S := ⟨mem_univ _, hidx p₀.2⟩
      let toOi₀ : C(S, I × O i₀) :=
        ⟨fun q ↦ (q.val.1, ⟨q.val.2, q.property.2⟩),
          (continuous_fst.comp continuous_subtypeVal).prodMk
            ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)⟩
      let localFn : I × Z → W := fun p ↦
        if hp : p.2 ∈ (O i₀ : Set Z) then H i₀ (p.1, ⟨p.2, hp⟩) else F₀ p.2
      have hdom : S.domRestrict localFn = ⇑((H i₀).toContinuousMap.comp toOi₀) := by
        ext q
        dsimp only [S, localFn, Set.domRestrict_apply, ContinuousMap.comp_apply, toOi₀,
          ContinuousMap.coe_mk]
        split_ifs with hmem
        · rfl
        · exact False.elim (hmem q.property.2)
      have hcont : ContinuousAt localFn p₀ :=
        (continuousOn_iff_continuous_domRestrict.mpr
          (hdom ▸ ((H i₀).continuous.comp toOi₀.continuous))).continuousAt
          (hSopen.mem_nhds hp₀S)
      refine hcont.congr (Filter.eventuallyEq_of_mem (hSopen.mem_nhds hp₀S) fun p hp ↦ ?_)
      have hi : idx p.2 = i₀ := hidx_eq hp.2
      dsimp only [localFn]
      split_ifs with hmem
      · have hpoint : ∀ (j : ι) (hj : p.2 ∈ (O j : Set Z)), j = i₀ →
            (H i₀) (p.1, ⟨p.2, hmem⟩) = (H j) (p.1, ⟨p.2, hj⟩) := by
          rintro j hj rfl
          rfl
        exact hpoint (idx p.2) (hidx p.2) hi
      · exact False.elim (hmem hp.2)
    map_zero_left := fun z ↦ (H (idx z)).apply_zero ⟨z, hidx z⟩
    map_one_left := fun z ↦ (H (idx z)).apply_one ⟨z, hidx z⟩ }⟩

/-- **Composition subadditivity (Macías-Virgós--Mosquera-Lois)**: on a normal space `X`,
`binaryHomotopicDistanceCount (g.comp f) (g'.comp f') univ ≤
  binaryHomotopicDistanceCount f f' univ + binaryHomotopicDistanceCount g g' univ`. -/
theorem binaryHomotopicDistanceCount_comp_le {Z : Type*} [TopologicalSpace Z] [NormalSpace X]
    (f f' : C(X, Y)) (g g' : C(Y, Z)) :
    binaryHomotopicDistanceCount (g.comp f) (g'.comp f') univ ≤
      binaryHomotopicDistanceCount f f' univ + binaryHomotopicDistanceCount g g' univ := by
  cases hf : binaryHomotopicDistanceCount f f' univ with
  | top => simp
  | coe m =>
    cases hg : binaryHomotopicDistanceCount g g' univ with
    | top => simp
    | coe n =>
      obtain ⟨cf⟩ := nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq hf
      obtain ⟨cg⟩ := nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq hg
      obtain ⟨W, P, Wpiece, idxL, idxR, hWcov, hWunion, hWdisj, hWsub⟩ :=
        exists_normal_bipartite_level_cover cf.opens (fun j ↦ Opens.comap f (cg.opens j))
          cf.subset_iUnion (fun x _ ↦ by simpa using cg.subset_iUnion (mem_univ (f x)))
      have hpieceHom : ∀ (k : Fin (m + n)) (p : P k),
          (((g.comp f).comp (subtypeVal (Wpiece k p : Set X)))).Homotopic
            (((g'.comp f').comp (subtypeVal (Wpiece k p : Set X)))) := by
        intro k p
        let toU : C(Wpiece k p, cf.opens (idxL k p)) :=
          ⟨fun w ↦ ⟨w.val, (hWsub k p w.property).1⟩, by fun_prop⟩
        let toV : C(Wpiece k p, cg.opens (idxR k p)) :=
          ⟨fun w ↦ ⟨f w.val, (hWsub k p w.property).2⟩, by fun_prop⟩
        have hstep1 : ((g.comp f).comp (subtypeVal (Wpiece k p : Set X))).Homotopic
            ((g'.comp f).comp (subtypeVal (Wpiece k p : Set X))) :=
          (cg.pairwise_homotopic (idxR k p) false true).comp (Homotopic.refl toV)
        have hstep2 : ((g'.comp f).comp (subtypeVal (Wpiece k p : Set X))).Homotopic
            ((g'.comp f').comp (subtypeVal (Wpiece k p : Set X))) :=
          (Homotopic.refl g').comp
            ((cf.pairwise_homotopic (idxL k p) false true).comp (Homotopic.refl toU))
        exact hstep1.trans hstep2
      have hWkHom : ∀ k : Fin (m + n),
          (((g.comp f).comp (subtypeVal (W k : Set X)))).Homotopic
            (((g'.comp f').comp (subtypeVal (W k : Set X)))) := by
        intro k
        let O : P k → Opens (W k) := fun p ↦
          ⟨{w : W k | w.val ∈ (Wpiece k p : Set X)},
            (Wpiece k p).isOpen.preimage continuous_subtypeVal⟩
        refine homotopic_of_pairwise_disjoint_open_cover O
          (fun w _ ↦ by
            obtain ⟨p, hp⟩ := mem_iUnion.mp ((Set.ext_iff.mp (hWunion k) w.val).mp w.property)
            exact mem_iUnion.mpr ⟨p, hp⟩)
          (fun p₁ p₂ hne ↦ disjoint_left.mpr fun w hw₁ hw₂ ↦
            disjoint_left.mp (hWdisj k hne) hw₁ hw₂)
          (fun p ↦ ?_)
        let toPiece : C(O p, Wpiece k p) := ⟨fun w ↦ ⟨w.val.val, w.property⟩, by fun_prop⟩
        exact (hpieceHom k p).comp (Homotopic.refl toPiece)
      have hcover : HigherHomotopicCover
          (fun b : Bool ↦ cond b (g'.comp f') (g.comp f)) univ (m + n) :=
        { opens := W
          subset_iUnion := hWcov
          pairwise_homotopic := fun k b₁ b₂ ↦ by
            cases b₁ <;> cases b₂
            · exact Homotopic.refl _
            · exact hWkHom k
            · exact (hWkHom k).symm
            · exact Homotopic.refl _ }
      rw [binaryHomotopicDistanceCount_def]
      simpa using hcover.homotopicDistanceCount_le

/-- **Product map subadditivity (Borat--Vergili)**: when `X × X'` is a normal space,
`homotopicDistanceCount (fun i ↦ (f i).prodMap (g i)) univ ≤
  homotopicDistanceCount f univ + homotopicDistanceCount g univ`. -/
theorem homotopicDistanceCount_prodMap_le [NormalSpace (X × X')]
    (f : ι → C(X, Y)) (g : ι → C(X', Y')) :
    homotopicDistanceCount (fun i ↦ (f i).prodMap (g i)) univ ≤
      homotopicDistanceCount f univ + homotopicDistanceCount g univ := by
  cases hf : homotopicDistanceCount f univ with
  | top => simp
  | coe m =>
    cases hg : homotopicDistanceCount g univ with
    | top => simp
    | coe n =>
      obtain ⟨cf⟩ := nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq hf
      obtain ⟨cg⟩ := nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq hg
      obtain ⟨W, P, Wpiece, idxL, idxR, hWcov, hWunion, hWdisj, hWsub⟩ :=
        exists_normal_bipartite_level_cover
          (fun i ↦ Opens.comap ContinuousMap.fst (cf.opens i))
          (fun j ↦ Opens.comap ContinuousMap.snd (cg.opens j))
          (fun p _ ↦ by simpa using cf.subset_iUnion (mem_univ p.1))
          (fun p _ ↦ by simpa using cg.subset_iUnion (mem_univ p.2))
      have hpieceHom : ∀ (k : Fin (m + n)) (p : P k) (i₁ i₂ : ι),
          (((f i₁).prodMap (g i₁)).comp (subtypeVal (Wpiece k p : Set (X × X')))).Homotopic
            (((f i₂).prodMap (g i₂)).comp (subtypeVal (Wpiece k p : Set (X × X')))) := by
        intro k p i₁ i₂
        let toU : C(Wpiece k p, cf.opens (idxL k p)) :=
          ⟨fun w ↦ ⟨w.val.1, (hWsub k p w.property).1⟩, by fun_prop⟩
        let toV : C(Wpiece k p, cg.opens (idxR k p)) :=
          ⟨fun w ↦ ⟨w.val.2, (hWsub k p w.property).2⟩, by fun_prop⟩
        obtain ⟨Hf⟩ := cf.pairwise_homotopic (idxL k p) i₁ i₂
        obtain ⟨Hg⟩ := cg.pairwise_homotopic (idxR k p) i₁ i₂
        refine ⟨{
          toFun := fun q : I × Wpiece k p ↦ (Hf (q.1, toU q.2), Hg (q.1, toV q.2))
          continuous_toFun :=
            (Hf.continuous.comp (continuous_fst.prodMk (toU.continuous.comp continuous_snd))).prodMk
              (Hg.continuous.comp (continuous_fst.prodMk (toV.continuous.comp continuous_snd)))
          map_zero_left := fun w ↦ Prod.ext (Hf.apply_zero (toU w)) (Hg.apply_zero (toV w))
          map_one_left := fun w ↦ Prod.ext (Hf.apply_one (toU w)) (Hg.apply_one (toV w)) }⟩
      have hWkHom : ∀ (k : Fin (m + n)) (i₁ i₂ : ι),
          (((f i₁).prodMap (g i₁)).comp (subtypeVal (W k : Set (X × X')))).Homotopic
            (((f i₂).prodMap (g i₂)).comp (subtypeVal (W k : Set (X × X')))) := by
        intro k i₁ i₂
        let O : P k → Opens (W k) := fun p ↦
          ⟨{w : W k | w.val ∈ (Wpiece k p : Set (X × X'))},
            (Wpiece k p).isOpen.preimage continuous_subtypeVal⟩
        refine homotopic_of_pairwise_disjoint_open_cover O
          (fun w _ ↦ by
            obtain ⟨p, hp⟩ := mem_iUnion.mp ((Set.ext_iff.mp (hWunion k) w.val).mp w.property)
            exact mem_iUnion.mpr ⟨p, hp⟩)
          (fun p₁ p₂ hne ↦ disjoint_left.mpr fun w hw₁ hw₂ ↦
            disjoint_left.mp (hWdisj k hne) hw₁ hw₂)
          (fun p ↦ ?_)
        let toPiece : C(O p, Wpiece k p) := ⟨fun w ↦ ⟨w.val.val, w.property⟩, by fun_prop⟩
        exact (hpieceHom k p i₁ i₂).comp (Homotopic.refl toPiece)
      have hcover : HigherHomotopicCover (fun i ↦ (f i).prodMap (g i)) univ (m + n) :=
        { opens := W
          subset_iUnion := hWcov
          pairwise_homotopic := hWkHom }
      simpa using hcover.homotopicDistanceCount_le
end Calculus

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On the contractible Euclidean line `ℝ`, every family `f : ι → C(ℝ, ℝ)` has normalized
homotopic distance `0`. -/
@[simp, grind =] theorem homotopicDistance_real {ι : Type*} (f : ι → C(ℝ, ℝ)) :
    homotopicDistance f = 0 := by
  have hle := homotopicDistance_le_normalizedLSCategory f
  rw [normalizedLSCategory_of_contractibleSpace] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Sharpness witness for path-connectedness of the target in
`homotopicDistanceCount_le_lsCategoryCount`: on the discrete two-point space `Bool`,
`binaryHomotopicDistanceCount (ContinuousMap.id Bool) (ContinuousMap.const Bool false) univ = ⊤`. -/
theorem binaryHomotopicDistanceCount_id_const_bool :
    binaryHomotopicDistanceCount (ContinuousMap.id Bool) (ContinuousMap.const Bool false) univ =
      ⊤ := by
  rw [binaryHomotopicDistanceCount_def, homotopicDistanceCount_eq_top_iff]
  refine fun n ↦ ⟨fun c ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ true))
  obtain ⟨H⟩ := c.pairwise_homotopic j false true
  let γ : I → Bool := fun t ↦ H (t, ⟨true, hj⟩)
  have hconst : γ 0 = γ 1 :=
    (H.continuous.comp (continuous_id.prodMk continuous_const)).isConst_of_preconnectedSpace 0 1
  have h0 : γ 0 = true := H.apply_zero ⟨true, hj⟩
  have h1 : γ 1 = false := H.apply_one ⟨true, hj⟩
  rw [h0, h1] at hconst
  exact Bool.false_ne_true hconst.symm

/-- Normalized disconnected-target sharpness witness:
`binaryHomotopicDistance (ContinuousMap.id Bool) (ContinuousMap.const Bool false) = ⊤`. -/
theorem binaryHomotopicDistance_id_const_bool :
    binaryHomotopicDistance (ContinuousMap.id Bool) (ContinuousMap.const Bool false) = ⊤ := by
  rw [binaryHomotopicDistance_def, binaryHomotopicDistanceCount_id_const_bool]
  rfl

/-- The identity map on `Circle` is not homotopic to the constant map at `1 : Circle`. -/
theorem not_homotopic_id_const_circle :
    ¬ (ContinuousMap.id Circle).Homotopic (ContinuousMap.const Circle 1) := by
  intro hhom
  have hcontr : ContractibleSpace Circle :=
    (contractible_iff_id_nullhomotopic Circle).mpr ⟨1, hhom⟩
  have htc : topologicalComplexity Circle = 0 := topologicalComplexity_eq_zero_iff.mpr hcontr
  rw [topologicalComplexity_circle] at htc
  exact one_ne_zero htc

/-- Non-trivial path-connected manifold witness (unnormalized): on the unit circle `S¹`,
`binaryHomotopicDistanceCount (ContinuousMap.id Circle) (ContinuousMap.const Circle 1) univ = 2`. -/
theorem binaryHomotopicDistanceCount_id_const_circle :
    binaryHomotopicDistanceCount (ContinuousMap.id Circle) (ContinuousMap.const Circle 1) univ =
      2 := by
  refine le_antisymm ?_ ?_
  · have hle := homotopicDistanceCount_le_lsCategoryCount
      (fun b : Bool ↦ cond b (ContinuousMap.const Circle 1) (ContinuousMap.id Circle)) univ
    rw [lsCategoryCount_univ_eq_normalizedLSCategory_add_one,
      ← topologicalComplexity_eq_normalizedLSCategory_of_isTopologicalGroup Circle,
      topologicalComplexity_circle] at hle
    exact hle
  · have h1 : 1 ≤ binaryHomotopicDistanceCount (ContinuousMap.id Circle)
        (ContinuousMap.const Circle 1) univ :=
      Order.one_le_iff_pos.mpr (homotopicDistanceCount_pos_iff.mpr univ_nonempty)
    have hne : binaryHomotopicDistanceCount (ContinuousMap.id Circle)
        (ContinuousMap.const Circle 1) univ ≠ 1 := fun heq ↦
      not_homotopic_id_const_circle
        ((binaryHomotopicDistanceCount_eq_one_iff_homotopic _ _).mp heq)
    cases hx : binaryHomotopicDistanceCount (ContinuousMap.id Circle)
        (ContinuousMap.const Circle 1) univ with
    | top => simp
    | coe n =>
      rcases n with _ | _ | n
      · simp only [hx, Nat.cast_zero, nonpos_iff_eq_zero, one_ne_zero] at h1
      · exact absurd hx hne
      · norm_cast
        omega

/-- Non-trivial path-connected manifold witness (normalized): on the unit circle `S¹`,
`binaryHomotopicDistance (ContinuousMap.id Circle) (ContinuousMap.const Circle 1) = 1`. -/
theorem binaryHomotopicDistance_id_const_circle :
    binaryHomotopicDistance (ContinuousMap.id Circle) (ContinuousMap.const Circle 1) = 1 := by
  rw [binaryHomotopicDistance_def, binaryHomotopicDistanceCount_id_const_circle]
  rfl
end Witnesses
end TauCeti
