module

public import PaperLib.Topology.Coarse.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Gromov Asymptotic Dimension on Abstract Coarse Spaces

This module develops Gromov's asymptotic dimension on abstract coarse spaces `CoarseSpace X`:
uniformly controlled-bounded families `CoarseSpace.IsUniformlyBoundedFamily`, coarse
`E`-multiplicity bounds `CoarseSpace.HasCoarseMultiplicityLE` (via `Set.encard`, with its finite
`Set.ncard` equivalence), `E`-disjoint families `CoarseSpace.IsScaleDisjoint`, finite scale
colorings `CoarseSpace.HasScaleColoring`, the subset and global dimension predicates
`CoarseSpace.HasAsymptoticDimLESet` and `CoarseSpace.HasAsymptoticDimLE`, and the
`WithTop ℕ`-valued invariants `CoarseSpace.asymptoticDimSet` and `CoarseSpace.asymptoticDim`.

We prove the scale-coloring sufficiency criterion, the three-way characterization of
zero-dimensional coarse spaces, monotonicity and subspace pullback invariance, the
Bell–Dranishnikov binary union theorem (`asdim(A ∪ B) = max (asdim A) (asdim B)`), vanishing of
asymptotic dimension on coarsely bounded, discrete `(X, ⊥)`, and ultrametric spaces, the length
space characterization `asdim X = 0 ↔ BoundedSpace X` on `TauCeti.IsLengthSpace X`, and the exact
evaluations `asdim ℝ = 1` and `asdim ℤ = 1` for the Euclidean metric coarse structures.

## Main declarations

- `CoarseSpace.IsUniformlyBoundedFamily`, `CoarseSpace.HasCoarseMultiplicityLE`,
  `CoarseSpace.IsScaleDisjoint`, `CoarseSpace.HasScaleColoring`.
- `CoarseSpace.HasAsymptoticDimLESet`, `CoarseSpace.HasAsymptoticDimLE`,
  `CoarseSpace.asymptoticDimSet`, `CoarseSpace.asymptoticDim`.
- `CoarseSpace.hasAsymptoticDimLESet_of_forall_hasScaleColoring`,
  `CoarseSpace.asymptoticDim_eq_zero_iff_scaleDisjoint`,
  `CoarseSpace.asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled`.
- `CoarseSpace.hasAsymptoticDimLESet_iff_subtype`,
  `CoarseSpace.asymptoticDimSet_eq_asymptoticDim_subtype`,
  `CoarseSpace.HasAsymptoticDimLESet.union`, `CoarseSpace.asymptoticDimSet_union`.
- `CoarseSpace.asymptoticDim_eq_zero_of_isSmall_univ`, `CoarseSpace.asymptoticDim_bot`,
  `CoarseSpace.asymptoticDim_ofPseudoMetricSpace_of_isUltrametricDist`,
  `CoarseSpace.asymptoticDim_ofPseudoMetricSpace_eq_zero_iff_boundedSpace_of_isLengthSpace`.
- `CoarseSpace.hasAsymptoticDimLE_one_real`, `CoarseSpace.asymptoticDim_ofPseudoMetricSpace_real`,
  `CoarseSpace.hasAsymptoticDimLE_one_int`, `CoarseSpace.asymptoticDim_ofPseudoMetricSpace_int`.

## References

* Najmeh Khajoei, *Unified dynamical systems on coarse spaces*, arXiv:2105.02729 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped SetRel ENNReal

universe u

namespace CoarseSpace

private lemma mem_image_singleton_iff {X : Type*} {E : SetRel X X} {x y : X} :
    y ∈ E.image {x} ↔ (x, y) ∈ E := by simp [SetRel.mem_image]

section ScaleFamilies

/-- An indexed family `U : ι → Set X` of subsets of a coarse space `X` is **uniformly
controlled-bounded** (uniformly $\mathcal{E}$-bounded) if `⋃ i, U i ×ˢ U i` is controlled. -/
def IsUniformlyBoundedFamily {X ι : Type*} [CoarseSpace X] (U : ι → Set X) : Prop :=
  IsControlled (⋃ i : ι, U i ×ˢ U i)

theorem isUniformlyBoundedFamily_def {X ι : Type*} [CoarseSpace X] (U : ι → Set X) :
    IsUniformlyBoundedFamily U ↔ IsControlled (⋃ i : ι, U i ×ˢ U i) := .rfl

@[simp, grind =] theorem isUniformlyBoundedFamily_iff {X ι : Type*} [CoarseSpace X]
    {U : ι → Set X} : IsUniformlyBoundedFamily U ↔ IsControlled (⋃ i : ι, U i ×ˢ U i) := .rfl

/-- Every uniformly controlled-bounded family admits a reflexive symmetric controlled diameter
gauge `D` containing `U i ×ˢ U i` for every index `i`. -/
theorem IsUniformlyBoundedFamily.exists_symm_refl_gauge {X ι : Type*} [CoarseSpace X]
    {U : ι → Set X} (hU : IsUniformlyBoundedFamily U) :
    ∃ D : SetRel X X, IsControlled D ∧ D.IsRefl ∧ D.IsSymm ∧ ∀ i : ι, U i ×ˢ U i ⊆ D :=
  let E₀ : SetRel X X := ⋃ i : ι, U i ×ˢ U i
  ⟨SetRel.id ∪ E₀ ∪ E₀.inv, hU.symm_refl_superset, isRefl_id_union_inv E₀, isSymm_id_union_inv E₀,
    fun i ↦ (subset_iUnion (fun j ↦ U j ×ˢ U j) i).trans
      (subset_union_right.trans subset_union_left)⟩

/-- Pointwise shrinking preserves `IsUniformlyBoundedFamily`. -/
theorem IsUniformlyBoundedFamily.mono_sets {X ι : Type*} [CoarseSpace X] {U V : ι → Set X}
    (hU : IsUniformlyBoundedFamily U) (hVU : ∀ i, V i ⊆ U i) : IsUniformlyBoundedFamily V :=
  hU.mono (iUnion_mono fun i ↦ prod_mono (hVU i) (hVU i))

/-- Reindexing an indexed family preserves `IsUniformlyBoundedFamily`. -/
theorem IsUniformlyBoundedFamily.comp {X ι κ : Type*} [CoarseSpace X] {U : ι → Set X}
    (hU : IsUniformlyBoundedFamily U) (g : κ → ι) : IsUniformlyBoundedFamily (U ∘ g) :=
  hU.mono (iUnion_subset fun k ↦ subset_iUnion (fun i ↦ U i ×ˢ U i) (g k))

/-- Deduplicating `U : ι → Set X` to `Set.range U` preserves `IsUniformlyBoundedFamily`. -/
theorem IsUniformlyBoundedFamily.range {X ι : Type*} [CoarseSpace X] {U : ι → Set X}
    (hU : IsUniformlyBoundedFamily U) :
    IsUniformlyBoundedFamily (Subtype.val : Set.range U → Set X) :=
  hU.mono (iUnion_subset fun ⟨_, ⟨i, rfl⟩⟩ ↦ subset_iUnion (fun j ↦ U j ×ˢ U j) i)

/-- Combining two uniformly controlled-bounded families via `Sum.elim` preserves boundedness. -/
theorem IsUniformlyBoundedFamily.sumElim {X ι κ : Type*} [CoarseSpace X] {U : ι → Set X}
    {V : κ → Set X} (hU : IsUniformlyBoundedFamily U) (hV : IsUniformlyBoundedFamily V) :
    IsUniformlyBoundedFamily (Sum.elim U V) := by
  rw [isUniformlyBoundedFamily_iff, iUnion_sum]; exact hU.union hV

variable {X ι : Type*}

/-- A family `U : ι → Set X` has **`E`-multiplicity at most `m`** if for every `x : X`, the active
index set `{i : ι | (E.image {x} ∩ U i).Nonempty}` has extended cardinality at most `m`. -/
def HasCoarseMultiplicityLE (E : SetRel X X) (m : ℕ) (U : ι → Set X) : Prop :=
  ∀ x : X, {i : ι | (E.image {x} ∩ U i).Nonempty}.encard ≤ m

theorem hasCoarseMultiplicityLE_def (E : SetRel X X) (m : ℕ) (U : ι → Set X) :
    HasCoarseMultiplicityLE E m U ↔ ∀ x : X, {i : ι | (E.image {x} ∩ U i).Nonempty}.encard ≤ m :=
  .rfl

/-- `HasCoarseMultiplicityLE E m U` holds iff at every `x : X` the active index set is finite and
has natural cardinality `Set.ncard` at most `m`. -/
theorem hasCoarseMultiplicityLE_iff_finite_ncard_le {E : SetRel X X} {m : ℕ} {U : ι → Set X} :
    HasCoarseMultiplicityLE E m U ↔
      ∀ x : X, {i : ι | (E.image {x} ∩ U i).Nonempty}.Finite ∧
        {i : ι | (E.image {x} ∩ U i).Nonempty}.ncard ≤ m := by
  simp_rw [hasCoarseMultiplicityLE_def, Set.encard_le_coe_iff_finite_ncard_le]

/-- Monotonicity of `HasCoarseMultiplicityLE` in the multiplicity bound `m`. -/
theorem HasCoarseMultiplicityLE.mono_nat {E : SetRel X X} {m₁ m₂ : ℕ} {U : ι → Set X}
    (h : HasCoarseMultiplicityLE E m₁ U) (hm : m₁ ≤ m₂) : HasCoarseMultiplicityLE E m₂ U :=
  fun x ↦ (h x).trans (Nat.cast_le.mpr hm)

/-- Antitonicity of `HasCoarseMultiplicityLE` in the scale relation `E`. -/
theorem HasCoarseMultiplicityLE.anti_rel {E₁ E₂ : SetRel X X} {m : ℕ} {U : ι → Set X}
    (h : HasCoarseMultiplicityLE E₂ m U) (hE : E₁ ⊆ E₂) : HasCoarseMultiplicityLE E₁ m U :=
  fun x ↦ (Set.encard_mono (show {i | (E₁.image {x} ∩ U i).Nonempty} ⊆
      {i | (E₂.image {x} ∩ U i).Nonempty} from fun _ hi ↦
    hi.mono (inter_subset_inter_left _ (SetRel.image_subset_image_left hE)))).trans (h x)

/-- Deduplicating `U : ι → Set X` to `Set.range U` preserves `HasCoarseMultiplicityLE E m`. -/
theorem HasCoarseMultiplicityLE.range {E : SetRel X X} {m : ℕ} {U : ι → Set X}
    (h : HasCoarseMultiplicityLE E m U) :
    HasCoarseMultiplicityLE E m (Subtype.val : Set.range U → Set X) := fun x ↦ by
  let S : Set (Set.range U) := {s | (E.image {x} ∩ (s : Set X)).Nonempty}
  have hsub : (Subtype.val : Set.range U → Set X) '' S ⊆
      U '' {i : ι | (E.image {x} ∩ U i).Nonempty} := by
    rintro _ ⟨⟨_, ⟨i, rfl⟩⟩, hs, rfl⟩; exact ⟨i, hs, rfl⟩
  exact (Subtype.val_injective.encard_image S).symm.le.trans
    ((Set.encard_mono hsub).trans ((Set.encard_image_le U _).trans (h x)))

/-- A family `U : ι → Set X` is **`E`-disjoint** (disjoint at scale `E`) if `U i ×ˢ U j` is
disjoint from `E` for all distinct indices `i ≠ j`. -/
def IsScaleDisjoint (E : SetRel X X) (U : ι → Set X) : Prop :=
  Pairwise fun i j ↦ Disjoint (U i ×ˢ U j) E

theorem isScaleDisjoint_def (E : SetRel X X) (U : ι → Set X) :
    IsScaleDisjoint E U ↔ Pairwise fun i j ↦ Disjoint (U i ×ˢ U j) E := .rfl

/-- Pointwise characterization of `IsScaleDisjoint`: distinct members have no `E`-related pair. -/
theorem isScaleDisjoint_iff {E : SetRel X X} {U : ι → Set X} :
    IsScaleDisjoint E U ↔ ∀ ⦃i j : ι⦄ ⦃x y : X⦄, i ≠ j → x ∈ U i → y ∈ U j → (x, y) ∉ E :=
  ⟨fun h _ _ _ _ hij hx hy ↦ disjoint_left.mp (h hij) ⟨hx, hy⟩,
    fun h _ _ hij ↦ disjoint_left.mpr fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ h hij hx hy⟩

/-- Under `IsScaleDisjoint E U`, any `E`-related pair `(x, y)` in `U i ×ˢ U j` forces `i = j`. -/
theorem IsScaleDisjoint.eq_of_mem {E : SetRel X X} {U : ι → Set X} (h : IsScaleDisjoint E U)
    {i j : ι} {x y : X} (hx : x ∈ U i) (hy : y ∈ U j) (hxy : (x, y) ∈ E) : i = j := by
  by_contra hij; exact isScaleDisjoint_iff.mp h hij hx hy hxy

/-- Antitonicity of `IsScaleDisjoint` in the scale relation `E`. -/
theorem IsScaleDisjoint.anti_rel {E₁ E₂ : SetRel X X} {U : ι → Set X} (h : IsScaleDisjoint E₂ U)
    (hE : E₁ ⊆ E₂) : IsScaleDisjoint E₁ U := fun _ _ hij ↦ (h hij).mono_right hE

/-- Deduplicating `U : ι → Set X` to `Set.range U` preserves `IsScaleDisjoint E`. -/
theorem IsScaleDisjoint.range {E : SetRel X X} {U : ι → Set X} (h : IsScaleDisjoint E U) :
    IsScaleDisjoint E (Subtype.val : Set.range U → Set X) := by
  rw [isScaleDisjoint_iff]; rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩ _ _ hij hx hy hxy
  exact hij (Subtype.ext (congrArg U (h.eq_of_mem hx hy hxy)))

end ScaleFamilies

section SetDefinitions

variable {X : Type*} [CoarseSpace X]

/-- A subset `Y ⊆ X` admits an **`(n + 1)`-coloring at scale `E`** if there exist `n + 1` families
`C : Fin (n + 1) → Set (Set X)` of subsets of `X` such that each color family is uniformly
controlled-bounded and `E`-disjoint, and their union covers `Y`. -/
def HasScaleColoring (E : SetRel X X) (n : ℕ) (Y : Set X) : Prop :=
  ∃ C : Fin (n + 1) → Set (Set X), (∀ c, IsUniformlyBoundedFamily (Subtype.val : C c → Set X)) ∧
    (∀ c, IsScaleDisjoint E (Subtype.val : C c → Set X)) ∧ Y ⊆ ⋃ (c : Fin (n + 1)) (s : C c), ↑s

theorem hasScaleColoring_def (E : SetRel X X) (n : ℕ) (Y : Set X) :
    HasScaleColoring E n Y ↔ ∃ C : Fin (n + 1) → Set (Set X),
      (∀ c, IsUniformlyBoundedFamily (Subtype.val : C c → Set X)) ∧
      (∀ c, IsScaleDisjoint E (Subtype.val : C c → Set X)) ∧
      Y ⊆ ⋃ (c : Fin (n + 1)) (s : C c), (s : Set X) := .rfl

/-- Construct `HasScaleColoring E n Y` from an indexed family `U : ∀ c : Fin (n + 1), J c → Set X`
over arbitrary index types `J c : Type*`. -/
theorem hasScaleColoring_of_indexed {E : SetRel X X} {n : ℕ} {Y : Set X}
    {J : Fin (n + 1) → Type*} (U : ∀ c, J c → Set X)
    (hBdd : ∀ c, IsUniformlyBoundedFamily (U c)) (hDisj : ∀ c, IsScaleDisjoint E (U c))
    (hCov : Y ⊆ ⋃ (c : Fin (n + 1)) (j : J c), U c j) : HasScaleColoring E n Y :=
  ⟨fun c ↦ Set.range (U c), fun c ↦ (hBdd c).range, fun c ↦ (hDisj c).range,
    hCov.trans (iUnion_mono fun c ↦ iUnion_subset fun j ↦
      subset_iUnion (Subtype.val : Set.range (U c) → Set X) ⟨U c j, j, rfl⟩)⟩

/-- A subset `Y ⊆ X` has **asymptotic dimension at most `n`** ($\mathrm{asdim}_{\mathcal{E}}(Y) \le
n$) if for every controlled relation `E`, there exists a uniformly controlled-bounded cover of `Y`
in `X` whose `E`-multiplicity on `X` is at most `n + 1`. -/
def HasAsymptoticDimLESet (n : ℕ) (Y : Set X) : Prop :=
  ∀ E : SetRel X X, IsControlled E → ∃ 𝒞 : Set (Set X),
    IsUniformlyBoundedFamily (Subtype.val : 𝒞 → Set X) ∧
    HasCoarseMultiplicityLE E (n + 1) (Subtype.val : 𝒞 → Set X) ∧ Y ⊆ ⋃ s : 𝒞, (s : Set X)

theorem hasAsymptoticDimLESet_def (n : ℕ) (Y : Set X) :
    HasAsymptoticDimLESet n Y ↔ ∀ E : SetRel X X, IsControlled E → ∃ 𝒞 : Set (Set X),
      IsUniformlyBoundedFamily (Subtype.val : 𝒞 → Set X) ∧
      HasCoarseMultiplicityLE E (n + 1) (Subtype.val : 𝒞 → Set X) ∧ Y ⊆ ⋃ s : 𝒞, (s : Set X) := .rfl

/-- Convert an arbitrary indexed cover `U : ι → Set X` of `Y` of `E`-multiplicity `≤ n + 1` into a
`Set (Set X)`-indexed witness via `Set.range U`. -/
theorem exists_set_cover_of_indexed {ι : Type*} {E : SetRel X X} {n : ℕ} {Y : Set X}
    (U : ι → Set X) (hBdd : IsUniformlyBoundedFamily U)
    (hMult : HasCoarseMultiplicityLE E (n + 1) U) (hCov : Y ⊆ ⋃ i : ι, U i) :
    ∃ 𝒞 : Set (Set X), IsUniformlyBoundedFamily (Subtype.val : 𝒞 → Set X) ∧
      HasCoarseMultiplicityLE E (n + 1) (Subtype.val : 𝒞 → Set X) ∧ Y ⊆ ⋃ s : 𝒞, (s : Set X) :=
  ⟨Set.range U, hBdd.range, hMult.range, hCov.trans (iUnion_subset fun i ↦
    subset_iUnion (Subtype.val : Set.range U → Set X) ⟨U i, i, rfl⟩)⟩

/-- Establish `HasAsymptoticDimLESet n Y` from indexed covers over arbitrary universe-polymorphic
index types `ι E : Type*`. -/
theorem hasAsymptoticDimLESet_of_exists_indexed {n : ℕ} {Y : Set X} {ι : SetRel X X → Type*}
    (h : ∀ E : SetRel X X, IsControlled E → ∃ U : ι E → Set X,
      IsUniformlyBoundedFamily U ∧ HasCoarseMultiplicityLE E (n + 1) U ∧ Y ⊆ ⋃ i, U i) :
    HasAsymptoticDimLESet n Y := fun E hE ↦
  let ⟨U, hBdd, hMult, hCov⟩ := h E hE; exists_set_cover_of_indexed U hBdd hMult hCov

/-- The **asymptotic dimension** $\mathrm{asdim}_{\mathcal{E}}(Y) \in \mathbb{N} \cup \{\infty\}$
of a subset `Y ⊆ X`, defined as the infimum in `WithTop ℕ` of `{n : ℕ | HasAsymptoticDimLESet n Y}`
(equal to `⊤` when no finite bound exists). -/
noncomputable def asymptoticDimSet (Y : Set X) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasAsymptoticDimLESet n Y})

theorem asymptoticDimSet_def (Y : Set X) :
    asymptoticDimSet Y = sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasAsymptoticDimLESet n Y}) :=
  rfl

end SetDefinitions

/-- A coarse space `X` has **asymptotic dimension at most `n`** ($\mathrm{asdim}(X, \mathcal{E})
\le n$) if `HasAsymptoticDimLESet n (Set.univ : Set X)` holds. -/
def HasAsymptoticDimLE (n : ℕ) (X : Type*) [CoarseSpace X] : Prop :=
  HasAsymptoticDimLESet n (Set.univ : Set X)

theorem hasAsymptoticDimLE_def (n : ℕ) (X : Type*) [CoarseSpace X] :
    HasAsymptoticDimLE n X ↔ HasAsymptoticDimLESet n (Set.univ : Set X) := .rfl

/-- The **asymptotic dimension** $\mathrm{asdim}(X, \mathcal{E}) \in \mathbb{N} \cup \{\infty\}$
of a coarse space `X`. -/
noncomputable def asymptoticDim (X : Type*) [CoarseSpace X] : WithTop ℕ :=
  asymptoticDimSet (Set.univ : Set X)

theorem asymptoticDim_def (X : Type*) [CoarseSpace X] :
    asymptoticDim X = asymptoticDimSet (Set.univ : Set X) := rfl

section GaloisAndMonotonicity

variable {X : Type*} [CoarseSpace X]

@[simp, grind =] theorem hasAsymptoticDimLESet_univ_iff {n : ℕ} :
    HasAsymptoticDimLESet n (Set.univ : Set X) ↔ HasAsymptoticDimLE n X := .rfl

variable (X) in
@[simp] theorem asymptoticDimSet_univ : asymptoticDimSet (Set.univ : Set X) = asymptoticDim X := rfl

/-- Monotonicity of `HasAsymptoticDimLESet` in the dimension bound `n`. -/
theorem HasAsymptoticDimLESet.mono_nat {m n : ℕ} {A : Set X} (h : HasAsymptoticDimLESet m A)
    (hmn : m ≤ n) : HasAsymptoticDimLESet n A := fun E hE ↦
  let ⟨𝒞, hBdd, hMult, hCov⟩ := h E hE
  ⟨𝒞, hBdd, hMult.mono_nat (Nat.add_le_add_right hmn 1), hCov⟩

/-- Monotonicity of `HasAsymptoticDimLE` in the dimension bound `n`. -/
theorem HasAsymptoticDimLE.mono {m n : ℕ} (h : HasAsymptoticDimLE m X) (hmn : m ≤ n) :
    HasAsymptoticDimLE n X := HasAsymptoticDimLESet.mono_nat h hmn

/-- Monotonicity of `HasAsymptoticDimLESet` under subset inclusion `A ⊆ B`. -/
theorem HasAsymptoticDimLESet.mono_set {n : ℕ} {A B : Set X} (hB : HasAsymptoticDimLESet n B)
    (hAB : A ⊆ B) : HasAsymptoticDimLESet n A := fun E hE ↦
  let ⟨𝒞, hBdd, hMult, hCov⟩ := hB E hE; ⟨𝒞, hBdd, hMult, hAB.trans hCov⟩

/-- Galois characterization of `asymptoticDimSet`: `asymptoticDimSet Y ≤ n` in `WithTop ℕ` iff
`HasAsymptoticDimLESet n Y`. -/
@[simp, grind =] theorem asymptoticDimSet_le_natCast_iff {n : ℕ} {Y : Set X} :
    asymptoticDimSet Y ≤ (n : WithTop ℕ) ↔ HasAsymptoticDimLESet n Y := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ sInf_le ⟨n, hn, rfl⟩⟩
  by_contra hnot
  have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤ asymptoticDimSet Y := le_sInf <| by
    rintro _ ⟨m, hm, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hmn ↦ hnot (hm.mono_nat hmn)))
  exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp (hge.trans hle))

/-- Galois characterization of `asymptoticDim`: `asymptoticDim X ≤ n` in `WithTop ℕ` iff
`HasAsymptoticDimLE n X`. -/
@[simp, grind =] theorem asymptoticDim_le_natCast_iff {n : ℕ} :
    asymptoticDim X ≤ (n : WithTop ℕ) ↔ HasAsymptoticDimLE n X := asymptoticDimSet_le_natCast_iff

@[simp, grind =] theorem asymptoticDimSet_eq_zero_iff {Y : Set X} :
    asymptoticDimSet Y = 0 ↔ HasAsymptoticDimLESet 0 Y := by
  rw [← nonpos_iff_eq_zero]; exact asymptoticDimSet_le_natCast_iff (n := 0)

/-- `asymptoticDim X = 0` iff `HasAsymptoticDimLE 0 X`. -/
@[simp, grind =] theorem asymptoticDim_eq_zero_iff :
    asymptoticDim X = 0 ↔ HasAsymptoticDimLE 0 X := asymptoticDimSet_eq_zero_iff

@[simp] theorem asymptoticDimSet_eq_top_iff {Y : Set X} :
    asymptoticDimSet Y = ⊤ ↔ ∀ n : ℕ, ¬ HasAsymptoticDimLESet n Y := by
  rw [asymptoticDimSet_def, sInf_eq_top]
  exact ⟨fun h n hn ↦ WithTop.coe_ne_top (h n ⟨n, hn, rfl⟩),
    by rintro h _ ⟨n, hn, rfl⟩; exact (h n hn).elim⟩

@[simp] theorem asymptoticDim_eq_top_iff :
    asymptoticDim X = ⊤ ↔ ∀ n : ℕ, ¬ HasAsymptoticDimLE n X := asymptoticDimSet_eq_top_iff

/-- `asymptoticDim X = 1` iff `HasAsymptoticDimLE 1 X` and `¬ HasAsymptoticDimLE 0 X`. -/
theorem asymptoticDim_eq_one_iff :
    asymptoticDim X = 1 ↔ HasAsymptoticDimLE 1 X ∧ ¬ HasAsymptoticDimLE 0 X := by
  have h1 : (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) := rfl
  refine ⟨fun h ↦ ⟨asymptoticDim_le_natCast_iff.mp (h ▸ le_rfl), fun h0 ↦
      one_ne_zero (h.symm.trans (asymptoticDim_eq_zero_iff.mpr h0))⟩,
    fun ⟨h1le, hnot0⟩ ↦ le_antisymm (h1 ▸ asymptoticDim_le_natCast_iff.mpr h1le) ?_⟩
  cases hd : asymptoticDim X with
  | top => exact le_top
  | coe m =>
    rcases m.eq_zero_or_pos with rfl | hm
    · exact (hnot0 (asymptoticDim_eq_zero_iff.mp hd)).elim
    · exact h1 ▸ WithTop.coe_le_coe.mpr hm

/-- Monotonicity of `asymptoticDimSet` under subset inclusion `A ⊆ B`. -/
@[gcongr] theorem asymptoticDimSet_mono {A B : Set X} (hAB : A ⊆ B) :
    asymptoticDimSet A ≤ asymptoticDimSet B := by
  cases hB : asymptoticDimSet B with
  | top => exact le_top
  | coe n =>
    exact asymptoticDimSet_le_natCast_iff.mpr
      ((asymptoticDimSet_le_natCast_iff.mp (hB ▸ le_rfl)).mono_set hAB)

@[simp] theorem asymptoticDimSet_empty : asymptoticDimSet (∅ : Set X) = 0 := by
  rw [asymptoticDimSet_eq_zero_iff]
  refine fun _ _ ↦ ⟨∅, ?_, fun _ ↦ Set.encard_le_one_iff.mpr fun a ↦ a.property.elim, empty_subset
      _⟩
  rw [isUniformlyBoundedFamily_iff, iUnion_of_empty]; exact isControlled_empty

end GaloisAndMonotonicity

section IndexedEquivalences

variable {X : Type u} [CoarseSpace X]

/-- Equivalence between `HasScaleColoring E n Y` and existence of `Type u`-indexed color families
for `X : Type u`. -/
theorem hasScaleColoring_iff_exists_indexed {E : SetRel X X} {n : ℕ} {Y : Set X} :
    HasScaleColoring E n Y ↔ ∃ (J : Fin (n + 1) → Type u) (U : ∀ c, J c → Set X),
      (∀ c, IsUniformlyBoundedFamily (U c)) ∧ (∀ c, IsScaleDisjoint E (U c)) ∧
      Y ⊆ ⋃ (c : Fin (n + 1)) (j : J c), U c j :=
  ⟨fun ⟨C, hBdd, hDisj, hCov⟩ ↦ ⟨fun c ↦ ↥(C c), fun c ↦ (Subtype.val : C c → Set X), hBdd,
      hDisj, hCov⟩,
    fun ⟨_, U, hBdd, hDisj, hCov⟩ ↦ hasScaleColoring_of_indexed U hBdd hDisj hCov⟩

/-- Equivalence between `HasAsymptoticDimLESet n Y` and existence of `Type u`-indexed covers for
`X : Type u`. -/
theorem hasAsymptoticDimLESet_iff_exists_indexed {n : ℕ} {Y : Set X} :
    HasAsymptoticDimLESet n Y ↔ ∀ E : SetRel X X, IsControlled E →
      ∃ (ι : Type u) (U : ι → Set X),
        IsUniformlyBoundedFamily U ∧ HasCoarseMultiplicityLE E (n + 1) U ∧ Y ⊆ ⋃ i : ι, U i :=
  ⟨fun h E hE ↦ let ⟨𝒞, hBdd, hMult, hCov⟩ := h E hE; ⟨𝒞, Subtype.val, hBdd, hMult, hCov⟩,
    fun h E hE ↦ let ⟨_, U, hBdd, hMult, hCov⟩ := h E hE
      exists_set_cover_of_indexed U hBdd hMult hCov⟩

end IndexedEquivalences

section ColoringAndZeroDim

variable {X : Type*} [CoarseSpace X]

/-- **Scale-coloring sufficiency**: if `A ⊆ X` admits an `(n + 1)`-coloring at every controlled
scale `E`, then `HasAsymptoticDimLESet n A`. -/
theorem hasAsymptoticDimLESet_of_forall_hasScaleColoring {n : ℕ} {A : Set X}
    (h : ∀ E : SetRel X X, IsControlled E → HasScaleColoring E n A) :
    HasAsymptoticDimLESet n A := by
  intro E hE
  let E₁ : SetRel X X := E ∪ SetRel.id
  have hE₁ : IsControlled E₁ := hE.union isControlled_id
  obtain ⟨C, hBdd, hDisj, hCov⟩ := h (E₁.inv ○ E₁) (hE₁.inv.comp hE₁)
  let U : (Σ c : Fin (n + 1), C c) → Set X := fun p ↦ (p.2 : Set X)
  have hBddU : IsUniformlyBoundedFamily U := by
    rw [isUniformlyBoundedFamily_iff, iUnion_sigma]; exact IsControlled.iUnion_finite hBdd
  have hCovU : A ⊆ ⋃ p : Σ c : Fin (n + 1), C c, U p := by rwa [iUnion_sigma]
  have hMultU : HasCoarseMultiplicityLE E (n + 1) U := fun x ↦ by
    let S : Set (Σ c : Fin (n + 1), C c) := {p | (E.image {x} ∩ U p).Nonempty}
    have hinj : Set.InjOn Sigma.fst S := by
      rintro ⟨c₁, s₁⟩ ⟨y₁, hy₁E, hy₁s⟩ ⟨c₂, s₂⟩ ⟨y₂, hy₂E, hy₂s⟩ (hc : c₁ = c₂); subst hc
      exact congrArg (Sigma.mk c₁) ((hDisj c₁).eq_of_mem hy₁s hy₂s
        ⟨x, Or.inl (mem_image_singleton_iff.mp hy₁E), Or.inl (mem_image_singleton_iff.mp hy₂E)⟩)
    calc S.encard
        = (Sigma.fst '' S).encard := hinj.encard_image.symm
      _ ≤ (Set.univ : Set (Fin (n + 1))).encard := Set.encard_mono (subset_univ _)
      _ = n + 1 := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
  exact exists_set_cover_of_indexed U hBddU hMultU hCovU

/-- Global form of `hasAsymptoticDimLESet_of_forall_hasScaleColoring`: if `Set.univ : Set X`
admits an `(n + 1)`-coloring at every controlled scale, then `HasAsymptoticDimLE n X`. -/
theorem hasAsymptoticDimLE_of_forall_hasScaleColoring {n : ℕ}
    (h : ∀ E : SetRel X X, IsControlled E → HasScaleColoring E n (Set.univ : Set X)) :
    HasAsymptoticDimLE n X :=
  hasAsymptoticDimLESet_of_forall_hasScaleColoring h

private lemma isControlled_iUnion_relPow_of_hasAsymptoticDimLE_zero
    (h0 : HasAsymptoticDimLE 0 X) {V : SetRel X X} (hV : IsControlled V)
    (hRefl : V.IsRefl) (hSymm : V.IsSymm) : IsControlled (⋃ k : ℕ, relPow V k) := by
  obtain ⟨𝒞, hBdd, hMult, hCov⟩ := h0 V hV
  have hstep : ∀ {x y : X} {s₁ s₂ : 𝒞}, (x, y) ∈ V → x ∈ (s₁ : Set X) → y ∈ (s₂ : Set X) →
      s₁ = s₂ := fun {x y s₁ s₂} hxy hx hy ↦
    Set.encard_le_one_iff.mp (hMult y) s₁ s₂
      ⟨x, mem_image_singleton_iff.mpr (hSymm.symm x y hxy), hx⟩
      ⟨y, mem_image_singleton_iff.mpr (hRefl.refl y), hy⟩
  have hpow : ∀ (k : ℕ) {x y : X}, (x, y) ∈ relPow V k →
      ∃ s : 𝒞, x ∈ (s : Set X) ∧ y ∈ (s : Set X) := by
    intro k; induction k with
    | zero =>
      intro x y hxy; rw [relPow_zero, SetRel.mem_id] at hxy; subst hxy
      obtain ⟨s, hs⟩ := mem_iUnion.mp (hCov (mem_univ x)); exact ⟨s, hs, hs⟩
    | succ _ ih =>
      rintro x z ⟨y, hxy, hyz⟩
      obtain ⟨s₁, hx₁, hy₁⟩ := ih hxy; obtain ⟨s₂, hz₂⟩ := mem_iUnion.mp (hCov (mem_univ z))
      exact ⟨s₁, hx₁, hstep hyz hy₁ hz₂ ▸ hz₂⟩
  refine hBdd.mono (iUnion_subset fun k ⟨x, y⟩ hxy ↦ ?_)
  obtain ⟨s, hx, hy⟩ := hpow k hxy; exact mem_iUnion.mpr ⟨s, hx, hy⟩

private lemma scaleDisjoint_cover_of_forall_iUnion_relPow
    (hPow : ∀ V : SetRel X X, IsControlled V → V.IsRefl → V.IsSymm →
      IsControlled (⋃ k : ℕ, relPow V k)) {E : SetRel X X} (hE : IsControlled E) :
    ∃ 𝒞 : Set (Set X), IsUniformlyBoundedFamily (Subtype.val : 𝒞 → Set X) ∧
      IsScaleDisjoint E (Subtype.val : 𝒞 → Set X) ∧ (Set.univ : Set X) ⊆ ⋃ s : 𝒞, (s : Set X) := by
  let V : SetRel X X := SetRel.id ∪ E ∪ E.inv
  have hSymm : V.IsSymm := isSymm_id_union_inv E
  let W : SetRel X X := ⋃ k : ℕ, relPow V k
  have hW : IsControlled W := hPow V hE.symm_refl_superset (isRefl_id_union_inv E) hSymm
  have hW_symm : ∀ {x y : X}, (x, y) ∈ W → (y, x) ∈ W := fun {x y} hxy ↦ by
    rcases mem_iUnion.mp hxy with ⟨k, hk⟩
    have hinv : (y, x) ∈ (relPow V k).inv := hk
    rw [@relPow_inv_of_isSymm X V hSymm k] at hinv; exact mem_iUnion.mpr ⟨k, hinv⟩
  have hW_trans : ∀ {x y z : X}, (x, y) ∈ W → (y, z) ∈ W → (x, z) ∈ W := fun {x y z} hxy hyz ↦ by
    rcases mem_iUnion.mp hxy with ⟨k₁, hk₁⟩; rcases mem_iUnion.mp hyz with ⟨k₂, hk₂⟩
    exact mem_iUnion.mpr ⟨k₁ + k₂, (relPow_add V k₁ k₂).symm ▸ ⟨y, hk₁, hk₂⟩⟩
  let U : X → Set X := fun x ↦ W.image {x}
  have hBddU : IsUniformlyBoundedFamily U := hW.mono (iUnion_subset fun _ ⟨_, _⟩ ⟨hy₁, hy₂⟩ ↦
    hW_trans (hW_symm (mem_image_singleton_iff.mp hy₁)) (mem_image_singleton_iff.mp hy₂))
  refine ⟨Set.range U, hBddU.range, isScaleDisjoint_iff.mpr ?_, fun x _ ↦
    mem_iUnion.mpr ⟨⟨U x, x, rfl⟩, mem_image_singleton_iff.mpr (mem_iUnion.mpr ⟨0, rfl⟩)⟩⟩
  rintro ⟨_, ⟨x₁, rfl⟩⟩ ⟨_, ⟨x₂, rfl⟩⟩ y₁ y₂ hne hy₁ hy₂ hy₁y₂
  apply hne; apply Subtype.ext; ext z; simp only [U, mem_image_singleton_iff]
  have hy₁y₂W : (y₁, y₂) ∈ W := mem_iUnion.mpr ⟨1, (relPow_one V).symm ▸ Or.inl (Or.inr hy₁y₂)⟩
  have hx₁x₂ : (x₁, x₂) ∈ W :=
    hW_trans (hW_trans (mem_image_singleton_iff.mp hy₁) hy₁y₂W)
      (hW_symm (mem_image_singleton_iff.mp hy₂))
  exact ⟨fun hx₁z ↦ hW_trans (hW_symm hx₁x₂) hx₁z, fun hx₂z ↦ hW_trans hx₁x₂ hx₂z⟩

/-- `asymptoticDim X = 0` iff for every controlled relation `E`, `X` admits a uniformly
controlled-bounded `E`-disjoint cover. -/
theorem asymptoticDim_eq_zero_iff_scaleDisjoint :
    asymptoticDim X = 0 ↔ ∀ E : SetRel X X, IsControlled E → ∃ 𝒞 : Set (Set X),
      IsUniformlyBoundedFamily (Subtype.val : 𝒞 → Set X) ∧
      IsScaleDisjoint E (Subtype.val : 𝒞 → Set X) ∧ (Set.univ : Set X) ⊆ ⋃ s : 𝒞, (s : Set X) := by
  rw [asymptoticDim_eq_zero_iff]
  refine ⟨fun h0 E hE ↦ scaleDisjoint_cover_of_forall_iUnion_relPow
    (fun V hV hR hS ↦ isControlled_iUnion_relPow_of_hasAsymptoticDimLE_zero (V := V) h0 hV hR hS)
    hE, fun h ↦ hasAsymptoticDimLE_of_forall_hasScaleColoring fun E hE ↦ ?_⟩
  obtain ⟨𝒞, hBdd, hDisj, hCov⟩ := h E hE
  refine ⟨fun _ ↦ 𝒞, fun _ ↦ hBdd, fun _ ↦ hDisj, hCov.trans fun x hx ↦ ?_⟩
  rcases mem_iUnion.mp hx with ⟨s, hxs⟩; exact mem_iUnion₂.mpr ⟨0, s, hxs⟩

/-- `asymptoticDim X = 0` iff for every reflexive symmetric controlled relation `V`, the transitive
closure `⋃ k : ℕ, relPow V k` is controlled. -/
theorem asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled :
    asymptoticDim X = 0 ↔ ∀ V : SetRel X X, IsControlled V → V.IsRefl → V.IsSymm →
      IsControlled (⋃ k : ℕ, relPow V k) :=
  ⟨fun h0 V hV hR hS ↦ isControlled_iUnion_relPow_of_hasAsymptoticDimLE_zero (V := V)
      (asymptoticDim_eq_zero_iff.mp h0) hV hR hS,
    fun hPow ↦ asymptoticDim_eq_zero_iff_scaleDisjoint.mpr fun _ hE ↦
      scaleDisjoint_cover_of_forall_iUnion_relPow hPow hE⟩

end ColoringAndZeroDim

section SubspaceAndUnion

variable {X : Type*} [CoarseSpace X]

/-- Subspace invariance of `HasAsymptoticDimLESet`: `HasAsymptoticDimLESet n A` in `X` iff `A`
equipped with `Subtype.instCoarseSpace` satisfies `HasAsymptoticDimLE n A`. -/
theorem hasAsymptoticDimLESet_iff_subtype {n : ℕ} {A : Set X} :
    HasAsymptoticDimLESet n A ↔ HasAsymptoticDimLE n A := by
  refine ⟨fun hA E hE ↦ ?_, fun hSub E hE ↦ ?_⟩
  · let E' : SetRel X X := Prod.map (Subtype.val : A → X) Subtype.val '' E
    obtain ⟨𝒞, hBdd, hMult, hCov⟩ := hA E' (isControlled_subtype_iff.mp hE)
    let U : 𝒞 → Set A := fun s ↦ (Subtype.val : A → X) ⁻¹' (s : Set X)
    have hBddU : IsUniformlyBoundedFamily U := by
      rw [isUniformlyBoundedFamily_iff, isControlled_subtype_iff]; refine hBdd.mono ?_
      rintro _ ⟨⟨_, _⟩, hmem, rfl⟩
      rcases mem_iUnion.mp hmem with ⟨s, ha₁, ha₂⟩; exact mem_iUnion.mpr ⟨s, ha₁, ha₂⟩
    have hMultU : HasCoarseMultiplicityLE E (n + 1) U := fun a ↦
      (Set.encard_mono (show {s : 𝒞 | (E.image {a} ∩ U s).Nonempty} ⊆
          {s : 𝒞 | (E'.image {a.val} ∩ (s : Set X)).Nonempty} from fun _ ⟨b, hbE, hbs⟩ ↦
        ⟨b.val, mem_image_singleton_iff.mpr ⟨(a, b), mem_image_singleton_iff.mp hbE, rfl⟩,
          hbs⟩)).trans
        (hMult a.val)
    exact exists_set_cover_of_indexed U hBddU hMultU fun a _ ↦
      let ⟨s, hs⟩ := mem_iUnion.mp (hCov a.property); mem_iUnion.mpr ⟨s, hs⟩
  · let F_A : SetRel A A := Prod.map (Subtype.val : A → X) Subtype.val ⁻¹' (E.inv ○ E)
    obtain ⟨𝒞, hBdd, hMult, hCov⟩ := hSub F_A (isControlled_comap_preimage (hE.inv.comp hE))
    let U : 𝒞 → Set X := fun t ↦ (Subtype.val : A → X) '' (t : Set A)
    have hBddU : IsUniformlyBoundedFamily U := by
      refine (isControlled_subtype_iff.mp hBdd).mono (iUnion_subset fun t ↦ ?_)
      rintro ⟨_, _⟩ ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩
      exact ⟨(a₁, a₂), mem_iUnion.mpr ⟨t, ha₁, ha₂⟩, rfl⟩
    have hMultU : HasCoarseMultiplicityLE E (n + 1) U := fun x ↦ by
      by_cases hne : (E.image {x} ∩ A).Nonempty
      · rcases hne with ⟨y₀, hy₀E, hy₀A⟩
        have hsub : {t : 𝒞 | (E.image {x} ∩ U t).Nonempty} ⊆
            {t : 𝒞 | (F_A.image {⟨y₀, hy₀A⟩} ∩ (t : Set A)).Nonempty} := by
          rintro t ⟨_, hyE, ⟨b, hbt, rfl⟩⟩
          exact ⟨b, mem_image_singleton_iff.mpr ⟨x, (mem_image_singleton_iff (E := E)).mp hy₀E,
            (mem_image_singleton_iff (E := E)).mp hyE⟩, hbt⟩
        exact (Set.encard_mono hsub).trans (hMult ⟨y₀, hy₀A⟩)
      · have hemp : {t : 𝒞 | (E.image {x} ∩ U t).Nonempty} = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr ?_
          rintro _ ⟨_, hyE, ⟨b, _, rfl⟩⟩; exact hne ⟨b.val, hyE, b.property⟩
        rw [hemp, Set.encard_empty]; exact bot_le
    exact exists_set_cover_of_indexed U hBddU hMultU fun x hx ↦
      let ⟨t, ht⟩ := mem_iUnion.mp (hCov (mem_univ (⟨x, hx⟩ : A)))
      mem_iUnion.mpr ⟨t, ⟨x, hx⟩, ht, rfl⟩

/-- Subspace invariance of `asymptoticDimSet`: the relative asymptotic dimension of `A ⊆ X`
coincides with `asymptoticDim A` for the pullback coarse structure `Subtype.instCoarseSpace`. -/
theorem asymptoticDimSet_eq_asymptoticDim_subtype (A : Set X) :
    asymptoticDimSet A = asymptoticDim A := by
  simp_rw [asymptoticDim_def, asymptoticDimSet_def, hasAsymptoticDimLESet_univ_iff,
    hasAsymptoticDimLESet_iff_subtype]

/-- **Bell–Dranishnikov binary union theorem** (`HasAsymptoticDimLESet` form): if
`HasAsymptoticDimLESet n A` and `HasAsymptoticDimLESet n B`, then
`HasAsymptoticDimLESet n (A ∪ B)`. -/
theorem HasAsymptoticDimLESet.union {n : ℕ} {A B : Set X}
    (hA : HasAsymptoticDimLESet n A) (hB : HasAsymptoticDimLESet n B) :
    HasAsymptoticDimLESet n (A ∪ B) := by
  classical
  intro E hE
  let V : SetRel X X := SetRel.id ∪ E ∪ E.inv
  have hV : IsControlled V := hE.symm_refl_superset
  have hV_refl : V.IsRefl := isRefl_id_union_inv E
  have hV_symm : V.IsSymm := isSymm_id_union_inv E
  obtain ⟨𝒞A, hBddA, hMultA, hCovA⟩ := hA V hV
  obtain ⟨DA, hDA, hDA_refl, hDA_symm, hU_DA⟩ := hBddA.exists_symm_refl_gauge
  let V₂ : SetRel X X := V ○ V
  have hV₂ : IsControlled V₂ := hV.comp hV
  let W : SetRel X X := V ○ (DA ○ V₂)
  obtain ⟨𝒞B, hBddB, hMultB, hCovB⟩ := hB W (hV.comp (hDA.comp hV₂))
  obtain ⟨DB, hDB, _, _, hB_DB⟩ := hBddB.exists_symm_refl_gauge
  let P : 𝒞A → Prop := fun i ↦ ∃ j : 𝒞B, (V₂.image (i : Set X) ∩ (j : Set X)).Nonempty
  let pickJ : {i : 𝒞A // P i} → 𝒞B := fun i ↦ Classical.choose i.property
  let Btilde : 𝒞B → Set X := fun j ↦
    (j : Set X) ∪ ⋃ (i : {i : 𝒞A // P i}) (_ : pickJ i = j), (i.val : Set X)
  have hBridge : ∀ (j : 𝒞B) {z : X}, z ∈ Btilde j → ∃ b ∈ (j : Set X), (z, b) ∈ DA ○ V₂ := by
    rintro j z (hzj | hzu)
    · exact ⟨z, hzj, z, hDA_refl.refl z, z, hV_refl.refl z, hV_refl.refl z⟩
    · rcases mem_iUnion₂.mp hzu with ⟨i, rfl, hzi⟩
      rcases Classical.choose_spec i.property with ⟨b, ⟨u', hu'i, hu'b⟩, hbj⟩
      exact ⟨b, hbj, u', hU_DA i.val ⟨hzi, hu'i⟩, hu'b⟩
  let K := {i : 𝒞A // ¬ P i} ⊕ 𝒞B
  let C : K → Set X := Sum.elim (fun i ↦ (i.val : Set X)) Btilde
  have hBdd_tilde : IsUniformlyBoundedFamily Btilde := by
    refine (((hDA.comp hV₂).comp hDB).comp (hV₂.comp hDA)).mono (iUnion_subset fun j ↦ ?_)
    rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
    obtain ⟨b₁, hb₁, hz₁b₁⟩ := hBridge j hz₁
    obtain ⟨b₂, hb₂, ⟨u₂, hz₂u₂, v₂, hu₂v₂, hv₂b₂⟩⟩ := hBridge j hz₂
    exact ⟨b₂, ⟨b₁, hz₁b₁, hB_DB j ⟨hb₁, hb₂⟩⟩,
      u₂, ⟨v₂, hV_symm.symm v₂ b₂ hv₂b₂, hV_symm.symm u₂ v₂ hu₂v₂⟩, hDA_symm.symm z₂ u₂ hz₂u₂⟩
  have hBddC : IsUniformlyBoundedFamily C := (hBddA.comp Subtype.val).sumElim hBdd_tilde
  have hCovC : A ∪ B ⊆ ⋃ k : K, C k := union_subset
    (fun x hx ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hCovA hx)
      by_cases hi : P i
      · exact mem_iUnion.mpr ⟨Sum.inr (pickJ ⟨i, hi⟩), Or.inr (mem_iUnion₂.mpr ⟨⟨i, hi⟩, rfl, hxi⟩)⟩
      · exact mem_iUnion.mpr ⟨Sum.inl ⟨i, hi⟩, hxi⟩)
    (fun x hx ↦ let ⟨j, hxj⟩ := mem_iUnion.mp (hCovB hx); mem_iUnion.mpr ⟨Sum.inr j, Or.inl hxj⟩)
  have hMultV : HasCoarseMultiplicityLE V (n + 1) C := fun x ↦ by
    let SK : Set K := {k | (V.image {x} ∩ C k).Nonempty}
    by_cases hOut : ∃ i₀ : {i : 𝒞A // ¬ P i}, (V.image {x} ∩ (i₀.val : Set X)).Nonempty
    · obtain ⟨i₀, u₀, hu₀V, hu₀i⟩ := hOut
      have hinr : ∀ {j : 𝒞B}, Sum.inr j ∈ SK →
          ∃ i : {i : 𝒞A // P i}, pickJ i = j ∧ (V.image {x} ∩ (i.val : Set X)).Nonempty := by
        rintro j ⟨y, hyV, hyj | hyu⟩
        · exact (i₀.property ⟨j, y, ⟨u₀, hu₀i, x, hV_symm.symm x u₀
            (mem_image_singleton_iff.mp hu₀V),
            mem_image_singleton_iff.mp hyV⟩, hyj⟩).elim
        · rcases mem_iUnion₂.mp hyu with ⟨i, hij, hyi⟩; exact ⟨i, hij, y, hyV, hyi⟩
      let f : K → 𝒞A := fun
        | Sum.inl i => i.val
        | Sum.inr j => if hj : Sum.inr j ∈ SK then (Classical.choose (hinr hj)).val else i₀.val
      have hf_sub : f '' SK ⊆ {i : 𝒞A | (V.image {x} ∩ (i : Set X)).Nonempty} := by
        rintro _ ⟨i | j, hk, rfl⟩
        · exact hk
        · simp only [f, hk, ↓reduceDIte]; exact (Classical.choose_spec (hinr hk)).2
      have hf_inj : Set.InjOn f SK := by
        rintro (i₁ | j₁) h₁ (i₂ | j₂) h₂ hEq
        · exact congrArg Sum.inl (Subtype.ext hEq)
        · simp only [f, h₂, ↓reduceDIte] at hEq
          exact (i₁.property (hEq.symm ▸ (Classical.choose (hinr h₂)).property)).elim
        · simp only [f, h₁, ↓reduceDIte] at hEq
          exact (i₂.property (hEq ▸ (Classical.choose (hinr h₁)).property)).elim
        · simp only [f, h₁, h₂, ↓reduceDIte] at hEq
          have hj₁ := (Classical.choose_spec (hinr h₁)).1
          have hj₂ := (Classical.choose_spec (hinr h₂)).1
          exact congrArg Sum.inr (hj₁.symm.trans ((congrArg pickJ (Subtype.ext hEq)).trans hj₂))
      exact hf_inj.encard_image.symm.le.trans ((Set.encard_mono hf_sub).trans (hMultA x))
    · push Not at hOut
      let SB : Set 𝒞B := {j | (W.image {x} ∩ (j : Set X)).Nonempty}
      have hsub : SK ⊆ Sum.inr '' SB := by
        rintro (i | j) hk
        · exact (hk.ne_empty (hOut i)).elim
        · rcases hk with ⟨y, hyV, hyBt⟩
          obtain ⟨b, hbj, hyb⟩ := hBridge j hyBt
          exact ⟨j, ⟨b, mem_image_singleton_iff.mpr ⟨y, mem_image_singleton_iff.mp hyV, hyb⟩,
            hbj⟩, rfl⟩
      exact (Set.encard_mono hsub).trans ((Set.encard_image_le Sum.inr SB).trans (hMultB x))
  exact exists_set_cover_of_indexed C hBddC
    (hMultV.anti_rel (subset_union_right.trans subset_union_left)) hCovC

/-- **Bell–Dranishnikov binary union formula**: for any subsets `A, B ⊆ X` of a coarse space,
`asymptoticDimSet (A ∪ B) = max (asymptoticDimSet A) (asymptoticDimSet B)`. -/
theorem asymptoticDimSet_union (A B : Set X) :
    asymptoticDimSet (A ∪ B) = max (asymptoticDimSet A) (asymptoticDimSet B) := by
  refine le_antisymm ?_
    (max_le (asymptoticDimSet_mono subset_union_left) (asymptoticDimSet_mono subset_union_right))
  cases hm : max (asymptoticDimSet A) (asymptoticDimSet B) with
  | top => exact le_top
  | coe n =>
    exact asymptoticDimSet_le_natCast_iff.mpr
      ((asymptoticDimSet_le_natCast_iff.mp ((le_max_left _ _).trans_eq hm)).union
        (asymptoticDimSet_le_natCast_iff.mp ((le_max_right _ _).trans_eq hm)))

end SubspaceAndUnion

section ZeroDimAndLengthSpaces

/-- Every coarsely bounded space (`IsSmall (Set.univ : Set X)`) has asymptotic dimension `0`. -/
theorem asymptoticDim_eq_zero_of_isSmall_univ {X : Type*} [CoarseSpace X]
    (h : IsSmall (Set.univ : Set X)) : asymptoticDim X = 0 :=
  asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled.mpr fun _ _ _ _ ↦
    ((isSmall_def (Set.univ : Set X)).mp h).mono fun ⟨x, y⟩ _ ↦ ⟨mem_univ x, mem_univ y⟩

/-- The indiscrete coarse space `(X, ⊤)` has asymptotic dimension `0`. -/
@[simp] theorem asymptoticDim_top (X : Type*) : @asymptoticDim X ⊤ = 0 :=
  @asymptoticDim_eq_zero_of_isSmall_univ X ⊤ ((@isSmall_def X ⊤ Set.univ).mpr (isControlled_top _))

/-- Every discrete coarse space `(X, ⊥)` has asymptotic dimension `0`. -/
@[simp] theorem asymptoticDim_bot (X : Type*) : @asymptoticDim X ⊥ = 0 := by
  refine (@asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled X ⊥).mpr fun V hV _ _ ↦ ?_
  rw [isControlled_bot_iff] at hV ⊢
  refine iUnion_subset fun k ↦ ?_
  induction k with
  | zero => exact Subset.rfl
  | succ _ ih =>
    rintro ⟨_, _⟩ ⟨_, hxy, hyz⟩; exact (SetRel.mem_id.mp (ih hxy)).trans (SetRel.mem_id.mp (hV hyz))

/-- Every bounded pseudometric space has asymptotic dimension `0` in `ofPseudoMetricSpace X`. -/
theorem asymptoticDim_ofPseudoMetricSpace_of_boundedSpace {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] : @asymptoticDim X (ofPseudoMetricSpace X) = 0 :=
  @asymptoticDim_eq_zero_of_isSmall_univ X (ofPseudoMetricSpace X)
    (isSmall_ofPseudoMetricSpace_iff.mpr BoundedSpace.bounded_univ)

/-- Every ultrametric pseudometric space (`IsUltrametricDist X`) has asymptotic dimension `0` in
`ofPseudoMetricSpace X`. -/
theorem asymptoticDim_ofPseudoMetricSpace_of_isUltrametricDist {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] : @asymptoticDim X (ofPseudoMetricSpace X) = 0 := by
  refine (@asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled X (ofPseudoMetricSpace X)).mpr
    fun V hV _ _ ↦ ?_
  rcases isControlled_ofPseudoMetricSpace_iff.mp hV with ⟨R, hR₀, hVR⟩
  have hpow : ∀ (k : ℕ) (p : X × X), p ∈ relPow V k → dist p.1 p.2 ≤ R := by
    intro k; induction k with
    | zero => intro p hp; rw [SetRel.mem_id.mp hp, dist_self]; exact hR₀
    | succ _ ih =>
      rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      exact (dist_triangle_max x y z).trans (max_le (ih (x, y) hxy) (hVR (y, z) hyz))
  refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun p hp ↦ ?_⟩
  rcases mem_iUnion.mp hp with ⟨k, hpk⟩; exact hpow k p hpk

private lemma unitEntourage_controlled_refl_symm (X : Type*) [PseudoMetricSpace X] :
    @IsControlled X (ofPseudoMetricSpace X) {p : X × X | dist p.1 p.2 ≤ 1} ∧
      SetRel.IsRefl {p : X × X | dist p.1 p.2 ≤ 1} ∧
      SetRel.IsSymm {p : X × X | dist p.1 p.2 ≤ 1} :=
  ⟨isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ hp ↦ hp⟩,
    ⟨fun x ↦ by change dist x x ≤ 1; rw [dist_self]; exact zero_le_one⟩,
    ⟨fun x y hxy ↦ by change dist y x ≤ 1; rwa [dist_comm]⟩⟩

private lemma chain_mem_relPow {X : Type*} {V : SetRel X X} (u : ℕ → X) {m : ℕ}
    (hstep : ∀ k < m, (u k, u (k + 1)) ∈ V) : ∀ j ≤ m, (u 0, u j) ∈ relPow V j
  | 0, _ => rfl
  | j + 1, hj =>
    ⟨u j, chain_mem_relPow u hstep j (Nat.le_of_succ_le hj), hstep j (Nat.lt_of_succ_le hj)⟩

/-- On any length pseudometric space (`TauCeti.IsLengthSpace X`), the metric coarse structure
`ofPseudoMetricSpace X` has asymptotic dimension `0` if and only if `BoundedSpace X`. -/
theorem asymptoticDim_ofPseudoMetricSpace_eq_zero_iff_boundedSpace_of_isLengthSpace {X : Type*}
    [PseudoMetricSpace X] [TauCeti.IsLengthSpace X] :
    @asymptoticDim X (ofPseudoMetricSpace X) = 0 ↔ BoundedSpace X := by
  classical
  refine ⟨fun h0 ↦ ?_, fun _ ↦ asymptoticDim_ofPseudoMetricSpace_of_boundedSpace⟩
  let V : SetRel X X := {p : X × X | dist p.1 p.2 ≤ 1}
  obtain ⟨hV, hRefl, hSymm⟩ := unitEntourage_controlled_refl_symm X
  have hPow := (@asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled X (ofPseudoMetricSpace X)).mp
    h0 V hV hRefl hSymm
  rcases isControlled_ofPseudoMetricSpace_iff.mp hPow with ⟨R, _, hR⟩
  refine ⟨Metric.isBounded_iff.mpr ⟨R, fun x _ y _ ↦ ?_⟩⟩
  let m : ℕ := ⌊dist x y⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hd_lt_m : dist x y < (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (dist x y)
  obtain ⟨γ, hγ, hlen⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hd_lt_m
  have hBV : BoundedVariationOn γ (Icc 0 1) := (hlen.trans_le le_top).ne
  let L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLm : L ≤ m := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen.le).trans_eq
    (ENNReal.toReal_ofReal hm_pos_real.le)
  let v : ℝ → ℝ := variationOnFromTo γ (Icc 0 1) 0
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hv0 : v 0 = 0 := variationOnFromTo.self γ (Icc 0 1) 0
  have hv1 : v 1 = L := by simp [v, L, variationOnFromTo.eq_of_le γ (Icc 0 1) zero_le_one]
  have hv_cont : ContinuousOn v (Icc 0 1) := fun t ht ↦
    (hBV.locallyBoundedVariationOn.continuousWithinAt_variationOnFromTo_iff h0I ht).mpr
      (hγ.continuousOn t ht)
  have hsub_img : Icc 0 L ⊆ v '' Icc 0 1 := by
    simpa only [hv0, hv1] using intermediate_value_Icc zero_le_one hv_cont
  have hval_mem : ∀ {k : ℕ}, k ≤ m → (k : ℝ) / m * L ∈ Icc 0 L := fun hk ↦
    ⟨by positivity,
      mul_le_of_le_one_left hL0 (div_le_one_of_le₀ (Nat.cast_le.mpr hk) hm_pos_real.le)⟩
  let sampleTime : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else if k = m then 1
    else if hk : k ≤ m then Classical.choose (hsub_img (hval_mem hk)) else 0
  have ht_mem : ∀ k ≤ m, sampleTime k ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
    dsimp only [sampleTime]; split_ifs
    exacts [h0I, right_mem_Icc.mpr zero_le_one, (Classical.choose_spec (hsub_img (hval_mem hk))).1]
  have hv_eq : ∀ k ≤ m, v (sampleTime k) = (k : ℝ) / m * L := by
    intro k hk; dsimp only [sampleTime]; split_ifs with hk0 hkm
    · simp [hk0, hv0]
    · rw [hkm, hv1, div_self hm_pos_real.ne', one_mul]
    · exact (Classical.choose_spec (hsub_img (hval_mem hk))).2
  have hstep : ∀ k < m, (γ (sampleTime k), γ (sampleTime (k + 1))) ∈ V := fun k hk ↦ by
    change dist (γ (sampleTime k)) (γ (sampleTime (k + 1))) ≤ 1
    have hd_var : dist (γ (sampleTime k)) (γ (sampleTime (k + 1))) ≤
        |v (sampleTime k) - v (sampleTime (k + 1))| :=
      hBV.locallyBoundedVariationOn.dist_le_abs_sub_variationOnFromTo
        h0I (ht_mem k hk.le) (ht_mem (k + 1) (Nat.succ_le_of_lt hk))
    rw [hv_eq k hk.le, hv_eq (k + 1) (Nat.succ_le_of_lt hk)] at hd_var
    have hdiff : (k : ℝ) / m * L - ((k + 1 : ℕ) : ℝ) / m * L = -(L / m) := by push_cast; ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hL0 hm_pos_real.le)] at hd_var
    exact hd_var.trans (div_le_one_of_le₀ hLm hm_pos_real.le)
  have hchain := chain_mem_relPow (fun k ↦ γ (sampleTime k)) hstep m le_rfl
  simp only [sampleTime, ↓reduceIte, hγ.source, hm_pos.ne', hγ.target] at hchain
  exact hR (x, y) (mem_iUnion.mpr ⟨m, hchain⟩)

private lemma dist_zero_natCast_int (m : ℕ) : dist (0 : ℤ) (m : ℤ) = (m : ℝ) := by
  rw [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg m)]

private lemma dist_natCast_succ_int (k : ℕ) : dist (k : ℤ) (((k + 1 : ℕ) : ℤ)) = 1 := by
  rw [Int.dist_eq]; push_cast; rw [sub_add_cancel_left, abs_neg, abs_one]

/-- `(ℤ, ofPseudoMetricSpace ℤ)` does not satisfy `HasAsymptoticDimLE 0`. -/
theorem not_hasAsymptoticDimLE_zero_int : ¬ @HasAsymptoticDimLE 0 ℤ (ofPseudoMetricSpace ℤ) := by
  intro h0
  obtain ⟨hV, hRefl, hSymm⟩ := unitEntourage_controlled_refl_symm ℤ
  have hPow := @isControlled_iUnion_relPow_of_hasAsymptoticDimLE_zero ℤ (ofPseudoMetricSpace ℤ)
    h0 _ hV hRefl hSymm
  rcases isControlled_ofPseudoMetricSpace_iff.mp hPow with ⟨R, _, hR⟩
  obtain ⟨m, hm⟩ := exists_nat_gt R
  have hle : dist (0 : ℤ) (m : ℤ) ≤ R := hR (0, m) (mem_iUnion.mpr
    ⟨m, chain_mem_relPow (fun k : ℕ ↦ (k : ℤ)) (fun k _ ↦ (dist_natCast_succ_int k).le) m le_rfl⟩)
  exact hm.not_ge (dist_zero_natCast_int m ▸ hle)

/-- The asymptotic dimension of `(ℤ, ofPseudoMetricSpace ℤ)` is nonzero. -/
theorem asymptoticDim_ofPseudoMetricSpace_int_ne_zero :
    @asymptoticDim ℤ (ofPseudoMetricSpace ℤ) ≠ 0 :=
  fun h ↦ not_hasAsymptoticDimLE_zero_int
    ((@asymptoticDim_eq_zero_iff ℤ (ofPseudoMetricSpace ℤ)).mp h)

end ZeroDimAndLengthSpaces

section IntAndRealDimension

private def realColoringInterval (R : ℝ) (c : Fin 2) (k : ℤ) : Set ℝ :=
  Ico ((2 * (k : ℝ) + (c.val : ℝ)) * (R + 1)) ((2 * (k : ℝ) + (c.val : ℝ) + 1) * (R + 1))

private lemma dist_le_of_mem_realColoringInterval {R : ℝ} {c : Fin 2} {k : ℤ} {x y : ℝ}
    (hx : x ∈ realColoringInterval R c k) (hy : y ∈ realColoringInterval R c k) :
    dist x y ≤ R + 1 := by
  rcases hx with ⟨hx₁, hx₂⟩; rcases hy with ⟨hy₁, hy₂⟩
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

private lemma isScaleDisjoint_realColoringInterval {R : ℝ} (hR : 0 ≤ R) (c : Fin 2) :
    IsScaleDisjoint {p : ℝ × ℝ | dist p.1 p.2 ≤ R} (realColoringInterval R c) := by
  rw [isScaleDisjoint_iff]; intro k₁ k₂ x y hk ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ hxy
  change dist x y ≤ R at hxy; rw [Real.dist_eq, abs_le] at hxy
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

private lemma mem_iUnion_realColoringInterval {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    x ∈ ⋃ (c : Fin 2) (k : ℤ), realColoringInterval R c k := by
  have hL : 0 < R + 1 := by linarith
  let m : ℤ := ⌊x / (R + 1)⌋
  have hm₁ : (m : ℝ) * (R + 1) ≤ x := (le_div_iff₀ hL).mp (Int.floor_le (x / (R + 1)))
  have hm₂ : x < ((m : ℝ) + 1) * (R + 1) := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / (R + 1)))
  let k : ℤ := m / 2
  have hdiv := Int.mul_ediv_add_emod m 2
  rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
  · have hmk : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : m = 2 * k)
    rw [hmk] at hm₁ hm₂; exact mem_iUnion₂.mpr ⟨0, k, by simpa using hm₁, by simpa using hm₂⟩
  · have hmk : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : m = 2 * k + 1)
    rw [hmk] at hm₁ hm₂; exact mem_iUnion₂.mpr ⟨1, k, by simpa using hm₁, by simpa using hm₂⟩

/-- `(ℝ, ofPseudoMetricSpace ℝ)` has asymptotic dimension at most `1`. -/
theorem hasAsymptoticDimLE_one_real : @HasAsymptoticDimLE 1 ℝ (ofPseudoMetricSpace ℝ) := by
  refine @hasAsymptoticDimLE_of_forall_hasScaleColoring ℝ (ofPseudoMetricSpace ℝ) 1 fun E hE ↦ ?_
  rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hER⟩
  refine @hasScaleColoring_of_indexed ℝ (ofPseudoMetricSpace ℝ) E 1 Set.univ (fun _ ↦ ℤ)
    (realColoringInterval R) (fun c ↦ isControlled_ofPseudoMetricSpace_iff.mpr ⟨R + 1,
      by positivity, fun p hp ↦ let ⟨_, hpk⟩ := mem_iUnion.mp hp
        dist_le_of_mem_realColoringInterval hpk.1 hpk.2⟩)
    (fun c ↦ (isScaleDisjoint_realColoringInterval hR₀ c).anti_rel fun p hp ↦ hER p hp)
    fun x _ ↦ mem_iUnion_realColoringInterval hR₀ x

/-- `(ℝ, ofPseudoMetricSpace ℝ)` has exact asymptotic dimension `1`. -/
@[simp] theorem asymptoticDim_ofPseudoMetricSpace_real :
    @asymptoticDim ℝ (ofPseudoMetricSpace ℝ) = 1 :=
  (@asymptoticDim_eq_one_iff ℝ (ofPseudoMetricSpace ℝ)).mpr ⟨hasAsymptoticDimLE_one_real, fun h0 ↦
    Bornology.not_boundedSpace_real
      (asymptoticDim_ofPseudoMetricSpace_eq_zero_iff_boundedSpace_of_isLengthSpace.mp
        ((@asymptoticDim_eq_zero_iff ℝ (ofPseudoMetricSpace ℝ)).mpr h0))⟩

private lemma hasScaleColoring_one_int {E : SetRel ℤ ℤ}
    (hE : @IsControlled ℤ (ofPseudoMetricSpace ℤ) E) :
    @HasScaleColoring ℤ (ofPseudoMetricSpace ℤ) E 1 Set.univ := by
  rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hER⟩
  let U : Fin 2 → ℤ → Set ℤ := fun c k ↦ ((↑) : ℤ → ℝ) ⁻¹' realColoringInterval R c k
  refine @hasScaleColoring_of_indexed ℤ (ofPseudoMetricSpace ℤ) E 1 Set.univ (fun _ ↦ ℤ) U
    (fun c ↦ isControlled_ofPseudoMetricSpace_iff.mpr ⟨R + 1, by positivity, fun p hp ↦ by
      rcases mem_iUnion.mp hp with ⟨k, hp₁, hp₂⟩
      rw [Int.dist_eq, ← Real.dist_eq]; exact dist_le_of_mem_realColoringInterval hp₁ hp₂⟩)
    (fun c ↦ isScaleDisjoint_iff.mpr fun {k₁ k₂ z₁ z₂} hk hz₁ hz₂ hzE ↦
      isScaleDisjoint_iff.mp (isScaleDisjoint_realColoringInterval hR₀ c) hk hz₁ hz₂
        (show dist (z₁ : ℝ) (z₂ : ℝ) ≤ R by
          rw [Real.dist_eq, ← Int.dist_eq]; exact hER (z₁, z₂) hzE))
    fun z _ ↦ let ⟨c, k, hzk⟩ := mem_iUnion₂.mp (mem_iUnion_realColoringInterval hR₀ (z : ℝ))
      mem_iUnion₂.mpr ⟨c, k, hzk⟩

/-- `(ℤ, ofPseudoMetricSpace ℤ)` has asymptotic dimension at most `1`. -/
theorem hasAsymptoticDimLE_one_int : @HasAsymptoticDimLE 1 ℤ (ofPseudoMetricSpace ℤ) :=
  @hasAsymptoticDimLE_of_forall_hasScaleColoring ℤ (ofPseudoMetricSpace ℤ) 1
    fun _ hE ↦ hasScaleColoring_one_int hE

/-- `(ℤ, ofPseudoMetricSpace ℤ)` has exact asymptotic dimension `1`. -/
@[simp] theorem asymptoticDim_ofPseudoMetricSpace_int :
    @asymptoticDim ℤ (ofPseudoMetricSpace ℤ) = 1 :=
  (@asymptoticDim_eq_one_iff ℤ (ofPseudoMetricSpace ℤ)).mpr
    ⟨hasAsymptoticDimLE_one_int, not_hasAsymptoticDimLE_zero_int⟩

end IntAndRealDimension

section Witnesses

/-- Positive witness on `ℤ`: singletons form a uniformly controlled-bounded family in
`ofPseudoMetricSpace ℤ`. -/
theorem exists_isUniformlyBoundedFamily_int :
    ∃ U : ℤ → Set ℤ, @IsUniformlyBoundedFamily ℤ ℤ (ofPseudoMetricSpace ℤ) U :=
  ⟨fun z ↦ {z}, isControlled_ofPseudoMetricSpace_iff.mpr ⟨0, le_rfl, fun p hp ↦ by
    rcases mem_iUnion.mp hp with ⟨z, hp₁, hp₂⟩
    rw [mem_singleton_iff.mp hp₁, mem_singleton_iff.mp hp₂, dist_self]⟩⟩

/-- Negative witness on `ℤ`: the family of intervals `Icc 0 (n : ℤ)` is not uniformly
controlled-bounded in `ofPseudoMetricSpace ℤ`. -/
theorem exists_not_isUniformlyBoundedFamily_int :
    ∃ U : ℕ → Set ℤ, ¬ @IsUniformlyBoundedFamily ℤ ℕ (ofPseudoMetricSpace ℤ) U := by
  refine ⟨fun n ↦ Icc 0 (n : ℤ), fun h ↦ ?_⟩
  rcases isControlled_ofPseudoMetricSpace_iff.mp h with ⟨R, _, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt R
  exact hn.not_ge (by simpa using (hR (0, n)
    (mem_iUnion.mpr ⟨n, ⟨le_rfl, Nat.cast_nonneg n⟩, ⟨Nat.cast_nonneg n, le_rfl⟩⟩)))

/-- Positive witness on `ℤ`: singletons have `SetRel.id`-multiplicity at most `1` and are
`SetRel.id`-disjoint. -/
theorem exists_hasCoarseMultiplicityLE_and_isScaleDisjoint_int :
    ∃ U : ℤ → Set ℤ, HasCoarseMultiplicityLE SetRel.id 1 U ∧ IsScaleDisjoint SetRel.id U := by
  refine ⟨fun z ↦ {z}, fun x ↦ Set.encard_le_one_iff.mpr ?_,
    isScaleDisjoint_iff.mpr fun {_ _ _ _} hab hx hy hxy ↦ hab ((mem_singleton_iff.mp hx).symm.trans
      ((SetRel.mem_id.mp hxy).trans (mem_singleton_iff.mp hy)))⟩
  rintro a b ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
  exact (SetRel.mem_id.mp (mem_image_singleton_iff.mp hy₁)).symm.trans
    (SetRel.mem_id.mp (mem_image_singleton_iff.mp hy₂))

/-- Negative witness on `ℤ`: the constant `Set.univ` family fails `HasCoarseMultiplicityLE` and
`IsScaleDisjoint` at `SetRel.id`. -/
theorem exists_not_hasCoarseMultiplicityLE_and_not_isScaleDisjoint_int :
    ∃ U : ℤ → Set ℤ, ¬ HasCoarseMultiplicityLE SetRel.id 1 U ∧ ¬ IsScaleDisjoint SetRel.id U :=
  ⟨fun _ ↦ Set.univ, fun h ↦ zero_ne_one (Set.encard_le_one_iff.mp (h 0) (0 : ℤ) 1
      ⟨0, mem_image_singleton_iff.mpr rfl, mem_univ 0⟩
      ⟨0, mem_image_singleton_iff.mpr rfl, mem_univ 1⟩),
    fun h ↦ isScaleDisjoint_iff.mp h zero_ne_one (mem_univ (0 : ℤ)) (mem_univ 0) rfl⟩

/-- Positive and negative witnesses for `HasScaleColoring` on `(ℤ, ofPseudoMetricSpace ℤ)` at unit
scale: `Set.univ` admits a `2`-coloring (`n = 1`) but no `1`-coloring (`n = 0`). -/
theorem hasScaleColoring_one_and_not_zero_unit_int :
    @HasScaleColoring ℤ (ofPseudoMetricSpace ℤ) {p : ℤ × ℤ | dist p.1 p.2 ≤ 1} 1 Set.univ ∧
      ¬ @HasScaleColoring ℤ (ofPseudoMetricSpace ℤ) {p : ℤ × ℤ | dist p.1 p.2 ≤ 1} 0 Set.univ := by
  refine ⟨hasScaleColoring_one_int (unitEntourage_controlled_refl_symm ℤ).1, ?_⟩
  rintro ⟨C, hBdd, hDisj, hCov⟩
  rcases isControlled_ofPseudoMetricSpace_iff.mp (hBdd 0) with ⟨R, _, hR⟩
  have hcov0 : ∀ z : ℤ, ∃ s : C 0, z ∈ (s : Set ℤ) := fun z ↦ by
    rcases mem_iUnion₂.mp (hCov (mem_univ z)) with ⟨c, s, hzs⟩
    exact Fin.eq_zero c ▸ ⟨s, hzs⟩
  obtain ⟨s₀, hs₀⟩ := hcov0 0
  have hmem_all : ∀ m : ℕ, (m : ℤ) ∈ (s₀ : Set ℤ) := by
    intro m; induction m with
    | zero => exact hs₀
    | succ m ih =>
      obtain ⟨s₁, hs₁⟩ := hcov0 ((m + 1 : ℕ) : ℤ)
      exact (hDisj 0).eq_of_mem ih hs₁ (by simp) ▸ hs₁
  obtain ⟨m, hm⟩ := exists_nat_gt R
  exact hm.not_ge (by simpa using hR (0, m) (mem_iUnion.mpr ⟨s₀, hs₀, hmem_all m⟩))

end Witnesses

end CoarseSpace
