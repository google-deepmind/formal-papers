module

public import PaperLib.Topology.SelectionPrinciples.Basic
public import PaperLib.Topology.SelectionPrinciples.GammaSets
public import PaperLib.Topology.SelectionPrinciples.Star

/-!
# Kočinac Star Selection Principles and Covering Property Hierarchy

General theory of unrestricted open covers $\mathcal{O}_{\mathrm{all}}(X)$ (`Topology.openCovers`),
set and point stars (`Topology.setStar`, `Topology.ptStar`), Kočinac's star selection principles
$\mathrm{S}^*_1$, $\mathrm{S}^*_{\mathrm{fin}}$, $\mathrm{SS}^*_{\mathcal{K}}$, $\mathrm{SS}^*_1$,
and $\mathrm{SS}^*_{\mathrm{fin}}$ (`Topology.HasStarSingleSelection`,
`Topology.HasStarFinSelection`, `Topology.HasStronglyStarSelection`,
`Topology.HasStronglyStarSingleSelection`, `Topology.HasStronglyStarFinSelection`), Menger
and star/strongly-star Menger and Rothberger
covering properties (`Topology.IsMengerSpace`, `Topology.IsStarMengerSpace`,
`Topology.IsStronglyStarMengerSpace`, `Topology.IsStarRothbergerSpace`,
`Topology.IsStronglyStarRothbergerSpace`), their complete unconditional implication hierarchy,
compactness base case, and homeomorphism invariance.

## Main declarations

- `Topology.openCovers`, `Topology.openCovers_def`, `Topology.mem_openCovers_iff`,
  `Topology.properOpenCovers_subset_openCovers`: unrestricted open covers
  $\mathcal{O}_{\mathrm{all}}(X)$.
- `Topology.setStar`, `Topology.ptStar`, `Topology.setStar_eq_starOf`,
  `Topology.ptStar_eq_starOfPoint`, `Topology.mem_setStar_iff`, `Topology.mem_ptStar_iff`,
  `Topology.setStar_eq_biUnion_ptStar`, `Topology.setStar_iUnion`, `Topology.setStar_biUnion`,
  `Topology.isOpen_setStar`, `Topology.isOpen_ptStar`: set and point stars with respect to a cover.
- `Topology.HasStarSingleSelection`, `Topology.HasStarFinSelection`,
  `Topology.HasStronglyStarSelection`, `Topology.HasStronglyStarSingleSelection`,
  `Topology.HasStronglyStarFinSelection`, `Topology.hasStronglyStarSingleSelection_iff_exists_seq`,
  `Topology.HasStarSingleSelection.hasStarFinSelection`,
  `Topology.HasStronglyStarSingleSelection.hasStronglyStarFinSelection`: Kočinac's star selection
  principles, monotonicity, and basic reductions.
- `Topology.IsMengerSpace`, `Topology.IsStarMengerSpace`, `Topology.IsStronglyStarMengerSpace`,
  `Topology.IsStarRothbergerSpace`, `Topology.IsStronglyStarRothbergerSpace`,
  `Topology.isStronglyStarMengerSpace_iff_isStronglyStarMenger`,
  `Topology.isStronglyStarRothbergerSpace_iff_isStronglyStarRothberger`,
  `Topology.hasSingleSelection_openCovers_iff_isRothbergerSpace`: star covering properties.
- `Topology.IsRothbergerSpace.isMengerSpace`,
  `Topology.IsRothbergerSpace.isStronglyStarRothbergerSpace`,
  `Topology.IsStronglyStarRothbergerSpace.isStarRothbergerSpace`,
  `Topology.IsMengerSpace.isStronglyStarMengerSpace`,
  `Topology.IsStronglyStarMengerSpace.isStarMengerSpace`,
  `Topology.IsStronglyStarRothbergerSpace.isStronglyStarMengerSpace`,
  `Topology.IsStarRothbergerSpace.isStarMengerSpace`, `Topology.isMengerSpace_of_compactSpace`,
  `Topology.isRothbergerSpace_iff_of_homeomorph`, `Topology.isMengerSpace_iff_of_homeomorph`,
  `Topology.isStarMengerSpace_iff_of_homeomorph`,
  `Topology.isStronglyStarMengerSpace_iff_of_homeomorph`,
  `Topology.isStarRothbergerSpace_iff_of_homeomorph`,
  `Topology.isStronglyStarRothbergerSpace_iff_of_homeomorph`: unconditional covering hierarchy,
  compactness base case, and homeomorphism invariance.

## References

* Javier Casas de la Rosa, *Relationships between some selection principles and star selection
  principles*, arXiv:2109.11588 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Topology

/-! ### Unrestricted open covers -/

section OpenCovers

/-- The collection $\mathcal{O}_{\mathrm{all}}(X)$ of all unrestricted open covers of $X$,
consisting of all families of open subsets of $X$ whose union equals $X$ (possibly containing $X$
itself). -/
def openCovers (X : Type*) [TopologicalSpace X] : Set (Set (Set X)) :=
  unrestrictedCoversIn {U : Set X | IsOpen U}

/-- Definitional equality unfolding `Topology.openCovers`. -/
theorem openCovers_def (X : Type*) [TopologicalSpace X] :
    openCovers X = unrestrictedCoversIn {U : Set X | IsOpen U} := by rfl

@[simp, grind =] theorem mem_openCovers_iff {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ openCovers X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ := by
  rw [openCovers_def, mem_unrestrictedCoversIn_iff, isUnrestrictedCover_iff]; rfl

/-- Every proper open cover of $X$ is an unrestricted open cover of $X$. -/
theorem properOpenCovers_subset_openCovers (X : Type*) [TopologicalSpace X] :
    properOpenCovers X ⊆ openCovers X := fun _ h𝒰 ↦ by
  rw [mem_properOpenCovers_iff, isProperCover_iff] at h𝒰
  exact mem_openCovers_iff.mpr ⟨h𝒰.1, h𝒰.2.1⟩

end OpenCovers

/-! ### Set and point stars -/

section Stars
variable {X : Type*}

/-- The **star** $\mathrm{St}(A, \mathcal{U}) = \bigcup \{U \in \mathcal{U} :
U \cap A \neq \emptyset\}$ of a subset $A \subseteq X$ with respect to a family
$\mathcal{U} \subseteq \mathcal{P}(X)$. -/
def setStar (A : Set X) (𝒰 : Set (Set X)) : Set X := ⋃₀ {U ∈ 𝒰 | (U ∩ A).Nonempty}

/-- Definitional equality unfolding `Topology.setStar`. -/
theorem setStar_def (A : Set X) (𝒰 : Set (Set X)) :
    setStar A 𝒰 = ⋃₀ {U ∈ 𝒰 | (U ∩ A).Nonempty} := by rfl

/-- The **point star** $\mathrm{St}(x, \mathcal{U}) = \mathrm{St}(\{x\}, \mathcal{U})$ of a point
$x \in X$ with respect to a family $\mathcal{U} \subseteq \mathcal{P}(X)$. -/
def ptStar (x : X) (𝒰 : Set (Set X)) : Set X := setStar {x} 𝒰

/-- Definitional equality unfolding `Topology.ptStar`. -/
theorem ptStar_def (x : X) (𝒰 : Set (Set X)) : ptStar x 𝒰 = setStar {x} 𝒰 := by rfl

@[simp, grind =] theorem mem_setStar_iff {A : Set X} {𝒰 : Set (Set X)} {y : X} :
    y ∈ setStar A 𝒰 ↔ ∃ U ∈ 𝒰, (U ∩ A).Nonempty ∧ y ∈ U := by
  simp only [setStar_def, Set.mem_sUnion, Set.mem_ofPred_eq, and_assoc]

@[simp, grind =] theorem mem_ptStar_iff {x y : X} {𝒰 : Set (Set X)} :
    y ∈ ptStar x 𝒰 ↔ ∃ U ∈ 𝒰, x ∈ U ∧ y ∈ U := by simp [ptStar_def]

/-- `Topology.setStar` coincides with `Topology.starOf`. -/
theorem setStar_eq_starOf (A : Set X) (𝒰 : Set (Set X)) : setStar A 𝒰 = starOf A 𝒰 := by
  ext y; simp only [mem_setStar_iff, mem_starOf]

/-- `Topology.ptStar` coincides with `Topology.starOfPoint`. -/
theorem ptStar_eq_starOfPoint (x : X) (𝒰 : Set (Set X)) : ptStar x 𝒰 = starOfPoint x 𝒰 := by
  ext y; simp only [mem_ptStar_iff, mem_starOfPoint]

/-- The set star of a singleton `{x}` agrees with `ptStar x 𝒰`. -/
theorem setStar_singleton (x : X) (𝒰 : Set (Set X)) : setStar {x} 𝒰 = ptStar x 𝒰 := by rfl

@[simp, grind =] theorem setStar_empty (𝒰 : Set (Set X)) : setStar (∅ : Set X) 𝒰 = ∅ := by
  ext y; simp

@[simp, grind =] theorem setStar_empty_right (A : Set X) : setStar A (∅ : Set (Set X)) = ∅ := by
  ext y; simp

@[simp, grind =] theorem ptStar_empty (x : X) : ptStar x (∅ : Set (Set X)) = ∅ := by
  ext y; simp

/-- `setStar` is monotone in its first argument. -/
theorem setStar_mono_left {A B : Set X} {𝒰 : Set (Set X)} (h : A ⊆ B) :
    setStar A 𝒰 ⊆ setStar B 𝒰 := fun _ hy ↦
  let ⟨U, hU, hUA, hyU⟩ := mem_setStar_iff.mp hy
  mem_setStar_iff.mpr ⟨U, hU, hUA.mono (Set.inter_subset_inter_right U h), hyU⟩

/-- `setStar` is monotone in its second argument. -/
theorem setStar_mono_right {A : Set X} {𝒰 𝒱 : Set (Set X)} (h : 𝒰 ⊆ 𝒱) :
    setStar A 𝒰 ⊆ setStar A 𝒱 := fun _ hy ↦
  let ⟨U, hU, hUA, hyU⟩ := mem_setStar_iff.mp hy
  mem_setStar_iff.mpr ⟨U, h hU, hUA, hyU⟩

/-- `ptStar` is monotone with respect to cover inclusion. -/
theorem ptStar_mono {x : X} {𝒰 𝒱 : Set (Set X)} (h : 𝒰 ⊆ 𝒱) : ptStar x 𝒰 ⊆ ptStar x 𝒱 :=
  setStar_mono_right h

/-- Any member $U \in \mathcal{U}$ meeting $A$ is contained in `setStar A 𝒰`. -/
theorem subset_setStar_of_inter_nonempty {U A : Set X} {𝒰 : Set (Set X)}
    (hU : U ∈ 𝒰) (hne : (U ∩ A).Nonempty) : U ⊆ setStar A 𝒰 :=
  fun _ hy ↦ mem_setStar_iff.mpr ⟨U, hU, hne, hy⟩

/-- Every nonempty member $U \in \mathcal{U}$ is contained in its own star `setStar U 𝒰`. -/
theorem subset_setStar_of_mem {U : Set X} {𝒰 : Set (Set X)}
    (hU : U ∈ 𝒰) (hne : U.Nonempty) : U ⊆ setStar U 𝒰 :=
  subset_setStar_of_inter_nonempty hU (by rwa [Set.inter_self])

/-- Every member $U \in \mathcal{U}$ containing $x$ is contained in `ptStar x 𝒰`. -/
theorem mem_ptStar_of_mem {U : Set X} {𝒰 : Set (Set X)} {x : X}
    (hU : U ∈ 𝒰) (hx : x ∈ U) : U ⊆ ptStar x 𝒰 :=
  fun _ hy ↦ mem_ptStar_iff.mpr ⟨U, hU, hx, hy⟩

/-- If $x \in A$, then `ptStar x 𝒰` is contained in `setStar A 𝒰`. -/
theorem ptStar_subset_setStar_of_mem {x : X} {A : Set X} {𝒰 : Set (Set X)} (hx : x ∈ A) :
    ptStar x 𝒰 ⊆ setStar A 𝒰 :=
  setStar_mono_left (Set.singleton_subset_iff.mpr hx)

/-- Decomposition of a set star as the union of point stars over its elements. -/
theorem setStar_eq_biUnion_ptStar (A : Set X) (𝒰 : Set (Set X)) :
    setStar A 𝒰 = ⋃ x ∈ A, ptStar x 𝒰 := by
  ext y
  simp only [mem_setStar_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion, mem_ptStar_iff]
  exact ⟨fun ⟨U, hU, ⟨x, hxU, hxA⟩, hyU⟩ ↦ ⟨x, hxA, U, hU, hxU, hyU⟩,
    fun ⟨x, hxA, U, hU, hxU, hyU⟩ ↦ ⟨U, hU, ⟨x, hxU, hxA⟩, hyU⟩⟩

/-- `setStar` commutes with indexed unions in its first argument. -/
theorem setStar_iUnion {ι : Type*} (A : ι → Set X) (𝒰 : Set (Set X)) :
    setStar (⋃ i, A i) 𝒰 = ⋃ i, setStar (A i) 𝒰 := by
  ext y; simp only [mem_setStar_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨U, hU, ⟨x, hxU, i, hxA⟩, hyU⟩ ↦ ⟨i, U, hU, ⟨x, hxU, hxA⟩, hyU⟩,
    fun ⟨i, U, hU, ⟨x, hxU, hxA⟩, hyU⟩ ↦ ⟨U, hU, ⟨x, hxU, i, hxA⟩, hyU⟩⟩

/-- `setStar` commutes with bounded indexed unions in its first argument. -/
theorem setStar_biUnion {ι : Type*} (s : Set ι) (A : ι → Set X) (𝒰 : Set (Set X)) :
    setStar (⋃ i ∈ s, A i) 𝒰 = ⋃ i ∈ s, setStar (A i) 𝒰 := by
  ext y; simp only [mem_setStar_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨U, hU, ⟨x, hxU, i, hi, hxA⟩, hyU⟩ ↦ ⟨i, hi, U, hU, ⟨x, hxU, hxA⟩, hyU⟩,
    fun ⟨i, hi, U, hU, ⟨x, hxU, hxA⟩, hyU⟩ ↦ ⟨U, hU, ⟨x, hxU, i, hi, hxA⟩, hyU⟩⟩

/-- The star `setStar A 𝒰` with respect to a family of open sets is open. -/
theorem isOpen_setStar [TopologicalSpace X] {A : Set X} {𝒰 : Set (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) : IsOpen (setStar A 𝒰) :=
  isOpen_sUnion fun U hU ↦ h𝒰 U hU.1

/-- The point star `ptStar x 𝒰` with respect to a family of open sets is open. -/
theorem isOpen_ptStar [TopologicalSpace X] {x : X} {𝒰 : Set (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) : IsOpen (ptStar x 𝒰) :=
  isOpen_setStar h𝒰

end Stars

/-! ### Kočinac star selection principles -/

section StarSelectionPrinciples
variable {X : Type*} {𝒜 𝒜' ℬ ℬ' : Set (Set (Set X))}

/-- Kočinac's star selection principle $\mathrm{S}^*_1(\mathcal{A}, \mathcal{B})$: for every
sequence $\langle \mathcal{U}_n \rangle$ in $\mathcal{A}$ there exist $U_n \in \mathcal{U}_n$ with
$\{\mathrm{St}(U_n, \mathcal{U}_n) : n \in \mathbb{N}\} \in \mathcal{B}$. -/
def HasStarSingleSelection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
    ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ Set.range (fun n ↦ setStar (U n) (𝒰 n)) ∈ ℬ

/-- Definitional equality unfolding `Topology.HasStarSingleSelection`. -/
theorem hasStarSingleSelection_def (𝒜 ℬ : Set (Set (Set X))) :
    HasStarSingleSelection 𝒜 ℬ = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ Set.range (fun n ↦ setStar (U n) (𝒰 n)) ∈ ℬ) := by rfl

@[simp, grind =] theorem hasStarSingleSelection_iff :
    HasStarSingleSelection 𝒜 ℬ ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ Set.range (fun n ↦ setStar (U n) (𝒰 n)) ∈ ℬ := by rfl

/-- `HasStarSingleSelection` is contravariant in $\mathcal{A}$ and covariant in $\mathcal{B}$. -/
theorem HasStarSingleSelection.mono (h : HasStarSingleSelection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜)
    (hℬ : ℬ ⊆ ℬ') : HasStarSingleSelection 𝒜' ℬ' :=
  fun 𝒰 h𝒰 ↦ let ⟨U, hU, hr⟩ := h 𝒰 fun n ↦ h𝒜 (h𝒰 n); ⟨U, hU, hℬ hr⟩

/-- Kočinac's star selection principle $\mathrm{S}^*_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$:
for every sequence $\langle \mathcal{U}_n \rangle$ in $\mathcal{A}$ there exist finite subfamilies
$\mathcal{V}_n \subseteq \mathcal{U}_n$ such that
$\bigcup_n \{\mathrm{St}(V, \mathcal{U}_n) : V \in \mathcal{V}_n\} \in \mathcal{B}$. -/
def HasStarFinSelection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
    ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧
      (⋃ n, (fun V ↦ setStar V (𝒰 n)) '' 𝒱 n) ∈ ℬ

/-- Definitional equality unfolding `Topology.HasStarFinSelection`. -/
theorem hasStarFinSelection_def (𝒜 ℬ : Set (Set (Set X))) :
    HasStarFinSelection 𝒜 ℬ = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧
        (⋃ n, (fun V ↦ setStar V (𝒰 n)) '' 𝒱 n) ∈ ℬ) := by rfl

@[simp, grind =] theorem hasStarFinSelection_iff :
    HasStarFinSelection 𝒜 ℬ ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite) ∧
        (⋃ n, (fun V ↦ setStar V (𝒰 n)) '' 𝒱 n) ∈ ℬ := by rfl

/-- `HasStarFinSelection` is contravariant in $\mathcal{A}$ and covariant in $\mathcal{B}$. -/
theorem HasStarFinSelection.mono (h : HasStarFinSelection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasStarFinSelection 𝒜' ℬ' :=
  fun 𝒰 h𝒰 ↦ let ⟨𝒱, h𝒱, hun⟩ := h 𝒰 fun n ↦ h𝒜 (h𝒰 n); ⟨𝒱, h𝒱, hℬ hun⟩

/-- Kočinac's strongly star selection principle
$\mathrm{SS}^*_{\mathcal{K}}(\mathcal{A}, \mathcal{B})$ parameterized by a family
$\mathcal{K} \subseteq \mathcal{P}(X)$: for every sequence $\langle \mathcal{U}_n \rangle$ in
$\mathcal{A}$ there exist $K_n \in \mathcal{K}$ with
$\{\mathrm{St}(K_n, \mathcal{U}_n) : n \in \mathbb{N}\} \in \mathcal{B}$. -/
def HasStronglyStarSelection (𝒦 : Set (Set X)) (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
    ∃ K : ℕ → Set X, (∀ n, K n ∈ 𝒦) ∧ Set.range (fun n ↦ setStar (K n) (𝒰 n)) ∈ ℬ

/-- Definitional equality unfolding `Topology.HasStronglyStarSelection`. -/
theorem hasStronglyStarSelection_def (𝒦 : Set (Set X)) (𝒜 ℬ : Set (Set (Set X))) :
    HasStronglyStarSelection 𝒦 𝒜 ℬ = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ K : ℕ → Set X, (∀ n, K n ∈ 𝒦) ∧ Set.range (fun n ↦ setStar (K n) (𝒰 n)) ∈ ℬ) := by rfl

@[simp, grind =] theorem hasStronglyStarSelection_iff {𝒦 : Set (Set X)} :
    HasStronglyStarSelection 𝒦 𝒜 ℬ ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ K : ℕ → Set X, (∀ n, K n ∈ 𝒦) ∧ Set.range (fun n ↦ setStar (K n) (𝒰 n)) ∈ ℬ := by rfl

/-- `HasStronglyStarSelection` is covariant in $\mathcal{K}$, contravariant in $\mathcal{A}$, and
covariant in $\mathcal{B}$. -/
theorem HasStronglyStarSelection.mono {𝒦 𝒦' : Set (Set X)}
    (h : HasStronglyStarSelection 𝒦 𝒜 ℬ) (h𝒦 : 𝒦 ⊆ 𝒦') (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasStronglyStarSelection 𝒦' 𝒜' ℬ' :=
  fun 𝒰 h𝒰 ↦ let ⟨K, hK, hr⟩ := h 𝒰 fun n ↦ h𝒜 (h𝒰 n); ⟨K, fun n ↦ h𝒦 (hK n), hℬ hr⟩

/-- Kočinac's strongly star selection principle $\mathrm{SS}^*_1(\mathcal{A}, \mathcal{B})$,
defined as $\mathrm{SS}^*_{\mathcal{K}}(\mathcal{A}, \mathcal{B})$ for singletons
$\mathcal{K} = \{\{x\} : x \in X\}$. -/
def HasStronglyStarSingleSelection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  HasStronglyStarSelection (Set.range singleton) 𝒜 ℬ

/-- Definitional equality unfolding `Topology.HasStronglyStarSingleSelection`. -/
theorem hasStronglyStarSingleSelection_def (𝒜 ℬ : Set (Set (Set X))) :
    HasStronglyStarSingleSelection 𝒜 ℬ = HasStronglyStarSelection (Set.range singleton) 𝒜 ℬ := by
  rfl

@[simp, grind =] theorem hasStronglyStarSingleSelection_iff :
    HasStronglyStarSingleSelection 𝒜 ℬ ↔ HasStronglyStarSelection (Set.range singleton) 𝒜 ℬ := by
  rfl

/-- `HasStronglyStarSingleSelection` is contravariant in $\mathcal{A}$ and covariant in
$\mathcal{B}$. -/
theorem HasStronglyStarSingleSelection.mono (h : HasStronglyStarSingleSelection 𝒜 ℬ)
    (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') : HasStronglyStarSingleSelection 𝒜' ℬ' :=
  HasStronglyStarSelection.mono h Set.Subset.rfl h𝒜 hℬ

/-- Kočinac's strongly star selection principle
$\mathrm{SS}^*_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$, defined as
$\mathrm{SS}^*_{\mathcal{K}}(\mathcal{A}, \mathcal{B})$ for finite subsets
$\mathcal{K} = \{K \subseteq X : K \text{ is finite}\}$. -/
def HasStronglyStarFinSelection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  HasStronglyStarSelection {K : Set X | K.Finite} 𝒜 ℬ

/-- Definitional equality unfolding `Topology.HasStronglyStarFinSelection`. -/
theorem hasStronglyStarFinSelection_def (𝒜 ℬ : Set (Set (Set X))) :
    HasStronglyStarFinSelection 𝒜 ℬ = HasStronglyStarSelection {K : Set X | K.Finite} 𝒜 ℬ := by
  rfl

@[simp, grind =] theorem hasStronglyStarFinSelection_iff :
    HasStronglyStarFinSelection 𝒜 ℬ ↔ HasStronglyStarSelection {K : Set X | K.Finite} 𝒜 ℬ := by
  rfl

/-- `HasStronglyStarFinSelection` is contravariant in $\mathcal{A}$ and covariant in
$\mathcal{B}$. -/
theorem HasStronglyStarFinSelection.mono (h : HasStronglyStarFinSelection 𝒜 ℬ)
    (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') : HasStronglyStarFinSelection 𝒜' ℬ' :=
  HasStronglyStarSelection.mono h Set.Subset.rfl h𝒜 hℬ

/-- Point-sequence characterization of $\mathrm{SS}^*_1(\mathcal{A}, \mathcal{B})$ in terms of
point stars `ptStar (x n) (𝒰 n)`. -/
theorem hasStronglyStarSingleSelection_iff_exists_seq :
    HasStronglyStarSingleSelection 𝒜 ℬ ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
        ∃ x : ℕ → X, Set.range (fun n ↦ ptStar (x n) (𝒰 n)) ∈ ℬ := by
  rw [hasStronglyStarSingleSelection_iff, hasStronglyStarSelection_iff]
  refine ⟨fun h 𝒰 h𝒰 ↦ ?_, fun h 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨K, hK, hr⟩ := h 𝒰 h𝒰
    choose x hx using hK
    exact ⟨x, by simpa only [← hx, ptStar_def] using hr⟩
  · obtain ⟨x, hr⟩ := h 𝒰 h𝒰
    exact ⟨fun n ↦ {x n}, fun n ↦ ⟨x n, rfl⟩, by simpa only [ptStar_def] using hr⟩

/-- $\mathrm{S}^*_1(\mathcal{A}, \mathcal{B})$ implies
$\mathrm{S}^*_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$. -/
theorem HasStarSingleSelection.hasStarFinSelection (h : HasStarSingleSelection 𝒜 ℬ) :
    HasStarFinSelection 𝒜 ℬ := fun 𝒰 h𝒰 ↦ by
  obtain ⟨U, hU, hr⟩ := h 𝒰 h𝒰
  refine ⟨fun n ↦ {U n}, fun n ↦ ⟨Set.singleton_subset_iff.mpr (hU n), Set.finite_singleton _⟩, ?_⟩
  simpa only [Set.image_singleton, Set.iUnion_singleton_eq_range] using hr

/-- $\mathrm{SS}^*_1(\mathcal{A}, \mathcal{B})$ implies
$\mathrm{SS}^*_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$. -/
theorem HasStronglyStarSingleSelection.hasStronglyStarFinSelection
    (h : HasStronglyStarSingleSelection 𝒜 ℬ) : HasStronglyStarFinSelection 𝒜 ℬ :=
  HasStronglyStarSelection.mono h
    (by rintro _ ⟨x, rfl⟩; exact Set.finite_singleton x) Set.Subset.rfl Set.Subset.rfl

end StarSelectionPrinciples

/-! ### Star covering properties, hierarchy, and topological invariance -/

section CoveringProperties

/-- A topological space $X$ is a **Menger space** (`IsMengerSpace X`) if it satisfies
$\mathrm{S}_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
def IsMengerSpace (X : Type*) [TopologicalSpace X] : Prop :=
  HasFinSelection (openCovers X) (openCovers X)

/-- Definitional equality unfolding `Topology.IsMengerSpace`. -/
theorem isMengerSpace_def (X : Type*) [TopologicalSpace X] :
    IsMengerSpace X = HasFinSelection (openCovers X) (openCovers X) := by rfl

@[simp, grind =] theorem isMengerSpace_iff {X : Type*} [TopologicalSpace X] :
    IsMengerSpace X ↔ HasFinSelection (openCovers X) (openCovers X) := by rfl

/-- A topological space $X$ is a **star-Menger space** (`IsStarMengerSpace X`) if it satisfies
$\mathrm{S}^*_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
def IsStarMengerSpace (X : Type*) [TopologicalSpace X] : Prop :=
  HasStarFinSelection (openCovers X) (openCovers X)

/-- Definitional equality unfolding `Topology.IsStarMengerSpace`. -/
theorem isStarMengerSpace_def (X : Type*) [TopologicalSpace X] :
    IsStarMengerSpace X = HasStarFinSelection (openCovers X) (openCovers X) := by rfl

@[simp, grind =] theorem isStarMengerSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStarMengerSpace X ↔ HasStarFinSelection (openCovers X) (openCovers X) := by rfl

/-- A topological space $X$ is a **strongly star-Menger space** (`IsStronglyStarMengerSpace X`) if
it satisfies
$\mathrm{SS}^*_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
def IsStronglyStarMengerSpace (X : Type*) [TopologicalSpace X] : Prop :=
  HasStronglyStarFinSelection (openCovers X) (openCovers X)

/-- Definitional equality unfolding `Topology.IsStronglyStarMengerSpace`. -/
theorem isStronglyStarMengerSpace_def (X : Type*) [TopologicalSpace X] :
    IsStronglyStarMengerSpace X = HasStronglyStarFinSelection (openCovers X) (openCovers X) := by
  rfl

@[simp, grind =] theorem isStronglyStarMengerSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStronglyStarMengerSpace X ↔ HasStronglyStarFinSelection (openCovers X) (openCovers X) := by
  rfl

/-- A topological space $X$ is a **star-Rothberger space** (`IsStarRothbergerSpace X`) if it
satisfies $\mathrm{S}^*_1(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
def IsStarRothbergerSpace (X : Type*) [TopologicalSpace X] : Prop :=
  HasStarSingleSelection (openCovers X) (openCovers X)

/-- Definitional equality unfolding `Topology.IsStarRothbergerSpace`. -/
theorem isStarRothbergerSpace_def (X : Type*) [TopologicalSpace X] :
    IsStarRothbergerSpace X = HasStarSingleSelection (openCovers X) (openCovers X) := by rfl

@[simp, grind =] theorem isStarRothbergerSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStarRothbergerSpace X ↔ HasStarSingleSelection (openCovers X) (openCovers X) := by rfl

/-- A topological space $X$ is a **strongly star-Rothberger space**
(`IsStronglyStarRothbergerSpace X`) if it satisfies
$\mathrm{SS}^*_1(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
def IsStronglyStarRothbergerSpace (X : Type*) [TopologicalSpace X] : Prop :=
  HasStronglyStarSingleSelection (openCovers X) (openCovers X)

/-- Definitional equality unfolding `Topology.IsStronglyStarRothbergerSpace`. -/
theorem isStronglyStarRothbergerSpace_def (X : Type*) [TopologicalSpace X] :
    IsStronglyStarRothbergerSpace X =
      HasStronglyStarSingleSelection (openCovers X) (openCovers X) := by rfl

@[simp, grind =] theorem isStronglyStarRothbergerSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStronglyStarRothbergerSpace X ↔
      HasStronglyStarSingleSelection (openCovers X) (openCovers X) := by rfl

/-- Equivalence between `Topology.IsStronglyStarMengerSpace` and `Topology.IsStronglyStarMenger`. -/
theorem isStronglyStarMengerSpace_iff_isStronglyStarMenger {X : Type*} [TopologicalSpace X] :
    IsStronglyStarMengerSpace X ↔ IsStronglyStarMenger X := by
  rw [isStronglyStarMengerSpace_iff, hasStronglyStarFinSelection_iff, hasStronglyStarSelection_iff,
    isStronglyStarMenger_iff]
  refine ⟨fun h 𝒰 h𝒰 ↦ ?_, fun h 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨K, hK, hr⟩ := h 𝒰 fun n ↦ mem_openCovers_iff.mpr (isOpenCover_iff.mp (h𝒰 n))
    refine ⟨K, hK, ?_⟩
    simpa only [setStar_eq_starOf, Set.sUnion_range] using (mem_openCovers_iff.mp hr).2
  · obtain ⟨K, hK, hcov⟩ := h 𝒰 fun n ↦ isOpenCover_iff.mpr (mem_openCovers_iff.mp (h𝒰 n))
    refine ⟨K, hK, mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩; exact isOpen_setStar (mem_openCovers_iff.mp (h𝒰 n)).1
    · simpa only [setStar_eq_starOf, Set.sUnion_range] using hcov

/-- Equivalence between `Topology.IsStronglyStarRothbergerSpace` and
`Topology.IsStronglyStarRothberger`. -/
theorem isStronglyStarRothbergerSpace_iff_isStronglyStarRothberger {X : Type*}
    [TopologicalSpace X] :
    IsStronglyStarRothbergerSpace X ↔ IsStronglyStarRothberger X := by
  rw [isStronglyStarRothbergerSpace_iff, hasStronglyStarSingleSelection_iff_exists_seq,
    isStronglyStarRothberger_iff]
  refine ⟨fun h 𝒰 h𝒰 ↦ ?_, fun h 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨x, hr⟩ := h 𝒰 fun n ↦ mem_openCovers_iff.mpr (isOpenCover_iff.mp (h𝒰 n))
    refine ⟨x, ?_⟩
    simpa only [ptStar_eq_starOfPoint, Set.sUnion_range] using (mem_openCovers_iff.mp hr).2
  · obtain ⟨x, hcov⟩ := h 𝒰 fun n ↦ isOpenCover_iff.mpr (mem_openCovers_iff.mp (h𝒰 n))
    refine ⟨x, mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩; exact isOpen_ptStar (mem_openCovers_iff.mp (h𝒰 n)).1
    · simpa only [ptStar_eq_starOfPoint, Set.sUnion_range] using hcov

/-- A topological space $X$ satisfies
$\mathrm{S}_1(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$ if and only if $X$ is
a Rothberger space. -/
theorem hasSingleSelection_openCovers_iff_isRothbergerSpace {X : Type*} [TopologicalSpace X] :
    HasSingleSelection (openCovers X) (openCovers X) ↔ IsRothbergerSpace X := by
  rw [hasSingleSelection_iff, isRothbergerSpace_iff]
  refine ⟨fun h 𝒰 h𝒰 ↦ ?_, fun h 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨U, hU, hr⟩ := h 𝒰 fun n ↦ mem_openCovers_iff.mpr (h𝒰 n)
    exact ⟨U, hU, by simpa only [Set.sUnion_range] using (mem_openCovers_iff.mp hr).2⟩
  · obtain ⟨U, hU, hcov⟩ := h 𝒰 fun n ↦ mem_openCovers_iff.mp (h𝒰 n)
    refine ⟨U, hU, mem_openCovers_iff.mpr ⟨?_, by simpa only [Set.sUnion_range] using hcov⟩⟩
    rintro _ ⟨n, rfl⟩; exact (mem_openCovers_iff.mp (h𝒰 n)).1 (U n) (hU n)

/-- Every Rothberger space is a Menger space. -/
theorem IsRothbergerSpace.isMengerSpace {X : Type*} [TopologicalSpace X]
    (h : IsRothbergerSpace X) : IsMengerSpace X :=
  (hasSingleSelection_openCovers_iff_isRothbergerSpace.mpr h).hasFinSelection

/-- Every Rothberger space is a strongly star-Rothberger space. -/
theorem IsRothbergerSpace.isStronglyStarRothbergerSpace {X : Type*} [TopologicalSpace X]
    (h : IsRothbergerSpace X) : IsStronglyStarRothbergerSpace X := by
  classical
  have hne : Nonempty X := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    obtain ⟨U, hU, _⟩ := isRothbergerSpace_iff.mp h (fun _ ↦ ∅) fun _ ↦
      ⟨fun _ h' ↦ False.elim h', Set.eq_univ_iff_forall.mpr fun x ↦ (hempty.false x).elim⟩
    exact hU 0
  obtain ⟨x₀⟩ := hne
  rw [isStronglyStarRothbergerSpace_iff, hasStronglyStarSingleSelection_iff_exists_seq]
  intro 𝒰 h𝒰
  obtain ⟨U, hU, hcov⟩ := isRothbergerSpace_iff.mp h 𝒰 fun n ↦ mem_openCovers_iff.mp (h𝒰 n)
  let x : ℕ → X := fun n ↦ if hUn : (U n).Nonempty then hUn.some else x₀
  have hsub : ∀ n, U n ⊆ ptStar (x n) (𝒰 n) := fun n y hy ↦ by
    have hUn : (U n).Nonempty := ⟨y, hy⟩
    have hx : x n ∈ U n := by simp only [x, hUn, ↓reduceDIte]; exact hUn.some_mem
    exact mem_ptStar_of_mem (hU n) hx hy
  refine ⟨x, mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩⟩
  · rintro _ ⟨n, rfl⟩; exact isOpen_ptStar (mem_openCovers_iff.mp (h𝒰 n)).1
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ y)
    exact Set.mem_sUnion.mpr ⟨ptStar (x n) (𝒰 n), ⟨n, rfl⟩, hsub n hn⟩

/-- Every strongly star-Rothberger space is a star-Rothberger space. -/
theorem IsStronglyStarRothbergerSpace.isStarRothbergerSpace {X : Type*} [TopologicalSpace X]
    (h : IsStronglyStarRothbergerSpace X) : IsStarRothbergerSpace X := by
  rw [isStronglyStarRothbergerSpace_iff, hasStronglyStarSingleSelection_iff_exists_seq] at h
  rw [isStarRothbergerSpace_iff, hasStarSingleSelection_iff]
  intro 𝒰 h𝒰; obtain ⟨x, hx⟩ := h 𝒰 h𝒰
  choose U hU_mem hxU using fun n ↦
    Set.mem_sUnion.mp ((mem_openCovers_iff.mp (h𝒰 n)).2.symm ▸ Set.mem_univ (x n))
  refine ⟨U, hU_mem, mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩⟩
  · rintro _ ⟨n, rfl⟩; exact isOpen_setStar (mem_openCovers_iff.mp (h𝒰 n)).1
  · obtain ⟨_, ⟨n, rfl⟩, hy⟩ :=
      Set.mem_sUnion.mp ((mem_openCovers_iff.mp hx).2.symm ▸ Set.mem_univ y)
    exact Set.mem_sUnion.mpr ⟨setStar (U n) (𝒰 n), ⟨n, rfl⟩,
      ptStar_subset_setStar_of_mem (hxU n) hy⟩

/-- Every Menger space is a strongly star-Menger space. -/
theorem IsMengerSpace.isStronglyStarMengerSpace {X : Type*} [TopologicalSpace X]
    (h : IsMengerSpace X) : IsStronglyStarMengerSpace X := by
  classical
  rw [isMengerSpace_iff, hasFinSelection_iff] at h
  rw [isStronglyStarMengerSpace_iff, hasStronglyStarFinSelection_iff, hasStronglyStarSelection_iff]
  intro 𝒰 h𝒰; obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 h𝒰
  let 𝒱' : ∀ n, Set (Set X) := fun n ↦ {V ∈ 𝒱 n | V.Nonempty}
  let K : ℕ → Set X := fun n ↦ Set.range fun V : 𝒱' n ↦ (Set.mem_ofPred_eq.mp V.property).2.some
  have hK_fin : ∀ n, (K n).Finite := fun n ↦ by
    have : Finite (𝒱' n) := ((h𝒱 n).2.subset (Set.sep_subset _ _)).to_subtype
    exact Set.finite_range _
  refine ⟨K, hK_fin, mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩⟩
  · rintro _ ⟨n, rfl⟩; exact isOpen_setStar (mem_openCovers_iff.mp (h𝒰 n)).1
  · obtain ⟨V, hV_un, hyV⟩ :=
      Set.mem_sUnion.mp ((mem_openCovers_iff.mp hcov).2.symm ▸ Set.mem_univ y)
    obtain ⟨n, hV⟩ := Set.mem_iUnion.mp hV_un
    let v : 𝒱' n := ⟨V, Set.mem_ofPred_eq.mpr ⟨hV, ⟨y, hyV⟩⟩⟩
    have hne : (V ∩ K n).Nonempty :=
      ⟨(Set.mem_ofPred_eq.mp v.property).2.some,
          (Set.mem_ofPred_eq.mp v.property).2.some_mem, v, rfl⟩
    exact Set.mem_sUnion.mpr ⟨setStar (K n) (𝒰 n), ⟨n, rfl⟩,
      subset_setStar_of_inter_nonempty ((h𝒱 n).1 hV) hne hyV⟩

/-- Every strongly star-Menger space is a star-Menger space. -/
theorem IsStronglyStarMengerSpace.isStarMengerSpace {X : Type*} [TopologicalSpace X]
    (h : IsStronglyStarMengerSpace X) : IsStarMengerSpace X := by
  rw [isStronglyStarMengerSpace_iff, hasStronglyStarFinSelection_iff,
    hasStronglyStarSelection_iff] at h
  rw [isStarMengerSpace_iff, hasStarFinSelection_iff]
  intro 𝒰 h𝒰; obtain ⟨K, hK, hcov⟩ := h 𝒰 h𝒰
  choose pick hpick_mem hpick_in using fun (n : ℕ) (x : K n) ↦
    Set.mem_sUnion.mp ((mem_openCovers_iff.mp (h𝒰 n)).2.symm ▸ Set.mem_univ x.val)
  let 𝒱 : ℕ → Set (Set X) := fun n ↦ Set.range (pick n)
  have h𝒱 : ∀ n, 𝒱 n ⊆ 𝒰 n ∧ (𝒱 n).Finite := fun n ↦ by
    have : Finite (K n) := (hK n).to_subtype
    exact ⟨by rintro _ ⟨x, rfl⟩; exact hpick_mem n x, Set.finite_range (pick n)⟩
  refine ⟨𝒱, h𝒱, mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩⟩
  · intro W hW; obtain ⟨n, V, _, rfl⟩ := Set.mem_iUnion.mp hW
    exact isOpen_setStar (mem_openCovers_iff.mp (h𝒰 n)).1
  · obtain ⟨_, ⟨n, rfl⟩, hy⟩ :=
      Set.mem_sUnion.mp ((mem_openCovers_iff.mp hcov).2.symm ▸ Set.mem_univ y)
    obtain ⟨W, hW, ⟨z, hzW, hzK⟩, hyW⟩ := mem_setStar_iff.mp hy
    let x : K n := ⟨z, hzK⟩
    exact Set.mem_sUnion.mpr ⟨setStar (pick n x) (𝒰 n),
      Set.mem_iUnion.mpr ⟨n, pick n x, ⟨x, rfl⟩, rfl⟩,
      subset_setStar_of_inter_nonempty hW ⟨z, hzW, hpick_in n x⟩ hyW⟩

/-- Every strongly star-Rothberger space is a strongly star-Menger space. -/
theorem IsStronglyStarRothbergerSpace.isStronglyStarMengerSpace {X : Type*} [TopologicalSpace X]
    (h : IsStronglyStarRothbergerSpace X) : IsStronglyStarMengerSpace X :=
  HasStronglyStarSingleSelection.hasStronglyStarFinSelection h

/-- Every star-Rothberger space is a star-Menger space. -/
theorem IsStarRothbergerSpace.isStarMengerSpace {X : Type*} [TopologicalSpace X]
    (h : IsStarRothbergerSpace X) : IsStarMengerSpace X :=
  HasStarSingleSelection.hasStarFinSelection h

/-- Every compact topological space is a Menger space. -/
theorem isMengerSpace_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    IsMengerSpace X := by
  classical
  rw [isMengerSpace_iff, hasFinSelection_iff]; intro 𝒰 h𝒰
  obtain ⟨h0_open, h0_cov⟩ := mem_openCovers_iff.mp (h𝒰 0)
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := isCompact_univ.elim_finite_subcover_image h0_open
    (by rw [← Set.sUnion_eq_biUnion, h0_cov])
  refine ⟨fun n ↦ if n = 0 then t else ∅, fun n ↦ ?_, mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
  · dsimp only; split_ifs with hn
    · subst hn; exact ⟨ht_sub, ht_fin⟩
    · exact ⟨Set.empty_subset _, Set.finite_empty⟩
  · intro U hU; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hU
    by_cases h0 : n = 0
    · subst h0; simp only [↓reduceIte] at hn; exact h0_open U (ht_sub hn)
    · simp only [h0, ↓reduceIte, Set.mem_empty_iff_false] at hn
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x))
    exact Set.mem_sUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨0, by simp [hUt]⟩, hxU⟩

private lemma mem_openCovers_image_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ∈ openCovers X) :
    (fun U ↦ e '' U) '' 𝒰 ∈ openCovers Y := by
  obtain ⟨hopen, hcov⟩ := mem_openCovers_iff.mp h𝒰
  refine mem_openCovers_iff.mpr ⟨by rintro _ ⟨U, hU, rfl⟩; exact e.isOpen_image.mpr (hopen U hU),
    Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ (e.symm y))
  exact Set.mem_sUnion.mpr ⟨e '' U, ⟨U, hU, rfl⟩, e.symm y, hxU, e.apply_symm_apply y⟩

private lemma image_symm_image_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (𝒱 : Set (Set Y)) :
    (fun U ↦ e '' U) '' ((fun V ↦ e.symm '' V) '' 𝒱) = 𝒱 := by
  ext V; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact ⟨by rintro ⟨W, hW, rfl⟩; simpa [Set.image_image] using hW,
    fun hV ↦ ⟨V, hV, by ext y; simp⟩⟩

private lemma image_setStar_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (𝒰 : Set (Set X)) :
    e '' setStar A 𝒰 = setStar (e '' A) ((fun U ↦ e '' U) '' 𝒰) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; obtain ⟨U, hU, ⟨z, hzU, hzA⟩, hxU⟩ := mem_setStar_iff.mp hx
    exact mem_setStar_iff.mpr
      ⟨e '' U, ⟨U, hU, rfl⟩, ⟨e z, ⟨z, hzU, rfl⟩, ⟨z, hzA, rfl⟩⟩, x, hxU, rfl⟩
  · intro hy
    obtain ⟨_, ⟨U, hU, rfl⟩, ⟨_, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, heq⟩⟩, x, hxU, rfl⟩ :=
      mem_setStar_iff.mp hy
    cases e.injective heq
    exact ⟨x, mem_setStar_iff.mpr ⟨U, hU, ⟨z₁, hz₁, hz₂⟩, hxU⟩, rfl⟩

private lemma isRothbergerSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : IsRothbergerSpace X) : IsRothbergerSpace Y := by
  rw [← hasSingleSelection_openCovers_iff_isRothbergerSpace, hasSingleSelection_iff] at h ⊢
  intro 𝒱 h𝒱
  obtain ⟨U, hU, hr⟩ := h (fun n ↦ (fun V ↦ e.symm '' V) '' 𝒱 n) fun n ↦
    mem_openCovers_image_homeomorph e.symm (h𝒱 n)
  choose V hV hUV using hU
  have heU : ∀ n, e '' U n = V n := fun n ↦ by rw [← hUV n, Set.image_image]; ext y; simp
  have himg := mem_openCovers_image_homeomorph e hr
  exact ⟨V, hV, by rwa [← Set.range_comp, show (fun U ↦ e '' U) ∘ U = V from funext heU] at himg⟩

/-- The Rothberger covering property is invariant under homeomorphisms. -/
theorem isRothbergerSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsRothbergerSpace X ↔ IsRothbergerSpace Y :=
  ⟨isRothbergerSpace_of_homeomorph e, isRothbergerSpace_of_homeomorph e.symm⟩

private lemma isMengerSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : IsMengerSpace X) : IsMengerSpace Y := by
  rw [isMengerSpace_iff, hasFinSelection_iff] at h ⊢; intro 𝒱 h𝒱
  obtain ⟨𝒲, h𝒲, hr⟩ := h (fun n ↦ (fun V ↦ e.symm '' V) '' 𝒱 n) fun n ↦
    mem_openCovers_image_homeomorph e.symm (h𝒱 n)
  refine ⟨fun n ↦ (fun U ↦ e '' U) '' 𝒲 n, fun n ↦ ⟨?_, (h𝒲 n).2.image _⟩,
    by rw [← Set.image_iUnion]; exact mem_openCovers_image_homeomorph e hr⟩
  rintro _ ⟨U, hU, rfl⟩; obtain ⟨V, hV, rfl⟩ := (h𝒲 n).1 hU; simpa [Set.image_image] using hV

/-- The Menger covering property is invariant under homeomorphisms. -/
theorem isMengerSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsMengerSpace X ↔ IsMengerSpace Y :=
  ⟨isMengerSpace_of_homeomorph e, isMengerSpace_of_homeomorph e.symm⟩

private lemma isStarMengerSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : IsStarMengerSpace X) : IsStarMengerSpace Y := by
  rw [isStarMengerSpace_iff, hasStarFinSelection_iff] at h ⊢; intro 𝒱 h𝒱
  let 𝒰 : ℕ → Set (Set X) := fun n ↦ (fun V ↦ e.symm '' V) '' 𝒱 n
  obtain ⟨𝒲, h𝒲, hr⟩ := h 𝒰 fun n ↦ mem_openCovers_image_homeomorph e.symm (h𝒱 n)
  refine ⟨fun n ↦ (fun U ↦ e '' U) '' 𝒲 n, fun n ↦ ⟨?_, (h𝒲 n).2.image _⟩, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩; obtain ⟨V, hV, rfl⟩ := (h𝒲 n).1 hU; simpa [Set.image_image] using hV
  · have himg := mem_openCovers_image_homeomorph e hr; rw [Set.image_iUnion] at himg
    have hcongr : (⋃ n, (fun U ↦ e '' U) '' ((fun V ↦ setStar V (𝒰 n)) '' 𝒲 n)) =
        ⋃ n, (fun V ↦ setStar V (𝒱 n)) '' ((fun U ↦ e '' U) '' 𝒲 n) :=
      Set.iUnion_congr fun n ↦ by
        rw [Set.image_image, Set.image_image]; refine Set.image_congr fun W _ ↦ ?_
        rw [image_setStar_homeomorph, image_symm_image_cover e (𝒱 n)]
    rwa [hcongr] at himg

/-- The star-Menger covering property is invariant under homeomorphisms. -/
theorem isStarMengerSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsStarMengerSpace X ↔ IsStarMengerSpace Y :=
  ⟨isStarMengerSpace_of_homeomorph e, isStarMengerSpace_of_homeomorph e.symm⟩

private lemma hasStronglyStarSelection_openCovers_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {𝒦X : Set (Set X)} {𝒦Y : Set (Set Y)}
    (h𝒦 : ∀ K ∈ 𝒦X, e '' K ∈ 𝒦Y)
    (h : HasStronglyStarSelection 𝒦X (openCovers X) (openCovers X)) :
    HasStronglyStarSelection 𝒦Y (openCovers Y) (openCovers Y) := by
  rw [hasStronglyStarSelection_iff] at h ⊢; intro 𝒱 h𝒱
  let 𝒰 : ℕ → Set (Set X) := fun n ↦ (fun V ↦ e.symm '' V) '' 𝒱 n
  obtain ⟨K, hK, hr⟩ := h 𝒰 fun n ↦ mem_openCovers_image_homeomorph e.symm (h𝒱 n)
  have himg := mem_openCovers_image_homeomorph e hr
  refine ⟨fun n ↦ e '' K n, fun n ↦ h𝒦 (K n) (hK n), ?_⟩
  rwa [← Set.range_comp, show ((fun U ↦ e '' U) ∘ fun n ↦ setStar (K n) (𝒰 n)) =
      fun n ↦ setStar (e '' K n) (𝒱 n) from funext fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [image_setStar_homeomorph, image_symm_image_cover e (𝒱 n)]] at himg

/-- The strongly star-Menger covering property is invariant under homeomorphisms. -/
theorem isStronglyStarMengerSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsStronglyStarMengerSpace X ↔ IsStronglyStarMengerSpace Y :=
  ⟨hasStronglyStarSelection_openCovers_of_homeomorph e fun _ hK ↦ hK.image e,
    hasStronglyStarSelection_openCovers_of_homeomorph e.symm fun _ hK ↦ hK.image e.symm⟩

private lemma isStarRothbergerSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : IsStarRothbergerSpace X) : IsStarRothbergerSpace Y := by
  rw [isStarRothbergerSpace_iff, hasStarSingleSelection_iff] at h ⊢; intro 𝒱 h𝒱
  let 𝒰 : ℕ → Set (Set X) := fun n ↦ (fun V ↦ e.symm '' V) '' 𝒱 n
  obtain ⟨U, hU, hr⟩ := h 𝒰 fun n ↦ mem_openCovers_image_homeomorph e.symm (h𝒱 n)
  choose V hV hUV using hU
  have heU : ∀ n, e '' U n = V n := fun n ↦ by rw [← hUV n, Set.image_image]; ext y; simp
  have himg := mem_openCovers_image_homeomorph e hr
  refine ⟨V, hV, ?_⟩
  rwa [← Set.range_comp, show ((fun W ↦ e '' W) ∘ fun n ↦ setStar (U n) (𝒰 n)) =
      fun n ↦ setStar (V n) (𝒱 n) from funext fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [image_setStar_homeomorph, heU n, image_symm_image_cover e (𝒱 n)]] at himg

/-- The star-Rothberger covering property is invariant under homeomorphisms. -/
theorem isStarRothbergerSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsStarRothbergerSpace X ↔ IsStarRothbergerSpace Y :=
  ⟨isStarRothbergerSpace_of_homeomorph e, isStarRothbergerSpace_of_homeomorph e.symm⟩

/-- The strongly star-Rothberger covering property is invariant under homeomorphisms. -/
theorem isStronglyStarRothbergerSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsStronglyStarRothbergerSpace X ↔ IsStronglyStarRothbergerSpace Y :=
  ⟨hasStronglyStarSelection_openCovers_of_homeomorph e
      (by rintro _ ⟨x, rfl⟩; exact ⟨e x, Set.image_singleton.symm⟩),
    hasStronglyStarSelection_openCovers_of_homeomorph e.symm
      (by rintro _ ⟨y, rfl⟩; exact ⟨e.symm y, Set.image_singleton.symm⟩)⟩

end CoveringProperties

end Topology
