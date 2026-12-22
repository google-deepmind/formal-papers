module

public import PaperLib.Topology.SelectionPrinciples.GammaSets

/-!
# Point Stars, $t$-Covers ($\tau$-Covers), and Subcover Selection Principles

Foundational theory of point stars (`Topology.pointStar`), Tsaban's $\tau$-covers / van der
Zypen's $t$-covers (`Topology.IsTCover`, `Topology.tCoversIn`, `Topology.tOpenCovers`), the
cover hierarchy
$\Gamma \subseteq \mathrm{T} \subseteq \Omega \subseteq \Lambda \subseteq \mathcal{O}$ on
nonempty carriers, sharpness of `[Nonempty X]`, finite-deletion stability, strictness witnesses
on $\mathbb{N}$, the subcover selection principle $\binom{\mathcal{F}}{\mathcal{G}}$
(`Topology.HasSubcoverSelection`), and its bridge to Gerlits--Nagy property $(\gamma)$.

## Main declarations

- `Topology.pointStar`, `Topology.isLargeCover_iff_pointStar`,
  `Topology.isGammaCover_iff_pointStar`: point stars and star characterizations of large and
  $\gamma$-covers.
- `Topology.IsTCover`, `Topology.tCoversIn`, `Topology.tOpenCovers`: $t$-cover ($\tau$-cover)
  predicate and cover collections (`_def`, `_iff` APIs).
- `Topology.IsTCover.isLargeCover`, `Topology.IsTCover.isProperCover`,
  `Topology.IsGammaCover.isLargeCover`, `Topology.IsGammaCover.pointStar_sdiff_finite`,
  `Topology.IsGammaCover.isTCover`, `Topology.IsTCover.infinite_supset_finset`,
  `Topology.IsTCover.isOmegaCover`, `Topology.isTCover_empty_of_isEmpty`,
  `Topology.not_isOmegaCover_empty`, `Topology.IsTCover.diff_finite`,
  `Topology.gammaCoversIn_subset_tCoversIn`, `Topology.tCoversIn_subset_omegaCoversIn`,
  `Topology.tCoversIn_subset_largeCoversIn`, `Topology.gammaOpenCovers_subset_tOpenCovers`,
  `Topology.tOpenCovers_subset_omegaOpenCovers`, `Topology.tOpenCovers_subset_largeOpenCovers`:
  cover hierarchy, Tsaban's inclusion $\mathrm{T} \subseteq \Omega$ on nonempty carriers,
  sharpness of nonemptiness, and finite-deletion stability.
- `Topology.exists_isTCover_not_isGammaCover_nat`,
  `Topology.exists_isOmegaCover_not_isTCover_nat`: strictness witnesses on $\mathbb{N}$.
- `Topology.HasSubcoverSelection`, `Topology.HasSubcoverSelection.refl`,
  `Topology.HasSubcoverSelection.of_subset`, `Topology.HasSubcoverSelection.trans`,
  `Topology.HasSubcoverSelection.mono`, `Topology.hasSubcoverSelection_empty_left`,
  `Topology.not_hasSubcoverSelection_of_nonempty_of_eq_empty`,
  `Topology.hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_iff`,
  `Topology.HasSubcoverSelection.omega_t_of_omega_gamma`,
  `Topology.HasGammaProperty.hasSubcoverSelection_omegaOpenCovers_tOpenCovers`,
  `Topology.hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_of_countable`,
  `Topology.hasSubcoverSelection_omegaOpenCovers_tOpenCovers_of_countable`,
  `Topology.not_hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_univ_real`: subcover
  selection principle, bridge to property $(\gamma)$, and negative witness on `Set.univ : Set ℝ`.

## References

* Dominic van der Zypen, *${Ω\choose T}\neq {Ω\choose Γ}$*, arXiv:2509.00032 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Topology

/-! ### Point stars -/

section PointStars

variable {X : Type*}

/-- The **point star** of a family $\mathcal{U} \subseteq \mathcal{P}(X)$ at $x \in X$, namely
$\mathrm{st}(x, \mathcal{U}) = \{U \in \mathcal{U} \mid x \in U\}$. -/
def pointStar (𝒰 : Set (Set X)) (x : X) : Set (Set X) := {U ∈ 𝒰 | x ∈ U}

theorem pointStar_def (𝒰 : Set (Set X)) (x : X) :
    pointStar 𝒰 x = {U ∈ 𝒰 | x ∈ U} := by rfl

@[simp, grind =] theorem mem_pointStar_iff {𝒰 : Set (Set X)} {x : X} {U : Set X} :
    U ∈ pointStar 𝒰 x ↔ U ∈ 𝒰 ∧ x ∈ U := by rfl

/-- Every point star `pointStar 𝒰 x` is a subfamily of `𝒰`. -/
theorem pointStar_subset (𝒰 : Set (Set X)) (x : X) : pointStar 𝒰 x ⊆ 𝒰 :=
  fun _ hU ↦ (mem_pointStar_iff.mp hU).1

/-- Monotonicity of `pointStar` with respect to set-family inclusion. -/
theorem pointStar_mono {𝒰 𝒱 : Set (Set X)} (h : 𝒰 ⊆ 𝒱) (x : X) :
    pointStar 𝒰 x ⊆ pointStar 𝒱 x := fun _ hU ↦
  let ⟨hU𝒰, hxU⟩ := mem_pointStar_iff.mp hU
  mem_pointStar_iff.mpr ⟨h hU𝒰, hxU⟩

@[simp] theorem pointStar_empty (x : X) : pointStar (∅ : Set (Set X)) x = ∅ := by
  ext U; simp

/-- The complement of `pointStar 𝒰 x` in `𝒰` consists of the members of `𝒰` missing `x`. -/
theorem sdiff_pointStar_eq (𝒰 : Set (Set X)) (x : X) :
    𝒰 \ pointStar 𝒰 x = {U ∈ 𝒰 | x ∉ U} := by
  ext U
  simp only [Set.mem_sdiff, mem_pointStar_iff, Set.mem_sep_iff]
  tauto

/-- The difference `pointStar 𝒰 x \ pointStar 𝒰 y` consists of all members of `𝒰` containing `x`
and missing `y`. -/
theorem pointStar_sdiff_pointStar_eq (𝒰 : Set (Set X)) (x y : X) :
    pointStar 𝒰 x \ pointStar 𝒰 y = {U ∈ 𝒰 | x ∈ U ∧ y ∉ U} := by
  ext U
  simp only [Set.mem_sdiff, mem_pointStar_iff, Set.mem_sep_iff]
  tauto

/-- A family `𝒰` is a large cover if and only if it is a proper cover whose point star at every
point is infinite. -/
theorem isLargeCover_iff_pointStar {𝒰 : Set (Set X)} :
    IsLargeCover 𝒰 ↔ IsProperCover 𝒰 ∧ ∀ x : X, (pointStar 𝒰 x).Infinite := by
  simp only [isLargeCover_iff, pointStar_def]

/-- A family `𝒰` is a $\gamma$-cover if and only if it is an infinite proper cover such that every
point star has finite complement in `𝒰`. -/
theorem isGammaCover_iff_pointStar {𝒰 : Set (Set X)} :
    IsGammaCover 𝒰 ↔ IsProperCover 𝒰 ∧ 𝒰.Infinite ∧ ∀ x : X, (𝒰 \ pointStar 𝒰 x).Finite := by
  simp only [isGammaCover_iff, sdiff_pointStar_eq]

end PointStars

/-! ### $t$-covers ($\tau$-covers) -/

section TCovers

section SetTCovers

variable {X : Type*}

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is a **$t$-cover** (or **$\tau$-cover** in
Tsaban's terminology) if it is a large cover and for all $x, y \in X$, at least one of the star
differences `pointStar 𝒰 x \ pointStar 𝒰 y` or `pointStar 𝒰 y \ pointStar 𝒰 x` is finite. -/
def IsTCover (𝒰 : Set (Set X)) : Prop :=
  IsLargeCover 𝒰 ∧
    ∀ x y : X, (pointStar 𝒰 x \ pointStar 𝒰 y).Finite ∨ (pointStar 𝒰 y \ pointStar 𝒰 x).Finite

theorem isTCover_def (𝒰 : Set (Set X)) :
    IsTCover 𝒰 = (IsLargeCover 𝒰 ∧
      ∀ x y : X, (pointStar 𝒰 x \ pointStar 𝒰 y).Finite ∨
        (pointStar 𝒰 y \ pointStar 𝒰 x).Finite) := by rfl

theorem isTCover_iff {𝒰 : Set (Set X)} :
    IsTCover 𝒰 ↔ IsLargeCover 𝒰 ∧
      ∀ x y : X, (pointStar 𝒰 x \ pointStar 𝒰 y).Finite ∨
        (pointStar 𝒰 y \ pointStar 𝒰 x).Finite := by rfl

/-- The family $\mathrm{T}(\mathcal{A})$ of all $t$-covers of $X$ contained in $\mathcal{A}$. -/
def tCoversIn (𝒜 : Set (Set X)) : Set (Set (Set X)) := {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsTCover 𝒰}

theorem tCoversIn_def (𝒜 : Set (Set X)) :
    tCoversIn 𝒜 = {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsTCover 𝒰} := by rfl

@[simp, grind =] theorem mem_tCoversIn_iff {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ tCoversIn 𝒜 ↔ 𝒰 ⊆ 𝒜 ∧ IsTCover 𝒰 := by rfl

end SetTCovers

section OpenTCovers

variable (X : Type*) [TopologicalSpace X]

/-- The family $\mathrm{T}(X)$ of all open $t$-covers of a topological space $X$. -/
def tOpenCovers : Set (Set (Set X)) := tCoversIn {U : Set X | IsOpen U}

theorem tOpenCovers_def : tOpenCovers X = tCoversIn {U : Set X | IsOpen U} := by rfl

variable {X}

theorem mem_tOpenCovers_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ tOpenCovers X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsTCover 𝒰 := by rfl

end OpenTCovers

end TCovers

/-! ### Hierarchy, finite-deletion stability, and Tsaban's theorem $\mathrm{T} \subseteq \Omega$ -/

section TCoverHierarchy

section General

variable {X : Type*}

/-- Every $t$-cover is a large cover. -/
theorem IsTCover.isLargeCover {𝒰 : Set (Set X)} (h : IsTCover 𝒰) : IsLargeCover 𝒰 :=
  (isTCover_iff.mp h).1

/-- Every $t$-cover is a proper cover. -/
theorem IsTCover.isProperCover {𝒰 : Set (Set X)} (h : IsTCover 𝒰) : IsProperCover 𝒰 :=
  h.isLargeCover.isProperCover

/-- Every $\gamma$-cover is a large cover. -/
theorem IsGammaCover.isLargeCover {𝒰 : Set (Set X)} (h : IsGammaCover 𝒰) : IsLargeCover 𝒰 :=
  h.isOmegaCover.isLargeCover

/-- For any $\gamma$-cover $\mathcal{U}$ and any $x, y \in X$, the star difference
`pointStar 𝒰 x \ pointStar 𝒰 y` is finite. -/
theorem IsGammaCover.pointStar_sdiff_finite {𝒰 : Set (Set X)} (h : IsGammaCover 𝒰) (x y : X) :
    (pointStar 𝒰 x \ pointStar 𝒰 y).Finite :=
  ((isGammaCover_iff_pointStar.mp h).2.2 y).subset
    (Set.sdiff_subset_sdiff_left (pointStar_subset 𝒰 x))

/-- Every $\gamma$-cover is a $t$-cover. -/
theorem IsGammaCover.isTCover {𝒰 : Set (Set X)} (h : IsGammaCover 𝒰) : IsTCover 𝒰 :=
  isTCover_iff.mpr ⟨h.isLargeCover, fun x y ↦ Or.inl (h.pointStar_sdiff_finite x y)⟩

private lemma exists_finset_min_of_total_trans {r : X → X → Prop}
    (hrefl : ∀ x, r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (htot : ∀ x y, r x y ∨ r y x) (A : Finset X) (hA : A.Nonempty) :
    ∃ m ∈ A, ∀ y ∈ A, r m y := by
  classical
  refine Finset.induction_on A (fun h ↦ absurd h Finset.not_nonempty_empty)
    (fun a s _ ih _ ↦ ?_) hA
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨a, Finset.mem_singleton_self a, fun y hy ↦ by
      rw [Finset.mem_singleton.mp hy]; exact hrefl a⟩
  · obtain ⟨m₀, hm₀, hmin⟩ := ih hs
    rcases htot a m₀ with ham₀ | hm₀a
    · refine ⟨a, Finset.mem_insert_self a s, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with hy | hys
      · exact hy ▸ hrefl a
      · exact htrans ham₀ (hmin y hys)
    · refine ⟨m₀, Finset.mem_insert_of_mem hm₀, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact hm₀a
      · exact hmin y hys

/-- On a nonempty type $X$, every finite subset of $X$ is contained in infinitely many members of
any $t$-cover $\mathcal{U}$. -/
theorem IsTCover.infinite_supset_finset [Nonempty X] {𝒰 : Set (Set X)} (h : IsTCover 𝒰)
    (A : Finset X) : {U ∈ 𝒰 | (A : Set X) ⊆ U}.Infinite := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have heq : {U ∈ 𝒰 | ((∅ : Finset X) : Set X) ⊆ U} = 𝒰 := by
      ext U; simp
    rw [heq]
    exact h.isLargeCover.infinite
  · let r : X → X → Prop := fun x y ↦ (pointStar 𝒰 x \ pointStar 𝒰 y).Finite
    have hrefl : ∀ x : X, r x x := fun x ↦ by simp [r]
    have htrans : ∀ ⦃x y z : X⦄, r x y → r y z → r x z := fun x y z hxy hyz ↦
      (hxy.union hyz).subset fun U hU ↦ by
        by_cases hUy : U ∈ pointStar 𝒰 y
        · exact Or.inr ⟨hUy, hU.2⟩
        · exact Or.inl ⟨hU.1, hUy⟩
    obtain ⟨m, _, hm⟩ :=
      exists_finset_min_of_total_trans hrefl htrans (isTCover_iff.mp h).2 A hA
    let bad : Set (Set X) := ⋃ y ∈ (A : Set X), (pointStar 𝒰 m \ pointStar 𝒰 y)
    have hbad_fin : bad.Finite := A.finite_toSet.biUnion fun y hy ↦ hm y hy
    have hstar_inf : (pointStar 𝒰 m).Infinite :=
      (isLargeCover_iff_pointStar.mp h.isLargeCover).2 m
    refine (hstar_inf.sdiff hbad_fin).mono ?_
    rintro U ⟨hUm, hUnot⟩
    refine ⟨pointStar_subset 𝒰 m hUm, fun y hy ↦ by_contra fun hyU ↦ ?_⟩
    exact hUnot (Set.mem_biUnion hy ⟨hUm, fun hUy ↦ hyU (mem_pointStar_iff.mp hUy).2⟩)

/-- **Tsaban's inclusion $\mathrm{T} \subseteq \Omega$**: on a nonempty type $X$, every $t$-cover
is an $\omega$-cover. -/
theorem IsTCover.isOmegaCover [Nonempty X] {𝒰 : Set (Set X)} (h : IsTCover 𝒰) :
    IsOmegaCover 𝒰 :=
  isOmegaCover_iff.mpr ⟨h.isProperCover, fun A ↦
    let ⟨U, hU, hAU⟩ := (h.infinite_supset_finset A).nonempty
    ⟨U, hU, hAU⟩⟩

/-- On an empty type $X$, the empty family `∅ : Set (Set X)` is vacuously a $t$-cover. -/
theorem isTCover_empty_of_isEmpty [IsEmpty X] : IsTCover (∅ : Set (Set X)) := by
  refine isTCover_iff.mpr ⟨isLargeCover_iff_pointStar.mpr ⟨isProperCover_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · ext x; exact isEmptyElim x
  · exact Set.notMem_empty _
  · intro x; exact isEmptyElim x
  · intro x; exact isEmptyElim x

/-- The empty family `∅ : Set (Set X)` is never an $\omega$-cover (in particular on `[IsEmpty X]`,
witnessing that `[Nonempty X]` is sharp in `IsTCover.isOmegaCover`). -/
theorem not_isOmegaCover_empty : ¬ IsOmegaCover (∅ : Set (Set X)) :=
  fun h ↦ by
    obtain ⟨_, hU, _⟩ := (isOmegaCover_iff.mp h).2 ∅
    exact hU

/-- Deleting finitely many sets from a $t$-cover leaves a $t$-cover. -/
theorem IsTCover.diff_finite {𝒰 ℱ : Set (Set X)} (h : IsTCover 𝒰) (hℱ : ℱ.Finite) :
    IsTCover (𝒰 \ ℱ) := by
  refine isTCover_iff.mpr ⟨h.isLargeCover.diff_finite hℱ, fun x y ↦ ?_⟩
  have hsub : ∀ a b : X,
      pointStar (𝒰 \ ℱ) a \ pointStar (𝒰 \ ℱ) b ⊆ pointStar 𝒰 a \ pointStar 𝒰 b :=
    fun a b U hU ↦ by
      rw [pointStar_sdiff_pointStar_eq] at hU ⊢
      exact ⟨hU.1.1, hU.2⟩
  rcases (isTCover_iff.mp h).2 x y with hxy | hyx
  · exact Or.inl (hxy.subset (hsub x y))
  · exact Or.inr (hyx.subset (hsub y x))

/-- $\Gamma(\mathcal{A}) \subseteq \mathrm{T}(\mathcal{A})$ for every family $\mathcal{A}$. -/
theorem gammaCoversIn_subset_tCoversIn (𝒜 : Set (Set X)) :
    gammaCoversIn 𝒜 ⊆ tCoversIn 𝒜 := fun _ h ↦
  let ⟨hsub, hgam⟩ := mem_gammaCoversIn_iff.mp h
  mem_tCoversIn_iff.mpr ⟨hsub, hgam.isTCover⟩

/-- $\mathrm{T}(\mathcal{A}) \subseteq \Omega(\mathcal{A})$ for every family $\mathcal{A}$ on a
nonempty type $X$. -/
theorem tCoversIn_subset_omegaCoversIn [Nonempty X] (𝒜 : Set (Set X)) :
    tCoversIn 𝒜 ⊆ omegaCoversIn 𝒜 := fun _ h ↦
  let ⟨hsub, ht⟩ := mem_tCoversIn_iff.mp h
  mem_omegaCoversIn_iff.mpr ⟨hsub, ht.isOmegaCover⟩

/-- $\mathrm{T}(\mathcal{A}) \subseteq \Lambda(\mathcal{A})$ for every family $\mathcal{A}$. -/
theorem tCoversIn_subset_largeCoversIn (𝒜 : Set (Set X)) :
    tCoversIn 𝒜 ⊆ largeCoversIn 𝒜 := fun _ h ↦
  let ⟨hsub, ht⟩ := mem_tCoversIn_iff.mp h
  mem_largeCoversIn_iff.mpr ⟨hsub, ht.isLargeCover⟩

end General

section OpenHierarchy

variable (X : Type*) [TopologicalSpace X]

/-- $\Gamma(X) \subseteq \mathrm{T}(X)$ for every topological space $X$. -/
theorem gammaOpenCovers_subset_tOpenCovers :
    gammaOpenCovers X ⊆ tOpenCovers X := by
  rw [gammaOpenCovers_def, tOpenCovers_def]
  exact gammaCoversIn_subset_tCoversIn _

/-- $\mathrm{T}(X) \subseteq \Omega(X)$ for every nonempty topological space $X$. -/
theorem tOpenCovers_subset_omegaOpenCovers [Nonempty X] :
    tOpenCovers X ⊆ omegaOpenCovers X := by
  rw [tOpenCovers_def, omegaOpenCovers_def]
  exact tCoversIn_subset_omegaCoversIn _

/-- $\mathrm{T}(X) \subseteq \Lambda(X)$ for every topological space $X$. -/
theorem tOpenCovers_subset_largeOpenCovers :
    tOpenCovers X ⊆ largeOpenCovers X := by
  rw [tOpenCovers_def, largeOpenCovers_def]
  exact tCoversIn_subset_largeCoversIn _

end OpenHierarchy

end TCoverHierarchy

/-! ### Strictness witnesses on $\mathbb{N}$ -/

section StrictnessWitnesses

/-- Strictness witness on $\mathbb{N}$: the family
$\{\{k \le n\} \cup \{m\} \mid n, m \in \mathbb{N},\; n + 2 \le m\}$ is a $t$-cover that is not a
$\gamma$-cover. -/
theorem exists_isTCover_not_isGammaCover_nat :
    ∃ 𝒰 : Set (Set ℕ), IsTCover 𝒰 ∧ ¬ IsGammaCover 𝒰 := by
  let 𝒰 : Set (Set ℕ) :=
    {U : Set ℕ | ∃ n m : ℕ, n + 2 ≤ m ∧ U = Set.Iic n ∪ {m}}
  have huniv : Set.univ ∉ 𝒰 := by
    rintro ⟨n, m, hnm, hEq⟩
    have hmem : n + 1 ∈ Set.Iic n ∪ ({m} : Set ℕ) := hEq ▸ Set.mem_univ (n + 1)
    rcases hmem with hle | heq
    · exact Nat.not_succ_le_self n hle
    · rw [Set.mem_singleton_iff] at heq; omega
  have hstar_inf : ∀ x : ℕ, (pointStar 𝒰 x).Infinite := fun x ↦ by
    let f : ℕ → Set ℕ := fun k ↦ Set.Iic x ∪ {x + 2 + k}
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have hmem : x + 2 + a ∈ f b := hab ▸ (Or.inr rfl : x + 2 + a ∈ f a)
      rcases hmem with hle | heq
      · simp only [Set.mem_Iic] at hle; omega
      · rw [Set.mem_singleton_iff] at heq; omega
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨k, rfl⟩
    exact mem_pointStar_iff.mpr ⟨⟨x, x + 2 + k, by omega, rfl⟩, Or.inl (le_refl x)⟩
  have hcov : ⋃₀ 𝒰 = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨U, hU⟩ := (hstar_inf x).nonempty
    obtain ⟨hU𝒰, hxU⟩ := mem_pointStar_iff.mp hU
    exact Set.mem_sUnion.mpr ⟨U, hU𝒰, hxU⟩
  have hsdiff_fin : ∀ x y : ℕ, x < y → (pointStar 𝒰 y \ pointStar 𝒰 x).Finite := fun x y hxy ↦ by
    refine ((Set.finite_Iio x).image fun n : ℕ ↦ Set.Iic n ∪ ({y} : Set ℕ)).subset ?_
    intro U hU
    rw [pointStar_sdiff_pointStar_eq] at hU
    rcases hU with ⟨⟨n, m, hnm, rfl⟩, hyU, hxU⟩
    have hnx : n < x := lt_of_not_ge fun hxn ↦ hxU (Or.inl hxn)
    have hmy : m = y := by
      rcases hyU with hyn | hym
      · exact absurd (lt_of_le_of_lt hyn (lt_trans hnx hxy)) (lt_irrefl y)
      · exact (Set.mem_singleton_iff.mp hym).symm
    exact ⟨n, hnx, hmy ▸ rfl⟩
  have ht : IsTCover 𝒰 := by
    refine isTCover_iff.mpr
      ⟨isLargeCover_iff_pointStar.mpr ⟨isProperCover_iff.mpr ⟨hcov, huniv⟩, hstar_inf⟩,
        fun x y ↦ ?_⟩
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact Or.inr (hsdiff_fin x y hxy)
    · simp
    · exact Or.inl (hsdiff_fin y x hyx)
  refine ⟨𝒰, ht, fun hgam ↦ ?_⟩
  let g : ℕ → Set ℕ := fun k ↦ Set.Iic 0 ∪ {k + 2}
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hmem : a + 2 ∈ g b := hab ▸ (Or.inr rfl : a + 2 ∈ g a)
    rcases hmem with hle | heq
    · simp only [Set.mem_Iic] at hle; omega
    · rw [Set.mem_singleton_iff] at heq; omega
  have hg_sub : Set.range g ⊆ 𝒰 \ pointStar 𝒰 1 := by
    rintro _ ⟨k, rfl⟩
    rw [sdiff_pointStar_eq]
    refine ⟨⟨0, k + 2, by omega, rfl⟩, fun h1 ↦ ?_⟩
    rcases h1 with hle | heq
    · simp only [Set.mem_Iic] at hle; omega
    · rw [Set.mem_singleton_iff] at heq; omega
  exact (Set.infinite_range_of_injective hg_inj)
    (((isGammaCover_iff_pointStar.mp hgam).2.2 1).subset hg_sub)

/-- Strictness witness on $\mathbb{N}$: the family of all finite subsets of $\mathbb{N}$ is an
$\omega$-cover that is not a $t$-cover. -/
theorem exists_isOmegaCover_not_isTCover_nat :
    ∃ 𝒰 : Set (Set ℕ), IsOmegaCover 𝒰 ∧ ¬ IsTCover 𝒰 := by
  let 𝒰 : Set (Set ℕ) := {s : Set ℕ | s.Finite}
  have homega : IsOmegaCover 𝒰 := isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
    ⟨isUnrestrictedOmegaCover_iff.mpr fun A ↦ ⟨(A : Set ℕ), A.finite_toSet, Set.Subset.rfl⟩,
      Set.infinite_univ⟩
  refine ⟨𝒰, homega, fun ht ↦ ?_⟩
  have hstar_inf : ∀ x y : ℕ, x ≠ y → (pointStar 𝒰 x \ pointStar 𝒰 y).Infinite :=
    fun x y hxy ↦ by
      let k : ℕ := max x y + 1
      let f : ℕ → Set ℕ := fun n ↦ {x, n + k}
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        have hmem : a + k ∈ f b := hab ▸ (by simp [f] : a + k ∈ f a)
        simp only [f, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        omega
      refine (Set.infinite_range_of_injective hf_inj).mono ?_
      rintro _ ⟨n, rfl⟩
      rw [pointStar_sdiff_pointStar_eq]
      refine ⟨Set.toFinite _, Or.inl rfl, fun hy ↦ ?_⟩
      simp only [f, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      omega
  rcases (isTCover_iff.mp ht).2 0 1 with h01 | h10
  · exact hstar_inf 0 1 (by decide) h01
  · exact hstar_inf 1 0 (by decide) h10

end StrictnessWitnesses

/-! ### Subcover selection principle $\binom{\mathcal{F}}{\mathcal{G}}$ -/

section SubcoverSelection

section General

variable {Y : Type*}

/-- The **subcover selection principle** $\binom{\mathcal{F}}{\mathcal{G}}$: every family
$\mathcal{U} \in \mathcal{F}$ admits a subfamily $\mathcal{V} \subseteq \mathcal{U}$ with
$\mathcal{V} \in \mathcal{G}$. -/
def HasSubcoverSelection (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∀ 𝒰 ∈ ℱ, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ 𝒢

theorem hasSubcoverSelection_def (ℱ 𝒢 : Set (Set Y)) :
    HasSubcoverSelection ℱ 𝒢 = (∀ 𝒰 ∈ ℱ, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ 𝒢) := by rfl

theorem hasSubcoverSelection_iff {ℱ 𝒢 : Set (Set Y)} :
    HasSubcoverSelection ℱ 𝒢 ↔ ∀ 𝒰 ∈ ℱ, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ 𝒢 := by rfl

/-- Reflexivity of `HasSubcoverSelection`: $\binom{\mathcal{F}}{\mathcal{F}}$ holds for every
collection $\mathcal{F}$. -/
theorem HasSubcoverSelection.refl (ℱ : Set (Set Y)) : HasSubcoverSelection ℱ ℱ :=
  hasSubcoverSelection_iff.mpr fun 𝒰 h𝒰 ↦ ⟨𝒰, Set.Subset.rfl, h𝒰⟩

/-- Any inclusion $\mathcal{F} \subseteq \mathcal{G}$ witnesses
$\binom{\mathcal{F}}{\mathcal{G}}$. -/
theorem HasSubcoverSelection.of_subset {ℱ 𝒢 : Set (Set Y)} (h : ℱ ⊆ 𝒢) :
    HasSubcoverSelection ℱ 𝒢 :=
  hasSubcoverSelection_iff.mpr fun 𝒰 h𝒰 ↦ ⟨𝒰, Set.Subset.rfl, h h𝒰⟩

/-- Transitivity of `HasSubcoverSelection`: $\binom{\mathcal{F}}{\mathcal{G}}$ and
$\binom{\mathcal{G}}{\mathcal{H}}$ imply $\binom{\mathcal{F}}{\mathcal{H}}$. -/
theorem HasSubcoverSelection.trans {ℱ 𝒢 ℋ : Set (Set Y)}
    (h₁ : HasSubcoverSelection ℱ 𝒢) (h₂ : HasSubcoverSelection 𝒢 ℋ) :
    HasSubcoverSelection ℱ ℋ :=
  hasSubcoverSelection_iff.mpr fun 𝒰 h𝒰 ↦
    let ⟨𝒱, h𝒱𝒰, h𝒱⟩ := hasSubcoverSelection_iff.mp h₁ 𝒰 h𝒰
    let ⟨𝒲, h𝒲𝒱, h𝒲⟩ := hasSubcoverSelection_iff.mp h₂ 𝒱 h𝒱
    ⟨𝒲, h𝒲𝒱.trans h𝒱𝒰, h𝒲⟩

/-- Monotonicity of `HasSubcoverSelection`: contravariant in the source collection and covariant
in the target collection. -/
theorem HasSubcoverSelection.mono {ℱ ℱ' 𝒢 𝒢' : Set (Set Y)}
    (h : HasSubcoverSelection ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') :
    HasSubcoverSelection ℱ' 𝒢' :=
  (HasSubcoverSelection.of_subset hℱ).trans (h.trans (HasSubcoverSelection.of_subset h𝒢))

/-- $\binom{\emptyset}{\mathcal{G}}$ holds vacuously for every target collection $\mathcal{G}$. -/
theorem hasSubcoverSelection_empty_left (𝒢 : Set (Set Y)) :
    HasSubcoverSelection (∅ : Set (Set Y)) 𝒢 :=
  hasSubcoverSelection_iff.mpr fun _ h ↦ False.elim h

/-- If $\mathcal{F}$ is nonempty and $\mathcal{G} = \emptyset$, then
$\binom{\mathcal{F}}{\mathcal{G}}$ fails. -/
theorem not_hasSubcoverSelection_of_nonempty_of_eq_empty {ℱ 𝒢 : Set (Set Y)}
    (hℱ : ℱ.Nonempty) (h𝒢 : 𝒢 = ∅) : ¬ HasSubcoverSelection ℱ 𝒢 := fun h ↦ by
  obtain ⟨𝒰, h𝒰⟩ := hℱ
  obtain ⟨_, _, h𝒱⟩ := hasSubcoverSelection_iff.mp h 𝒰 h𝒰
  rw [h𝒢] at h𝒱
  exact h𝒱

end General

section GammaBridge

/-- A topological space $X$ satisfies $\binom{\Omega(X)}{\Gamma(X)}$ if and only if $X$ has
property $(\gamma)$. -/
theorem hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_iff
    (X : Type*) [TopologicalSpace X] :
    HasSubcoverSelection (omegaOpenCovers X) (gammaOpenCovers X) ↔ HasGammaProperty X := by
  rw [hasSubcoverSelection_iff, hasGammaProperty_iff]

/-- Every topological space satisfying $\binom{\Omega(X)}{\Gamma(X)}$ satisfies
$\binom{\Omega(X)}{\mathrm{T}(X)}$. -/
theorem HasSubcoverSelection.omega_t_of_omega_gamma {X : Type*} [TopologicalSpace X]
    (h : HasSubcoverSelection (omegaOpenCovers X) (gammaOpenCovers X)) :
    HasSubcoverSelection (omegaOpenCovers X) (tOpenCovers X) :=
  h.mono Set.Subset.rfl (gammaOpenCovers_subset_tOpenCovers X)

/-- Every topological space with property $(\gamma)$ satisfies
$\binom{\Omega(X)}{\mathrm{T}(X)}$. -/
theorem HasGammaProperty.hasSubcoverSelection_omegaOpenCovers_tOpenCovers
    {X : Type*} [TopologicalSpace X] (h : HasGammaProperty X) :
    HasSubcoverSelection (omegaOpenCovers X) (tOpenCovers X) :=
  ((hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_iff X).mpr h).omega_t_of_omega_gamma

/-- Every countable topological space satisfies $\binom{\Omega(X)}{\Gamma(X)}$. -/
theorem hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_of_countable
    {X : Type*} [TopologicalSpace X] [Countable X] :
    HasSubcoverSelection (omegaOpenCovers X) (gammaOpenCovers X) :=
  (hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_iff X).mpr HasGammaProperty.of_countable

/-- Every countable topological space satisfies $\binom{\Omega(X)}{\mathrm{T}(X)}$. -/
theorem hasSubcoverSelection_omegaOpenCovers_tOpenCovers_of_countable
    {X : Type*} [TopologicalSpace X] [Countable X] :
    HasSubcoverSelection (omegaOpenCovers X) (tOpenCovers X) :=
  HasGammaProperty.of_countable.hasSubcoverSelection_omegaOpenCovers_tOpenCovers

/-- Negative witness on $\mathbb{R}$: `Set.univ : Set ℝ` fails
$\binom{\Omega(X)}{\Gamma(X)}$. -/
theorem not_hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_univ_real :
    ¬ HasSubcoverSelection (omegaOpenCovers (Set.univ : Set ℝ))
      (gammaOpenCovers (Set.univ : Set ℝ)) := by
  rw [hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_iff]
  exact not_hasGammaProperty_univ_real

end GammaBridge

end SubcoverSelection

end Topology

end
