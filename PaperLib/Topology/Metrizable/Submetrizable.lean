module

public import Mathlib.Topology.Metrizable.Uniformity

import Mathlib.Topology.ContinuousMap.Basic

/-!
# Diagonal Hierarchy and Submetrizable Topological Spaces

This module develops open neighborhoods of the diagonal $\Delta_X \subseteq X \times X$, the
hierarchy of $G_\delta$-diagonals, regular $G_\delta$-diagonals, and zero-set diagonals, and
submetrizable topological spaces together with continuous pseudometrics, functional Hausdorff
separation, coarser-metrizable-topology and continuous-metric characterizations, and compact
metrizability.

## Main declarations

- `TopologicalSpace.openDiagonalNhds`, `TopologicalSpace.HasGDeltaDiagonal`,
  `TopologicalSpace.hasGDeltaDiagonal_iff_isGδ_diagonal`,
  `TopologicalSpace.HasRegularGDeltaDiagonal`, `TopologicalSpace.HasZeroSetDiagonal`:
  open neighborhoods of the diagonal $\Delta_X \subseteq X \times X$, $G_\delta$-diagonals (and
  their equivalence with `IsGδ (Set.diagonal X)`), regular $G_\delta$-diagonals, and zero-set
  diagonals.
- `TopologicalSpace.biInter_openDiagonalNhds_eq_diagonal`,
  `TopologicalSpace.t1Space_iff_biInter_openDiagonalNhds_eq_diagonal`,
  `TopologicalSpace.biInter_closure_openDiagonalNhds_eq_diagonal`,
  `TopologicalSpace.t25Space_iff_biInter_closure_openDiagonalNhds`:
  characterizations of $T_1$ and Urysohn ($T_{2\frac{1}{2}}$) separation via intersections of open
  diagonal neighborhoods and their closures.
- `TopologicalSpace.HasZeroSetDiagonal.hasRegularGDeltaDiagonal`,
  `TopologicalSpace.HasRegularGDeltaDiagonal.hasGDeltaDiagonal`,
  `TopologicalSpace.HasRegularGDeltaDiagonal.t25Space`,
  `TopologicalSpace.HasRegularGDeltaDiagonal.t2Space`,
  `TopologicalSpace.HasGDeltaDiagonal.t1Space`,
  `TopologicalSpace.HasZeroSetDiagonal.of_continuous_injective`,
  `TopologicalSpace.HasRegularGDeltaDiagonal.of_continuous_injective`,
  `TopologicalSpace.HasGDeltaDiagonal.of_continuous_injective`:
  implications and continuous-injection pullbacks along the diagonal hierarchy.
- `TopologicalSpace.IsSubmetrizableSpace`, `TopologicalSpace.IsContinuousPseudometric`,
  `TopologicalSpace.IsFunctionallyHausdorff`:
  submetrizable spaces, continuous pseudometrics, and functionally Hausdorff spaces.
- `TopologicalSpace.isSubmetrizableSpace_iff_exists_continuous_metric`,
  `TopologicalSpace.isSubmetrizableSpace_iff_exists_coarser_metrizable`,
  `TopologicalSpace.isSubmetrizableSpace_tfae`,
  `TopologicalSpace.IsSubmetrizableSpace.hasZeroSetDiagonal`,
  `TopologicalSpace.IsSubmetrizableSpace.hasRegularGDeltaDiagonal`,
  `TopologicalSpace.IsSubmetrizableSpace.hasGDeltaDiagonal`,
  `TopologicalSpace.IsSubmetrizableSpace.isFunctionallyHausdorff`,
  `TopologicalSpace.IsSubmetrizableSpace.t25Space`,
  `TopologicalSpace.IsSubmetrizableSpace.t2Space`,
  `TopologicalSpace.IsSubmetrizableSpace.metrizableSpace_of_compactSpace`:
  characterizations and consequences of submetrizability.
- `TopologicalSpace.isSubmetrizableSpace_real`,
  `TopologicalSpace.isContinuousPseudometric_real`,
  `TopologicalSpace.hasZeroSetDiagonal_real`,
  `TopologicalSpace.hasRegularGDeltaDiagonal_real`,
  `TopologicalSpace.hasGDeltaDiagonal_real`,
  `TopologicalSpace.isFunctionallyHausdorff_real`,
  `TopologicalSpace.not_hasGDeltaDiagonal_prod_induced_snd`,
  `TopologicalSpace.not_hasRegularGDeltaDiagonal_prod_induced_snd`,
  `TopologicalSpace.not_hasZeroSetDiagonal_prod_induced_snd`,
  `TopologicalSpace.not_isSubmetrizableSpace_prod_induced_snd`,
  `TopologicalSpace.not_isFunctionallyHausdorff_prod_induced_snd`,
  `TopologicalSpace.not_isContinuousPseudometric_induced_indicator_Ioi_real`:
  concrete positive and negative witnesses on $\mathbb{R}$ and $\mathbb{R} \times \mathbb{R}$.

## Source correspondence

-
  `TopologicalSpace.openDiagonalNhds`, `TopologicalSpace.HasGDeltaDiagonal`,
  `TopologicalSpace.HasRegularGDeltaDiagonal`, `TopologicalSpace.HasZeroSetDiagonal`,
  `TopologicalSpace.IsSubmetrizableSpace`.
-
  `TopologicalSpace.openDiagonalNhds`, `TopologicalSpace.openDiagonalNhds_def`,
  `TopologicalSpace.mem_openDiagonalNhds_iff`, `TopologicalSpace.HasGDeltaDiagonal`,
  `TopologicalSpace.hasGDeltaDiagonal_iff`,
  `TopologicalSpace.hasGDeltaDiagonal_iff_exists_isOpen`,
  `TopologicalSpace.hasGDeltaDiagonal_iff_isGδ_diagonal`,
  `TopologicalSpace.HasRegularGDeltaDiagonal`, `TopologicalSpace.hasRegularGDeltaDiagonal_iff`,
  `TopologicalSpace.HasZeroSetDiagonal`, `TopologicalSpace.hasZeroSetDiagonal_iff`,
  `TopologicalSpace.hasZeroSetDiagonal_iff_exists_continuous`,
  `TopologicalSpace.hasZeroSetDiagonal_real`, `TopologicalSpace.hasRegularGDeltaDiagonal_real`,
  `TopologicalSpace.hasGDeltaDiagonal_real`,
  `TopologicalSpace.not_hasGDeltaDiagonal_prod_induced_snd`,
  `TopologicalSpace.not_hasRegularGDeltaDiagonal_prod_induced_snd`,
  `TopologicalSpace.not_hasZeroSetDiagonal_prod_induced_snd`.
-
  `TopologicalSpace.diagonal_subset_biInter_openDiagonalNhds`,
  `TopologicalSpace.biInter_openDiagonalNhds_eq_diagonal`,
  `TopologicalSpace.t1Space_iff_biInter_openDiagonalNhds_eq_diagonal`,
  `TopologicalSpace.biInter_closure_openDiagonalNhds_eq_diagonal`,
  `TopologicalSpace.t25Space_iff_biInter_closure_openDiagonalNhds`.
-
  `TopologicalSpace.HasZeroSetDiagonal.hasRegularGDeltaDiagonal`,
  `TopologicalSpace.HasRegularGDeltaDiagonal.hasGDeltaDiagonal`,
  `TopologicalSpace.HasRegularGDeltaDiagonal.t25Space`,
  `TopologicalSpace.HasRegularGDeltaDiagonal.t2Space`,
  `TopologicalSpace.HasGDeltaDiagonal.t1Space`,
  `TopologicalSpace.HasZeroSetDiagonal.of_continuous_injective`,
  `TopologicalSpace.HasRegularGDeltaDiagonal.of_continuous_injective`,
  `TopologicalSpace.HasGDeltaDiagonal.of_continuous_injective`,
  `TopologicalSpace.hasZeroSetDiagonal_congr`,
  `TopologicalSpace.hasRegularGDeltaDiagonal_congr`,
  `TopologicalSpace.hasGDeltaDiagonal_congr`.
-
  `TopologicalSpace.IsSubmetrizableSpace`, `TopologicalSpace.isSubmetrizableSpace_iff`,
  `TopologicalSpace.IsContinuousPseudometric`, `TopologicalSpace.isContinuousPseudometric_iff`,
  `TopologicalSpace.IsFunctionallyHausdorff`, `TopologicalSpace.isFunctionallyHausdorff_iff`,
  `TopologicalSpace.isFunctionallyHausdorff_iff_exists_continuous`,
  `TopologicalSpace.isSubmetrizableSpace_real`, `TopologicalSpace.isContinuousPseudometric_real`,
  `TopologicalSpace.isFunctionallyHausdorff_real`,
  `TopologicalSpace.not_isSubmetrizableSpace_prod_induced_snd`,
  `TopologicalSpace.not_isFunctionallyHausdorff_prod_induced_snd`,
  `TopologicalSpace.not_isContinuousPseudometric_induced_indicator_Ioi_real`.
-
  `TopologicalSpace.isContinuousPseudometric_iff_le`,
  `TopologicalSpace.IsFunctionallyHausdorff.t25Space`,
  `TopologicalSpace.IsFunctionallyHausdorff.t2Space`,
  `TopologicalSpace.IsFunctionallyHausdorff.of_continuous_injective`,
  `TopologicalSpace.isFunctionallyHausdorff_congr`,
  `TopologicalSpace.isSubmetrizableSpace_of_metrizableSpace`,
  `TopologicalSpace.isSubmetrizableSpace_of_continuous_injective`,
  `TopologicalSpace.IsSubmetrizableSpace.of_continuous_injective`,
  `TopologicalSpace.isSubmetrizableSpace_congr`,
  `TopologicalSpace.isSubmetrizableSpace_iff_exists_continuous_metric`,
  `TopologicalSpace.isSubmetrizableSpace_iff_exists_isContinuousPseudometric`,
  `TopologicalSpace.isSubmetrizableSpace_iff_exists_coarser_metrizable`,
  `TopologicalSpace.isSubmetrizableSpace_tfae`,
  `TopologicalSpace.IsSubmetrizableSpace.hasZeroSetDiagonal`,
  `TopologicalSpace.IsSubmetrizableSpace.hasRegularGDeltaDiagonal`,
  `TopologicalSpace.IsSubmetrizableSpace.hasGDeltaDiagonal`,
  `TopologicalSpace.IsSubmetrizableSpace.isFunctionallyHausdorff`,
  `TopologicalSpace.IsSubmetrizableSpace.t25Space`,
  `TopologicalSpace.IsSubmetrizableSpace.t2Space`,
  `TopologicalSpace.IsSubmetrizableSpace.metrizableSpace_of_compactSpace`.

## References

* Meng Bao, Xiaoyuan Zhang, Xiaoquan Xu, *Topological gyrogroups with Frechet-Urysohn property
  and omega^{omega}-base*, arXiv:2104.11875 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

section DiagonalNeighborhoods

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- For a topological space $X$, `openDiagonalNhds X` is the family $\mathcal{N}(\Delta_X)$ of all
open subsets of $X \times X$ containing the diagonal $\Delta_X = \{(x, x) \mid x \in X\}$. -/
def openDiagonalNhds : Set (Set (X × X)) :=
  {U : Set (X × X) | IsOpen U ∧ Set.diagonal X ⊆ U}

variable (X) in
/-- Explicit equational unfolding of `openDiagonalNhds`. -/
lemma openDiagonalNhds_def :
    openDiagonalNhds X = {U : Set (X × X) | IsOpen U ∧ Set.diagonal X ⊆ U} :=
  rfl

/-- For a topological space $X$, a subset $U \subseteq X \times X$ belongs to
`openDiagonalNhds X` if and only if $U$ is open in $X \times X$ and contains $\Delta_X$. -/
@[simp, grind =]
lemma mem_openDiagonalNhds_iff {U : Set (X × X)} :
    U ∈ openDiagonalNhds X ↔ IsOpen U ∧ Set.diagonal X ⊆ U :=
  Iff.rfl

variable (X) in
/-- A topological space $X$ has a *$G_\delta$-diagonal* if there exists a sequence
$(U_n)_{n \in \mathbb{N}}$ of open neighborhoods of the diagonal $\Delta_X$ in $X \times X$ whose
intersection equals $\Delta_X$. -/
def HasGDeltaDiagonal : Prop :=
  ∃ U : ℕ → Set (X × X), (∀ n, U n ∈ openDiagonalNhds X) ∧ (⋂ n, U n) = Set.diagonal X

/-- A topological space $X$ satisfies `HasGDeltaDiagonal` if and only if there exists a sequence
$(U_n)_{n \in \mathbb{N}}$ of open neighborhoods of $\Delta_X$ in $X \times X$ with
$\bigcap_{n \in \mathbb{N}} U_n = \Delta_X$. -/
@[simp, grind =]
lemma hasGDeltaDiagonal_iff :
    HasGDeltaDiagonal X ↔
      ∃ U : ℕ → Set (X × X), (∀ n, U n ∈ openDiagonalNhds X) ∧ (⋂ n, U n) = Set.diagonal X :=
  Iff.rfl

variable (X) in
/-- A topological space $X$ has a $G_\delta$-diagonal if and only if there exists a sequence
$(U_n)_{n \in \mathbb{N}}$ of open subsets of $X \times X$ (without pre-requiring
$\Delta_X \subseteq U_n$) such that $\Delta_X = \bigcap_{n \in \mathbb{N}} U_n$. -/
theorem hasGDeltaDiagonal_iff_exists_isOpen :
    HasGDeltaDiagonal X ↔
      ∃ U : ℕ → Set (X × X), (∀ n, IsOpen (U n)) ∧ Set.diagonal X = ⋂ n, U n := by
  refine ⟨fun ⟨U, hU, hInter⟩ ↦ ⟨U, fun n ↦ (hU n).1, hInter.symm⟩,
    fun ⟨U, hU, hInter⟩ ↦ ⟨U, fun n ↦ ⟨hU n, ?_⟩, hInter.symm⟩⟩
  rw [hInter]
  exact Set.iInter_subset U n

variable (X) in
/-- A topological space $X$ has a $G_\delta$-diagonal if and only if its diagonal
$\Delta_X \subseteq X \times X$ is a $G_\delta$ set. -/
theorem hasGDeltaDiagonal_iff_isGδ_diagonal :
    HasGDeltaDiagonal X ↔ IsGδ (Set.diagonal X) :=
  (hasGDeltaDiagonal_iff_exists_isOpen X).trans isGδ_iff_eq_iInter_nat.symm

variable (X) in
/-- A topological space $X$ has a *regular $G_\delta$-diagonal* if there exists a sequence
$(U_n)_{n \in \mathbb{N}}$ of open neighborhoods of the diagonal $\Delta_X$ in $X \times X$ such
that $\bigcap_{n \in \mathbb{N}} \overline{U_n} = \Delta_X$. -/
def HasRegularGDeltaDiagonal : Prop :=
  ∃ U : ℕ → Set (X × X),
    (∀ n, U n ∈ openDiagonalNhds X) ∧ (⋂ n, closure (U n)) = Set.diagonal X

/-- A topological space $X$ satisfies `HasRegularGDeltaDiagonal` if and only if there exists a
sequence $(U_n)_{n \in \mathbb{N}}$ of open neighborhoods of $\Delta_X$ in $X \times X$ with
$\bigcap_{n \in \mathbb{N}} \overline{U_n} = \Delta_X$. -/
@[simp, grind =]
lemma hasRegularGDeltaDiagonal_iff :
    HasRegularGDeltaDiagonal X ↔
      ∃ U : ℕ → Set (X × X),
        (∀ n, U n ∈ openDiagonalNhds X) ∧ (⋂ n, closure (U n)) = Set.diagonal X :=
  Iff.rfl

variable (X) in
/-- A topological space $X$ has a *zero-set diagonal* if there exists a continuous function
$f \in C(X \times X, \mathbb{R})$ such that $f(x, y) = 0 \leftrightarrow x = y$ for all
$x, y \in X$. -/
def HasZeroSetDiagonal : Prop :=
  ∃ f : C(X × X, ℝ), ∀ x y : X, f (x, y) = 0 ↔ x = y

/-- A topological space $X$ satisfies `HasZeroSetDiagonal` if and only if there exists a continuous
function $f \in C(X \times X, \mathbb{R})$ whose zero set is the diagonal $\Delta_X$. -/
@[simp, grind =]
lemma hasZeroSetDiagonal_iff :
    HasZeroSetDiagonal X ↔ ∃ f : C(X × X, ℝ), ∀ x y : X, f (x, y) = 0 ↔ x = y :=
  Iff.rfl

variable (X) in
/-- Unbundled characterization of `HasZeroSetDiagonal`: a topological space $X$ has a zero-set
diagonal if and only if there exists a continuous map $f : X \times X \to \mathbb{R}$ such that
$f(x, y) = 0 \leftrightarrow x = y$ for all $x, y \in X$. -/
theorem hasZeroSetDiagonal_iff_exists_continuous :
    HasZeroSetDiagonal X ↔
      ∃ f : X × X → ℝ, Continuous f ∧ ∀ x y : X, f (x, y) = 0 ↔ x = y :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f, f.continuous, hf⟩, fun ⟨f, hcont, hf⟩ ↦ ⟨⟨f, hcont⟩, hf⟩⟩

/-- For any topological space $X$, the diagonal $\Delta_X$ is contained in the intersection of all
open diagonal neighborhoods in $X \times X$. -/
lemma diagonal_subset_biInter_openDiagonalNhds :
    Set.diagonal X ⊆ ⋂ U ∈ openDiagonalNhds X, U :=
  Set.subset_iInter₂ fun _ hU ↦ hU.2

variable (X) in
/-- In a $T_1$ space $X$, the intersection of all open neighborhoods of the diagonal
$\Delta_X \subseteq X \times X$ equals $\Delta_X$. -/
theorem biInter_openDiagonalNhds_eq_diagonal [T1Space X] :
    (⋂ U ∈ openDiagonalNhds X, U) = Set.diagonal X := by
  refine Set.Subset.antisymm (fun ⟨x, y⟩ hp ↦ ?_) diagonal_subset_biInter_openDiagonalNhds
  rw [Set.mem_diagonal_iff]
  by_contra hxy
  exact Set.mem_iInter₂.mp hp {(x, y)}ᶜ
    ⟨isOpen_compl_singleton, Set.subset_compl_singleton_iff.mpr hxy⟩ rfl

variable (X) in
/-- For a topological space $X$, the intersection of all open neighborhoods of
$\Delta_X \subseteq X \times X$ equals $\Delta_X$ if and only if $X$ is a $T_1$ space. -/
theorem t1Space_iff_biInter_openDiagonalNhds_eq_diagonal :
    T1Space X ↔ (⋂ U ∈ openDiagonalNhds X, U) = Set.diagonal X := by
  refine ⟨fun _ ↦ biInter_openDiagonalNhds_eq_diagonal X, fun h ↦ ?_⟩
  rw [t1Space_iff_exists_open]
  intro x y hxy
  have hnot : (x, y) ∉ ⋂ U ∈ openDiagonalNhds X, U := by
    rw [h, Set.mem_diagonal_iff]
    exact hxy
  simp only [Set.mem_iInter, mem_openDiagonalNhds_iff, not_forall, exists_prop] at hnot
  rcases hnot with ⟨U, ⟨hU_open, hU_diag⟩, hxyU⟩
  rcases isOpen_prod_iff.mp hU_open x x (hU_diag rfl) with ⟨u, v, hu, hv, hxu, hxv, huv⟩
  exact ⟨u ∩ v, hu.inter hv, ⟨hxu, hxv⟩, fun hy ↦ hxyU (huv ⟨hxu, hy.2⟩)⟩

variable (X) in
/-- In a Urysohn ($T_{2\frac{1}{2}}$) space $X$, the intersection of the closures in $X \times X$
of all open neighborhoods of the diagonal $\Delta_X$ equals $\Delta_X$. -/
theorem biInter_closure_openDiagonalNhds_eq_diagonal [T25Space X] :
    (⋂ U ∈ openDiagonalNhds X, closure U) = Set.diagonal X := by
  ext ⟨x, y⟩
  simp only [Set.mem_iInter, mem_openDiagonalNhds_iff, Set.mem_diagonal_iff]
  constructor
  · intro h
    by_contra hxy
    rcases exists_open_nhds_disjoint_closure hxy with ⟨u, hxu, hu, v, hyv, hv, huv⟩
    have hU_open : IsOpen ((closure u ×ˢ closure v)ᶜ : Set (X × X)) :=
      (isClosed_closure.prod isClosed_closure).isOpen_compl
    have hU_diag : Set.diagonal X ⊆ (closure u ×ˢ closure v)ᶜ := by
      rintro ⟨z₁, z₂⟩ hz ⟨hzu, hzv⟩
      have hzeq : z₁ = z₂ := hz
      exact Set.disjoint_left.mp huv hzu (hzeq ▸ hzv)
    have hxy_cl : (x, y) ∈ closure ((closure u ×ˢ closure v)ᶜ) :=
      h _ ⟨hU_open, hU_diag⟩
    rcases mem_closure_iff.mp hxy_cl (u ×ˢ v) (hu.prod hv) ⟨hxu, hyv⟩ with
      ⟨⟨a, b⟩, ⟨hau, hbv⟩, hab⟩
    exact hab ⟨subset_closure hau, subset_closure hbv⟩
  · rintro rfl U ⟨_, hdiag⟩
    exact subset_closure (hdiag rfl)

variable (X) in
/-- For a topological space $X$, the intersection of the closures in $X \times X$ of all open
neighborhoods of $\Delta_X$ equals $\Delta_X$ if and only if $X$ is a Urysohn ($T_{2\frac{1}{2}}$)
space. -/
theorem t25Space_iff_biInter_closure_openDiagonalNhds :
    T25Space X ↔ (⋂ U ∈ openDiagonalNhds X, closure U) = Set.diagonal X := by
  refine ⟨fun _ ↦ biInter_closure_openDiagonalNhds_eq_diagonal X, fun h ↦ ⟨fun x y hxy ↦ ?_⟩⟩
  have hnot : (x, y) ∉ ⋂ U ∈ openDiagonalNhds X, closure U := by
    rw [h]
    exact hxy
  simp only [Set.mem_iInter, mem_openDiagonalNhds_iff, not_forall, exists_prop] at hnot
  rcases hnot with ⟨U, ⟨hU_open, hU_diag⟩, hxy_not_cl⟩
  rcases isOpen_prod_iff.mp (isClosed_closure (s := U)).isOpen_compl x y hxy_not_cl with
    ⟨u, v, hu, hv, hxu, hyv, huv⟩
  have hdisj : Disjoint (closure u) (closure v) := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    have hzz_cl : (z, z) ∈ closure (u ×ˢ v) := by
      rw [closure_prod_eq]
      exact ⟨hzu, hzv⟩
    rcases mem_closure_iff.mp hzz_cl U hU_open (hU_diag rfl) with ⟨p, hp_U, hp_uv⟩
    exact huv hp_uv (subset_closure hp_U)
  exact ((nhds_basis_opens x).lift'_closure.disjoint_iff
    (nhds_basis_opens y).lift'_closure).mpr ⟨u, ⟨hxu, hu⟩, v, ⟨hyv, hv⟩, hdisj⟩

/-- Every topological space with a zero-set diagonal has a regular $G_\delta$-diagonal. -/
theorem HasZeroSetDiagonal.hasRegularGDeltaDiagonal (hX : HasZeroSetDiagonal X) :
    HasRegularGDeltaDiagonal X := by
  rcases hX with ⟨f, hf⟩
  have hdist : Continuous (fun p : X × X ↦ dist (f p) 0) :=
    continuous_dist.comp (f.continuous.prodMk continuous_const)
  let U : ℕ → Set (X × X) :=
    fun n ↦ (fun p : X × X ↦ dist (f p) 0) ⁻¹' Set.Iio (1 / ((n : ℝ) + 1))
  have hU : ∀ n, U n ∈ openDiagonalNhds X := fun n ↦ ⟨isOpen_Iio.preimage hdist, by
    rintro ⟨x, y⟩ (rfl : x = y)
    rw [Set.mem_preimage, Set.mem_Iio, (hf x x).mpr rfl, dist_self]
    positivity⟩
  refine ⟨U, hU, Set.Subset.antisymm ?_ (Set.subset_iInter fun n ↦ (hU n).2.trans subset_closure)⟩
  rintro ⟨x, y⟩ hp
  rw [Set.mem_diagonal_iff, ← hf x y]
  by_contra hne
  rcases exists_nat_one_div_lt (dist_pos.mpr hne) with ⟨n, hn⟩
  have hcl : closure (U n) ⊆ (fun p : X × X ↦ dist (f p) 0) ⁻¹' Set.Iic (1 / ((n : ℝ) + 1)) :=
    closure_minimal (Set.preimage_mono Set.Iio_subset_Iic_self) (isClosed_Iic.preimage hdist)
  have hle : dist (f (x, y)) 0 ≤ 1 / ((n : ℝ) + 1) := hcl (Set.mem_iInter.mp hp n)
  linarith

/-- Every topological space with a regular $G_\delta$-diagonal has a $G_\delta$-diagonal. -/
theorem HasRegularGDeltaDiagonal.hasGDeltaDiagonal (hX : HasRegularGDeltaDiagonal X) :
    HasGDeltaDiagonal X := by
  rcases hX with ⟨U, hU_nhds, hU_cl⟩
  refine ⟨U, hU_nhds, Set.Subset.antisymm ?_ (Set.subset_iInter fun n ↦ (hU_nhds n).2)⟩
  rw [← hU_cl]
  exact Set.iInter_mono fun _ ↦ subset_closure

/-- Every topological space with a regular $G_\delta$-diagonal is a Urysohn ($T_{2\frac{1}{2}}$)
space. -/
theorem HasRegularGDeltaDiagonal.t25Space (hX : HasRegularGDeltaDiagonal X) : T25Space X := by
  rcases hX with ⟨U, hU_nhds, hU_cl⟩
  rw [t25Space_iff_biInter_closure_openDiagonalNhds]
  refine Set.Subset.antisymm ?_ (Set.subset_iInter₂ fun _ hV ↦ hV.2.trans subset_closure)
  rw [← hU_cl]
  exact Set.subset_iInter fun n ↦ Set.biInter_subset_of_mem (hU_nhds n)

/-- Every topological space with a regular $G_\delta$-diagonal is a Hausdorff ($T_2$) space. -/
theorem HasRegularGDeltaDiagonal.t2Space (hX : HasRegularGDeltaDiagonal X) : T2Space X :=
  let _ := hX.t25Space
  inferInstance

/-- Every topological space with a $G_\delta$-diagonal is a $T_1$ space. -/
theorem HasGDeltaDiagonal.t1Space (hX : HasGDeltaDiagonal X) : T1Space X := by
  rcases hX with ⟨U, hU_nhds, hU_inter⟩
  rw [t1Space_iff_biInter_openDiagonalNhds_eq_diagonal]
  refine Set.Subset.antisymm ?_ diagonal_subset_biInter_openDiagonalNhds
  rw [← hU_inter]
  exact Set.subset_iInter fun n ↦ Set.biInter_subset_of_mem (hU_nhds n)

end DiagonalNeighborhoods

section DiagonalPullbacks

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Having a zero-set diagonal pulls back along any continuous injective map $f : X \to Y$ between
topological spaces $X$ and $Y$. -/
theorem HasZeroSetDiagonal.of_continuous_injective (hY : HasZeroSetDiagonal Y) {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) : HasZeroSetDiagonal X := by
  rcases hY with ⟨g, hg⟩
  exact ⟨g.comp ⟨Prod.map f f, hf.prodMap hf⟩, fun x y ↦ (hg (f x) (f y)).trans hinj.eq_iff⟩

private lemma preimage_prodMap_mem_openDiagonalNhds {V : Set (Y × Y)}
    (hV : V ∈ openDiagonalNhds Y) {f : X → Y} (hf : Continuous f) :
    Prod.map f f ⁻¹' V ∈ openDiagonalNhds X :=
  ⟨hV.1.preimage (hf.prodMap hf), fun ⟨_, _⟩ h ↦ hV.2 (congrArg f h)⟩

/-- Having a regular $G_\delta$-diagonal pulls back along any continuous injective map
$f : X \to Y$ between topological spaces $X$ and $Y$. -/
theorem HasRegularGDeltaDiagonal.of_continuous_injective (hY : HasRegularGDeltaDiagonal Y)
    {f : X → Y} (hf : Continuous f) (hinj : Function.Injective f) :
    HasRegularGDeltaDiagonal X := by
  rcases hY with ⟨V, hV_nhds, hV_cl⟩
  have hU : ∀ n, Prod.map f f ⁻¹' V n ∈ openDiagonalNhds X :=
    fun n ↦ preimage_prodMap_mem_openDiagonalNhds (hV_nhds n) hf
  refine ⟨_, hU, Set.Subset.antisymm ?_ (Set.subset_iInter fun n ↦ (hU n).2.trans subset_closure)⟩
  rintro ⟨x, y⟩ hp
  have hmem : (f x, f y) ∈ ⋂ n, closure (V n) :=
    Set.mem_iInter.mpr fun n ↦
      (hf.prodMap hf).closure_preimage_subset (V n) (Set.mem_iInter.mp hp n)
  rw [hV_cl, Set.mem_diagonal_iff] at hmem
  exact hinj hmem

/-- Having a $G_\delta$-diagonal pulls back along any continuous injective map $f : X \to Y$
between topological spaces $X$ and $Y$. -/
theorem HasGDeltaDiagonal.of_continuous_injective (hY : HasGDeltaDiagonal Y) {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) : HasGDeltaDiagonal X := by
  rcases hY with ⟨V, hV_nhds, hV_inter⟩
  refine ⟨fun n ↦ Prod.map f f ⁻¹' V n,
    fun n ↦ preimage_prodMap_mem_openDiagonalNhds (hV_nhds n) hf, ?_⟩
  rw [← Set.preimage_iInter, hV_inter]
  ext ⟨x, y⟩
  exact hinj.eq_iff

/-- Homeomorphic topological spaces simultaneously satisfy or fail `HasZeroSetDiagonal`. -/
theorem hasZeroSetDiagonal_congr (e : X ≃ₜ Y) :
    HasZeroSetDiagonal X ↔ HasZeroSetDiagonal Y :=
  ⟨fun hX ↦ hX.of_continuous_injective e.symm.continuous e.symm.injective,
    fun hY ↦ hY.of_continuous_injective e.continuous e.injective⟩

/-- Homeomorphic topological spaces simultaneously satisfy or fail `HasRegularGDeltaDiagonal`. -/
theorem hasRegularGDeltaDiagonal_congr (e : X ≃ₜ Y) :
    HasRegularGDeltaDiagonal X ↔ HasRegularGDeltaDiagonal Y :=
  ⟨fun hX ↦ hX.of_continuous_injective e.symm.continuous e.symm.injective,
    fun hY ↦ hY.of_continuous_injective e.continuous e.injective⟩

/-- Homeomorphic topological spaces simultaneously satisfy or fail `HasGDeltaDiagonal`. -/
theorem hasGDeltaDiagonal_congr (e : X ≃ₜ Y) :
    HasGDeltaDiagonal X ↔ HasGDeltaDiagonal Y :=
  ⟨fun hX ↦ hX.of_continuous_injective e.symm.continuous e.symm.injective,
    fun hY ↦ hY.of_continuous_injective e.continuous e.injective⟩

end DiagonalPullbacks

section InducedMetrizability

universe u

private lemma metrizableSpace_induced {X : Type u} {Y : Type*} [tY : TopologicalSpace Y]
    [MetrizableSpace Y] {f : X → Y} (hinj : Function.Injective f) :
    @MetrizableSpace X (tY.induced f) :=
  @Topology.IsEmbedding.metrizableSpace X Y (tY.induced f) tY _ f
    (@Topology.IsEmbedding.mk X Y (tY.induced f) tY f
      (@Topology.IsInducing.induced X Y tY f) hinj)

end InducedMetrizability

section ContinuousPseudometricAndFunctionalHausdorff

/-- A pseudometric structure $d$ on a topological space $X$ is a *continuous pseudometric* if its
distance function $(x, y) \mapsto d(x, y)$ is continuous on $X \times X$ equipped with the product
topology. -/
def IsContinuousPseudometric {X : Type*} [TopologicalSpace X] (d : PseudoMetricSpace X) : Prop :=
  Continuous (fun p : X × X ↦ @dist X d.toDist p.1 p.2)

/-- A pseudometric structure $d$ on a topological space $X$ satisfies `IsContinuousPseudometric` if
and only if its distance function $(x, y) \mapsto d(x, y)$ is continuous on $X \times X$. -/
@[simp, grind =]
lemma isContinuousPseudometric_iff {X : Type*} [TopologicalSpace X] {d : PseudoMetricSpace X} :
    IsContinuousPseudometric d ↔ Continuous (fun p : X × X ↦ @dist X d.toDist p.1 p.2) :=
  Iff.rfl

/-- On a topological space $(X, t_X)$, a pseudometric $d$ is continuous on $X \times X$ if and only
if the topology induced by $d$ is coarser than $t_X$ (`tX ≤ d.toUniformSpace.toTopologicalSpace` in
Mathlib's order on `TopologicalSpace X`, meaning every $d$-open set is $t_X$-open). -/
theorem isContinuousPseudometric_iff_le {X : Type*} [tX : TopologicalSpace X]
    (d : PseudoMetricSpace X) :
    IsContinuousPseudometric d ↔ tX ≤ d.toUniformSpace.toTopologicalSpace := by
  rw [isContinuousPseudometric_iff,
    ← @continuous_id_iff_le X tX d.toUniformSpace.toTopologicalSpace]
  refine ⟨fun hcont ↦ ?_, fun hid ↦ ?_⟩
  · rw [@continuous_def X X tX d.toUniformSpace.toTopologicalSpace]
    intro U hU
    rw [@Metric.isOpen_iff X d] at hU
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hU x hx with ⟨ε, hε, hball⟩
    refine ⟨(fun y ↦ @dist X d.toDist y x) ⁻¹' Set.Iio ε, hball,
      isOpen_Iio.preimage (hcont.comp (continuous_id.prodMk continuous_const)), ?_⟩
    simpa [@dist_self X d] using hε
  · have hid_prod :=
      @Continuous.prodMap X X X X d.toUniformSpace.toTopologicalSpace
        d.toUniformSpace.toTopologicalSpace tX tX id id hid hid
    exact @Continuous.comp _ _ _ (id _) (id _) _ _ _ (@continuous_dist X d) hid_prod

section FunctionalHausdorff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- A topological space $X$ is *functionally Hausdorff* if any two distinct points $x \neq y$ in $X$
can be separated by a continuous real-valued function $f \in C(X, \mathbb{R})$. -/
def IsFunctionallyHausdorff : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ f : C(X, ℝ), f x ≠ f y

/-- A topological space $X$ satisfies `IsFunctionallyHausdorff` if and only if any two distinct
points $x \neq y$ in $X$ are separated by some continuous function $f \in C(X, \mathbb{R})$. -/
@[simp, grind =]
lemma isFunctionallyHausdorff_iff :
    IsFunctionallyHausdorff X ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ f : C(X, ℝ), f x ≠ f y :=
  Iff.rfl

variable (X) in
/-- Unbundled characterization of `IsFunctionallyHausdorff`: a topological space $X$ is functionally
Hausdorff if and only if for all $x \neq y$ in $X$ there exists a continuous function
$f : X \to \mathbb{R}$ with $f(x) \neq f(y)$. -/
theorem isFunctionallyHausdorff_iff_exists_continuous :
    IsFunctionallyHausdorff X ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∃ f : X → ℝ, Continuous f ∧ f x ≠ f y :=
  ⟨fun hX _ _ hxy ↦ let ⟨f, hf⟩ := hX hxy; ⟨f, f.continuous, hf⟩,
    fun hX _ _ hxy ↦ let ⟨f, hcont, hf⟩ := hX hxy; ⟨⟨f, hcont⟩, hf⟩⟩

/-- Every functionally Hausdorff space is a Urysohn ($T_{2\frac{1}{2}}$) space. -/
theorem IsFunctionallyHausdorff.t25Space (hX : IsFunctionallyHausdorff X) : T25Space X where
  t2_5 _ _ hxy := by
    rcases hX hxy with ⟨f, hfx⟩
    exact (tendsto_lift'_closure_nhds f.continuous _).disjoint (T25Space.t2_5 hfx)
      (tendsto_lift'_closure_nhds f.continuous _)

/-- Every functionally Hausdorff space is a Hausdorff ($T_2$) space. -/
theorem IsFunctionallyHausdorff.t2Space (hX : IsFunctionallyHausdorff X) : T2Space X :=
  have := hX.t25Space
  inferInstance

/-- Functional Hausdorff separation pulls back along any continuous injective map $f : X \to Y$. -/
theorem IsFunctionallyHausdorff.of_continuous_injective (hY : IsFunctionallyHausdorff Y)
    {f : X → Y} (hf : Continuous f) (hinj : Function.Injective f) :
    IsFunctionallyHausdorff X := fun _ _ hxy ↦
  let ⟨g, hg⟩ := hY (hinj.ne hxy)
  ⟨g.comp ⟨f, hf⟩, hg⟩

/-- Homeomorphic topological spaces simultaneously satisfy or fail `IsFunctionallyHausdorff`. -/
theorem isFunctionallyHausdorff_congr (e : X ≃ₜ Y) :
    IsFunctionallyHausdorff X ↔ IsFunctionallyHausdorff Y :=
  ⟨fun hX ↦ hX.of_continuous_injective e.symm.continuous e.symm.injective,
    fun hY ↦ hY.of_continuous_injective e.continuous e.injective⟩

end FunctionalHausdorff

end ContinuousPseudometricAndFunctionalHausdorff

section SubmetrizableSpaces

/- Explicit universe `u` keeps `IsSubmetrizableSpace` single-universe (`∃ Y : Type u, ...` avoids
an unpinned target universe parameter); this is equivalent to arbitrary-universe targets because any
continuous injection into a metrizable space pulls back to a coarser metrizable topology on `X`
itself (`isSubmetrizableSpace_of_continuous_injective`). -/
universe u

/-- A topological space $X$ is *submetrizable* if it admits a continuous injective map into a
metrizable topological space. -/
def IsSubmetrizableSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (tY : TopologicalSpace Y), @MetrizableSpace Y tY ∧
    ∃ f : X → Y, @Continuous X Y _ tY f ∧ Function.Injective f

/-- A topological space $X$ satisfies `IsSubmetrizableSpace` if and only if it admits a continuous
injective map into a metrizable topological space $Y$ in the same universe. -/
@[simp, grind =]
lemma isSubmetrizableSpace_iff {X : Type u} [TopologicalSpace X] :
    IsSubmetrizableSpace X ↔
      ∃ (Y : Type u) (tY : TopologicalSpace Y), @MetrizableSpace Y tY ∧
        ∃ f : X → Y, @Continuous X Y _ tY f ∧ Function.Injective f :=
  Iff.rfl

/-- A topological space $(X, t_X)$ is submetrizable if and only if there exists a coarser
metrizable topology $t'$ on $X$. In Mathlib's order on `TopologicalSpace X`, the inequality
`tX ≤ t'` means that $t'$ is coarser than $t_X$ (every $t'$-open subset of $X$ is $t_X$-open). -/
theorem isSubmetrizableSpace_iff_exists_coarser_metrizable (X : Type u) [tX : TopologicalSpace X] :
    IsSubmetrizableSpace X ↔ ∃ t' : TopologicalSpace X, tX ≤ t' ∧ @MetrizableSpace X t' := by
  refine ⟨fun ⟨Y, tY, hmetY, f, hf, hinj⟩ ↦ ?_, fun ⟨t', hle, hmet⟩ ↦
    ⟨X, t', hmet, id, (@continuous_id_iff_le X tX t').mpr hle, Function.injective_id⟩⟩
  let : TopologicalSpace Y := tY
  exact ⟨tY.induced f, continuous_iff_le_induced.mp hf, metrizableSpace_induced hinj⟩

/-- A topological space $X$ is submetrizable if and only if it admits a metric whose distance
function is continuous with respect to the product topology on $X \times X$. -/
theorem isSubmetrizableSpace_iff_exists_continuous_metric (X : Type u) [tX : TopologicalSpace X] :
    IsSubmetrizableSpace X ↔
      ∃ m : MetricSpace X, Continuous (fun p : X × X ↦ @dist X m.toDist p.1 p.2) := by
  rw [isSubmetrizableSpace_iff_exists_coarser_metrizable]
  refine ⟨fun ⟨t', hle, hmet⟩ ↦ ?_, fun ⟨m, hcont⟩ ↦
    ⟨m.toUniformSpace.toTopologicalSpace,
      (isContinuousPseudometric_iff_le m.toPseudoMetricSpace).mp hcont,
      @EMetricSpace.metrizableSpace X m.toEMetricSpace⟩⟩
  let m : MetricSpace X := @metrizableSpaceMetric X t' hmet
  exact ⟨m, (@isContinuousPseudometric_iff_le X tX m.toPseudoMetricSpace).mpr hle⟩

/-- A topological space $X$ is submetrizable if and only if it admits a metric space structure
whose underlying pseudometric satisfies `IsContinuousPseudometric`. -/
theorem isSubmetrizableSpace_iff_exists_isContinuousPseudometric (X : Type u)
    [TopologicalSpace X] :
    IsSubmetrizableSpace X ↔
      ∃ m : MetricSpace X, IsContinuousPseudometric m.toPseudoMetricSpace :=
  isSubmetrizableSpace_iff_exists_continuous_metric X

/-- For a topological space $(X, t_X)$, the following are equivalent:
1. $X$ is submetrizable;
2. $X$ admits a metric whose distance function is continuous on $X \times X$;
3. $X$ admits a coarser metrizable topology $t'$ (`tX ≤ t'` in Mathlib's order on
   `TopologicalSpace X`, meaning every $t'$-open set is $t_X$-open). -/
theorem isSubmetrizableSpace_tfae (X : Type u) [tX : TopologicalSpace X] :
    List.TFAE [
      IsSubmetrizableSpace X,
      ∃ m : MetricSpace X, Continuous (fun p : X × X ↦ @dist X m.toDist p.1 p.2),
      ∃ t' : TopologicalSpace X, tX ≤ t' ∧ @MetrizableSpace X t' ] := by
  tfae_have 1 ↔ 2 := isSubmetrizableSpace_iff_exists_continuous_metric X
  tfae_have 1 ↔ 3 := isSubmetrizableSpace_iff_exists_coarser_metrizable X
  tfae_finish

section SubmetrizableConsequences

variable {X : Type u} [TopologicalSpace X]

variable (X) in
/-- Every metrizable topological space is submetrizable. -/
theorem isSubmetrizableSpace_of_metrizableSpace [MetrizableSpace X] :
    IsSubmetrizableSpace X :=
  ⟨X, inferInstance, inferInstance, id, continuous_id, Function.injective_id⟩

/-- Any topological space admitting a continuous injection into a metrizable space (in any
universe) is submetrizable. -/
theorem isSubmetrizableSpace_of_continuous_injective {Y : Type*} [tY : TopologicalSpace Y]
    [MetrizableSpace Y] {f : X → Y} (hf : Continuous f)
    (hinj : Function.Injective f) : IsSubmetrizableSpace X :=
  (isSubmetrizableSpace_iff_exists_coarser_metrizable X).mpr
    ⟨tY.induced f, continuous_iff_le_induced.mp hf, metrizableSpace_induced hinj⟩

/-- Submetrizability pulls back along any continuous injective map (across arbitrary universes). -/
theorem IsSubmetrizableSpace.of_continuous_injective {Z : Type*} [TopologicalSpace Z]
    (hZ : IsSubmetrizableSpace Z) {f : X → Z} (hf : Continuous f)
    (hinj : Function.Injective f) : IsSubmetrizableSpace X := by
  rcases hZ with ⟨Y, tY, hmetY, g, hg, hinj_g⟩
  let : TopologicalSpace Y := tY
  exact isSubmetrizableSpace_of_continuous_injective (hg.comp hf) (hinj_g.comp hinj)

/-- Homeomorphic topological spaces simultaneously satisfy or fail `IsSubmetrizableSpace`. -/
theorem isSubmetrizableSpace_congr {Z : Type*} [TopologicalSpace Z] (e : X ≃ₜ Z) :
    IsSubmetrizableSpace X ↔ IsSubmetrizableSpace Z :=
  ⟨fun hX ↦ hX.of_continuous_injective e.symm.continuous e.symm.injective,
    fun hZ ↦ hZ.of_continuous_injective e.continuous e.injective⟩

/-- Every submetrizable topological space has a zero-set diagonal. -/
theorem IsSubmetrizableSpace.hasZeroSetDiagonal (hX : IsSubmetrizableSpace X) :
    HasZeroSetDiagonal X := by
  rcases (isSubmetrizableSpace_iff_exists_continuous_metric X).mp hX with ⟨m, hcont⟩
  exact ⟨⟨fun p : X × X ↦ @dist X m.toDist p.1 p.2, hcont⟩, fun x y ↦ @dist_eq_zero X m x y⟩

/-- Every submetrizable topological space has a regular $G_\delta$-diagonal. -/
theorem IsSubmetrizableSpace.hasRegularGDeltaDiagonal (hX : IsSubmetrizableSpace X) :
    HasRegularGDeltaDiagonal X :=
  hX.hasZeroSetDiagonal.hasRegularGDeltaDiagonal

/-- Every submetrizable topological space has a $G_\delta$-diagonal. -/
theorem IsSubmetrizableSpace.hasGDeltaDiagonal (hX : IsSubmetrizableSpace X) :
    HasGDeltaDiagonal X :=
  hX.hasRegularGDeltaDiagonal.hasGDeltaDiagonal

/-- Every submetrizable topological space is functionally Hausdorff. -/
theorem IsSubmetrizableSpace.isFunctionallyHausdorff (hX : IsSubmetrizableSpace X) :
    IsFunctionallyHausdorff X := by
  rcases (isSubmetrizableSpace_iff_exists_continuous_metric X).mp hX with ⟨m, hcont⟩
  intro x y hxy
  refine ⟨⟨fun z : X ↦ @dist X m.toDist x z,
    hcont.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro hdist
  have hzero : @dist X m.toDist x y = 0 := hdist.symm.trans (@dist_self X m.toPseudoMetricSpace x)
  exact hxy ((@dist_eq_zero X m x y).mp hzero)

/-- Every submetrizable topological space is a Urysohn ($T_{2\frac{1}{2}}$) space. -/
theorem IsSubmetrizableSpace.t25Space (hX : IsSubmetrizableSpace X) : T25Space X :=
  hX.isFunctionallyHausdorff.t25Space

/-- Every submetrizable topological space is a Hausdorff ($T_2$) space. -/
theorem IsSubmetrizableSpace.t2Space (hX : IsSubmetrizableSpace X) : T2Space X :=
  hX.isFunctionallyHausdorff.t2Space

/-- Every compact submetrizable topological space is metrizable. -/
theorem IsSubmetrizableSpace.metrizableSpace_of_compactSpace [CompactSpace X]
    (hX : IsSubmetrizableSpace X) : MetrizableSpace X := by
  rcases hX with ⟨Y, tY, hmetY, f, hf, hinj⟩
  let : TopologicalSpace Y := tY
  exact (hf.isClosedEmbedding hinj).isEmbedding.metrizableSpace

end SubmetrizableConsequences

end SubmetrizableSpaces

section NonVacuityWitnesses

/-- The Euclidean real line $\mathbb{R}$ is submetrizable. -/
theorem isSubmetrizableSpace_real : IsSubmetrizableSpace ℝ :=
  isSubmetrizableSpace_of_metrizableSpace ℝ

/-- The standard metric structure on $\mathbb{R}$ defines a continuous pseudometric. -/
theorem isContinuousPseudometric_real :
    IsContinuousPseudometric (inferInstance : PseudoMetricSpace ℝ) :=
  continuous_dist

/-- The Euclidean real line $\mathbb{R}$ has a zero-set diagonal. -/
theorem hasZeroSetDiagonal_real : HasZeroSetDiagonal ℝ :=
  isSubmetrizableSpace_real.hasZeroSetDiagonal

/-- The Euclidean real line $\mathbb{R}$ has a regular $G_\delta$-diagonal. -/
theorem hasRegularGDeltaDiagonal_real : HasRegularGDeltaDiagonal ℝ :=
  isSubmetrizableSpace_real.hasRegularGDeltaDiagonal

/-- The Euclidean real line $\mathbb{R}$ has a $G_\delta$-diagonal. -/
theorem hasGDeltaDiagonal_real : HasGDeltaDiagonal ℝ :=
  isSubmetrizableSpace_real.hasGDeltaDiagonal

/-- The Euclidean real line $\mathbb{R}$ is functionally Hausdorff. -/
theorem isFunctionallyHausdorff_real : IsFunctionallyHausdorff ℝ :=
  isSubmetrizableSpace_real.isFunctionallyHausdorff

private abbrev inducedSndTop : TopologicalSpace (ℝ × ℝ) :=
  induced Prod.snd inferInstance

private lemma not_t1Space_induced_snd : ¬ @T1Space (ℝ × ℝ) inducedSndTop := by
  intro hT1
  rcases isOpen_induced_iff.mp (@isOpen_compl_singleton (ℝ × ℝ) inducedSndTop hT1 (0, 0)) with
    ⟨U, _, hU⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ ({((0 : ℝ), (0 : ℝ))}ᶜ : Set (ℝ × ℝ)) := by simp
  rw [← hU, Set.mem_preimage] at h10
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Prod.snd ⁻¹' U := h10
  rw [hU] at h00
  exact h00 rfl

/-- The nontrivial product $\mathbb{R} \times \mathbb{R}$ equipped with the topology induced by
`Prod.snd` does not have a $G_\delta$-diagonal. -/
theorem not_hasGDeltaDiagonal_prod_induced_snd :
    ¬ @HasGDeltaDiagonal (ℝ × ℝ) (induced Prod.snd inferInstance) :=
  fun h ↦ not_t1Space_induced_snd (@HasGDeltaDiagonal.t1Space (ℝ × ℝ) inducedSndTop h)

/-- The nontrivial product $\mathbb{R} \times \mathbb{R}$ equipped with the topology induced by
`Prod.snd` does not have a regular $G_\delta$-diagonal. -/
theorem not_hasRegularGDeltaDiagonal_prod_induced_snd :
    ¬ @HasRegularGDeltaDiagonal (ℝ × ℝ) (induced Prod.snd inferInstance) :=
  fun h ↦ not_hasGDeltaDiagonal_prod_induced_snd
    (@HasRegularGDeltaDiagonal.hasGDeltaDiagonal (ℝ × ℝ) inducedSndTop h)

/-- The nontrivial product $\mathbb{R} \times \mathbb{R}$ equipped with the topology induced by
`Prod.snd` does not have a zero-set diagonal. -/
theorem not_hasZeroSetDiagonal_prod_induced_snd :
    ¬ @HasZeroSetDiagonal (ℝ × ℝ) (induced Prod.snd inferInstance) :=
  fun h ↦ not_hasRegularGDeltaDiagonal_prod_induced_snd
    (@HasZeroSetDiagonal.hasRegularGDeltaDiagonal (ℝ × ℝ) inducedSndTop h)

/-- The nontrivial product $\mathbb{R} \times \mathbb{R}$ equipped with the topology induced by
`Prod.snd` is not submetrizable. -/
theorem not_isSubmetrizableSpace_prod_induced_snd :
    ¬ @IsSubmetrizableSpace (ℝ × ℝ) (induced Prod.snd inferInstance) :=
  fun h ↦ not_hasGDeltaDiagonal_prod_induced_snd
    (@IsSubmetrizableSpace.hasGDeltaDiagonal (ℝ × ℝ) inducedSndTop h)

/-- The nontrivial product $\mathbb{R} \times \mathbb{R}$ equipped with the topology induced by
`Prod.snd` is not functionally Hausdorff. -/
theorem not_isFunctionallyHausdorff_prod_induced_snd :
    ¬ @IsFunctionallyHausdorff (ℝ × ℝ) (induced Prod.snd inferInstance) := by
  intro h
  have : @T2Space (ℝ × ℝ) inducedSndTop :=
    @IsFunctionallyHausdorff.t2Space (ℝ × ℝ) inducedSndTop h
  exact not_t1Space_induced_snd (@T2Space.t1Space (ℝ × ℝ) inducedSndTop this)

/-- The step pseudometric on the Euclidean real line $\mathbb{R}$ induced by the indicator
function $\mathbf{1}_{(0, \infty)} : \mathbb{R} \to \mathbb{R}$ is not a continuous
pseudometric. -/
theorem not_isContinuousPseudometric_induced_indicator_Ioi_real :
    ¬ IsContinuousPseudometric
      (PseudoMetricSpace.induced (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) inferInstance) := by
  let g : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)
  intro hcont
  rw [isContinuousPseudometric_iff] at hcont
  have hg : Continuous (fun x : ℝ ↦ dist (g 0) (g x)) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  have hopen : IsOpen ((fun x : ℝ ↦ dist (g 0) (g x)) ⁻¹' Set.Iio (1 / 2)) :=
    isOpen_Iio.preimage hg
  have hg0 : g 0 = 0 := Set.indicator_of_notMem (by simp) _
  have hmem0 : (0 : ℝ) ∈ (fun x : ℝ ↦ dist (g 0) (g x)) ⁻¹' Set.Iio (1 / 2) := by simp [hg0]
  rcases Metric.isOpen_iff.mp hopen 0 hmem0 with ⟨ε, hε, hball⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hlt : dist (g 0) (g (ε / 2)) < 1 / 2 := hball hmem
  have hgpos : g (ε / 2) = 1 := Set.indicator_of_mem (half_pos hε) _
  rw [hg0, hgpos, Real.dist_eq] at hlt
  norm_num at hlt

/-- Non-vacuity witness: there exists a nontrivial submetrizable topological space. -/
example : ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ @IsSubmetrizableSpace X tX :=
  ⟨ℝ, inferInstance, inferInstance, isSubmetrizableSpace_real⟩

/-- Non-tautology witness: there exists a nontrivial non-submetrizable topological space. -/
example : ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ ¬ @IsSubmetrizableSpace X tX :=
  ⟨ℝ × ℝ, inducedSndTop, inferInstance, not_isSubmetrizableSpace_prod_induced_snd⟩

/-- Non-vacuity witness: there exists a continuous pseudometric on a nontrivial space. -/
example : ∃ (X : Type) (tX : TopologicalSpace X) (d : PseudoMetricSpace X),
    Nontrivial X ∧ @IsContinuousPseudometric X tX d :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, isContinuousPseudometric_real⟩

/-- Non-tautology witness: there exists a discontinuous pseudometric on a nontrivial space. -/
example : ∃ (X : Type) (tX : TopologicalSpace X) (d : PseudoMetricSpace X),
    Nontrivial X ∧ ¬ @IsContinuousPseudometric X tX d :=
  ⟨ℝ, inferInstance,
    PseudoMetricSpace.induced (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) inferInstance,
    inferInstance, not_isContinuousPseudometric_induced_indicator_Ioi_real⟩

/-- Non-vacuity witness: there exists a nontrivial space with a zero-set diagonal. -/
example : ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ @HasZeroSetDiagonal X tX :=
  ⟨ℝ, inferInstance, inferInstance, hasZeroSetDiagonal_real⟩

/-- Non-tautology witness: there exists a nontrivial space without a zero-set diagonal. -/
example : ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ ¬ @HasZeroSetDiagonal X tX :=
  ⟨ℝ × ℝ, inducedSndTop, inferInstance, not_hasZeroSetDiagonal_prod_induced_snd⟩

/-- Non-vacuity witness: there exists a nontrivial space with a regular $G_\delta$-diagonal. -/
example : ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ @HasRegularGDeltaDiagonal X tX :=
  ⟨ℝ, inferInstance, inferInstance, hasRegularGDeltaDiagonal_real⟩

/-- Non-tautology witness: there exists a nontrivial space without a regular
$G_\delta$-diagonal. -/
example : ∃ (X : Type) (tX : TopologicalSpace X),
    Nontrivial X ∧ ¬ @HasRegularGDeltaDiagonal X tX :=
  ⟨ℝ × ℝ, inducedSndTop, inferInstance, not_hasRegularGDeltaDiagonal_prod_induced_snd⟩

/-- Non-vacuity witness: there exists a nontrivial space with a $G_\delta$-diagonal. -/
example : ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ @HasGDeltaDiagonal X tX :=
  ⟨ℝ, inferInstance, inferInstance, hasGDeltaDiagonal_real⟩

/-- Non-tautology witness: there exists a nontrivial space without a $G_\delta$-diagonal. -/
example : ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ ¬ @HasGDeltaDiagonal X tX :=
  ⟨ℝ × ℝ, inducedSndTop, inferInstance, not_hasGDeltaDiagonal_prod_induced_snd⟩

/-- Non-vacuity witness: there exists a nontrivial functionally Hausdorff space. -/
example : ∃ (X : Type) (tX : TopologicalSpace X), Nontrivial X ∧ @IsFunctionallyHausdorff X tX :=
  ⟨ℝ, inferInstance, inferInstance, isFunctionallyHausdorff_real⟩

/-- Non-tautology witness: there exists a nontrivial space that is not functionally Hausdorff. -/
example : ∃ (X : Type) (tX : TopologicalSpace X),
    Nontrivial X ∧ ¬ @IsFunctionallyHausdorff X tX :=
  ⟨ℝ × ℝ, inducedSndTop, inferInstance, not_isFunctionallyHausdorff_prod_induced_snd⟩

end NonVacuityWitnesses

end TopologicalSpace
