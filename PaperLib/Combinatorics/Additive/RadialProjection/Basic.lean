module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Affine Lines, Discrete Radial Projections, and Steiner Line Variance

This module develops the foundational incidence geometry of affine lines, discrete radial
projections, quotient and affine-subspace monotonicity bounds, and Steiner $2$-design line-variance
and discrepancy inequalities over division rings and finite fields:
- Over any division ring $F$ and left $F$-vector space $V$, `PaperLib.AffineSubspace.IsAffineLine`
  characterizes nonempty affine subspaces of direction `finrank` equal to $1$, with unique
  determination by any pair of distinct points and cardinality $|F|$ when $F$ is finite
  (`PaperLib.AffineSubspace.isAffineLine_affineSpan_pair`,
  `PaperLib.AffineSubspace.eq_affineSpan_pair_of_isAffineLine`,
  `PaperLib.AffineSubspace.ncard_of_isAffineLine`).
- Over any ring $F$ and left $F$-module $V$, `PaperLib.AffineSubspace.radialProj F y E` sends a
  center $y \in V$ and a subset $E \subseteq V$ to
  $\{\mathrm{aff}_F(\{y, x\}) : x \in E \setminus \{y\}\}$, satisfying monotonicity, punctured
  invariance, basepoint incidence, affine-line membership over division rings, and nonemptiness
  when $|E| \ge 2$ (`PaperLib.AffineSubspace.radialProj_mono`,
  `PaperLib.AffineSubspace.radialProj_diff_singleton`,
  `PaperLib.AffineSubspace.isAffineLine_of_mem_radialProj`,
  `PaperLib.AffineSubspace.mem_of_mem_radialProj`,
  `PaperLib.AffineSubspace.nonempty_radialProj_of_two_le_ncard`,
  `PaperLib.AffineSubspace.one_le_ncard_radialProj_of_two_le_ncard`).
- Over a finite field $F$ of cardinality $q = |F|$ and a finite-dimensional $F$-vector space $V$,
  fiberwise decomposition yields the degree lower bound $|E \setminus \{y\}| \le (q - 1)|\pi^y(E)|$
  and the incident-intersection lower bound $|E| \le \sum_{\ell \in \pi^y(E)} |E \cap \ell|$ for
  $|E| \ge 2$, while pushing affine spans along `Submodule.mkQ` gives quotient monotonicity
  $|\pi^{\pi_\Gamma(y)}(\pi_\Gamma(E))| \le |\pi^y(E)|$ and containment in a $k$-dimensional affine
  subspace $\Lambda$ yields $|\pi^y(E)| \le \binom{k}{1}_q$
  (`PaperLib.AffineSubspace.ncard_diff_singleton_le_mul_ncard_radialProj`,
  `PaperLib.AffineSubspace.le_sum_ncard_inter_radialProj`,
  `PaperLib.AffineSubspace.ncard_radialProj_mkQ_image_le`,
  `PaperLib.AffineSubspace.ncard_radialProj_le_qBinom_of_subset_affineSubspace`).
- Point-pencil and total affine-line enumerations give $\binom{d}{1}_q$ affine lines through each
  point and $q^{d-1}\binom{d}{1}_q$ affine lines in $V$ ($d = \dim_F V \ge 1$), from which exact
  first and second factorial moments establish the Steiner variance bound and the high-dimensional
  Vinh point--line discrepancy bound (`PaperLib.AffineSubspace.ncard_isAffineLine_through`,
  `PaperLib.AffineSubspace.ncard_isAffineLine`,
  `PaperLib.AffineSubspace.sum_ncard_inter_isAffineLine`,
  `PaperLib.AffineSubspace.sum_ncard_inter_mul_sub_one_isAffineLine`,
  `PaperLib.AffineSubspace.sum_sq_ncard_inter_sub_div_le`, `PaperLib.qBinom_one_sub_one_lt`,
  `PaperLib.AffineSubspace.abs_incidences_sub_le`,
  `PaperLib.AffineSubspace.ncard_isAffineLine_zmod_two_fin_three`).

## Main declarations

- `PaperLib.AffineSubspace.IsAffineLine`: predicate asserting that an affine subspace
  $\ell \subseteq V$ is nonempty and satisfies $\dim_F \mathrm{dir}(\ell) = 1$.
- `PaperLib.AffineSubspace.isAffineLine_affineSpan_pair`,
  `PaperLib.AffineSubspace.eq_affineSpan_pair_of_isAffineLine`,
  `PaperLib.AffineSubspace.ncard_of_isAffineLine`: existence and uniqueness of the affine line
  through two distinct points, and cardinality $|F|$ over a finite division ring.
- `PaperLib.AffineSubspace.radialProj`: discrete radial projection
  $\pi^y(E) = \{\mathrm{aff}_F(\{y, x\}) : x \in E \setminus \{y\}\}$ of $E \subseteq V$ from
  $y \in V$.
- `PaperLib.AffineSubspace.ncard_diff_singleton_le_mul_ncard_radialProj`,
  `PaperLib.AffineSubspace.le_sum_ncard_inter_radialProj`,
  `PaperLib.AffineSubspace.le_sum_finset_ncard_inter_of_radialProj_subset`,
  `PaperLib.AffineSubspace.ncard_radialProj_mkQ_image_le`,
  `PaperLib.AffineSubspace.ncard_radialProj_le_qBinom_of_subset_affineSubspace`: fiberwise degree
  bound, incident-intersection lower bound, quotient monotonicity, and affine-subspace containment
  bound.
- `PaperLib.AffineSubspace.ncard_isAffineLine_through`,
  `PaperLib.AffineSubspace.ncard_isAffineLine`,
  `PaperLib.AffineSubspace.ncard_isAffineLine_zmod_two_fin_three`: enumeration of affine lines
  through a point, all affine lines in $V$, and the $28$ affine lines of $\mathbb{F}_2^3$.
- `PaperLib.AffineSubspace.sum_ncard_inter_isAffineLine`,
  `PaperLib.AffineSubspace.sum_ncard_inter_mul_sub_one_isAffineLine`,
  `PaperLib.AffineSubspace.sum_sq_ncard_inter_sub_div_le`,
  `PaperLib.AffineSubspace.sum_sq_ncard_inter_sub_div_lt`, `PaperLib.qBinom_one_sub_one_lt`,
  `PaperLib.AffineSubspace.ncard_incidences_eq_sum_ncard_inter`,
  `PaperLib.AffineSubspace.abs_incidences_sub_le`,
  `PaperLib.AffineSubspace.abs_sum_ncard_inter_sub_le`: Steiner $2$-design moment identities,
  variance bounds, and Vinh point--line discrepancy bounds.

## References

* Paige Bright, Ben Lund, Thang Pham, *On a radial projection conjecture and pinned directions
  in finite spaces*, arXiv:2311.05127 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace AffineSubspace

open _root_.AffineSubspace

section AffineLineDivisionRing

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

variable (F) in
/-- Over a division ring $F$ and a left $F$-vector space $V$, an affine subspace $\ell \subseteq V$
is an affine line if $\ell$ is nonempty and its direction submodule has dimension
$\dim_F \mathrm{dir}(\ell) = 1$. -/
@[expose]
def IsAffineLine (ℓ : AffineSubspace F V) : Prop :=
  (ℓ : Set V).Nonempty ∧ Module.finrank F ℓ.direction = 1

variable (F) in
/-- Definitional unfolding of `PaperLib.AffineSubspace.IsAffineLine`. -/
theorem isAffineLine_def (ℓ : AffineSubspace F V) :
    IsAffineLine F ℓ = ((ℓ : Set V).Nonempty ∧ Module.finrank F ℓ.direction = 1) :=
  rfl

/-- Characterization of `PaperLib.AffineSubspace.IsAffineLine` by nonemptiness and direction
`finrank` equal to $1$. -/
@[simp, grind =]
theorem isAffineLine_iff {ℓ : AffineSubspace F V} :
    IsAffineLine F ℓ ↔ (ℓ : Set V).Nonempty ∧ Module.finrank F ℓ.direction = 1 :=
  Iff.rfl

variable (F) in
/-- Over any division ring $F$, the affine span $\mathrm{aff}_F(\{x, y\})$ of two distinct points
$x \ne y$ in a left $F$-vector space $V$ is an affine line. -/
theorem isAffineLine_affineSpan_pair {x y : V} (hxy : x ≠ y) :
    IsAffineLine F (affineSpan F ({x, y} : Set V)) := by
  refine ⟨⟨x, left_mem_affineSpan_pair F x y⟩, ?_⟩
  rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub,
    finrank_span_singleton (sub_ne_zero.mpr hxy)]

/-- Any affine line $\ell \subseteq V$ over a division ring $F$ containing two distinct points
$x \ne y$ coincides with their affine span $\mathrm{aff}_F(\{x, y\})$. -/
theorem eq_affineSpan_pair_of_isAffineLine {ℓ : AffineSubspace F V} (hℓ : IsAffineLine F ℓ)
    {x y : V} (hx : x ∈ ℓ) (hy : y ∈ ℓ) (hxy : x ≠ y) :
    ℓ = affineSpan F ({x, y} : Set V) := by
  have hs_le : affineSpan F ({x, y} : Set V) ≤ ℓ :=
    affineSpan_le.mpr (Set.pair_subset hx hy)
  have hfd : FiniteDimensional F ℓ.direction :=
    FiniteDimensional.of_finrank_pos (by rw [hℓ.2]; exact Nat.one_pos)
  have hdir : (affineSpan F ({x, y} : Set V)).direction = ℓ.direction :=
    Submodule.eq_of_le_of_finrank_eq (direction_le hs_le)
      ((isAffineLine_affineSpan_pair F hxy).2.trans hℓ.2.symm)
  exact (eq_of_direction_eq_of_nonempty_of_le hdir ⟨x, left_mem_affineSpan_pair F x y⟩ hs_le).symm

/-- Over a finite division ring $F$, every affine line $\ell \subseteq V$ has set cardinality
`(ℓ : Set V).ncard = Fintype.card F`. -/
theorem ncard_of_isAffineLine [Fintype F] {ℓ : AffineSubspace F V} (hℓ : IsAffineLine F ℓ) :
    (ℓ : Set V).ncard = Fintype.card F := by
  have : Module.Finite F ℓ.direction :=
    FiniteDimensional.of_finrank_pos (by rw [hℓ.2]; exact Nat.one_pos)
  change Nat.card ℓ = Fintype.card F
  rw [card_eq_pow_finrank_direction hℓ.1, hℓ.2, pow_one]

end AffineLineDivisionRing

section RadialProjRing

variable {F V : Type*} [Ring F] [AddCommGroup V] [Module F V]

variable (F) in
/-- Over a ring $F$ and left $F$-module $V$, the discrete radial projection of $E \subseteq V$ from
a center $y \in V$ is $\pi^y(E) = \{\mathrm{aff}_F(\{y, x\}) : x \in E \setminus \{y\}\}$. -/
@[expose]
def radialProj (y : V) (E : Set V) : Set (AffineSubspace F V) :=
  (fun x : V ↦ affineSpan F ({y, x} : Set V)) '' (E \ {y})

variable (F) in
/-- Definitional unfolding of `PaperLib.AffineSubspace.radialProj` as an image of
$E \setminus \{y\}$. -/
theorem radialProj_def (y : V) (E : Set V) :
    radialProj F y E = (fun x : V ↦ affineSpan F ({y, x} : Set V)) '' (E \ {y}) :=
  rfl

/-- Membership in `PaperLib.AffineSubspace.radialProj F y E` holds if and only if $\ell$ is the
affine span $\mathrm{aff}_F(\{y, x\})$ for some $x \in E$ with $x \ne y$. -/
@[grind =]
theorem mem_radialProj_iff {y : V} {E : Set V} {ℓ : AffineSubspace F V} :
    ℓ ∈ radialProj F y E ↔ ∃ x ∈ E, x ≠ y ∧ affineSpan F ({y, x} : Set V) = ℓ := by
  simp only [radialProj, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, ⟨hx, hne⟩, hℓ⟩ ↦ ⟨x, hx, hne, hℓ⟩,
    fun ⟨x, hx, hne, hℓ⟩ ↦ ⟨x, ⟨hx, hne⟩, hℓ⟩⟩

variable (F) in
/-- The discrete radial projection of the empty set from any center $y$ is empty. -/
@[simp]
theorem radialProj_empty (y : V) : radialProj F y (∅ : Set V) = ∅ := by
  simp [radialProj]

variable (F) in
/-- The discrete radial projection of the singleton $\{y\}$ from $y$ itself is empty. -/
@[simp]
theorem radialProj_singleton_self (y : V) : radialProj F y ({y} : Set V) = ∅ := by
  simp [radialProj]

/-- Discrete radial projection from a fixed center $y$ is monotone in the projected set $E$. -/
theorem radialProj_mono {y : V} {E₁ E₂ : Set V} (h : E₁ ⊆ E₂) :
    radialProj F y E₁ ⊆ radialProj F y E₂ :=
  Set.image_mono (Set.sdiff_subset_sdiff_left h)

variable (F) in
/-- Puncturing $E$ at the center $y$ leaves `PaperLib.AffineSubspace.radialProj F y E` unchanged. -/
theorem radialProj_diff_singleton (y : V) (E : Set V) :
    radialProj F y (E \ {y}) = radialProj F y E := by
  rw [radialProj, radialProj, sdiff_idem]

/-- Every element $\ell \in \pi^y(E)$ contains the projection center $y$. -/
theorem mem_of_mem_radialProj {y : V} {E : Set V} {ℓ : AffineSubspace F V}
    (hℓ : ℓ ∈ radialProj F y E) : y ∈ ℓ := by
  rcases mem_radialProj_iff.mp hℓ with ⟨x, -, -, rfl⟩
  exact left_mem_affineSpan_pair F y x

variable (F) in
/-- Whenever $E \subseteq V$ has finite set cardinality `2 ≤ E.ncard`, the discrete radial
projection `radialProj F y E` is nonempty. -/
theorem nonempty_radialProj_of_two_le_ncard (y : V) {E : Set V} (hE : 2 ≤ E.ncard) :
    (radialProj F y E).Nonempty :=
  (Set.sdiff_nonempty_of_ncard_lt_ncard (s := {y}) (t := E) (by simp; omega)).image _

variable (F) in
/-- Whenever `2 ≤ E.ncard`, the discrete radial projection `radialProj F y E` has set cardinality
at least $1$. -/
theorem one_le_ncard_radialProj_of_two_le_ncard (y : V) {E : Set V} (hE : 2 ≤ E.ncard) :
    1 ≤ (radialProj F y E).ncard := by
  have hfin : (radialProj F y E).Finite :=
    ((Set.finite_of_ncard_pos (by omega : 0 < E.ncard)).sdiff).image _
  exact (Set.ncard_pos hfin).mpr (nonempty_radialProj_of_two_le_ncard F y hE)

end RadialProjRing

section RadialProjDivisionRing

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Over a division ring $F$, every element $\ell \in \pi^y(E)$ is an affine line. -/
theorem isAffineLine_of_mem_radialProj {y : V} {E : Set V} {ℓ : AffineSubspace F V}
    (hℓ : ℓ ∈ radialProj F y E) : IsAffineLine F ℓ := by
  rcases mem_radialProj_iff.mp hℓ with ⟨x, -, hxy, rfl⟩
  exact isAffineLine_affineSpan_pair F hxy.symm

end RadialProjDivisionRing

section QuotientMonotonicity

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]

/-- **Quotient Monotonicity of Discrete Radial Projections**: for any linear subspace
$\Gamma \le V$ in a finite $F$-vector space $V$ over a field $F$, pushing $y \in V$ and
$E \subseteq V$ along `Submodule.mkQ Γ` cannot increase the cardinality of the radial projection:
`|(radialProj F (Submodule.mkQ Γ y) (Submodule.mkQ Γ '' E)).ncard| ≤ (radialProj F y E).ncard`. -/
theorem ncard_radialProj_mkQ_image_le (Γ : Submodule F V) (y : V) (E : Set V) :
    (radialProj F (Submodule.mkQ Γ y) (Submodule.mkQ Γ '' E)).ncard ≤
      (radialProj F y E).ncard := by
  have hsub :
      radialProj F (Submodule.mkQ Γ y) (Submodule.mkQ Γ '' E) ⊆
        _root_.AffineSubspace.map (Submodule.mkQ Γ).toAffineMap '' radialProj F y E := by
    intro ℓ' hℓ'
    rcases mem_radialProj_iff.mp hℓ' with ⟨w, ⟨x, hxE, rfl⟩, hne, rfl⟩
    have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
    refine ⟨affineSpan F ({y, x} : Set V), mem_radialProj_iff.mpr ⟨x, hxE, hxy, rfl⟩, ?_⟩
    rw [map_span]
    simp
  exact (Set.ncard_le_ncard hsub).trans Set.ncard_image_le

end QuotientMonotonicity

section FiberAndSubspaceBounds

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

variable (F) in
/-- **Fiberwise Degree Lower Bound**: in a finite-dimensional vector space $V$ over a finite field
$F$ of cardinality $q = |F|$, for every $y \in V$ and $E \subseteq V$,
`|(E \ {y}).ncard| ≤ (Fintype.card F - 1) * (radialProj F y E).ncard`. -/
theorem ncard_diff_singleton_le_mul_ncard_radialProj (y : V) (E : Set V) :
    (E \ {y}).ncard ≤ (Fintype.card F - 1) * (radialProj F y E).ncard := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let L := (Set.toFinite (radialProj F y E)).toFinset
  let S := (Set.toFinite (E \ {y})).toFinset
  have hcov : S ⊆ L.biUnion (fun ℓ ↦ (Set.toFinite ((ℓ : Set V) \ {y})).toFinset) := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rw [Finset.mem_biUnion]
    refine ⟨affineSpan F ({y, x} : Set V), ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact mem_radialProj_iff.mpr ⟨x, hx.1, hx.2, rfl⟩
    · rw [Set.Finite.mem_toFinset]
      exact ⟨right_mem_affineSpan_pair F y x, hx.2⟩
  have hcardS : (E \ {y}).ncard = S.card := Set.ncard_eq_toFinset_card _ _
  have hcardL : (radialProj F y E).ncard = L.card := Set.ncard_eq_toFinset_card _ _
  rw [hcardS, hcardL, mul_comm]
  calc S.card
      ≤ (L.biUnion (fun ℓ ↦ (Set.toFinite ((ℓ : Set V) \ {y})).toFinset)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ ℓ ∈ L, ((Set.toFinite ((ℓ : Set V) \ {y})).toFinset).card := Finset.card_biUnion_le
    _ = ∑ _ℓ ∈ L, (Fintype.card F - 1) := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Set.Finite.mem_toFinset] at hℓ
        rw [← Set.ncard_eq_toFinset_card, Set.ncard_sdiff_singleton_of_mem
          (mem_of_mem_radialProj hℓ), ncard_of_isAffineLine (isAffineLine_of_mem_radialProj hℓ)]
    _ = L.card * (Fintype.card F - 1) := by rw [Finset.sum_const, smul_eq_mul]

end FiberAndSubspaceBounds

section IncidentIntersectionSum

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- If `2 ≤ E.ncard` and `L : Finset (AffineSubspace F V)` contains `radialProj F y E`, then
`E.ncard` is bounded above by `∑ ℓ ∈ L, (E ∩ (ℓ : Set V)).ncard` (whether $y \in E$ or $y \notin
E$). -/
theorem le_sum_finset_ncard_inter_of_radialProj_subset {y : V} {E : Set V}
    {L : Finset (AffineSubspace F V)} (hE : 2 ≤ E.ncard)
    (hL : radialProj F y E ⊆ (L : Set (AffineSubspace F V))) :
    E.ncard ≤ ∑ ℓ ∈ L, (E ∩ (ℓ : Set V)).ncard := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let S := (Set.toFinite (E \ {y})).toFinset
  have hcov : S ⊆ L.biUnion (fun ℓ ↦ (Set.toFinite ((E \ {y}) ∩ (ℓ : Set V))).toFinset) := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rw [Finset.mem_biUnion]
    refine ⟨affineSpan F ({y, x} : Set V),
      Finset.mem_coe.mp (hL (mem_radialProj_iff.mpr ⟨x, hx.1, hx.2, rfl⟩)), ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hx, right_mem_affineSpan_pair F y x⟩
  have hdiff : (E \ {y}).ncard ≤ ∑ ℓ ∈ L, ((E \ {y}) ∩ (ℓ : Set V)).ncard := by
    rw [Set.ncard_eq_toFinset_card (E \ {y})]
    refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
    refine le_of_eq (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    exact (Set.ncard_eq_toFinset_card _ _).symm
  by_cases hy : y ∈ E
  · obtain ⟨ℓ₀, hℓ₀⟩ := nonempty_radialProj_of_two_le_ncard F y hE
    have hℓ₀L : ℓ₀ ∈ L := Finset.mem_coe.mp (hL hℓ₀)
    have hyℓ₀ : y ∈ (E ∩ (ℓ₀ : Set V)) := ⟨hy, mem_of_mem_radialProj hℓ₀⟩
    have heq₀ : (E ∩ (ℓ₀ : Set V)) \ {y} = (E \ {y}) ∩ (ℓ₀ : Set V) := by
      ext z
      simp [and_left_comm, and_comm]
    have hstep₀ : ((E \ {y}) ∩ (ℓ₀ : Set V)).ncard + 1 = (E ∩ (ℓ₀ : Set V)).ncard := by
      rw [← heq₀, Set.ncard_sdiff_singleton_add_one hyℓ₀]
    have hmono : ∀ ℓ ∈ L.erase ℓ₀,
        ((E \ {y}) ∩ (ℓ : Set V)).ncard ≤ (E ∩ (ℓ : Set V)).ncard := fun ℓ _ ↦
      Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.sdiff_subset)
    calc E.ncard
        = (E \ {y}).ncard + 1 := (Set.ncard_sdiff_singleton_add_one hy).symm
      _ ≤ (∑ ℓ ∈ L, ((E \ {y}) ∩ (ℓ : Set V)).ncard) + 1 := Nat.add_le_add_right hdiff 1
      _ = (((E \ {y}) ∩ (ℓ₀ : Set V)).ncard + 1) +
            ∑ ℓ ∈ L.erase ℓ₀, ((E \ {y}) ∩ (ℓ : Set V)).ncard := by
          rw [← Finset.add_sum_erase L (fun ℓ ↦ ((E \ {y}) ∩ (ℓ : Set V)).ncard) hℓ₀L]
          omega
      _ ≤ (E ∩ (ℓ₀ : Set V)).ncard + ∑ ℓ ∈ L.erase ℓ₀, (E ∩ (ℓ : Set V)).ncard := by
          rw [hstep₀]
          exact Nat.add_le_add_left (Finset.sum_le_sum hmono) _
      _ = ∑ ℓ ∈ L, (E ∩ (ℓ : Set V)).ncard :=
          Finset.add_sum_erase L (fun ℓ ↦ (E ∩ (ℓ : Set V)).ncard) hℓ₀L
  · have hse : E \ {y} = E := Set.sdiff_singleton_eq_self hy
    simpa only [hse] using hdiff

/-- **Incident-Intersection Sum Lower Bound**: if `2 ≤ E.ncard`, then `E.ncard` is bounded above by
the sum of `(E ∩ (ℓ.1 : Set V)).ncard` over `ℓ : radialProj F y E` (both when $y \in E$ and when
$y \notin E$). -/
theorem le_sum_ncard_inter_radialProj {y : V} {E : Set V} [Fintype (radialProj F y E)]
    (hE : 2 ≤ E.ncard) :
    E.ncard ≤ ∑ ℓ : radialProj F y E, (E ∩ (ℓ.val : Set V)).ncard := by
  let L : Finset (AffineSubspace F V) :=
    (Finset.univ : Finset (radialProj F y E)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hL : radialProj F y E ⊆ (L : Set (AffineSubspace F V)) := by
    intro ℓ hℓ
    simp only [L, Finset.coe_map, Finset.coe_univ, Set.image_univ]
    exact ⟨⟨ℓ, hℓ⟩, rfl⟩
  simpa [L] using le_sum_finset_ncard_inter_of_radialProj_subset (F := F) (y := y) (L := L) hE hL

end IncidentIntersectionSum

section SubspaceContainmentBound

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Affine-Subspace Containment Upper Bound**: if $\Lambda \subseteq V$ is an affine subspace
over a finite field $F$ ($|F| = q$) whose direction has dimension $\dim_F \mathrm{dir}(\Lambda) =
k$, and if $E \subseteq \Lambda$ and $y \in \Lambda$, then
`(radialProj F y E).ncard ≤ qBinom (Fintype.card F) k 1`. -/
theorem ncard_radialProj_le_qBinom_of_subset_affineSubspace {Λ : AffineSubspace F V} {y : V}
    {E : Set V} {k : ℕ} (hE : E ⊆ (Λ : Set V)) (hy : y ∈ Λ)
    (hk : Module.finrank F Λ.direction = k) :
    (radialProj F y E).ncard ≤ qBinom (Fintype.card F) k 1 := by
  have : Finite V := Module.finite_of_finite F
  have hmaps : ∀ ℓ ∈ radialProj F y E,
      ℓ.direction ∈ {W : Submodule F V | W ≤ Λ.direction ∧ Module.finrank F W = 1} := by
    intro ℓ hℓ
    have hline := isAffineLine_of_mem_radialProj hℓ
    rcases mem_radialProj_iff.mp hℓ with ⟨x, hxE, -, rfl⟩
    exact ⟨direction_le (affineSpan_le.mpr (Set.pair_subset hy (hE hxE))), hline.2⟩
  have hinj : Set.InjOn _root_.AffineSubspace.direction (radialProj F y E) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hdir
    rw [← mk'_eq (mem_of_mem_radialProj hℓ₁), ← mk'_eq (mem_of_mem_radialProj hℓ₂), hdir]
  have hle : (radialProj F y E).ncard ≤
      {W : Submodule F V | W ≤ Λ.direction ∧ Module.finrank F W = 1}.ncard :=
    Set.ncard_le_ncard_of_injOn _root_.AffineSubspace.direction hmaps hinj
  have hrhs :
      {W : Submodule F V | W ≤ Λ.direction ∧ Module.finrank F W = 1}.ncard =
        qBinom (Fintype.card F) k 1 := by
    rw [Set.ncard_ofPred, Submodule.natCard_le_and_finrank_eq Λ.direction 1,
      Nat.card_eq_fintype_card, hk]
  exact hrhs ▸ hle

end SubspaceContainmentBound

end AffineSubspace

section GaussianBinomialRealBound

/-- For integers $q \ge 2$ and $d \ge 1$, the Gaussian $q$-binomial coefficient $\binom{d}{1}_q$
satisfies $\binom{d}{1}_q - 1 < \frac{q}{q - 1} q^{d-1}$ over $\mathbb{R}$. -/
theorem qBinom_one_sub_one_lt {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    ((qBinom q d 1 : ℕ) : ℝ) - 1 < ((q : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ (d - 1) := by
  have hq1_nat : 1 ≤ q := by omega
  have hpow_nat : 1 ≤ q ^ d := Nat.one_le_pow d q hq1_nat
  have htel := qBinom_one_right_mul_sub_one q d
  have htel_real : ((qBinom q d 1 : ℕ) : ℝ) * ((q : ℝ) - 1) = (q : ℝ) ^ d - 1 := by
    have hcast : ((qBinom q d 1 * (q - 1) : ℕ) : ℝ) = ((q ^ d - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast htel
    rw [Nat.cast_mul, Nat.cast_sub hq1_nat, Nat.cast_sub hpow_nat, Nat.cast_pow, Nat.cast_one]
      at hcast
    exact hcast
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq_pow : (q : ℝ) ^ d = (q : ℝ) * (q : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hmul :
      (((qBinom q d 1 : ℕ) : ℝ) - 1) * ((q : ℝ) - 1) <
        (((q : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ (d - 1)) * ((q : ℝ) - 1) := by
    have hrhs :
        (((q : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ (d - 1)) * ((q : ℝ) - 1) = (q : ℝ) ^ d := by
      rw [hq_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt hq_sub_pos)]
    have hlhs :
        (((qBinom q d 1 : ℕ) : ℝ) - 1) * ((q : ℝ) - 1) = (q : ℝ) ^ d - (q : ℝ) := by
      calc (((qBinom q d 1 : ℕ) : ℝ) - 1) * ((q : ℝ) - 1)
          = ((qBinom q d 1 : ℕ) : ℝ) * ((q : ℝ) - 1) - ((q : ℝ) - 1) := by ring
        _ = ((q : ℝ) ^ d - 1) - ((q : ℝ) - 1) := by rw [htel_real]
        _ = (q : ℝ) ^ d - (q : ℝ) := by ring
    rw [hlhs, hrhs]
    linarith
  exact lt_of_mul_lt_mul_right hmul hq_sub_pos.le

end GaussianBinomialRealBound

namespace AffineSubspace

open _root_.AffineSubspace

section LineCountingAndSteinerVariance

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

variable (F) in
/-- In a finite-dimensional vector space $V$ over a finite field $F$ of cardinality $q = |F|$, the
number of affine lines in $V$ passing through a given point $x \in V$ is
$\binom{\dim_F V}{1}_q$. -/
theorem ncard_isAffineLine_through (x : V) :
    {ℓ : AffineSubspace F V | IsAffineLine F ℓ ∧ x ∈ ℓ}.ncard =
      qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  let e : {ℓ : AffineSubspace F V // IsAffineLine F ℓ ∧ x ∈ ℓ} ≃
      {W : Submodule F V // Module.finrank F W = 1} :=
    { toFun := fun ℓ ↦ ⟨ℓ.val.direction, ℓ.property.1.2⟩
      invFun := fun W ↦
        ⟨mk' x W.val, ⟨⟨x, self_mem_mk' x W.val⟩, by rw [direction_mk']; exact W.property⟩,
          self_mem_mk' x W.val⟩
      left_inv := fun ℓ ↦ Subtype.ext (mk'_eq ℓ.property.2)
      right_inv := fun W ↦ Subtype.ext (direction_mk' x W.val) }
  rw [Set.ncard_ofPred, Nat.card_congr e, Submodule.natCard_finrank_eq 1, Nat.card_eq_fintype_card]

variable (F V) in
/-- In a finite-dimensional vector space $V$ of dimension $d = \dim_F V \ge 1$ over a finite field
$F$ of cardinality $q = |F|$, the total number of affine lines in $V$ is
$q^{d-1} \binom{d}{1}_q$. -/
theorem ncard_isAffineLine (hd : 1 ≤ Module.finrank F V) :
    {ℓ : AffineSubspace F V | IsAffineLine F ℓ}.ncard =
      Fintype.card F ^ (Module.finrank F V - 1) *
        qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let L := Finset.univ.filter (IsAffineLine F (V := V))
  have hcardL : {ℓ : AffineSubspace F V | IsAffineLine F ℓ}.ncard = L.card := by
    rw [Set.ncard_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdouble :
      (∑ x : V, ∑ ℓ ∈ L, (if x ∈ ℓ then (1 : ℕ) else 0)) =
        ∑ ℓ ∈ L, ∑ x : V, (if x ∈ ℓ then (1 : ℕ) else 0) :=
    Finset.sum_comm
  have hlhs :
      (∑ x : V, ∑ ℓ ∈ L, (if x ∈ ℓ then (1 : ℕ) else 0)) =
        (Fintype.card F ^ (Module.finrank F V - 1) *
          qBinom (Fintype.card F) (Module.finrank F V) 1) * Fintype.card F := by
    have hpt : ∀ x : V,
        (∑ ℓ ∈ L, (if x ∈ ℓ then (1 : ℕ) else 0)) =
          qBinom (Fintype.card F) (Module.finrank F V) 1 := by
      intro x
      rw [← Finset.card_filter]
      have hfilt : L.filter (fun ℓ ↦ x ∈ ℓ) =
          Finset.univ.filter (fun ℓ : AffineSubspace F V ↦ IsAffineLine F ℓ ∧ x ∈ ℓ) := by
        ext ℓ
        simp [L]
      rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Set.ncard_ofPred]
      exact ncard_isAffineLine_through F x
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.card_eq_pow_finrank (K := F) (V := V)]
    have hpow : Fintype.card F ^ Module.finrank F V =
        Fintype.card F ^ (Module.finrank F V - 1) * Fintype.card F := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    rw [hpow]
    ring
  have hrhs :
      (∑ ℓ ∈ L, ∑ x : V, (if x ∈ ℓ then (1 : ℕ) else 0)) = L.card * Fintype.card F := by
    have hline : ∀ ℓ ∈ L, (∑ x : V, (if x ∈ ℓ then (1 : ℕ) else 0)) = Fintype.card F := by
      intro ℓ hℓ
      have hℓ' : IsAffineLine F ℓ := (Finset.mem_filter.mp hℓ).2
      rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      change (ℓ : Set V).ncard = Fintype.card F
      exact ncard_of_isAffineLine hℓ'
    rw [Finset.sum_congr rfl hline, Finset.sum_const, smul_eq_mul]
  rw [hlhs, hrhs] at hdouble
  rw [hcardL]
  exact (Nat.eq_of_mul_eq_mul_right Fintype.card_pos hdouble).symm

/-- **First Moment Identity for Affine Line Intersections**: for any subset $A \subseteq V$ of a
finite-dimensional vector space $V$ over a finite field $F$ ($|F| = q$), summing
$|A \cap \ell|$ over all affine lines $\ell$ of $V$ yields $|A| \binom{\dim_F V}{1}_q$. -/
theorem sum_ncard_inter_isAffineLine [Fintype {ℓ : AffineSubspace F V // IsAffineLine F ℓ}]
    (A : Set V) :
    (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ}, (A ∩ (ℓ.val : Set V)).ncard) =
      A.ncard * qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let S := A.toFinset
  have hA : A.ncard = S.card := Set.ncard_eq_toFinset_card' A
  have hinter : ∀ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
      (A ∩ (ℓ.val : Set V)).ncard = ∑ a ∈ S, (if a ∈ ℓ.val then (1 : ℕ) else 0) := by
    intro ℓ
    rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp [S]
  simp_rw [hinter]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ S,
      (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        (if a ∈ ℓ.val then (1 : ℕ) else 0)) =
        qBinom (Fintype.card F) (Module.finrank F V) 1 := by
    intro a _
    rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have heq :
        Nat.card {ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ} // a ∈ ℓ.val} =
          Nat.card {ℓ : AffineSubspace F V // IsAffineLine F ℓ ∧ a ∈ ℓ} :=
      Nat.card_congr
        { toFun := fun ℓ ↦ ⟨ℓ.val.val, ℓ.val.property, ℓ.property⟩
          invFun := fun ℓ ↦ ⟨⟨ℓ.val, ℓ.property.1⟩, ℓ.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, ← Set.ncard_ofPred]
    exact ncard_isAffineLine_through F a
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hA]

end LineCountingAndSteinerVariance

section SteinerSecondMoment

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Second Factorial Moment Identity for Affine Line Intersections (Steiner $2$-Design)**: for any
subset $A \subseteq V$, summing $|A \cap \ell|(|A \cap \ell| - 1)$ over all affine lines $\ell$ of
$V$ yields $|A|(|A| - 1)$. -/
theorem sum_ncard_inter_mul_sub_one_isAffineLine
    [Fintype {ℓ : AffineSubspace F V // IsAffineLine F ℓ}] (A : Set V) :
    (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        (A ∩ (ℓ.val : Set V)).ncard * ((A ∩ (ℓ.val : Set V)).ncard - 1)) =
      A.ncard * (A.ncard - 1) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let S := A.toFinset
  have hA : A.ncard * (A.ncard - 1) = S.offDiag.card := by
    rw [Set.ncard_eq_toFinset_card' A, S.offDiag_card, Nat.mul_sub_one]
  have hinter : ∀ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
      (A ∩ (ℓ.val : Set V)).ncard * ((A ∩ (ℓ.val : Set V)).ncard - 1) =
        ∑ p ∈ S.offDiag, (if p.1 ∈ ℓ.val ∧ p.2 ∈ ℓ.val then (1 : ℕ) else 0) := by
    intro ℓ
    have hc : (A ∩ (ℓ.val : Set V)).ncard = (S.filter (· ∈ ℓ.val)).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext x
      simp [S]
    rw [hc, Nat.mul_sub_one, ← (S.filter (· ∈ ℓ.val)).offDiag_card, ← Finset.card_filter]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter]
    tauto
  simp_rw [hinter]
  rw [Finset.sum_comm, hA]
  have hpair : ∀ p ∈ S.offDiag,
      (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        (if p.1 ∈ ℓ.val ∧ p.2 ∈ ℓ.val then (1 : ℕ) else 0)) = 1 := by
    rintro ⟨x, y⟩ hp
    rw [Finset.mem_offDiag] at hp
    let ℓ₀ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ} :=
      ⟨affineSpan F ({x, y} : Set V), isAffineLine_affineSpan_pair F hp.2.2⟩
    have huniq : ∀ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        (x ∈ ℓ.val ∧ y ∈ ℓ.val) ↔ ℓ = ℓ₀ := by
      intro ℓ
      refine ⟨fun ⟨hx, hy⟩ ↦ Subtype.ext
          (eq_affineSpan_pair_of_isAffineLine ℓ.property hx hy hp.2.2),
        fun h ↦ ?_⟩
      subst h
      exact ⟨left_mem_affineSpan_pair F x y, right_mem_affineSpan_pair F x y⟩
    simp_rw [huniq]
    simp
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, mul_one]

end SteinerSecondMoment

section SteinerVariance

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Steiner $2$-Design Line Variance Inequality**: in a finite-dimensional vector space $V$ of
dimension $d = \dim_F V \ge 1$ over a finite field $F$ of cardinality $q = |F|$, for every subset
$A \subseteq V$,
$\sum_\ell (|A \cap \ell| - |A| / q^{d-1})^2 \le |A| (\binom{d}{1}_q - 1)$. -/
theorem sum_sq_ncard_inter_sub_div_le [Fintype {ℓ : AffineSubspace F V // IsAffineLine F ℓ}]
    (A : Set V) (hd : 1 ≤ Module.finrank F V) :
    (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        (((A ∩ (ℓ.val : Set V)).ncard : ℝ) -
          (A.ncard : ℝ) / (Fintype.card F : ℝ) ^ (Module.finrank F V - 1)) ^ 2) ≤
      (A.ncard : ℝ) *
        (((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) - 1) := by
  set q := Fintype.card F
  set d := Module.finrank F V
  set B := qBinom q d 1
  set a := (A.ncard : ℝ)
  set P := (q : ℝ) ^ (d - 1)
  have hP_pos : (0 : ℝ) < P := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hcard_lines :
      Fintype.card {ℓ : AffineSubspace F V // IsAffineLine F ℓ} = q ^ (d - 1) * B := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_ofPred]
    exact ncard_isAffineLine F V hd
  have hm1 :
      (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        ((A ∩ (ℓ.val : Set V)).ncard : ℝ)) = a * (B : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (sum_ncard_inter_isAffineLine (F := F) (V := V) A)
    simpa [a, B] using h
  have hnat_sq : ∀ n : ℕ, (n : ℝ) ^ 2 = ((n * (n - 1) : ℕ) : ℝ) + (n : ℝ) := by
    rintro (_ | n) <;> push_cast <;> ring
  have hnat_pair : ((A.ncard * (A.ncard - 1) : ℕ) : ℝ) = a * (a - 1) := by
    rcases eq_or_ne A.ncard 0 with h0 | hpos
    · simp [a, h0]
    · have h1 : 1 ≤ A.ncard := Nat.one_le_iff_ne_zero.mpr hpos
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  have hm2 :
      (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        ((A ∩ (ℓ.val : Set V)).ncard : ℝ) ^ 2) = a * (a - 1) + a * (B : ℝ) := by
    simp_rw [hnat_sq]
    rw [Finset.sum_add_distrib, hm1, ← hnat_pair]
    congr 1
    exact_mod_cast sum_ncard_inter_mul_sub_one_isAffineLine (F := F) (V := V) A
  have hexpand :
      (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        (((A ∩ (ℓ.val : Set V)).ncard : ℝ) - a / P) ^ 2) =
        a * ((B : ℝ) - 1) - (a ^ 2 / P) * ((B : ℝ) - P) := by
    have hterm : ∀ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        (((A ∩ (ℓ.val : Set V)).ncard : ℝ) - a / P) ^ 2 =
          ((A ∩ (ℓ.val : Set V)).ncard : ℝ) ^ 2 -
            2 * (a / P) * ((A ∩ (ℓ.val : Set V)).ncard : ℝ) + (a / P) ^ 2 := fun _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm2, hm1,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_lines, Nat.cast_mul, Nat.cast_pow]
    have hP_ne : P ≠ 0 := ne_of_gt hP_pos
    field_simp [P]
    ring
  have hPB : P ≤ (B : ℝ) := by
    have hmem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have hle_nat : q ^ (d - 1) ≤ B := by
      rw [show B = qBinom q d 1 from rfl, qBinom_one_right]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    have hcast : ((q ^ (d - 1) : ℕ) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hle_nat
    simpa [P] using hcast
  have hnonneg : (0 : ℝ) ≤ (a ^ 2 / P) * ((B : ℝ) - P) :=
    mul_nonneg (div_nonneg (sq_nonneg a) hP_pos.le) (sub_nonneg.mpr hPB)
  linarith

/-- Strict rational-factor Steiner variance bound for nonempty subsets $A \subseteq V$ when
$\dim_F V \ge 1$:
$\sum_\ell (|A \cap \ell| - |A| / q^{d-1})^2 < \frac{q}{q - 1} q^{d-1} |A|$. -/
theorem sum_sq_ncard_inter_sub_div_lt [Fintype {ℓ : AffineSubspace F V // IsAffineLine F ℓ}]
    {A : Set V} (hd : 1 ≤ Module.finrank F V) (hA : A.Nonempty) :
    (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
        (((A ∩ (ℓ.val : Set V)).ncard : ℝ) -
          (A.ncard : ℝ) / (Fintype.card F : ℝ) ^ (Module.finrank F V - 1)) ^ 2) <
      ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
        (Fintype.card F : ℝ) ^ (Module.finrank F V - 1) * (A.ncard : ℝ) := by
  have : Finite V := Module.finite_of_finite F
  have hA_pos : (0 : ℝ) < (A.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite A)).mpr hA)
  have hlt := qBinom_one_sub_one_lt (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))) hd
  refine (sum_sq_ncard_inter_sub_div_le A hd).trans_lt ?_
  calc (A.ncard : ℝ) * (((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) - 1)
      < (A.ncard : ℝ) *
          (((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
            (Fintype.card F : ℝ) ^ (Module.finrank F V - 1)) :=
        mul_lt_mul_of_pos_left hlt hA_pos
    _ = ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
          (Fintype.card F : ℝ) ^ (Module.finrank F V - 1) * (A.ncard : ℝ) := by ring

end SteinerVariance

section IncidenceDecomposition

variable {F V : Type*} [Ring F] [AddCommGroup V] [Module F V] [Finite V]

/-- In any finite module $V$, the point--subspace incidence count between $A \subseteq V$ and a
collection $L \subseteq \mathrm{AffineSubspace}_F(V)$ decomposes as the sum of
`(A ∩ (ℓ.1 : Set V)).ncard` over `ℓ : L`. -/
theorem ncard_incidences_eq_sum_ncard_inter (A : Set V)
    (L : Set (AffineSubspace F V)) [Fintype L] :
    {p : V × AffineSubspace F V | p.1 ∈ A ∧ p.2 ∈ L ∧ p.1 ∈ p.2}.ncard =
      ∑ ℓ : L, (A ∩ (ℓ.val : Set V)).ncard := by
  cases nonempty_fintype V
  classical
  rw [Set.ncard_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpart :
      (Finset.univ.filter
          (fun p : V × AffineSubspace F V ↦ p.1 ∈ A ∧ p.2 ∈ L ∧ p.1 ∈ p.2)).card =
        ∑ p ∈ (Finset.univ : Finset V) ×ˢ L.toFinset,
          (if p.1 ∈ A ∧ p.1 ∈ p.2 then (1 : ℕ) else 0) := by
    rw [← Finset.card_filter]
    congr 1
    ext ⟨x, ℓ⟩
    simp [and_left_comm]
  rw [hpart, Finset.sum_product_right]
  rw [← Finset.sum_coe_sort L.toFinset]
  refine Fintype.sum_equiv
    { toFun := fun ℓ ↦ ⟨ℓ.val, Set.mem_toFinset.mp ℓ.property⟩
      invFun := fun ℓ ↦ ⟨ℓ.val, Set.mem_toFinset.mpr ℓ.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    _ _ fun ℓ ↦ ?_
  rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

end IncidenceDecomposition

section VinhIncidenceBound

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **High-Dimensional Vinh Point--Line Sum Discrepancy Bound**: in a finite-dimensional vector
space $V$ of dimension $d = \dim_F V \ge 1$ over a finite field $F$ of cardinality $q = |F|$, for
any subset $A \subseteq V$ and any collection $L$ of affine lines in $V$,
$\bigl|\sum_{\ell \in L} |A \cap \ell| - |A| |L| / q^{d-1}\bigr| \le
\sqrt{(\binom{d}{1}_q - 1) |A| |L|}$. -/
theorem abs_sum_ncard_inter_sub_le
    (A : Set V) {L : Set (AffineSubspace F V)} [Fintype L]
    (hd : 1 ≤ Module.finrank F V) (hL : ∀ ℓ ∈ L, IsAffineLine F ℓ) :
    |(∑ ℓ : L, ((A ∩ (ℓ.val : Set V)).ncard : ℝ)) -
        (A.ncard : ℝ) * (L.ncard : ℝ) /
          (Fintype.card F : ℝ) ^ (Module.finrank F V - 1)| ≤
      Real.sqrt
        ((((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) - 1) *
          (A.ncard : ℝ) * (L.ncard : ℝ)) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  set μ : ℝ := (A.ncard : ℝ) / (Fintype.card F : ℝ) ^ (Module.finrank F V - 1)
  have hdiff :
      (∑ ℓ : L, ((A ∩ (ℓ.val : Set V)).ncard : ℝ)) -
          (A.ncard : ℝ) * (L.ncard : ℝ) /
            (Fintype.card F : ℝ) ^ (Module.finrank F V - 1) =
        ∑ ℓ : L, (((A ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) * 1 := by
    simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Set.fintypeCard_eq_ncard, μ]
    ring
  rw [hdiff, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset L)
    (fun ℓ : L ↦ ((A ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) (fun _ ↦ (1 : ℝ))
  have hones : (∑ _ℓ : L, (1 : ℝ) ^ 2) = (L.ncard : ℝ) := by
    simp
  rw [hones] at hcs
  let emb : L ↪ {ℓ : AffineSubspace F V // IsAffineLine F ℓ} :=
    ⟨fun ℓ ↦ ⟨ℓ.val, hL ℓ.val ℓ.property⟩, fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
  have hsub_sum :
      (∑ ℓ : L, (((A ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) ^ 2) ≤
        ∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
          (((A ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) ^ 2 := by
    change (∑ ℓ : L, (((A ∩ ((emb ℓ).val : Set V)).ncard : ℝ) - μ) ^ 2) ≤ _
    rw [← Finset.sum_map Finset.univ emb
      (fun ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ} ↦
        (((A ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
  have hvar := sum_sq_ncard_inter_sub_div_le (F := F) (V := V) A hd
  have hcomb :
      (∑ ℓ : L, (((A ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) ^ 2) * (L.ncard : ℝ) ≤
        ((((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) - 1) *
          (A.ncard : ℝ) * (L.ncard : ℝ)) := by
    calc (∑ ℓ : L, (((A ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) ^ 2) * (L.ncard : ℝ)
        ≤ ((A.ncard : ℝ) *
            (((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) - 1)) *
            (L.ncard : ℝ) :=
          mul_le_mul_of_nonneg_right (hsub_sum.trans hvar) (Nat.cast_nonneg _)
      _ = (((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) - 1) *
            (A.ncard : ℝ) * (L.ncard : ℝ) := by ring
  exact hcs.trans hcomb

/-- **High-Dimensional Vinh Point--Line Incidence Discrepancy Bound**: in a finite-dimensional
vector space $V$ of dimension $d = \dim_F V \ge 1$ over a finite field $F$ of cardinality
$q = |F|$, for any subset $A \subseteq V$ and any set $L$ of affine lines in $V$,
$\bigl||\{(a, \ell) \in A \times L : a \in \ell\}| - |A| |L| / q^{d-1}\bigr| \le
\sqrt{(\binom{d}{1}_q - 1) |A| |L|}$. -/
theorem abs_incidences_sub_le
    (A : Set V) {L : Set (AffineSubspace F V)}
    (hd : 1 ≤ Module.finrank F V) (hL : ∀ ℓ ∈ L, IsAffineLine F ℓ) :
    |(({p : V × AffineSubspace F V | p.1 ∈ A ∧ p.2 ∈ L ∧ p.1 ∈ p.2}.ncard : ℝ) -
        (A.ncard : ℝ) * (L.ncard : ℝ) /
          (Fintype.card F : ℝ) ^ (Module.finrank F V - 1))| ≤
      Real.sqrt
        ((((qBinom (Fintype.card F) (Module.finrank F V) 1 : ℕ) : ℝ) - 1) *
          (A.ncard : ℝ) * (L.ncard : ℝ)) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype L
  have hinc :
      ({p : V × AffineSubspace F V | p.1 ∈ A ∧ p.2 ∈ L ∧ p.1 ∈ p.2}.ncard : ℝ) =
        ∑ ℓ : L, ((A ∩ (ℓ.val : Set V)).ncard : ℝ) := by
    exact_mod_cast ncard_incidences_eq_sum_ncard_inter A L
  rw [hinc]
  exact abs_sum_ncard_inter_sub_le A hd hL

end VinhIncidenceBound

section ConcreteWitness

/-- Concrete geometric witness over $\mathbb{F}_2$: the $3$-dimensional binary vector space
$\mathbb{F}_2^3$ (`Fin 3 → ZMod 2`) contains exactly $2^{3-1} \binom{3}{1}_2 = 28$ affine lines. -/
theorem ncard_isAffineLine_zmod_two_fin_three :
    {ℓ : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2) | IsAffineLine (ZMod 2) ℓ}.ncard = 28 := by
  rw [ncard_isAffineLine (ZMod 2) (Fin 3 → ZMod 2) (by simp), ZMod.card, Module.finrank_fin_fun,
    qBinom_two_three_one]
  norm_num

end ConcreteWitness

end AffineSubspace

end PaperLib
