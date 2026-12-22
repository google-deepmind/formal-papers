module

public import PaperLib.Combinatorics.AssociationScheme.CoherentConfig
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Thin Coherent Configurations, Thin Association Schemes, and Schurian Characterization

Two-orbit (Schurian) coherent configurations of arbitrary finite group actions, configuration
automorphism groups, thin relations and thin coherent configurations, fiber partition and
bijection structure of basis relations, Chen--Ponomarenko's Schurian characterization proving that
every thin coherent configuration arises as the $2$-orbit configuration of its semiregular
automorphism group, thin association schemes, regular group schemes, and concrete witnesses.

## Main declarations

* `AssociationScheme.isCoherentConfig_orbital`, `AssociationScheme.configAutGroup`:
  $2$-orbit coherent configuration of an arbitrary group action and automorphism group of a matrix
  configuration.
* `AssociationScheme.IsThinMatrix`, `AssociationScheme.IsThinCoherentConfig`:
  thin $\{0, 1\}$-matrices, cardinality and permutation-matrix equivalences, and thin coherent
  configurations.
* `AssociationScheme.configDiagFinset`, `AssociationScheme.configDiagIndex`,
  `AssociationScheme.configFiber`, `AssociationScheme.configDomIndex`,
  `AssociationScheme.configCodIndex`, `AssociationScheme.IsThinCoherentConfig.fiberEquiv`:
  canonical fiber decomposition and fiber-bijection structure of thin coherent configurations.
* `AssociationScheme.IsThinCoherentConfig.exists_semiregular_orbital`,
  `AssociationScheme.isThinCoherentConfig_orbital`,
  `AssociationScheme.isThinCoherentConfig_orbital_iff`:
  Schurian equivalence between thin coherent configurations and $2$-orbit configurations of
  semiregular group actions.
* `AssociationScheme.IsThinAssociationScheme`, `AssociationScheme.regularSchemeMatrix`,
  `AssociationScheme.isThinAssociationScheme_regularSchemeMatrix`,
  `AssociationScheme.isCommAssociationScheme_regularSchemeMatrix_iff`:
  thin association schemes, regular group schemes, and commutativity equivalence.
* Concrete finite commutative, non-commutative, non-homogeneous, and non-thin witnesses.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
namespace AssociationScheme

/-! ### Section 1: Two-Orbit Coherent Configurations and Automorphism Groups -/

section OrbitalCoherentConfig

private lemma card_toFinset_eq_natCard {α : Type*} [Finite α] (s : Set α) :
    (Set.toFinite s).toFinset.card = Nat.card s := by
  cases nonempty_fintype α; classical
  rw [Set.Finite.toFinset_eq_toFinset, Set.toFinset_card, Fintype.card_eq_nat_card]

private lemma orbitalAdjMatrix_mul_apply {H X : Type*} [Group H] [Fintype X] [MulAction H X]
    (ω₁ ω₂ : Orbital H X) (x y : X) :
    (orbitalAdjMatrix H X ω₁ * orbitalAdjMatrix H X ω₂) x y =
      ((Set.toFinite {z : X | (x, z) ∈ MulAction.orbitRel.Quotient.orbit ω₁ ∧
        (z, y) ∈ MulAction.orbitRel.Quotient.orbit ω₂}).toFinset.card : ℂ) := by
  classical
  rw [orbitalAdjMatrix_def, orbitalAdjMatrix_def,
    mul_apply_eq_card_filter (isZeroOneMatrix_relAdjMatrix _) (isZeroOneMatrix_relAdjMatrix _),
    card_toFinset_eq_natCard, ← Fintype.card_eq_nat_card]
  exact congr_arg Nat.cast (Fintype.card_of_subtype _ fun z ↦ by
    simp [← mem_matrixRel_iff, matrixRel_relAdjMatrix]).symm

private lemma orbital_diag_iff {H X : Type*} [Group H] [MulAction H X] (ω : Orbital H X)
    {x y : X} (hxy : (x, y) ∈ MulAction.orbitRel.Quotient.orbit ω) :
    x = y ↔ ω.out.1 = ω.out.2 := by
  obtain ⟨h, hh⟩ := Quotient.exact
    ((MulAction.orbitRel.Quotient.mem_orbit.mp hxy).trans (Quotient.out_eq ω).symm)
  have hx : h • ω.out.1 = x := congr_arg Prod.fst hh
  have hy : h • ω.out.2 = y := congr_arg Prod.snd hh
  exact ⟨fun heq ↦ MulAction.injective h (hx.trans (heq.trans hy.symm)),
    fun heq ↦ hx.symm.trans ((congr_arg (h • ·) heq).trans hy)⟩

/-- **Two-orbit coherent configuration**: for any finite group action $H \curvearrowright X$
(not necessarily transitive), the orbital adjacency matrices `(orbitalAdjMatrix H X ω)` form a
coherent configuration on $X$. -/
theorem isCoherentConfig_orbital (H X : Type*) [Group H] [Fintype X] [DecidableEq X]
    [MulAction H X] [Fintype (Orbital H X)] : IsCoherentConfig (orbitalAdjMatrix H X) := by
  classical
  rw [isCoherentConfig_iff]
  refine ⟨fun ω ↦ by rw [orbitalAdjMatrix_def]; exact isZeroOneMatrix_relAdjMatrix _,
    fun ω h0 ↦ ?_,
    ⟨Finset.univ.filter fun ω : Orbital H X ↦ ω.out.1 = ω.out.2, Matrix.ext fun x y ↦ ?_⟩,
    Matrix.ext fun x y ↦ ?_, fun ω ↦ ?_, fun ω₁ ω₂ ↦ ?_⟩
  · obtain ⟨⟨x, y⟩, hxy⟩ := MulAction.orbitRel.Quotient.nonempty_orbit ω
    have h1 : orbitalAdjMatrix H X ω x y = 1 := by
      rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hxy
    exact one_ne_zero (h1.symm.trans (congr_fun (congr_fun h0 x) y))
  · rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      let q : Orbital H X := Quotient.mk (MulAction.orbitRel H (X × X)) (x, x)
      have hqmem : q ∈ Finset.univ.filter fun ω : Orbital H X ↦ ω.out.1 = ω.out.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (orbital_diag_iff q (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)).mp rfl⟩
      rw [Finset.sum_eq_single q]
      · rw [orbitalAdjMatrix_def]
        exact relAdjMatrix_apply_of_mem (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
      · intro ω _ hne
        rw [orbitalAdjMatrix_def]
        exact relAdjMatrix_apply_of_notMem fun h ↦
          hne (MulAction.orbitRel.Quotient.mem_orbit.mp h).symm
      · exact fun habs ↦ absurd hqmem habs
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      rw [orbitalAdjMatrix_def]
      exact relAdjMatrix_apply_of_notMem fun hmem ↦
        hxy ((orbital_diag_iff ω hmem).mpr (Finset.mem_filter.mp hω).2)
  · rw [Matrix.sum_apply, allOnes_apply]
    let q : Orbital H X := Quotient.mk (MulAction.orbitRel H (X × X)) (x, y)
    rw [Finset.sum_eq_single q]
    · rw [orbitalAdjMatrix_def]
      exact relAdjMatrix_apply_of_mem (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
    · intro ω _ hne
      rw [orbitalAdjMatrix_def]
      exact relAdjMatrix_apply_of_notMem fun h ↦
        hne (MulAction.orbitRel.Quotient.mem_orbit.mp h).symm
    · exact fun habs ↦ absurd (Finset.mem_univ q) habs
  · let p₀ : X × X := ω.out
    have hp₀ : Quotient.mk (MulAction.orbitRel H (X × X)) p₀ = ω := Quotient.out_eq ω
    refine ⟨Quotient.mk (MulAction.orbitRel H (X × X)) p₀.swap, ?_⟩
    rw [orbitalAdjMatrix_def, orbitalAdjMatrix_def, transpose_relAdjMatrix]
    congr 1; ext ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.swap_prod_mk, MulAction.orbitRel.Quotient.mem_orbit, ← hp₀]
    constructor <;> intro h <;> obtain ⟨g, hg⟩ := Quotient.exact h <;>
      exact Quotient.sound ⟨g, Prod.ext (congr_arg Prod.snd hg) (congr_arg Prod.fst hg)⟩
  · refine ⟨fun ω₃ ↦ ((Set.toFinite {z : X |
        (ω₃.out.1, z) ∈ MulAction.orbitRel.Quotient.orbit ω₁ ∧
        (z, ω₃.out.2) ∈ MulAction.orbitRel.Quotient.orbit ω₂}).toFinset.card : ℂ),
      Matrix.ext fun x y ↦ ?_⟩
    let q : Orbital H X := Quotient.mk (MulAction.orbitRel H (X × X)) (x, y)
    rw [orbitalAdjMatrix_mul_apply, Matrix.sum_apply, Finset.sum_eq_single q]
    · have h1 : orbitalAdjMatrix H X q x y = 1 := by
        rw [orbitalAdjMatrix_def]
        exact relAdjMatrix_apply_of_mem (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
      simp only [Matrix.smul_apply, smul_eq_mul, h1, mul_one]; congr 1
      obtain ⟨h, hh⟩ := Quotient.exact (Quotient.out_eq q).symm
      have hx : h • q.out.1 = x := congr_arg Prod.fst hh
      have hy : h • q.out.2 = y := congr_arg Prod.snd hh
      refine Finset.card_bij (fun z _ ↦ h⁻¹ • z) (fun z hz ↦ ?_)
        (fun _ _ _ _ heq ↦ MulAction.injective h⁻¹ heq) (fun z' hz' ↦ ?_)
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          MulAction.orbitRel.Quotient.mem_orbit] at hz ⊢
        have hx' : h⁻¹ • x = q.out.1 := by rw [← hx, inv_smul_smul]
        have hy' : h⁻¹ • y = q.out.2 := by rw [← hy, inv_smul_smul]
        exact ⟨hz.1 ▸ Quotient.sound ⟨h⁻¹, Prod.ext hx' rfl⟩,
          hz.2 ▸ Quotient.sound ⟨h⁻¹, Prod.ext rfl hy'⟩⟩
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          MulAction.orbitRel.Quotient.mem_orbit] at hz'
        refine ⟨h • z', ?_, inv_smul_smul h z'⟩
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          MulAction.orbitRel.Quotient.mem_orbit]
        exact ⟨hz'.1 ▸ Quotient.sound ⟨h, Prod.ext hx rfl⟩,
          hz'.2 ▸ Quotient.sound ⟨h, Prod.ext rfl hy⟩⟩
    · intro ω₃ _ hne
      have hnot : (x, y) ∉ MulAction.orbitRel.Quotient.orbit ω₃ := fun h ↦
        hne (MulAction.orbitRel.Quotient.mem_orbit.mp h).symm
      rw [Matrix.smul_apply, orbitalAdjMatrix_def, relAdjMatrix_apply_of_notMem hnot, smul_zero]
    · exact fun habs ↦ absurd (Finset.mem_univ q) habs

end OrbitalCoherentConfig

section ConfigAutGroup
variable {X I : Type*}

/-- The automorphism group of a matrix family $(A_i)_{i \in I}$ on $X$: permutations
$\sigma \in \mathrm{Sym}(X)$ preserving every entry $(A_i)_{\sigma x, \sigma y} =
(A_i)_{x, y}$. -/
@[expose] def configAutGroup (A : I → Matrix X X ℂ) : Subgroup (Equiv.Perm X) where
  carrier := {σ : Equiv.Perm X | ∀ i x y, A i (σ x) (σ y) = A i x y}
  mul_mem' {σ τ} hσ hτ i x y := (hσ i (τ x) (τ y)).trans (hτ i x y)
  one_mem' _ _ _ := rfl
  inv_mem' {σ} hσ i x y := by simpa using (hσ i (σ.symm x) (σ.symm y)).symm

/-- Definitional unfolding of `AssociationScheme.configAutGroup`. -/
lemma configAutGroup_def (A : I → Matrix X X ℂ) :
    (configAutGroup A : Set (Equiv.Perm X)) =
      {σ : Equiv.Perm X | ∀ i x y, A i (σ x) (σ y) = A i x y} := rfl

/-- Membership characterization of `AssociationScheme.configAutGroup`. -/
@[simp, grind =] lemma mem_configAutGroup_iff {A : I → Matrix X X ℂ} {σ : Equiv.Perm X} :
    σ ∈ configAutGroup A ↔ ∀ i x y, A i (σ x) (σ y) = A i x y := Iff.rfl

/-- Matrix-reindexing characterization of `AssociationScheme.configAutGroup`. -/
lemma mem_configAutGroup_iff_reindex {A : I → Matrix X X ℂ} {σ : Equiv.Perm X} :
    σ ∈ configAutGroup A ↔ ∀ i, Matrix.reindex σ σ (A i) = A i := by
  rw [mem_configAutGroup_iff]
  refine ⟨fun h i ↦ Matrix.ext fun x y ↦ ?_, fun h i x y ↦ ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
      (h i (σ.symm x) (σ.symm y)).symm
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
      (congr_fun (congr_fun (h i) (σ x)) (σ y)).symm

/-- Relation-preserving characterization of `AssociationScheme.configAutGroup` for
$\{0, 1\}$-matrix families. -/
lemma mem_configAutGroup_iff_matrixRel {A : I → Matrix X X ℂ} (hzo : ∀ i, IsZeroOneMatrix (A i))
    {σ : Equiv.Perm X} :
    σ ∈ configAutGroup A ↔
      ∀ i x y, (σ x, σ y) ∈ matrixRel (A i) ↔ (x, y) ∈ matrixRel (A i) := by
  rw [mem_configAutGroup_iff]
  refine ⟨fun h i x y ↦ by simp [mem_matrixRel_iff, h i x y], fun h i x y ↦ ?_⟩
  have hiff := mem_matrixRel_iff.symm.trans ((h i x y).trans mem_matrixRel_iff)
  rcases hzo i x y with h0 | h1
  · exact ((hzo i (σ x) (σ y)).resolve_right fun h1' ↦
      zero_ne_one (h0.symm.trans (hiff.mp h1'))).trans h0.symm
  · exact (hiff.mpr h1).trans h1.symm

end ConfigAutGroup

/-! ### Section 2: Thin Matrices, Thin Coherent Configurations, and Fiber Structure -/

section ThinMatrixDefs
variable {X R : Type*}

/-- A square matrix $M \in \mathrm{Mat}_{X \times X}(R)$ is *thin* if every row and every column
contains at most one entry equal to $1$. -/
@[expose] def IsThinMatrix [One R] (M : Matrix X X R) : Prop :=
  (∀ x, Set.Subsingleton {y : X | M x y = 1}) ∧ (∀ y, Set.Subsingleton {x : X | M x y = 1})

/-- Definitional unfolding of `AssociationScheme.IsThinMatrix`. -/
lemma isThinMatrix_def [One R] (M : Matrix X X R) :
    IsThinMatrix M = ((∀ x, Set.Subsingleton {y : X | M x y = 1}) ∧
      (∀ y, Set.Subsingleton {x : X | M x y = 1})) := rfl

/-- Characterization of `AssociationScheme.IsThinMatrix`. -/
@[simp, grind =] lemma isThinMatrix_iff [One R] {M : Matrix X X R} :
    IsThinMatrix M ↔ (∀ x, Set.Subsingleton {y : X | M x y = 1}) ∧
      (∀ y, Set.Subsingleton {x : X | M x y = 1}) := Iff.rfl

/-- Row uniqueness for a thin matrix: at most one column in row $x$ has entry $1$. -/
lemma IsThinMatrix.row_subsingleton [One R] {M : Matrix X X R} (hM : IsThinMatrix M)
    (x : X) : Set.Subsingleton {y : X | M x y = 1} := hM.1 x

/-- Column uniqueness for a thin matrix: at most one row in column $y$ has entry $1$. -/
lemma IsThinMatrix.col_subsingleton [One R] {M : Matrix X X R} (hM : IsThinMatrix M)
    (y : X) : Set.Subsingleton {x : X | M x y = 1} := hM.2 y

/-- The transpose of a thin matrix is thin. -/
lemma IsThinMatrix.transpose [One R] {M : Matrix X X R} (hM : IsThinMatrix M) :
    IsThinMatrix Mᵀ := ⟨hM.2, hM.1⟩

/-- Transposition preserves `AssociationScheme.IsThinMatrix`. -/
lemma isThinMatrix_transpose_iff [One R] {M : Matrix X X R} :
    IsThinMatrix Mᵀ ↔ IsThinMatrix M := ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Cardinality characterization of `AssociationScheme.IsThinMatrix` on a finite index set. -/
lemma isThinMatrix_iff_card_le_one [Fintype X] [One R] [DecidableEq R]
    {M : Matrix X X R} :
    IsThinMatrix M ↔ (∀ x, (Finset.univ.filter fun y ↦ M x y = 1).card ≤ 1) ∧
      (∀ y, (Finset.univ.filter fun x ↦ M x y = 1).card ≤ 1) := by
  rw [isThinMatrix_iff]
  refine and_congr (forall_congr' fun x ↦ ?_) (forall_congr' fun y ↦ ?_) <;>
    simp [Finset.card_le_one, Set.Subsingleton]

/-- For a $\{0, 1\}$-matrix $M$ over $\mathbb{C}$, $(M M^{\mathsf{T}})_{x, x}$ counts the
$1$-entries in row $x$. -/
lemma mul_transpose_diag_eq_card_filter [Fintype X] {M : Matrix X X ℂ} (hM : IsZeroOneMatrix M)
    (x : X) [DecidablePred fun y : X ↦ M x y = 1] :
    (M * Mᵀ) x x = ((Finset.univ.filter fun y : X ↦ M x y = 1).card : ℂ) := by
  classical
  rw [mul_apply_eq_card_filter hM hM.transpose x x]
  congr 2; ext y; simp [Matrix.transpose_apply]

/-- For a $\{0, 1\}$-matrix $M$ over $\mathbb{C}$, $(M^{\mathsf{T}} M)_{y, y}$ counts the
$1$-entries in column $y$. -/
lemma transpose_mul_diag_eq_card_filter [Fintype X] {M : Matrix X X ℂ} (hM : IsZeroOneMatrix M)
    (y : X) [DecidablePred fun x : X ↦ M x y = 1] :
    (Mᵀ * M) y y = ((Finset.univ.filter fun x : X ↦ M x y = 1).card : ℂ) := by
  classical
  rw [mul_apply_eq_card_filter hM.transpose hM y y]
  congr 2; ext x; simp [Matrix.transpose_apply]

/-- Diagonal $M M^{\mathsf{T}}$ characterization of thinness for complex $\{0, 1\}$-matrices. -/
lemma isThinMatrix_iff_mul_transpose_diag_le_one [Fintype X] {M : Matrix X X ℂ}
    (hM : IsZeroOneMatrix M) :
    IsThinMatrix M ↔ (∀ x, (M * Mᵀ) x x = 0 ∨ (M * Mᵀ) x x = 1) ∧
      (∀ y, (Mᵀ * M) y y = 0 ∨ (Mᵀ * M) y y = 1) := by
  classical
  rw [isThinMatrix_iff_card_le_one]
  refine and_congr (forall_congr' fun x ↦ ?_) (forall_congr' fun y ↦ ?_)
  · rw [mul_transpose_diag_eq_card_filter hM x]; norm_cast; omega
  · rw [transpose_mul_diag_eq_card_filter hM y]; norm_cast; omega

/-- The identity matrix $I_X$ is thin whenever $1 \ne 0$ in $R$. -/
lemma isThinMatrix_one [DecidableEq X] [Zero R] [One R] [NeZero (1 : R)] :
    IsThinMatrix (1 : Matrix X X R) := by
  have h10 : (1 : R) ≠ 0 := NeZero.ne 1
  refine ⟨fun x y₁ hy₁ y₂ hy₂ ↦ ?_, fun y x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · have h1 : x = y₁ := by by_contra hne; simp [Matrix.one_apply_ne hne] at hy₁
    have h2 : x = y₂ := by by_contra hne; simp [Matrix.one_apply_ne hne] at hy₂
    exact h1.symm.trans h2
  · have h1 : x₁ = y := by by_contra hne; simp [Matrix.one_apply_ne hne] at hx₁
    have h2 : x₂ = y := by by_contra hne; simp [Matrix.one_apply_ne hne] at hx₂
    exact h1.trans h2.symm

/-- Every permutation matrix `σ.toPEquiv.toMatrix` is thin whenever $1 \ne 0$ in $R$. -/
lemma isThinMatrix_toPEquiv [DecidableEq X] [Zero R] [One R] [NeZero (1 : R)]
    (σ : Equiv.Perm X) : IsThinMatrix (σ.toPEquiv.toMatrix : Matrix X X R) := by
  refine ⟨fun x y₁ hy₁ y₂ hy₂ ↦ ?_, fun y x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq] at hy₁ hy₂
    have h1 : σ x = y₁ := by by_contra h; simp [h] at hy₁
    have h2 : σ x = y₂ := by by_contra h; simp [h] at hy₂
    exact h1.symm.trans h2
  · simp only [Set.mem_ofPred_eq, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq] at hx₁ hx₂
    have h1 : σ x₁ = y := by by_contra h; simp [h] at hx₁
    have h2 : σ x₂ = y := by by_contra h; simp [h] at hx₂
    exact σ.injective (h1.trans h2.symm)

/-- Every permutation matrix `σ.permMatrix R` is thin whenever $1 \ne 0$ in $R$. -/
lemma isThinMatrix_permMatrix [DecidableEq X] [Zero R] [One R] [NeZero (1 : R)]
    (σ : Equiv.Perm X) : IsThinMatrix (σ.permMatrix R) := isThinMatrix_toPEquiv σ

/-- On a finite set, a $\{0, 1\}$-matrix is thin with at least one $1$ in every row if and only
if it is a permutation matrix `σ.toPEquiv.toMatrix`. -/
theorem isThinMatrix_and_exists_one_iff_exists_toPEquiv [Finite X] [DecidableEq X] [Zero R]
    [One R] [NeZero (1 : R)] {M : Matrix X X R} (hM : IsZeroOneMatrix M) :
    (IsThinMatrix M ∧ ∀ x, ∃ y, M x y = 1) ↔ ∃ σ : Equiv.Perm X, M = σ.toPEquiv.toMatrix := by
  constructor
  · rintro ⟨hT, hex⟩
    choose f hf using hex
    have hinj : Function.Injective f := fun x₁ x₂ hfx ↦
      hT.col_subsingleton (f x₁) (hf x₁) (hfx ▸ hf x₂)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), Matrix.ext fun x y ↦ ?_⟩
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.ofBijective_apply,
      Option.mem_def, Option.some.injEq]
    by_cases hy : f x = y
    · subst hy; simp [hf x]
    · simp only [hy, ↓reduceIte]
      exact (hM x y).resolve_right fun h1 ↦ hy (hT.row_subsingleton x (hf x) h1)
  · rintro ⟨σ, rfl⟩
    exact ⟨isThinMatrix_toPEquiv σ, fun x ↦ ⟨σ x, by simp⟩⟩

/-- A $\{0, 1\}$-matrix equals $I_X$ iff it is thin and has entry $1$ on the diagonal. -/
theorem eq_one_iff_isThinMatrix_of_diag [DecidableEq X] [Zero R] [One R] [NeZero (1 : R)]
    {M : Matrix X X R} (hM : IsZeroOneMatrix M) :
    M = 1 ↔ IsThinMatrix M ∧ ∀ x, M x x = 1 := by
  refine ⟨by rintro rfl; exact ⟨isThinMatrix_one, fun x ↦ Matrix.one_apply_eq x⟩,
    fun ⟨hT, hdiag⟩ ↦ Matrix.ext fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp [hdiag x]
  · simp only [Matrix.one_apply_ne hxy]
    exact (hM x y).resolve_right fun h1 ↦ hxy (hT.row_subsingleton x (hdiag x) h1)

end ThinMatrixDefs

section CoherentConfigFibers
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- A coherent configuration $(A_i)_{i \in I}$ is *thin* if every basis matrix $A_i$ is thin. -/
@[expose] def IsThinCoherentConfig (A : I → Matrix X X ℂ) : Prop :=
  IsCoherentConfig A ∧ ∀ i, IsThinMatrix (A i)

/-- Definitional unfolding of `AssociationScheme.IsThinCoherentConfig`. -/
lemma isThinCoherentConfig_def (A : I → Matrix X X ℂ) :
    IsThinCoherentConfig A = (IsCoherentConfig A ∧ ∀ i, IsThinMatrix (A i)) := rfl

/-- Characterization of `AssociationScheme.IsThinCoherentConfig`. -/
@[simp, grind =] lemma isThinCoherentConfig_iff {A : I → Matrix X X ℂ} :
    IsThinCoherentConfig A ↔ IsCoherentConfig A ∧ ∀ i, IsThinMatrix (A i) := Iff.rfl

/-- Underlying coherent configuration of a thin coherent configuration. -/
lemma IsThinCoherentConfig.isCoherentConfig {A : I → Matrix X X ℂ} (hT : IsThinCoherentConfig A) :
    IsCoherentConfig A := hT.1

/-- Every basis matrix of a thin coherent configuration is thin. -/
lemma IsThinCoherentConfig.isThinMatrix {A : I → Matrix X X ℂ} (hT : IsThinCoherentConfig A)
    (i : I) : IsThinMatrix (A i) := hT.2 i

/-- Reindexing invariance of `AssociationScheme.IsThinCoherentConfig`. -/
theorem IsThinCoherentConfig.reindex {J : Type*} [Fintype J] {A : I → Matrix X X ℂ}
    (hT : IsThinCoherentConfig A) (e : J ≃ I) : IsThinCoherentConfig (A ∘ e) :=
  ⟨hT.1.reindex e, fun j ↦ hT.2 (e j)⟩

section GeneralConfigAPI
variable {A : I → Matrix X X ℂ}

/-- Unique transpose index $i' \in I$ satisfying $(A_i)^{\mathsf{T}} = A_{i'}$. -/
@[expose] noncomputable def configTransposeIndex (hC : IsCoherentConfig A) (i : I) : I :=
  Classical.choose (hC.exists_transpose i)

/-- Definitional unfolding of `AssociationScheme.configTransposeIndex`. -/
lemma configTransposeIndex_def (hC : IsCoherentConfig A) (i : I) :
    configTransposeIndex hC i = Classical.choose (hC.exists_transpose i) := rfl

/-- Defining transpose identity $(A_i)^{\mathsf{T}} = A_{i'}$ for a coherent configuration. -/
lemma configTranspose_eq (hC : IsCoherentConfig A) (i : I) :
    (A i)ᵀ = A (configTransposeIndex hC i) := Classical.choose_spec (hC.exists_transpose i)

/-- The transpose index map of a coherent configuration is an involution. -/
@[simp] lemma configTransposeIndex_involutive (hC : IsCoherentConfig A) (i : I) :
    configTransposeIndex hC (configTransposeIndex hC i) = i :=
  hC.injective
    (by rw [← configTranspose_eq hC, ← configTranspose_eq hC, Matrix.transpose_transpose])

private lemma sum_smul_apply_of_one {c : I → ℂ} (hC : IsCoherentConfig A) {k : I} {x y : X}
    (hk : A k x y = 1) : (∑ m, c m • A m) x y = c k := by
  rw [Matrix.sum_apply, Finset.sum_eq_single k]
  · simp [hk]
  · exact fun m _ hmk ↦ by
      simp [apply_eq_zero_of_ne_of_sum_allOnes hC.isZeroOneMatrix hC.sum_eq_allOnes hk hmk]
  · exact fun habs ↦ absurd (Finset.mem_univ k) habs

/-- Uniqueness of structure constants $p_{ij}^k$ in a coherent configuration. -/
lemma eq_intersectionNumber_of_config_mul (hC : IsCoherentConfig A) {i j : I} {p : I → ℂ}
    (hp : A i * A j = ∑ k, p k • A k) (k : I) : p k = (intersectionNumber A i j k : ℂ) := by
  have hex : ∃ q : X × X, A k q.1 q.2 = 1 :=
    let ⟨x, y, h⟩ := exists_apply_eq_one_of_ne_zero (hC.isZeroOneMatrix k) (hC.ne_zero k)
    ⟨(x, y), h⟩
  have hlhs := congr_fun (congr_fun hp hex.choose.1) hex.choose.2
  rw [mul_apply_eq_card_filter (hC.isZeroOneMatrix i) (hC.isZeroOneMatrix j),
    sum_smul_apply_of_one hC hex.choose_spec] at hlhs
  rw [← hlhs, intersectionNumber_def]; simp only [hex, ↓reduceDIte]; congr 2; ext z; simp

/-- Multiplication law $A_i A_j = \sum_k p_{ij}^k A_k$ in a coherent configuration. -/
lemma config_mul_eq_sum_intersectionNumber (hC : IsCoherentConfig A) (i j : I) :
    A i * A j = ∑ k, (intersectionNumber A i j k : ℂ) • A k :=
  let ⟨p, hp⟩ := hC.exists_mul_eq_sum i j
  hp.trans (Finset.sum_congr rfl fun k _ ↦ by rw [eq_intersectionNumber_of_config_mul hC hp k])

/-- Diagonal index set $S \subseteq I$ of a coherent configuration. -/
@[expose] noncomputable def configDiagFinset (_hC : IsCoherentConfig A) : Finset I :=
  @Finset.filter I (fun i ↦ ∃ x : X, A i x x = 1) (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `AssociationScheme.configDiagFinset`. -/
lemma configDiagFinset_def (hC : IsCoherentConfig A) :
    configDiagFinset hC = @Finset.filter I (fun i ↦ ∃ x : X, A i x x = 1)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

/-- Membership characterization of `AssociationScheme.configDiagFinset`. -/
@[simp, grind =] lemma mem_configDiagFinset_iff (hC : IsCoherentConfig A) {i : I} :
    i ∈ configDiagFinset hC ↔ ∃ x : X, A i x x = 1 := by
  classical simp [configDiagFinset_def]

/-- Any subset $s \subseteq I$ summing to $I_X$ coincides with `configDiagFinset hC`. -/
lemma eq_configDiagFinset_of_sum_eq_one (hC : IsCoherentConfig A) {s : Finset I}
    (hs : ∑ i ∈ s, A i = 1) : s = configDiagFinset hC := by
  classical
  ext i; rw [mem_configDiagFinset_iff]
  refine ⟨fun his ↦ ?_, fun ⟨x, hxx⟩ ↦ by_contra fun hnot ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero (hC.isZeroOneMatrix i) (hC.ne_zero i)
    have hdiag : x = y := by_contra fun hne ↦ by
      have hev := congr_fun (congr_fun hs x) y
      rw [Matrix.sum_apply, Matrix.one_apply_ne hne, Finset.sum_eq_single i] at hev
      · exact one_ne_zero (hxy.symm.trans hev)
      · exact fun j _ hji ↦
          apply_eq_zero_of_ne_of_sum_allOnes hC.isZeroOneMatrix hC.sum_eq_allOnes hxy hji
      · exact fun habs ↦ absurd his habs
    subst hdiag; exact ⟨x, hxy⟩
  · have hev := congr_fun (congr_fun hs x) x
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at hev
    have h0 : ∑ j ∈ s, A j x x = 0 := Finset.sum_eq_zero fun j hj ↦
      apply_eq_zero_of_ne_of_sum_allOnes hC.isZeroOneMatrix hC.sum_eq_allOnes hxx
        fun heq ↦ hnot (heq ▸ hj)
    exact zero_ne_one (h0.symm.trans hev)

/-- The diagonal basic matrices of a coherent configuration sum to $I_X$. -/
lemma sum_configDiagFinset_eq_one (hC : IsCoherentConfig A) :
    ∑ i ∈ configDiagFinset hC, A i = 1 := by
  obtain ⟨s, hs⟩ := hC.exists_sum_eq_one; rwa [← eq_configDiagFinset_of_sum_eq_one hC hs]

/-- Every diagonal basic matrix is supported on the diagonal. -/
lemma eq_of_mem_configDiagFinset_of_apply_eq_one (hC : IsCoherentConfig A) {k : I}
    (hk : k ∈ configDiagFinset hC) {x y : X} (hxy : A k x y = 1) : x = y := by_contra fun hne ↦ by
  have hev := congr_fun (congr_fun (sum_configDiagFinset_eq_one hC) x) y
  rw [Matrix.sum_apply, Matrix.one_apply_ne hne, Finset.sum_eq_single k] at hev
  · exact one_ne_zero (hxy.symm.trans hev)
  · exact fun j _ hjk ↦
      apply_eq_zero_of_ne_of_sum_allOnes hC.isZeroOneMatrix hC.sum_eq_allOnes hxy hjk
  · exact fun habs ↦ absurd hk habs

private lemma diag_mul_apply (hC : IsCoherentConfig A) {k : I} (hk : k ∈ configDiagFinset hC)
    (M : Matrix X X ℂ) (x y : X) : (A k * M) x y = A k x x * M x y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · intro z _ hzx
    have h0 : A k x z = 0 := (hC.isZeroOneMatrix k x z).resolve_right fun h1 ↦
      hzx (eq_of_mem_configDiagFinset_of_apply_eq_one hC hk h1).symm
    simp [h0]
  · exact fun habs ↦ absurd (Finset.mem_univ x) habs

/-- The unique diagonal index $k \in I$ with $(A_k)_{x, x} = 1$ for a vertex $x \in X$. -/
@[expose] noncomputable def configDiagIndex (hC : IsCoherentConfig A) (x : X) : I :=
  Classical.choose (hC.existsUnique_apply_eq_one x x)

/-- Definitional unfolding of `AssociationScheme.configDiagIndex`. -/
lemma configDiagIndex_def (hC : IsCoherentConfig A) (x : X) :
    configDiagIndex hC x = Classical.choose (hC.existsUnique_apply_eq_one x x) := rfl

/-- Evaluation of the diagonal index matrix at $(x, x)$. -/
lemma apply_configDiagIndex (hC : IsCoherentConfig A) (x : X) :
    A (configDiagIndex hC x) x x = 1 :=
  (Classical.choose_spec (hC.existsUnique_apply_eq_one x x)).1

/-- Uniqueness characterization of `AssociationScheme.configDiagIndex`. -/
lemma configDiagIndex_eq_iff (hC : IsCoherentConfig A) {x : X} {k : I} :
    configDiagIndex hC x = k ↔ A k x x = 1 :=
  ⟨fun h ↦ h ▸ apply_configDiagIndex hC x,
    fun hk ↦ ((Classical.choose_spec (hC.existsUnique_apply_eq_one x x)).2 k hk).symm⟩

/-- Every `configDiagIndex hC x` lies in `configDiagFinset hC`. -/
lemma configDiagIndex_mem_diagFinset (hC : IsCoherentConfig A) (x : X) :
    configDiagIndex hC x ∈ configDiagFinset hC :=
  (mem_configDiagFinset_iff hC).mpr ⟨x, apply_configDiagIndex hC x⟩

/-- The fiber $\{x \in X \mid (A_k)_{x, x} = 1\}$ associated to index $k \in I$. -/
@[expose] def configFiber (_hC : IsCoherentConfig A) (k : I) : Set X := {x : X | A k x x = 1}

/-- Definitional unfolding of `AssociationScheme.configFiber`. -/
lemma configFiber_def (hC : IsCoherentConfig A) (k : I) :
    configFiber hC k = {x : X | A k x x = 1} := rfl

/-- Membership characterization of `AssociationScheme.configFiber`. -/
@[simp, grind =] lemma mem_configFiber_iff (hC : IsCoherentConfig A) {k : I} {x : X} :
    x ∈ configFiber hC k ↔ A k x x = 1 := Iff.rfl

/-- Every vertex lies in the fiber of its `configDiagIndex`. -/
lemma mem_configFiber_self (hC : IsCoherentConfig A) (x : X) :
    x ∈ configFiber hC (configDiagIndex hC x) := apply_configDiagIndex hC x

/-- Fiber membership in terms of `configDiagIndex`. -/
lemma configFiber_eq_setOf_diagIndex (hC : IsCoherentConfig A) (k : I) :
    configFiber hC k = {x : X | configDiagIndex hC x = k} := by
  ext x; simp [configDiagIndex_eq_iff]

/-- The unique domain fiber index of a basis matrix $A_i$. -/
@[expose] noncomputable def configDomIndex (hC : IsCoherentConfig A) (i : I) : I :=
  configDiagIndex hC (Classical.choose
    (exists_apply_eq_one_of_ne_zero (hC.isZeroOneMatrix i) (hC.ne_zero i)))

/-- Definitional unfolding of `AssociationScheme.configDomIndex`. -/
lemma configDomIndex_def (hC : IsCoherentConfig A) (i : I) :
    configDomIndex hC i = configDiagIndex hC (Classical.choose
      (exists_apply_eq_one_of_ne_zero (hC.isZeroOneMatrix i) (hC.ne_zero i))) := rfl

/-- The unique codomain fiber index of a basis matrix $A_i$. -/
@[expose] noncomputable def configCodIndex (hC : IsCoherentConfig A) (i : I) : I :=
  configDomIndex hC (configTransposeIndex hC i)

/-- Definitional unfolding of `AssociationScheme.configCodIndex`. -/
lemma configCodIndex_def (hC : IsCoherentConfig A) (i : I) :
    configCodIndex hC i = configDomIndex hC (configTransposeIndex hC i) := rfl

/-- For any basis relation $A_i$, every pair $(x, y)$ with $(A_i)_{x, y} = 1$ has $x$ in the
unique domain fiber `configDomIndex hC i`. -/
lemma configDiagIndex_eq_configDomIndex_of_apply_eq_one (hC : IsCoherentConfig A) {i : I}
    {x y : X} (hxy : A i x y = 1) : configDiagIndex hC x = configDomIndex hC i := by
  let hx0 := exists_apply_eq_one_of_ne_zero (hC.isZeroOneMatrix i) (hC.ne_zero i)
  let x₀ := hx0.choose
  let y₀ := hx0.choose_spec.choose
  have hxy₀ : A i x₀ y₀ = 1 := hx0.choose_spec.choose_spec
  let k := configDiagIndex hC x₀
  have hkdiag : k ∈ configDiagFinset hC := configDiagIndex_mem_diagFinset hC x₀
  have hmul₀ : (A k * A i) x₀ y₀ = 1 := by
    rw [diag_mul_apply hC hkdiag, apply_configDiagIndex hC x₀, hxy₀, mul_one]
  have hp : (intersectionNumber A k i i : ℂ) = 1 := by
    have hev := congr_fun (congr_fun (config_mul_eq_sum_intersectionNumber hC k i) x₀) y₀
    rw [sum_smul_apply_of_one hC hxy₀, hmul₀] at hev; exact hev.symm
  have hmul : (A k * A i) x y = 1 := by
    have hev := congr_fun (congr_fun (config_mul_eq_sum_intersectionNumber hC k i) x) y
    rw [sum_smul_apply_of_one hC hxy, hp] at hev; exact hev
  rw [diag_mul_apply hC hkdiag, hxy, mul_one] at hmul
  exact (configDiagIndex_eq_iff hC).mpr hmul

/-- For any basis relation $A_i$, every pair $(x, y)$ with $(A_i)_{x, y} = 1$ has $y$ in the
unique codomain fiber `configCodIndex hC i`. -/
lemma configDiagIndex_eq_configCodIndex_of_apply_eq_one (hC : IsCoherentConfig A) {i : I}
    {x y : X} (hxy : A i x y = 1) : configDiagIndex hC y = configCodIndex hC i :=
  configDiagIndex_eq_configDomIndex_of_apply_eq_one hC <| by
    rw [← configTranspose_eq hC, Matrix.transpose_apply, hxy]

/-- The domain index `configDomIndex hC i` lies in `configDiagFinset hC`. -/
lemma configDomIndex_mem_diagFinset (hC : IsCoherentConfig A) (i : I) :
    configDomIndex hC i ∈ configDiagFinset hC := configDiagIndex_mem_diagFinset hC _

/-- The codomain index `configCodIndex hC i` lies in `configDiagFinset hC`. -/
lemma configCodIndex_mem_diagFinset (hC : IsCoherentConfig A) (i : I) :
    configCodIndex hC i ∈ configDiagFinset hC := configDomIndex_mem_diagFinset hC _

/-- Domain index of the transpose relation equals the codomain index. -/
@[simp] lemma configDomIndex_transposeIndex (hC : IsCoherentConfig A) (i : I) :
    configDomIndex hC (configTransposeIndex hC i) = configCodIndex hC i := rfl

/-- Codomain index of the transpose relation equals the domain index. -/
@[simp] lemma configCodIndex_transposeIndex (hC : IsCoherentConfig A) (i : I) :
    configCodIndex hC (configTransposeIndex hC i) = configDomIndex hC i := by
  simp [configCodIndex_def]

/-- For a diagonal index $k$, both domain and codomain indices equal $k$. -/
lemma configDomIndex_of_mem_diagFinset (hC : IsCoherentConfig A) {k : I}
    (hk : k ∈ configDiagFinset hC) : configDomIndex hC k = k := by
  obtain ⟨x, hx⟩ := (mem_configDiagFinset_iff hC).mp hk
  exact (configDiagIndex_eq_configDomIndex_of_apply_eq_one hC hx).symm.trans
    ((configDiagIndex_eq_iff hC).mpr hx)

/-- Diagonal indices are fixed by `configTransposeIndex`. -/
lemma configTransposeIndex_of_mem_diagFinset (hC : IsCoherentConfig A) {k : I}
    (hk : k ∈ configDiagFinset hC) : configTransposeIndex hC k = k := by
  refine hC.injective ?_; rw [← configTranspose_eq hC]; ext x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · have h1 := (hC.isZeroOneMatrix k x y).resolve_right fun h ↦
      hxy (eq_of_mem_configDiagFinset_of_apply_eq_one hC hk h)
    have h2 := (hC.isZeroOneMatrix k y x).resolve_right fun h ↦
      hxy (eq_of_mem_configDiagFinset_of_apply_eq_one hC hk h).symm
    simp [Matrix.transpose_apply, h1, h2]

/-- In any coherent configuration, the number of $1$-entries in row $x$ of $A_i$ equals
$p_{i, i'}^{\mathrm{diag}(x)}$, hence is constant on each fiber. -/
lemma card_row_filter_eq_intersectionNumber (hC : IsCoherentConfig A) (i : I) (x : X)
    [DecidablePred fun y : X ↦ A i x y = 1] :
    (Finset.univ.filter fun y : X ↦ A i x y = 1).card =
      intersectionNumber A i (configTransposeIndex hC i) (configDiagIndex hC x) := by
  have hev := congr_fun (congr_fun
    (config_mul_eq_sum_intersectionNumber hC i (configTransposeIndex hC i)) x) x
  rw [← configTranspose_eq hC, mul_transpose_diag_eq_card_filter (hC.isZeroOneMatrix i),
    sum_smul_apply_of_one hC (apply_configDiagIndex hC x)] at hev
  exact Nat.cast_injective hev

/-- Row support of $A_i$ coincides with the domain fiber
`configFiber hC (configDomIndex hC i)`. -/
theorem rowSupport_eq_configFiber (hC : IsCoherentConfig A) (i : I) :
    {x : X | ∃ y : X, A i x y = 1} = configFiber hC (configDomIndex hC i) := by
  classical
  ext x; rw [mem_configFiber_iff, ← configDiagIndex_eq_iff hC]
  refine ⟨fun ⟨_, hxy⟩ ↦ configDiagIndex_eq_configDomIndex_of_apply_eq_one hC hxy, fun hdx ↦ ?_⟩
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_apply_eq_one_of_ne_zero (hC.isZeroOneMatrix i) (hC.ne_zero i)
  have hpos : 0 < (Finset.univ.filter fun y : X ↦ A i x y = 1).card := by
    rw [card_row_filter_eq_intersectionNumber hC i x, hdx,
      ← configDiagIndex_eq_configDomIndex_of_apply_eq_one hC hxy₀,
      ← card_row_filter_eq_intersectionNumber hC i x₀]
    exact Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₀⟩⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos; exact ⟨y, (Finset.mem_filter.mp hy).2⟩

/-- Column support of $A_i$ coincides with the codomain fiber
`configFiber hC (configCodIndex hC i)`. -/
theorem colSupport_eq_configFiber (hC : IsCoherentConfig A) (i : I) :
    {y : X | ∃ x : X, A i x y = 1} = configFiber hC (configCodIndex hC i) := by
  have h := rowSupport_eq_configFiber hC (configTransposeIndex hC i)
  rw [← configTranspose_eq hC i] at h; simpa [Matrix.transpose_apply] using h

end GeneralConfigAPI

section ThinFiberBijection
variable {A : I → Matrix X X ℂ}

/-- Every vertex $x$ in the domain fiber of $A_i$ in a thin coherent configuration has a unique
partner $y$ with $(A_i)_{x, y} = 1$, lying in the codomain fiber. -/
theorem IsThinCoherentConfig.existsUnique_of_mem_fiber_dom (hT : IsThinCoherentConfig A) (i : I)
    {x : X} (hx : x ∈ configFiber hT.1 (configDomIndex hT.1 i)) :
    ∃! y : X, A i x y = 1 ∧ y ∈ configFiber hT.1 (configCodIndex hT.1 i) := by
  obtain ⟨y, hy⟩ := (rowSupport_eq_configFiber hT.1 i).symm ▸ hx
  exact ⟨y, ⟨hy, (colSupport_eq_configFiber hT.1 i).symm ▸ ⟨x, hy⟩⟩,
    fun y' ⟨hy', _⟩ ↦ (hT.2 i).row_subsingleton x hy' hy⟩

/-- Every vertex $y$ in the codomain fiber of $A_i$ in a thin coherent configuration has a unique
partner $x$ with $(A_i)_{x, y} = 1$, lying in the domain fiber. -/
theorem IsThinCoherentConfig.existsUnique_of_mem_fiber_cod (hT : IsThinCoherentConfig A) (i : I)
    {y : X} (hy : y ∈ configFiber hT.1 (configCodIndex hT.1 i)) :
    ∃! x : X, A i x y = 1 ∧ x ∈ configFiber hT.1 (configDomIndex hT.1 i) := by
  obtain ⟨x, hx⟩ := (colSupport_eq_configFiber hT.1 i).symm ▸ hy
  exact ⟨x, ⟨hx, (rowSupport_eq_configFiber hT.1 i).symm ▸ ⟨y, hx⟩⟩,
    fun x' ⟨hx', _⟩ ↦ (hT.2 i).col_subsingleton y hx' hx⟩

/-- Every basis relation $A_i$ of a thin coherent configuration defines a bijection between its
domain fiber and codomain fiber. -/
@[expose] noncomputable def IsThinCoherentConfig.fiberEquiv (hT : IsThinCoherentConfig A)
    (i : I) :
    configFiber hT.1 (configDomIndex hT.1 i) ≃ configFiber hT.1 (configCodIndex hT.1 i) where
  toFun x := ⟨Classical.choose (hT.existsUnique_of_mem_fiber_dom i x.property),
    (Classical.choose_spec (hT.existsUnique_of_mem_fiber_dom i x.property)).1.2⟩
  invFun y := ⟨Classical.choose (hT.existsUnique_of_mem_fiber_cod i y.property),
    (Classical.choose_spec (hT.existsUnique_of_mem_fiber_cod i y.property)).1.2⟩
  left_inv x := Subtype.ext <| (hT.2 i).col_subsingleton _
    (Classical.choose_spec (hT.existsUnique_of_mem_fiber_cod i
      (Classical.choose_spec (hT.existsUnique_of_mem_fiber_dom i x.property)).1.2)).1.1
    (Classical.choose_spec (hT.existsUnique_of_mem_fiber_dom i x.property)).1.1
  right_inv y := Subtype.ext <| (hT.2 i).row_subsingleton _
    (Classical.choose_spec (hT.existsUnique_of_mem_fiber_dom i
      (Classical.choose_spec (hT.existsUnique_of_mem_fiber_cod i y.property)).1.2)).1.1
    (Classical.choose_spec (hT.existsUnique_of_mem_fiber_cod i y.property)).1.1

/-- Definitional unfolding of `IsThinCoherentConfig.fiberEquiv`. -/
lemma IsThinCoherentConfig.fiberEquiv_apply_coe (hT : IsThinCoherentConfig A) (i : I)
    (x : configFiber hT.1 (configDomIndex hT.1 i)) :
    (hT.fiberEquiv i x : X) =
        Classical.choose (hT.existsUnique_of_mem_fiber_dom i x.property) := rfl

/-- Evaluation of $A_i$ at $(x, \mathrm{fiberEquiv}_i(x))$ equals $1$. -/
lemma IsThinCoherentConfig.apply_fiberEquiv_eq_one (hT : IsThinCoherentConfig A)
    (i : I) (x : configFiber hT.1 (configDomIndex hT.1 i)) :
    A i x.val (hT.fiberEquiv i x).val = 1 :=
  (Classical.choose_spec (hT.existsUnique_of_mem_fiber_dom i x.property)).1.1

/-- Evaluation of $A_i$ at $(\mathrm{fiberEquiv}_i^{-1}(y), y)$ equals $1$. -/
lemma IsThinCoherentConfig.apply_fiberEquiv_symm_eq_one
    (hT : IsThinCoherentConfig A) (i : I) (y : configFiber hT.1 (configCodIndex hT.1 i)) :
    A i ((hT.fiberEquiv i).symm y).val y.val = 1 :=
  (Classical.choose_spec (hT.existsUnique_of_mem_fiber_cod i y.property)).1.1

/-- Equivalence between `hT.fiberEquiv i x = y` and `A i x.1 y.1 = 1`. -/
lemma IsThinCoherentConfig.fiberEquiv_eq_iff (hT : IsThinCoherentConfig A) (i : I)
    (x : configFiber hT.1 (configDomIndex hT.1 i))
    (y : configFiber hT.1 (configCodIndex hT.1 i)) :
    hT.fiberEquiv i x = y ↔ A i x.val y.val = 1 :=
  ⟨fun h ↦ h ▸ hT.apply_fiberEquiv_eq_one i x,
    fun h ↦ Subtype.ext ((hT.2 i).row_subsingleton x.val (hT.apply_fiberEquiv_eq_one i x) h)⟩

/-- Domain and codomain fibers of any basis matrix in a thin coherent configuration have equal
cardinality. -/
theorem IsThinCoherentConfig.card_fiber_eq (hT : IsThinCoherentConfig A) (i : I) :
    Nat.card (configFiber hT.1 (configDomIndex hT.1 i)) =
      Nat.card (configFiber hT.1 (configCodIndex hT.1 i)) := Nat.card_congr (hT.fiberEquiv i)

/-- Any two fibers of a thin coherent configuration have the same cardinality. -/
theorem IsThinCoherentConfig.card_fiber_eq_of_mem_diagFinset (hT : IsThinCoherentConfig A)
    {k₁ k₂ : I} (hk₁ : k₁ ∈ configDiagFinset hT.1) (hk₂ : k₂ ∈ configDiagFinset hT.1) :
    Nat.card (configFiber hT.1 k₁) = Nat.card (configFiber hT.1 k₂) := by
  obtain ⟨x₁, hx₁⟩ := (mem_configDiagFinset_iff hT.1).mp hk₁
  obtain ⟨x₂, hx₂⟩ := (mem_configDiagFinset_iff hT.1).mp hk₂
  obtain ⟨i, hi, _⟩ := hT.1.existsUnique_apply_eq_one x₁ x₂
  have hd : configDomIndex hT.1 i = k₁ :=
    (configDiagIndex_eq_configDomIndex_of_apply_eq_one hT.1 hi).symm.trans
      ((configDiagIndex_eq_iff hT.1).mpr hx₁)
  have hc : configCodIndex hT.1 i = k₂ :=
    (configDiagIndex_eq_configCodIndex_of_apply_eq_one hT.1 hi).symm.trans
      ((configDiagIndex_eq_iff hT.1).mpr hx₂)
  simpa [hd, hc] using hT.card_fiber_eq i

end ThinFiberBijection
end CoherentConfigFibers

/-! ### Section 3: Schurian Theorem for Thin Coherent Configurations -/

section SchurianTheorem
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {A : I → Matrix X X ℂ}

/-- The automorphism group `configAutGroup A` of a thin coherent configuration acts
semiregularly on $X$. -/
theorem IsThinCoherentConfig.semiregular_configAutGroup (hT : IsThinCoherentConfig A)
    (h : configAutGroup A) (x : X) (hx : h • x = x) : h = 1 := by
  ext y
  obtain ⟨i, hi, _⟩ := hT.1.existsUnique_apply_eq_one x y
  have hpres : A i (h.val x) (h.val y) = 1 :=
      ((mem_configAutGroup_iff.mp h.property) i x y).trans hi
  have hx' : h.val x = x := hx
  rw [hx'] at hpres
  exact (hT.2 i).row_subsingleton x hpres hi

/-- Every point stabilizer of `configAutGroup A` in a thin coherent configuration is trivial. -/
theorem IsThinCoherentConfig.stabilizer_configAutGroup_eq_bot (hT : IsThinCoherentConfig A)
    (x : X) : MulAction.stabilizer (configAutGroup A) x = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun h hh ↦ hT.semiregular_configAutGroup h x hh

private noncomputable def fiberTransMap (hT : IsThinCoherentConfig A) {x₁ x₂ : X}
    (hx : configDiagIndex hT.1 x₁ = configDiagIndex hT.1 x₂) (z : X) : X :=
  let j := Classical.choose (hT.1.existsUnique_apply_eq_one x₁ z)
  have hj : A j x₁ z = 1 := (Classical.choose_spec (hT.1.existsUnique_apply_eq_one x₁ z)).1
  have hmem : x₂ ∈ configFiber hT.1 (configDomIndex hT.1 j) := by
    rw [mem_configFiber_iff, ← configDiagIndex_eq_iff hT.1, ← hx]
    exact configDiagIndex_eq_configDomIndex_of_apply_eq_one hT.1 hj
  Classical.choose (hT.existsUnique_of_mem_fiber_dom j hmem)

private lemma fiberTransMap_spec (hT : IsThinCoherentConfig A) {x₁ x₂ : X}
    (hx : configDiagIndex hT.1 x₁ = configDiagIndex hT.1 x₂) (z : X) :
    ∀ j : I, A j x₁ z = 1 → A j x₂ (fiberTransMap hT hx z) = 1 := fun j hj ↦ by
  let j₀ := Classical.choose (hT.1.existsUnique_apply_eq_one x₁ z)
  have hj₀ : A j₀ x₁ z = 1 := (Classical.choose_spec (hT.1.existsUnique_apply_eq_one x₁ z)).1
  rw [(Classical.choose_spec (hT.1.existsUnique_apply_eq_one x₁ z)).2 j hj]
  have hmem : x₂ ∈ configFiber hT.1 (configDomIndex hT.1 j₀) := by
    rw [mem_configFiber_iff, ← configDiagIndex_eq_iff hT.1, ← hx]
    exact configDiagIndex_eq_configDomIndex_of_apply_eq_one hT.1 hj₀
  exact (Classical.choose_spec (hT.existsUnique_of_mem_fiber_dom j₀ hmem)).1.1

private lemma fiberTransMap_comp (hT : IsThinCoherentConfig A) {x₁ x₂ : X}
    (hx : configDiagIndex hT.1 x₁ = configDiagIndex hT.1 x₂) (z : X) :
    fiberTransMap hT hx.symm (fiberTransMap hT hx z) = z := by
  obtain ⟨j, hj, _⟩ := hT.1.existsUnique_apply_eq_one x₁ z
  exact (hT.2 j).row_subsingleton x₁ (fiberTransMap_spec hT hx.symm _ j
    (fiberTransMap_spec hT hx z j hj)) hj

private lemma exists_configAut_of_apply_eq_one (hT : IsThinCoherentConfig A) {i : I}
    {x₁ y₁ x₂ y₂ : X} (h₁ : A i x₁ y₁ = 1) (h₂ : A i x₂ y₂ = 1) :
    ∃ h : configAutGroup A, h • (x₁, y₁) = (x₂, y₂) := by
  have hx : configDiagIndex hT.1 x₁ = configDiagIndex hT.1 x₂ :=
    (configDiagIndex_eq_configDomIndex_of_apply_eq_one hT.1 h₁).trans
      (configDiagIndex_eq_configDomIndex_of_apply_eq_one hT.1 h₂).symm
  let σ : Equiv.Perm X := ⟨fiberTransMap hT hx, fiberTransMap hT hx.symm,
    fiberTransMap_comp hT hx, fiberTransMap_comp hT hx.symm⟩
  have hσ_aut : σ ∈ configAutGroup A := by
    rw [mem_configAutGroup_iff]; intro m u v
    obtain ⟨j₁, hj₁, _⟩ := hT.1.existsUnique_apply_eq_one x₁ u
    obtain ⟨j₂, hj₂, _⟩ := hT.1.existsUnique_apply_eq_one x₁ v
    have hj₁' : A j₁ x₂ (σ u) = 1 := fiberTransMap_spec hT hx u j₁ hj₁
    have hj₂' : A j₂ x₂ (σ v) = 1 := fiberTransMap_spec hT hx v j₂ hj₂
    obtain ⟨k, hk, _⟩ := hT.1.existsUnique_apply_eq_one u v
    obtain ⟨k', hk', _⟩ := hT.1.existsUnique_apply_eq_one (σ u) (σ v)
    let j₁' := configTransposeIndex hT.1 j₁
    have hj₁tr : A j₁' u x₁ = 1 := by rw [← configTranspose_eq hT.1, Matrix.transpose_apply, hj₁]
    have hj₁tr' : A j₁' (σ u) x₂ = 1 := by
      rw [← configTranspose_eq hT.1, Matrix.transpose_apply, hj₁']
    have hp_k' : 1 ≤ intersectionNumber A j₁' j₂ k' := by
      have hev := congr_fun (congr_fun
        (config_mul_eq_sum_intersectionNumber hT.1 j₁' j₂) (σ u)) (σ v)
      rw [sum_smul_apply_of_one hT.1 hk',
        mul_apply_eq_card_filter (hT.1.isZeroOneMatrix j₁') (hT.1.isZeroOneMatrix j₂)] at hev
      have hpos : 0 < (Finset.univ.filter fun z : X ↦
          A j₁' (σ u) z = 1 ∧ A j₂ z (σ v) = 1).card :=
        Finset.card_pos.mpr ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁tr', hj₂'⟩⟩
      have hnat := Nat.cast_injective (R := ℂ) hev.symm; omega
    have hdom_u : u ∈ configFiber hT.1 (configDomIndex hT.1 k') := by
      rw [mem_configFiber_iff, ← configDiagIndex_eq_iff hT.1]
      exact (configDiagIndex_eq_configCodIndex_of_apply_eq_one hT.1 hj₁).trans
        ((configDiagIndex_eq_configCodIndex_of_apply_eq_one hT.1 hj₁').symm.trans
          (configDiagIndex_eq_configDomIndex_of_apply_eq_one hT.1 hk'))
    obtain ⟨w, ⟨hw, _⟩, _⟩ := hT.existsUnique_of_mem_fiber_dom k' hdom_u
    have hevw := congr_fun (congr_fun (config_mul_eq_sum_intersectionNumber hT.1 j₁' j₂) u) w
    rw [sum_smul_apply_of_one hT.1 hw,
      mul_apply_eq_card_filter (hT.1.isZeroOneMatrix j₁') (hT.1.isZeroOneMatrix j₂)] at hevw
    have hcard : 0 < (Finset.univ.filter fun z : X ↦ A j₁' u z = 1 ∧ A j₂ z w = 1).card := by
      have hnat := Nat.cast_injective (R := ℂ) hevw; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_filter] at hz
    have hwv : w = v := (hT.2 j₂).row_subsingleton x₁
      (((hT.2 j₁').row_subsingleton u hz.2.1 hj₁tr) ▸ hz.2.2) hj₂
    have hk'k : k' = k :=
      ((Classical.choose_spec (hT.1.existsUnique_apply_eq_one u v)).2 k' (hwv ▸ hw)).trans
        ((Classical.choose_spec (hT.1.existsUnique_apply_eq_one u v)).2 k hk).symm
    rw [hk'k] at hk'
    by_cases hm : m = k
    · subst hm; exact hk'.trans hk.symm
    · exact (apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes hk'
        hm).trans (apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes hk
        hm).symm
  refine ⟨⟨σ, hσ_aut⟩, Prod.ext ?_ ?_⟩
  · exact (hT.2 _).row_subsingleton x₂
      (fiberTransMap_spec hT hx x₁ _ (apply_configDiagIndex hT.1 x₁))
      (hx ▸ apply_configDiagIndex hT.1 x₂)
  · exact (hT.2 i).row_subsingleton x₂ (fiberTransMap_spec hT hx y₁ i h₁) h₂

/-- Canonical bijection `Orbital (configAutGroup A) X ≃ I` between the $2$-orbits of the
automorphism group and the basis relations of a thin coherent configuration. -/
@[expose] noncomputable def IsThinCoherentConfig.orbitalEquiv (hT : IsThinCoherentConfig A) :
    Orbital (configAutGroup A) X ≃ I where
  toFun := Quotient.lift
    (fun p : X × X ↦ Classical.choose (hT.1.existsUnique_apply_eq_one p.1 p.2))
    fun p₁ p₂ ⟨h, hh⟩ ↦ by
      have hp2 := (Classical.choose_spec (hT.1.existsUnique_apply_eq_one p₂.1 p₂.2)).1
      have hpres : A (Classical.choose (hT.1.existsUnique_apply_eq_one p₂.1 p₂.2)) p₁.1 p₁.2 =
          1 := by
        rw [← hh]; exact ((mem_configAutGroup_iff.mp h.property) _ p₂.1 p₂.2).trans hp2
      exact ((Classical.choose_spec (hT.1.existsUnique_apply_eq_one p₁.1 p₁.2)).2 _ hpres).symm
  invFun i :=
    let hex := exists_apply_eq_one_of_ne_zero (hT.1.isZeroOneMatrix i) (hT.1.ne_zero i)
    Quotient.mk (MulAction.orbitRel (configAutGroup A) (X × X))
      (hex.choose, hex.choose_spec.choose)
  left_inv ω := Quotient.inductionOn ω fun ⟨x, y⟩ ↦ by
    dsimp only
    let i := Classical.choose (hT.1.existsUnique_apply_eq_one x y)
    have hxy := (Classical.choose_spec (hT.1.existsUnique_apply_eq_one x y)).1
    let hex := exists_apply_eq_one_of_ne_zero (hT.1.isZeroOneMatrix i) (hT.1.ne_zero i)
    obtain ⟨h, hh⟩ := exists_configAut_of_apply_eq_one hT hxy hex.choose_spec.choose_spec
    exact Quotient.sound ⟨h, hh⟩
  right_inv i := by
    dsimp only
    let hex := exists_apply_eq_one_of_ne_zero (hT.1.isZeroOneMatrix i) (hT.1.ne_zero i)
    exact ((Classical.choose_spec (hT.1.existsUnique_apply_eq_one
      hex.choose hex.choose_spec.choose)).2 i hex.choose_spec.choose_spec).symm

/-- Evaluation of `A (hT.orbitalEquiv ⟦(x, y)⟧) x y` equals `1`. -/
lemma IsThinCoherentConfig.apply_orbitalEquiv_mk (hT : IsThinCoherentConfig A) (x y : X) :
    A (hT.orbitalEquiv (Quotient.mk (MulAction.orbitRel (configAutGroup A) (X × X)) (x, y)))
      x y = 1 :=
  (Classical.choose_spec (hT.1.existsUnique_apply_eq_one x y)).1

/-- Each orbital adjacency matrix of `configAutGroup A` equals `A (hT.orbitalEquiv ω)`. -/
theorem IsThinCoherentConfig.orbitalAdjMatrix_orbitalEquiv (hT : IsThinCoherentConfig A)
    (ω : Orbital (configAutGroup A) X) :
    orbitalAdjMatrix (configAutGroup A) X ω = A (hT.orbitalEquiv ω) := by
  refine Quotient.inductionOn ω fun ⟨x₀, y₀⟩ ↦ ?_
  let q : Orbital (configAutGroup A) X :=
    Quotient.mk (MulAction.orbitRel (configAutGroup A) (X × X)) (x₀, y₀)
  have hq : A (hT.orbitalEquiv q) x₀ y₀ = 1 := hT.apply_orbitalEquiv_mk x₀ y₀
  rw [orbitalAdjMatrix_def, ← (hT.1.isZeroOneMatrix (hT.orbitalEquiv q)).relAdjMatrix_matrixRel]
  congr 1; ext ⟨x, y⟩
  simp only [MulAction.orbitRel.Quotient.mem_orbit, mem_matrixRel_iff]
  refine ⟨fun heq ↦ ?_, fun hxy ↦ ?_⟩
  · obtain ⟨h, hh⟩ := Quotient.exact heq
    have h1 := ((mem_configAutGroup_iff.mp h.property) (hT.orbitalEquiv q) x₀ y₀).trans hq
    have hfx : h.val x₀ = x := congr_arg Prod.fst hh
    have hfy : h.val y₀ = y := congr_arg Prod.snd hh
    rwa [hfx, hfy] at h1
  · obtain ⟨h, hh⟩ := exists_configAut_of_apply_eq_one hT hxy hq
    exact Quotient.sound ⟨h⁻¹, by dsimp only; rw [← hh]; exact inv_smul_smul h (x, y)⟩

/-- The coherent algebra of a thin coherent configuration equals the coherent algebra of the
$2$-orbit configuration of its automorphism group. -/
theorem IsThinCoherentConfig.coherentAlgebra_eq_orbital (hT : IsThinCoherentConfig A)
    [Fintype (Orbital (configAutGroup A) X)] :
    CoherentAlgebra.ofIsCoherentConfig hT.1 =
      CoherentAlgebra.ofIsCoherentConfig (isCoherentConfig_orbital (configAutGroup A) X) := by
  refine CoherentAlgebra.ext (SetLike.ext fun M ↦ ?_)
  simp only [CoherentAlgebra.mem_toSubalgebra, CoherentAlgebra.mem_ofIsCoherentConfig_iff]
  have hfun : orbitalAdjMatrix (configAutGroup A) X = A ∘ hT.orbitalEquiv :=
    funext hT.orbitalAdjMatrix_orbitalEquiv
  rw [hfun, Set.range_comp, hT.orbitalEquiv.range_eq_univ, Set.image_univ]

/-- **Schurian characterization of thin coherent configurations** (Chen--Ponomarenko Ex. 2.7.35):
for any thin coherent configuration $(A_i)_{i \in I}$ on $X$, the automorphism group
$H = \mathrm{Aut}(A)$ acts semiregularly on $X$, its orbitals correspond bijectively to $I$
preserving adjacency matrices, and its orbital coherent algebra coincides with that of $A$. -/
theorem IsThinCoherentConfig.exists_semiregular_orbital (hT : IsThinCoherentConfig A)
    [Fintype (Orbital (configAutGroup A) X)] :
    (∀ (h : configAutGroup A) (x : X), h • x = x → h = 1) ∧
      (∀ x : X, MulAction.stabilizer (configAutGroup A) x = ⊥) ∧
      (∃ e : Orbital (configAutGroup A) X ≃ I,
        ∀ ω, orbitalAdjMatrix (configAutGroup A) X ω = A (e ω)) ∧
      CoherentAlgebra.ofIsCoherentConfig hT.1 =
        CoherentAlgebra.ofIsCoherentConfig (isCoherentConfig_orbital (configAutGroup A) X) :=
  ⟨hT.semiregular_configAutGroup, hT.stabilizer_configAutGroup_eq_bot,
    ⟨hT.orbitalEquiv, hT.orbitalAdjMatrix_orbitalEquiv⟩, hT.coherentAlgebra_eq_orbital⟩

end SchurianTheorem

section OrbitalConverse

/-- **Converse Schurian theorem**: if a group $H$ acts semiregularly on a finite set $X$, then the
$2$-orbit coherent configuration `(orbitalAdjMatrix H X)` is thin. -/
theorem isThinCoherentConfig_orbital (H X : Type*) [Group H] [Fintype X] [DecidableEq X]
    [MulAction H X] [Fintype (Orbital H X)]
    (hsemi : ∀ (h : H) (x : X), h • x = x → h = 1) :
    IsThinCoherentConfig (orbitalAdjMatrix H X) := by
  refine ⟨isCoherentConfig_orbital H X, fun ω ↦
    ⟨fun x y₁ hy₁ y₂ hy₂ ↦ ?_, fun y x₁ hx₁ x₂ hx₂ ↦ ?_⟩⟩
  · simp only [Set.mem_ofPred_eq, orbitalAdjMatrix_def, ← mem_matrixRel_iff,
      matrixRel_relAdjMatrix, MulAction.orbitRel.Quotient.mem_orbit] at hy₁ hy₂
    obtain ⟨h, hh⟩ := Quotient.exact (hy₁.trans hy₂.symm)
    have hy : h • y₂ = y₁ := congr_arg Prod.snd hh
    rw [hsemi h x (congr_arg Prod.fst hh), one_smul] at hy; exact hy.symm
  · simp only [Set.mem_ofPred_eq, orbitalAdjMatrix_def, ← mem_matrixRel_iff,
      matrixRel_relAdjMatrix, MulAction.orbitRel.Quotient.mem_orbit] at hx₁ hx₂
    obtain ⟨h, hh⟩ := Quotient.exact (hx₁.trans hx₂.symm)
    have hx : h • x₂ = x₁ := congr_arg Prod.fst hh
    rw [hsemi h y (congr_arg Prod.snd hh), one_smul] at hx; exact hx.symm

/-- Semiregularity via trivial point stabilizers yields a thin $2$-orbit coherent
configuration. -/
theorem isThinCoherentConfig_orbital_of_stabilizer_eq_bot (H X : Type*) [Group H] [Fintype X]
    [DecidableEq X] [MulAction H X] [Fintype (Orbital H X)]
    (hstab : ∀ x : X, MulAction.stabilizer H x = ⊥) :
    IsThinCoherentConfig (orbitalAdjMatrix H X) :=
  isThinCoherentConfig_orbital H X fun _ x hx ↦
    Subgroup.mem_bot.mp ((hstab x).le (MulAction.mem_stabilizer_iff.mpr hx))

/-- For a faithful group action $H \curvearrowright X$, the $2$-orbit coherent configuration is
thin if and only if $H$ acts semiregularly on $X$. -/
theorem isThinCoherentConfig_orbital_iff (H X : Type*) [Group H] [Fintype X] [DecidableEq X]
    [MulAction H X] [FaithfulSMul H X] [Fintype (Orbital H X)] :
    IsThinCoherentConfig (orbitalAdjMatrix H X) ↔ ∀ (h : H) (x : X), h • x = x → h = 1 := by
  refine ⟨fun hT h x hx ↦ FaithfulSMul.eq_of_smul_eq_smul (α := X) fun y ↦ ?_,
    isThinCoherentConfig_orbital H X⟩
  let ω : Orbital H X := Quotient.mk (MulAction.orbitRel H (X × X)) (x, y)
  have h1 : orbitalAdjMatrix H X ω x y = 1 := by
    rw [orbitalAdjMatrix_def]
    exact relAdjMatrix_apply_of_mem (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
  have h2 : orbitalAdjMatrix H X ω x (h • y) = 1 := by
    rw [orbitalAdjMatrix_def]
    exact relAdjMatrix_apply_of_mem
      (MulAction.orbitRel.Quotient.mem_orbit.mpr (Quotient.sound ⟨h, Prod.ext hx rfl⟩))
  simpa using (hT.2 ω).row_subsingleton x h2 h1

end OrbitalConverse

/-! ### Section 4: Thin Association Schemes and Regular Group Schemes -/

section ThinAssociationSchemes
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

/-- An association scheme $(A_i)_{i \in I}$ on $X$ is *thin* if every basis matrix $A_i$ is thin
(equivalently, every relation has valency $1$). -/
@[expose] def IsThinAssociationScheme (i₀ : I) (A : I → Matrix X X ℂ) : Prop :=
  IsAssociationScheme i₀ A ∧ ∀ i, IsThinMatrix (A i)

/-- Definitional unfolding of `AssociationScheme.IsThinAssociationScheme`. -/
lemma isThinAssociationScheme_def (i₀ : I) (A : I → Matrix X X ℂ) :
    IsThinAssociationScheme i₀ A = (IsAssociationScheme i₀ A ∧ ∀ i, IsThinMatrix (A i)) := rfl

/-- Characterization of `AssociationScheme.IsThinAssociationScheme`. -/
@[simp, grind =] lemma isThinAssociationScheme_iff {i₀ : I} {A : I → Matrix X X ℂ} :
    IsThinAssociationScheme i₀ A ↔ IsAssociationScheme i₀ A ∧ ∀ i, IsThinMatrix (A i) := Iff.rfl

/-- Underlying association scheme of a thin association scheme. -/
lemma IsThinAssociationScheme.isAssociationScheme {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsThinAssociationScheme i₀ A) : IsAssociationScheme i₀ A := hA.1

/-- Underlying thin coherent configuration of a thin association scheme. -/
lemma IsThinAssociationScheme.isThinCoherentConfig {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsThinAssociationScheme i₀ A) : IsThinCoherentConfig A :=
  ⟨hA.1.isCoherentConfig, hA.2⟩

/-- Every basis matrix of a thin association scheme is thin. -/
lemma IsThinAssociationScheme.isThinMatrix {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsThinAssociationScheme i₀ A) (i : I) : IsThinMatrix (A i) := hA.2 i

/-- A thin association scheme is precisely a homogeneous thin coherent configuration with
$A_{i_0} = I_X$. -/
theorem isThinAssociationScheme_iff_isThinCoherentConfig {i₀ : I} {A : I → Matrix X X ℂ} :
    IsThinAssociationScheme i₀ A ↔ IsThinCoherentConfig A ∧ A i₀ = 1 := by
  rw [isThinAssociationScheme_iff, isThinCoherentConfig_iff,
    isAssociationScheme_iff_isCoherentConfig]
  tauto

/-- Reindexing invariance of `AssociationScheme.IsThinAssociationScheme`. -/
theorem IsThinAssociationScheme.reindex {J : Type*} [Fintype J] {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsThinAssociationScheme i₀ A) {j₀ : J} (e : J ≃ I) (he : e j₀ = i₀) :
    IsThinAssociationScheme j₀ (A ∘ e) := ⟨hA.1.reindex e he, fun j ↦ hA.2 (e j)⟩

/-- Every basis relation in a thin association scheme has valency $k_i = 1$. -/
lemma IsThinAssociationScheme.valency_eq_one {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsThinAssociationScheme i₀ A) (i : I) : valency A i = 1 := by
  classical
  have hpos := hA.1.valency_pos i
  obtain ⟨x⟩ := hA.1.nonempty_vertex
  have hle : (Finset.univ.filter fun y : X ↦ A i x y = 1).card ≤ 1 :=
    (isThinMatrix_iff_card_le_one.mp (hA.2 i)).1 x
  rw [hA.1.card_row_eq_valency i x] at hle; omega

/-- An association scheme is thin if and only if every basis relation has valency $1$. -/
theorem isThinAssociationScheme_iff_valency_eq_one {i₀ : I} {A : I → Matrix X X ℂ} :
    IsThinAssociationScheme i₀ A ↔ IsAssociationScheme i₀ A ∧ ∀ i, valency A i = 1 := by
  classical
  refine ⟨fun hA ↦ ⟨hA.1, hA.valency_eq_one⟩, fun ⟨hA, hval⟩ ↦ ⟨hA, fun i ↦ ?_⟩⟩
  rw [isThinMatrix_iff_card_le_one]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [hA.card_row_eq_valency i x, hval i]
  · have hcol : (Finset.univ.filter fun x : X ↦ A i x y = 1).card =
        valency A (hA.transposeIndex i) := by
      rw [← hA.card_row_eq_valency (hA.transposeIndex i) y]
      congr 1; ext x; simp [← hA.transpose_eq, Matrix.transpose_apply]
    rw [hcol, hval (hA.transposeIndex i)]

/-- An association scheme is thin if and only if every basis matrix is a permutation matrix. -/
theorem isThinAssociationScheme_iff_exists_toPEquiv {i₀ : I} {A : I → Matrix X X ℂ} :
    IsThinAssociationScheme i₀ A ↔
      IsAssociationScheme i₀ A ∧ ∀ i, ∃ σ : Equiv.Perm X, A i = σ.toPEquiv.toMatrix := by
  classical
  refine ⟨fun hA ↦ ⟨hA.1, fun i ↦ ?_⟩, fun ⟨hA, hperm⟩ ↦ ⟨hA, fun i ↦ ?_⟩⟩
  · refine (isThinMatrix_and_exists_one_iff_exists_toPEquiv (hA.1.isZeroOneMatrix i)).mp
      ⟨hA.2 i, fun x ↦ ?_⟩
    have hpos : 0 < (Finset.univ.filter fun y : X ↦ A i x y = 1).card := by
      rw [hA.1.card_row_eq_valency i x]; exact hA.1.valency_pos i
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos; exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  · obtain ⟨σ, hσ⟩ := hperm i; exact hσ ▸ isThinMatrix_toPEquiv σ

/-- For any thin association scheme on $X$, `configAutGroup A` acts transitively on $X$. -/
theorem IsThinAssociationScheme.isPretransitive_configAutGroup {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsThinAssociationScheme i₀ A) : MulAction.IsPretransitive (configAutGroup A) X := by
  refine ⟨fun x₁ x₂ ↦ ?_⟩
  obtain ⟨i, hi, _⟩ := hA.1.existsUnique_apply_eq_one x₁ x₂
  obtain ⟨σ, hσ⟩ := (isThinAssociationScheme_iff_exists_toPEquiv.mp hA).2 i
  have hy₂ : A i x₂ (σ x₂) = 1 := by simp [hσ, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  obtain ⟨h, hh⟩ := exists_configAut_of_apply_eq_one hA.isThinCoherentConfig hi hy₂
  exact ⟨h, congr_arg Prod.fst hh⟩

/-- The automorphism group of a thin association scheme has cardinality equal to $|X|$. -/
theorem IsThinAssociationScheme.card_configAutGroup {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsThinAssociationScheme i₀ A) :
    Nat.card (configAutGroup A) = Fintype.card X := by
  obtain ⟨x₀⟩ := hA.1.nonempty_vertex
  have _ := hA.isPretransitive_configAutGroup
  have hbij : Function.Bijective (fun h : configAutGroup A ↦ h • x₀) :=
    ⟨fun h₁ h₂ heq ↦ by
      have heq' : h₂ • x₀ = h₁ • x₀ := heq.symm
      have hfix : (h₁⁻¹ * h₂) • x₀ = x₀ := by rw [mul_smul, heq', inv_smul_smul]
      exact inv_mul_eq_one.mp (hA.isThinCoherentConfig.semiregular_configAutGroup _ x₀ hfix),
      fun y ↦ MulAction.exists_smul_eq (configAutGroup A) x₀ y⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).trans Nat.card_eq_fintype_card

end ThinAssociationSchemes

section RegularGroupSchemes

/-- The right-regular $\{0, 1\}$-matrix family $(A_g)_{g \in G}$ of a group $G$, with
$(A_g)_{x, y} = 1$ if $x g = y$ and $0$ otherwise. -/
@[expose] def regularSchemeMatrix (G : Type*) [Group G] [DecidableEq G] (g : G) : Matrix G G ℂ :=
  Matrix.of fun x y ↦ if x * g = y then 1 else 0

/-- Definitional unfolding of `AssociationScheme.regularSchemeMatrix`. -/
lemma regularSchemeMatrix_def (G : Type*) [Group G] [DecidableEq G] (g : G) :
    regularSchemeMatrix G g = Matrix.of fun x y ↦ if x * g = y then 1 else 0 := rfl

/-- Entrywise evaluation of `AssociationScheme.regularSchemeMatrix`. -/
@[simp, grind =] lemma regularSchemeMatrix_apply (G : Type*) [Group G] [DecidableEq G]
    (g x y : G) : regularSchemeMatrix G g x y = if x * g = y then 1 else 0 := rfl

/-- At the identity $1 \in G$, `regularSchemeMatrix G 1` equals the identity matrix $I_G$. -/
@[simp] lemma regularSchemeMatrix_one (G : Type*) [Group G] [DecidableEq G] :
    regularSchemeMatrix G 1 = 1 := by
  ext x y; by_cases h : x = y <;> simp [Matrix.one_apply, h]

/-- Multiplicativity of the regular group scheme: $A_g A_h = A_{g h}$. -/
@[simp] lemma regularSchemeMatrix_mul (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (g h : G) :
    regularSchemeMatrix G g * regularSchemeMatrix G h = regularSchemeMatrix G (g * h) := by
  ext x y; rw [Matrix.mul_apply, regularSchemeMatrix_apply, Finset.sum_eq_single (x * g)]
  · by_cases hxy : x * (g * h) = y <;> simp [hxy, mul_assoc]
  · intro z _ hne; simp [Ne.symm hne]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Transposition of the regular group scheme: $A_g^{\mathsf{T}} = A_{g^{-1}}$. -/
@[simp] lemma regularSchemeMatrix_transpose (G : Type*) [Group G] [DecidableEq G] (g : G) :
    (regularSchemeMatrix G g)ᵀ = regularSchemeMatrix G g⁻¹ := by
  ext x y; simp only [Matrix.transpose_apply, regularSchemeMatrix_apply]
  by_cases h : y * g = x
  · simp [h, show x * g⁻¹ = y from by rw [← h, mul_inv_cancel_right]]
  · simp [h, show x * g⁻¹ ≠ y from fun heq ↦ h (by rw [← heq, inv_mul_cancel_right])]

/-- Every matrix `regularSchemeMatrix G g` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_regularSchemeMatrix (G : Type*) [Group G] [DecidableEq G] (g : G) :
    IsZeroOneMatrix (regularSchemeMatrix G g) := fun x y ↦ by
  by_cases h : x * g = y <;> simp [h]

/-- Every matrix `regularSchemeMatrix G g` is thin. -/
lemma isThinMatrix_regularSchemeMatrix (G : Type*) [Group G] [DecidableEq G] (g : G) :
    IsThinMatrix (regularSchemeMatrix G g) := by
  refine ⟨fun x y₁ hy₁ y₂ hy₂ ↦ ?_, fun y x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, regularSchemeMatrix_apply] at hy₁ hy₂
    have h1 : x * g = y₁ := by by_contra h; simp [h] at hy₁
    have h2 : x * g = y₂ := by by_contra h; simp [h] at hy₂
    exact h1.symm.trans h2
  · simp only [Set.mem_ofPred_eq, regularSchemeMatrix_apply] at hx₁ hx₂
    have h1 : x₁ * g = y := by by_contra h; simp [h] at hx₁
    have h2 : x₂ * g = y := by by_contra h; simp [h] at hx₂
    exact mul_right_cancel (h1.trans h2.symm)

/-- Injectivity of $g \mapsto A_g$ for `regularSchemeMatrix`. -/
lemma regularSchemeMatrix_injective (G : Type*) [Group G] [DecidableEq G] :
    Function.Injective (regularSchemeMatrix G) := fun g h heq ↦ by
  have h1 := congr_fun (congr_fun heq 1) g
  simp only [regularSchemeMatrix_apply, one_mul, ↓reduceIte] at h1
  by_contra hne; simp [Ne.symm hne] at h1

/-- Every finite group $G$ yields a thin association scheme via its regular representation
`regularSchemeMatrix G`. -/
theorem isThinAssociationScheme_regularSchemeMatrix (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] : IsThinAssociationScheme (1 : G) (regularSchemeMatrix G) := by
  refine ⟨⟨isZeroOneMatrix_regularSchemeMatrix G, fun g h0 ↦ ?_, regularSchemeMatrix_one G,
    Matrix.ext fun x y ↦ ?_, fun g ↦ ⟨g⁻¹, regularSchemeMatrix_transpose G g⟩,
    fun g h ↦ ⟨fun k ↦ if k = g * h then 1 else 0, by simp [regularSchemeMatrix_mul]⟩⟩,
    isThinMatrix_regularSchemeMatrix G⟩
  · have h1 := congr_fun (congr_fun h0 1) g; simp at h1
  · rw [Matrix.sum_apply, allOnes_apply, Finset.sum_eq_single (x⁻¹ * y)]
    · simp
    · intro k _ hne; simp [show x * k ≠ y from fun heq ↦ hne (by rw [← heq, inv_mul_cancel_left])]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- The regular association scheme of a finite group $G$ is commutative if and only if $G$ is
abelian. -/
theorem isCommAssociationScheme_regularSchemeMatrix_iff (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    IsCommAssociationScheme (1 : G) (regularSchemeMatrix G) ↔ ∀ a b : G, a * b = b * a := by
  rw [isCommAssociationScheme_iff]
  refine ⟨fun ⟨_, hcomm⟩ a b ↦ regularSchemeMatrix_injective G <| (regularSchemeMatrix_mul G a b
      ).symm.trans ((hcomm a b).trans (regularSchemeMatrix_mul G b a)),
    fun hab ↦ ⟨(isThinAssociationScheme_regularSchemeMatrix G).1,
      fun a b ↦ by rw [regularSchemeMatrix_mul, regularSchemeMatrix_mul, hab a b]⟩⟩

/-- The regular association scheme of a finite group $G$ is symmetric if and only if every element
of $G$ is an involution ($g^{-1} = g$). -/
theorem isSymmAssociationScheme_regularSchemeMatrix_iff (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    IsSymmAssociationScheme (1 : G) (regularSchemeMatrix G) ↔ ∀ g : G, g⁻¹ = g := by
  rw [isSymmAssociationScheme_iff]
  refine ⟨fun ⟨_, hsym⟩ g ↦ regularSchemeMatrix_injective G <|
      (regularSchemeMatrix_transpose G g).symm.trans (hsym g),
    fun hinv ↦ ⟨(isThinAssociationScheme_regularSchemeMatrix G).1,
      fun g ↦ by rw [Matrix.IsSymm, regularSchemeMatrix_transpose, hinv g]⟩⟩

end RegularGroupSchemes

/-! ### Section 5: Concrete Finite Witnesses -/

section ConcreteWitnesses

/-- The directed $3$-cycle scheme `directedThreeCycleAdj` on $\mathbb{Z}/3\mathbb{Z}$ is a thin
commutative association scheme. -/
theorem isThinAssociationScheme_directedThreeCycleAdj :
    IsThinAssociationScheme (0 : Fin 3) directedThreeCycleAdj ∧
      IsCommAssociationScheme (0 : Fin 3) directedThreeCycleAdj := by
  have hrow : ∀ x y₁ y₂ : ZMod 3,
      directedThreeCycleClass x y₁ = directedThreeCycleClass x y₂ → y₁ = y₂ := by decide
  have hcol : ∀ y x₁ x₂ : ZMod 3,
      directedThreeCycleClass x₁ y = directedThreeCycleClass x₂ y → x₁ = x₂ := by decide
  refine ⟨⟨isCommAssociationScheme_directedThreeCycleAdj.1, fun i ↦ ?_⟩,
    isCommAssociationScheme_directedThreeCycleAdj⟩
  rw [isThinMatrix_iff]
  refine ⟨fun x y₁ hy₁ y₂ hy₂ ↦ ?_, fun y x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, directedThreeCycleAdj_def, ← mem_matrixRel_iff,
      matrixRel_relAdjMatrix] at hy₁ hy₂
    exact hrow x y₁ y₂ (hy₁.trans hy₂.symm)
  · simp only [Set.mem_ofPred_eq, directedThreeCycleAdj_def, ← mem_matrixRel_iff,
      matrixRel_relAdjMatrix] at hx₁ hx₂
    exact hcol y x₁ x₂ (hx₁.trans hx₂.symm)

/-- Positive commutative witness: `regularSchemeMatrix` on `Multiplicative (ZMod 3)` is a
nontrivial commutative thin association scheme. -/
theorem exists_isThinAssociationScheme_comm :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G) (_ : Nontrivial G),
      IsThinAssociationScheme (1 : G) (regularSchemeMatrix G) ∧
        IsCommAssociationScheme (1 : G) (regularSchemeMatrix G) :=
  ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, inferInstance, inferInstance,
    isThinAssociationScheme_regularSchemeMatrix (Multiplicative (ZMod 3)),
    (isCommAssociationScheme_regularSchemeMatrix_iff (Multiplicative (ZMod 3))).mpr fun a b ↦
      mul_comm a b⟩

/-- Non-commutative thin witness: `regularSchemeMatrix` on `Equiv.Perm (Fin 3)` is a thin
association scheme that is not commutative. -/
theorem exists_isThinAssociationScheme_noncomm :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G) (_ : Nontrivial G),
      IsThinAssociationScheme (1 : G) (regularSchemeMatrix G) ∧
        ¬ IsCommAssociationScheme (1 : G) (regularSchemeMatrix G) := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, inferInstance, inferInstance,
    isThinAssociationScheme_regularSchemeMatrix (Equiv.Perm (Fin 3)), fun hcomm ↦ ?_⟩
  have hab := (isCommAssociationScheme_regularSchemeMatrix_iff (Equiv.Perm (Fin 3))).mp hcomm
    (Equiv.swap 0 1) (Equiv.swap 1 2)
  exact absurd (congr_arg (· 0) hab) (by decide)

/-- Non-homogeneous thin coherent configuration witness: the $2$-orbit configuration of the
non-transitive semiregular involution subgroup generated by $(0\,1)(2\,3)$ on $\mathrm{Fin}\,4$
is a thin coherent configuration with no basis matrix equal to $I_4$. -/
theorem exists_isThinCoherentConfig_not_homogeneous :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (I : Type) (_ : Fintype I) (_ : Nontrivial I) (A : I → Matrix X X ℂ),
      IsThinCoherentConfig A ∧ ∀ i, A i ≠ 1 := by
  classical
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let H := Subgroup.zpowers σ
  have hσ_mul : σ * σ = 1 := by decide
  have hσ_inv : σ⁻¹ = σ := by decide
  have hpow : ∀ k : ℤ, σ ^ k = 1 ∨ σ ^ k = σ := fun k ↦ Int.induction_on k
    (Or.inl (zpow_zero σ))
    (fun m ih ↦ by rw [zpow_add_one]; rcases ih with h | h <;> simp [h, hσ_mul])
    (fun m ih ↦ by rw [zpow_sub_one, hσ_inv]; rcases ih with h | h <;> simp [h, hσ_mul])
  have hmem : ∀ h : H, h.val = 1 ∨ h.val = σ := fun ⟨_, hh⟩ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh; exact hpow k
  have hsemi : ∀ (h : H) (x : Fin 4), h • x = x → h = 1 := fun h x hx ↦ by
    rcases hmem h with h1 | hσ'
    · exact Subtype.ext h1
    · exfalso; have hfix : σ x = x := by change h.val x = x at hx; rwa [hσ'] at hx
      fin_cases x <;> revert hfix <;> decide
  have hsep : ∀ h : H, h.val 2 ≠ 0 ∧ h.val 0 ≠ 2 := fun h ↦ by
    rcases hmem h with h1 | hσ' <;> [simp [h1]; (rw [hσ']; decide)]
  let _ : Fintype (Orbital H (Fin 4)) := Fintype.ofFinite _
  have hnt : Nontrivial (Orbital H (Fin 4)) := ⟨⟨Quotient.mk _ (0, 0), Quotient.mk _ (2, 2),
    fun heq ↦ let ⟨h, hh⟩ := Quotient.exact heq; (hsep h).1 (congr_arg Prod.fst hh)⟩⟩
  refine ⟨Fin 4, inferInstance, inferInstance, inferInstance, Orbital H (Fin 4), inferInstance,
    hnt, orbitalAdjMatrix H (Fin 4), isThinCoherentConfig_orbital H (Fin 4) hsemi, fun ω h1 ↦ ?_⟩
  by_cases h00 : (0, 0) ∈ MulAction.orbitRel.Quotient.orbit ω
  · have h22 : (2, 2) ∉ MulAction.orbitRel.Quotient.orbit ω := fun h22' ↦ by
      rw [MulAction.orbitRel.Quotient.mem_orbit] at h00 h22'
      obtain ⟨h, hh⟩ := Quotient.exact (h22'.trans h00.symm)
      exact (hsep h).2 (congr_arg Prod.fst hh)
    have hev := congr_fun (congr_fun h1 2) 2
    rw [orbitalAdjMatrix_def, relAdjMatrix_apply_of_notMem h22, Matrix.one_apply_eq] at hev
    exact zero_ne_one hev
  · have hev := congr_fun (congr_fun h1 0) 0
    rw [orbitalAdjMatrix_def, relAdjMatrix_apply_of_notMem h00, Matrix.one_apply_eq] at hev
    exact zero_ne_one hev

/-- Negative witness: `completeSchemeAdj (Fin 3)` is a genuine association scheme that is not
thin (and hence not a thin coherent configuration). -/
theorem exists_isAssociationScheme_not_isThinAssociationScheme :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (I : Type) (_ : Fintype I) (_ : Nontrivial I) (i₀ : I) (A : I → Matrix X X ℂ),
      IsAssociationScheme i₀ A ∧ ¬ IsThinAssociationScheme i₀ A ∧ ¬ IsThinCoherentConfig A := by
  have hnot : ¬ ∀ i, IsThinMatrix (completeSchemeAdj (Fin 3) i) := fun h ↦ by
    have h12 : (1 : Fin 3) = 2 := (h 1).row_subsingleton 0
      (by simp [completeSchemeAdj_one, Matrix.one_apply_ne])
      (by simp [completeSchemeAdj_one, Matrix.one_apply_ne])
    exact absurd h12 (by decide)
  exact ⟨Fin 3, inferInstance, inferInstance, inferInstance, Fin 2, inferInstance, inferInstance,
    0, completeSchemeAdj (Fin 3), (isSymmAssociationScheme_completeSchemeAdj (Fin 3)).1,
    fun hT ↦ hnot hT.2, fun hT ↦ hnot hT.2⟩

end ConcreteWitnesses

end AssociationScheme
