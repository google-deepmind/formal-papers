module

public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Semistandard Straightening Bases and Brini's Bimodule Decomposition

This module develops symmetrizer row, column, and two-sided bimodule spans for doubly indexed
families in modules over commutative semirings, Schur-equivariant operator families, the ungraded
place-tensor matrix module with standard matrix-unit actions, semistandard straightening bases,
uniform straightening, and Brini's equivariant bimodule tensor product decomposition.

## Main declarations

- `SchurSuperalgebra.leftRowSpan`, `SchurSuperalgebra.rightColSpan`,
  `SchurSuperalgebra.bimoduleSpan`: full row, column, and two-sided $R$-submodule spans of a
  doubly indexed family $T: \iota \to \iota \to A$, with `_def`, `mem_*`, and `@[simp]` `*_le_iff`
  characterizations.
- `SchurSuperalgebra.ssRowSpan`, `SchurSuperalgebra.ssColSpan`,
  `SchurSuperalgebra.ssBimoduleSpan`: semistandard row, column, and two-sided $R$-submodule spans
  restricted to $SS \subseteq \iota$, with `_def`, `mem_*`, and `@[simp]` `*_le_iff`
  characterizations.
- `SchurSuperalgebra.IsSchurEquivariantFamily`, `SchurSuperalgebra.IsSemistandardBasis`,
  `SchurSuperalgebra.HasUniformStraightening`: predicates for Schur-equivariance under left and
  right linear operator families, semistandard straightening bases, and uniform row and column
  straightening, together with non-vacuity, non-tautology, and joint satisfiability witnesses over
  $\mathbb{Z}$.
- `SchurSuperalgebra.MatrixCoalgebra`, `SchurSuperalgebra.stdChi`, `SchurSuperalgebra.stdCoeff`,
  `SchurSuperalgebra.stdLeftAct`, `SchurSuperalgebra.stdRightAct`,
  `SchurSuperalgebra.isSchurEquivariantFamily_stdChi`: ungraded place-tensor matrix module on
  $(\mathrm{Fin}\, r \to \alpha)^2$ and Schur-equivariance of its standard basis family.
- `SchurSuperalgebra.ssRowBasis`, `SchurSuperalgebra.ssColBasis`,
  `SchurSuperalgebra.ssBimoduleBasis`, `SchurSuperalgebra.bimoduleBasis`,
  `SchurSuperalgebra.ssRowEquiv`, `SchurSuperalgebra.ssColEquiv`,
  `SchurSuperalgebra.bimoduleTensorDecomposition`,
  `SchurSuperalgebra.eq_ssRowEquiv_of_apply`, `SchurSuperalgebra.eq_ssColEquiv_of_apply`,
  `SchurSuperalgebra.eq_bimoduleTensorDecomposition_of_tmul`: canonical $R$-module bases, row and
  column change-of-slice linear equivalences, Brini's tensor product decomposition
  $D_{R, SS}(T, l) \otimes_R D_{R, SS}^\circ(T, l) \simeq_R A_R(T)$, uniqueness characterizations
  on basis elements, and two-sided equivariance under uniform straightening.

## Source correspondence

- Subsection:
  `SchurSuperalgebra.IsSchurEquivariantFamily`, `SchurSuperalgebra.IsSemistandardBasis`,
  `SchurSuperalgebra.HasUniformStraightening`, `SchurSuperalgebra.bimoduleTensorDecomposition`.
- Definition:
  `SchurSuperalgebra.leftRowSpan`, `SchurSuperalgebra.rightColSpan`,
  `SchurSuperalgebra.bimoduleSpan`, `SchurSuperalgebra.ssRowSpan`, `SchurSuperalgebra.ssColSpan`,
  `SchurSuperalgebra.ssBimoduleSpan`, `SchurSuperalgebra.MatrixCoalgebra`,
  `SchurSuperalgebra.stdChi`, `SchurSuperalgebra.stdCoeff`, `SchurSuperalgebra.stdLeftAct`,
  `SchurSuperalgebra.stdRightAct`, `SchurSuperalgebra.IsSchurEquivariantFamily`,
  `SchurSuperalgebra.IsSemistandardBasis`, `SchurSuperalgebra.HasUniformStraightening`.
- Theorem:
  `SchurSuperalgebra.isSchurEquivariantFamily_stdChi`,
  `SchurSuperalgebra.leftRowSpan_stable_leftAct`,
  `SchurSuperalgebra.rightColSpan_stable_rightAct`,
  `SchurSuperalgebra.bimoduleSpan_stable_leftAct`,
  `SchurSuperalgebra.bimoduleSpan_stable_rightAct`,
  `SchurSuperalgebra.ssRowSpan_eq_leftRowSpan`, `SchurSuperalgebra.ssColSpan_eq_rightColSpan`,
  `SchurSuperalgebra.ssBimoduleSpan_eq_bimoduleSpan`,
  `SchurSuperalgebra.ssRowSpan_stable_leftAct`, `SchurSuperalgebra.ssColSpan_stable_rightAct`,
  `SchurSuperalgebra.ssRowBasis`, `SchurSuperalgebra.ssColBasis`,
  `SchurSuperalgebra.ssBimoduleBasis`, `SchurSuperalgebra.bimoduleBasis`,
  `SchurSuperalgebra.ssRowEquiv`, `SchurSuperalgebra.eq_ssRowEquiv_of_apply`,
  `SchurSuperalgebra.ssColEquiv`, `SchurSuperalgebra.eq_ssColEquiv_of_apply`,
  `SchurSuperalgebra.bimoduleTensorDecomposition`,
  `SchurSuperalgebra.eq_bimoduleTensorDecomposition_of_tmul`,
  `SchurSuperalgebra.bimoduleTensorDecomposition_leftAct_tmul`,
  `SchurSuperalgebra.bimoduleTensorDecomposition_tmul_rightAct`,
  `SchurSuperalgebra.ssRowEquiv_coe_of_hasUniformStraightening`,
  `SchurSuperalgebra.ssColEquiv_coe_of_hasUniformStraightening`,
  `SchurSuperalgebra.ssRowEquiv_leftAct`, `SchurSuperalgebra.ssColEquiv_rightAct`,
  `SchurSuperalgebra.bimoduleTensorDecomposition_leftAct`,
  `SchurSuperalgebra.bimoduleTensorDecomposition_rightAct`.

## References

* Di Wang, *Levi-type Schur-Sergeev duality for general linear super groups*, arXiv:2206.15213
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace SchurSuperalgebra

section SymmetrizerSpans

variable {R : Type*} [CommSemiring R] {ι A : Type*} [AddCommMonoid A] [Module R A]

variable (R) in
/-- Left row span $D_R(T, i) = \mathrm{span}_R \{T(i, j) \mid j : \iota\}$ of $T$ in $A$. -/
def leftRowSpan (T : ι → ι → A) (i : ι) : Submodule R A :=
  Submodule.span R (Set.range (fun j : ι ↦ T i j))

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.leftRowSpan`. -/
theorem leftRowSpan_def (T : ι → ι → A) (i : ι) :
    leftRowSpan R T i = Submodule.span R (Set.range (fun j : ι ↦ T i j)) := rfl

variable (R) in
/-- Every generator $T(i, j)$ belongs to `SchurSuperalgebra.leftRowSpan` at row $i$. -/
theorem mem_leftRowSpan (T : ι → ι → A) (i j : ι) : T i j ∈ leftRowSpan R T i :=
  Submodule.subset_span ⟨j, rfl⟩

/-- Submodule containment characterization for `SchurSuperalgebra.leftRowSpan`. -/
@[simp]
theorem leftRowSpan_le_iff {T : ι → ι → A} {i : ι} {p : Submodule R A} :
    leftRowSpan R T i ≤ p ↔ ∀ j : ι, T i j ∈ p := by
  rw [leftRowSpan_def, Submodule.span_le, Set.range_subset_iff]; rfl

variable (R) in
/-- Right column span $D_R^\circ(T, j) = \mathrm{span}_R \{T(i, j) \mid i : \iota\}$ of $T$ in
$A$. -/
def rightColSpan (T : ι → ι → A) (j : ι) : Submodule R A :=
  Submodule.span R (Set.range (fun i : ι ↦ T i j))

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.rightColSpan`. -/
theorem rightColSpan_def (T : ι → ι → A) (j : ι) :
    rightColSpan R T j = Submodule.span R (Set.range (fun i : ι ↦ T i j)) := rfl

variable (R) in
/-- Every generator $T(i, j)$ belongs to `SchurSuperalgebra.rightColSpan` at column $j$. -/
theorem mem_rightColSpan (T : ι → ι → A) (i j : ι) : T i j ∈ rightColSpan R T j :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Submodule containment characterization for `SchurSuperalgebra.rightColSpan`. -/
@[simp]
theorem rightColSpan_le_iff {T : ι → ι → A} {j : ι} {p : Submodule R A} :
    rightColSpan R T j ≤ p ↔ ∀ i : ι, T i j ∈ p := by
  rw [rightColSpan_def, Submodule.span_le, Set.range_subset_iff]; rfl

variable (R) in
/-- Two-sided bimodule span $A_R(T) = \mathrm{span}_R \{T(i, j) \mid i, j : \iota\}$ of $T$ in
$A$. -/
def bimoduleSpan (T : ι → ι → A) : Submodule R A :=
  Submodule.span R (Set.range (fun q : ι × ι ↦ T q.1 q.2))

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.bimoduleSpan`. -/
theorem bimoduleSpan_def (T : ι → ι → A) :
    bimoduleSpan R T = Submodule.span R (Set.range (fun q : ι × ι ↦ T q.1 q.2)) := rfl

variable (R) in
/-- Every generator $T(i, j)$ belongs to `SchurSuperalgebra.bimoduleSpan`. -/
theorem mem_bimoduleSpan (T : ι → ι → A) (i j : ι) : T i j ∈ bimoduleSpan R T :=
  Submodule.subset_span ⟨(i, j), rfl⟩

/-- Submodule containment characterization for `SchurSuperalgebra.bimoduleSpan`. -/
@[simp]
theorem bimoduleSpan_le_iff {T : ι → ι → A} {p : Submodule R A} :
    bimoduleSpan R T ≤ p ↔ ∀ i j : ι, T i j ∈ p := by
  rw [bimoduleSpan_def, Submodule.span_le, Set.range_subset_iff, Prod.forall]; rfl

variable (R) in
/-- Semistandard row span $D_{R, SS}(T, i) = \mathrm{span}_R \{T(i, v) \mid v \in SS\}$ in $A$. -/
def ssRowSpan (T : ι → ι → A) (SS : Set ι) (i : ι) : Submodule R A :=
  Submodule.span R (Set.range (fun v : SS ↦ T i v.val))

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.ssRowSpan`. -/
theorem ssRowSpan_def (T : ι → ι → A) (SS : Set ι) (i : ι) :
    ssRowSpan R T SS i = Submodule.span R (Set.range (fun v : SS ↦ T i v.val)) := rfl

variable (R) in
/-- Every generator $T(i, v)$ with $v \in SS$ belongs to `SchurSuperalgebra.ssRowSpan`. -/
theorem mem_ssRowSpan (T : ι → ι → A) (SS : Set ι) (i : ι) {v : ι} (hv : v ∈ SS) :
    T i v ∈ ssRowSpan R T SS i :=
  Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩

/-- Submodule containment characterization for `SchurSuperalgebra.ssRowSpan`. -/
@[simp]
theorem ssRowSpan_le_iff {T : ι → ι → A} {SS : Set ι} {i : ι} {p : Submodule R A} :
    ssRowSpan R T SS i ≤ p ↔ ∀ v ∈ SS, T i v ∈ p := by
  rw [ssRowSpan_def, Submodule.span_le, Set.range_subset_iff, Subtype.forall]; rfl

variable (R) in
/-- Semistandard column span $D_{R, SS}^\circ(T, j) = \mathrm{span}_R \{T(u, j) \mid u \in SS\}$ in
$A$. -/
def ssColSpan (T : ι → ι → A) (SS : Set ι) (j : ι) : Submodule R A :=
  Submodule.span R (Set.range (fun u : SS ↦ T u.val j))

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.ssColSpan`. -/
theorem ssColSpan_def (T : ι → ι → A) (SS : Set ι) (j : ι) :
    ssColSpan R T SS j = Submodule.span R (Set.range (fun u : SS ↦ T u.val j)) := rfl

variable (R) in
/-- Every generator $T(u, j)$ with $u \in SS$ belongs to `SchurSuperalgebra.ssColSpan`. -/
theorem mem_ssColSpan (T : ι → ι → A) (SS : Set ι) (j : ι) {u : ι} (hu : u ∈ SS) :
    T u j ∈ ssColSpan R T SS j :=
  Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩

/-- Submodule containment characterization for `SchurSuperalgebra.ssColSpan`. -/
@[simp]
theorem ssColSpan_le_iff {T : ι → ι → A} {SS : Set ι} {j : ι} {p : Submodule R A} :
    ssColSpan R T SS j ≤ p ↔ ∀ u ∈ SS, T u j ∈ p := by
  rw [ssColSpan_def, Submodule.span_le, Set.range_subset_iff, Subtype.forall]; rfl

variable (R) in
/-- Semistandard bimodule span $A_{R, SS}(T) = \mathrm{span}_R \{T(u, v) \mid u, v \in SS\}$ in
$A$. -/
def ssBimoduleSpan (T : ι → ι → A) (SS : Set ι) : Submodule R A :=
  Submodule.span R (Set.range (fun q : SS × SS ↦ T q.1.val q.2.val))

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.ssBimoduleSpan`. -/
theorem ssBimoduleSpan_def (T : ι → ι → A) (SS : Set ι) :
    ssBimoduleSpan R T SS = Submodule.span R (Set.range (fun q : SS × SS ↦ T q.1.val q.2.val)) :=
      rfl

variable (R) in
/-- Every generator $T(u, v)$ with $u, v \in SS$ belongs to `SchurSuperalgebra.ssBimoduleSpan`. -/
theorem mem_ssBimoduleSpan (T : ι → ι → A) (SS : Set ι) {u v : ι} (hu : u ∈ SS) (hv : v ∈ SS) :
    T u v ∈ ssBimoduleSpan R T SS :=
  Submodule.subset_span ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩

/-- Submodule containment characterization for `SchurSuperalgebra.ssBimoduleSpan`. -/
@[simp]
theorem ssBimoduleSpan_le_iff {T : ι → ι → A} {SS : Set ι} {p : Submodule R A} :
    ssBimoduleSpan R T SS ≤ p ↔ ∀ u ∈ SS, ∀ v ∈ SS, T u v ∈ p := by
  rw [ssBimoduleSpan_def, Submodule.span_le, Set.range_subset_iff, Prod.forall, Subtype.forall]
  simp only [Subtype.forall, SetLike.mem_coe]

variable (R) in
/-- Semistandard straightening basis predicate on $T : \iota \to \iota \to A$ and $SS \subseteq
\iota$: every $T(i, j)$ straightens into $D_{R, SS}(T, i)$ and $D_{R, SS}^\circ(T, j)$, and
$(T(u, v))_{(u, v) \in SS \times SS}$ is $R$-linearly independent in $A$. -/
def IsSemistandardBasis (T : ι → ι → A) (SS : Set ι) : Prop :=
  (∀ i j : ι, T i j ∈ ssRowSpan R T SS i) ∧
    (∀ i j : ι, T i j ∈ ssColSpan R T SS j) ∧
    LinearIndependent R (fun p : SS × SS ↦ T p.1.val p.2.val)

variable (R) in
/-- Defining equivalence for `SchurSuperalgebra.IsSemistandardBasis`. -/
@[simp, grind =]
theorem isSemistandardBasis_iff (T : ι → ι → A) (SS : Set ι) :
    IsSemistandardBasis R T SS ↔
      (∀ i j : ι, T i j ∈ ssRowSpan R T SS i) ∧
        (∀ i j : ι, T i j ∈ ssColSpan R T SS j) ∧
        LinearIndependent R (fun p : SS × SS ↦ T p.1.val p.2.val) := Iff.rfl

variable (R) in
/-- Uniform row and column straightening predicate on $T : \iota \to \iota \to A$ onto
$SS \subseteq \iota$ with finitely supported coefficients independent of the opposite index. -/
def HasUniformStraightening (T : ι → ι → A) (SS : Set ι) : Prop :=
  (∃ rowCoeff : ι → (SS →₀ R), ∀ i j : ι, T i j = (rowCoeff j).sum fun v c ↦ c • T i v.val) ∧
    (∃ colCoeff : ι → (SS →₀ R), ∀ i j : ι, T i j = (colCoeff i).sum fun u c ↦ c • T u.val j)

variable (R) in
/-- Defining equivalence for `SchurSuperalgebra.HasUniformStraightening`. -/
@[simp, grind =]
theorem hasUniformStraightening_iff (T : ι → ι → A) (SS : Set ι) :
    HasUniformStraightening R T SS ↔
      (∃ rowCoeff : ι → (SS →₀ R), ∀ i j : ι, T i j = (rowCoeff j).sum fun v c ↦ c • T i v.val) ∧
        (∃ colCoeff : ι → (SS →₀ R), ∀ i j : ι, T i j = (colCoeff i).sum fun u c ↦ c • T u.val j) :=
  Iff.rfl

end SymmetrizerSpans

section SchurEquivariance

variable {R : Type*} [CommSemiring R] {ι A : Type*} [Fintype ι] [AddCommMonoid A] [Module R A]

variable (R) in
/-- Schur-equivariance predicate on $T : \iota \to \iota \to A$ over a finite index type $\iota$
with respect to left and right $R$-linear operator families and structure constants $c$. -/
def IsSchurEquivariantFamily (leftAct rightAct : ι → ι → (A →ₗ[R] A))
    (c : ι → ι → ι → ι → R) (T : ι → ι → A) : Prop :=
  (∀ u v i j : ι, leftAct u v (T i j) = ∑ a : ι, c u v a j • T i a) ∧
    (∀ u v i j : ι, rightAct u v (T i j) = ∑ b : ι, c u v i b • T b j)

variable (R) in
/-- Defining equivalence for `SchurSuperalgebra.IsSchurEquivariantFamily`. -/
@[simp, grind =]
theorem isSchurEquivariantFamily_iff (leftAct rightAct : ι → ι → (A →ₗ[R] A))
    (c : ι → ι → ι → ι → R) (T : ι → ι → A) :
    IsSchurEquivariantFamily R leftAct rightAct c T ↔
      (∀ u v i j : ι, leftAct u v (T i j) = ∑ a : ι, c u v a j • T i a) ∧
        (∀ u v i j : ι, rightAct u v (T i j) = ∑ b : ι, c u v i b • T b j) := Iff.rfl

end SchurEquivariance

section MatrixCoalgebra

variable {R : Type*} [CommSemiring R] {α : Type*} {r : ℕ}

variable (R α r) in
/-- Ungraded place-tensor matrix coalgebra module $C_R(\alpha, r)$ on
$(\mathrm{Fin}\, r \to \alpha)^2$. -/
abbrev MatrixCoalgebra : Type _ := ((Fin r → α) × (Fin r → α)) →₀ R

variable (R) in
/-- Standard basis generator $e_{(i, j)}$ in `SchurSuperalgebra.MatrixCoalgebra`. -/
noncomputable def stdChi (i j : Fin r → α) : MatrixCoalgebra R α r := Finsupp.single (i, j) 1

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.stdChi`. -/
theorem stdChi_def (i j : Fin r → α) : stdChi R i j = Finsupp.single (i, j) (1 : R) := rfl

variable (R) in
/-- Kronecker delta coefficient $\delta_{(u, v), (a, b)}$ in $R$ on degree-$r$ multiindex pairs. -/
noncomputable def stdCoeff (u v a b : Fin r → α) : R := by
  classical exact if u = a ∧ v = b then 1 else 0

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.stdCoeff`. -/
theorem stdCoeff_def (u v a b : Fin r → α) [Decidable (u = a ∧ v = b)] :
    stdCoeff R u v a b = if u = a ∧ v = b then 1 else 0 := by
  dsimp only [stdCoeff]; convert rfl

variable (R) in
/-- Standard left matrix-unit operator $\xi^L_{u, v}$ on `SchurSuperalgebra.MatrixCoalgebra`. -/
noncomputable def stdLeftAct [Fintype α] (u v : Fin r → α) :
    MatrixCoalgebra R α r →ₗ[R] MatrixCoalgebra R α r :=
  Finsupp.lsum R fun p : (Fin r → α) × (Fin r → α) ↦
    LinearMap.toSpanSingleton R (MatrixCoalgebra R α r)
      (∑ a : Fin r → α, stdCoeff R u v a p.2 • stdChi R p.1 a)

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.stdLeftAct`. -/
theorem stdLeftAct_def [Fintype α] (u v : Fin r → α) :
    stdLeftAct R u v =
      Finsupp.lsum R fun p : (Fin r → α) × (Fin r → α) ↦
        LinearMap.toSpanSingleton R (MatrixCoalgebra R α r)
          (∑ a : Fin r → α, stdCoeff R u v a p.2 • stdChi R p.1 a) := rfl

variable (R) in
/-- Action of `SchurSuperalgebra.stdLeftAct` on standard basis generators. -/
@[simp, grind =]
theorem stdLeftAct_stdChi [Fintype α] (u v i j : Fin r → α) :
    stdLeftAct R u v (stdChi R i j) = ∑ a : Fin r → α, stdCoeff R u v a j • stdChi R i a := by
  simp [stdLeftAct, stdChi]

variable (R) in
/-- Standard right matrix-unit operator $\xi^R_{u, v}$ on `SchurSuperalgebra.MatrixCoalgebra`. -/
noncomputable def stdRightAct [Fintype α] (u v : Fin r → α) :
    MatrixCoalgebra R α r →ₗ[R] MatrixCoalgebra R α r :=
  Finsupp.lsum R fun p : (Fin r → α) × (Fin r → α) ↦
    LinearMap.toSpanSingleton R (MatrixCoalgebra R α r)
      (∑ b : Fin r → α, stdCoeff R u v p.1 b • stdChi R b p.2)

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.stdRightAct`. -/
theorem stdRightAct_def [Fintype α] (u v : Fin r → α) :
    stdRightAct R u v =
      Finsupp.lsum R fun p : (Fin r → α) × (Fin r → α) ↦
        LinearMap.toSpanSingleton R (MatrixCoalgebra R α r)
          (∑ b : Fin r → α, stdCoeff R u v p.1 b • stdChi R b p.2) := rfl

variable (R) in
/-- Action of `SchurSuperalgebra.stdRightAct` on standard basis generators. -/
@[simp, grind =]
theorem stdRightAct_stdChi [Fintype α] (u v i j : Fin r → α) :
    stdRightAct R u v (stdChi R i j) = ∑ b : Fin r → α, stdCoeff R u v i b • stdChi R b j := by
  simp [stdRightAct, stdChi]

variable (R) in
/-- The standard basis family `SchurSuperalgebra.stdChi` on `SchurSuperalgebra.MatrixCoalgebra`
satisfies `SchurSuperalgebra.IsSchurEquivariantFamily`. -/
theorem isSchurEquivariantFamily_stdChi [Fintype α] :
    IsSchurEquivariantFamily R (stdLeftAct R) (stdRightAct R) (stdCoeff R)
      (stdChi R (α := α) (r := r)) := by
  refine ⟨fun u v i j ↦ ?_, fun u v i j ↦ ?_⟩ <;> simp

end MatrixCoalgebra

section BriniBases

variable {R : Type*} [CommSemiring R] {ι A : Type*} [AddCommMonoid A] [Module R A]
  {T : ι → ι → A} {SS : Set ι}

/-- For any semistandard straightening basis, $D_{R, SS}(T, i) = D_R(T, i)$. -/
theorem ssRowSpan_eq_leftRowSpan (h : IsSemistandardBasis R T SS) (i : ι) :
    ssRowSpan R T SS i = leftRowSpan R T i :=
  le_antisymm (ssRowSpan_le_iff.mpr fun v _ ↦ mem_leftRowSpan R T i v)
    (leftRowSpan_le_iff.mpr fun j ↦ h.1 i j)

/-- For any semistandard straightening basis, $D_{R, SS}^\circ(T, j) = D_R^\circ(T, j)$. -/
theorem ssColSpan_eq_rightColSpan (h : IsSemistandardBasis R T SS) (j : ι) :
    ssColSpan R T SS j = rightColSpan R T j :=
  le_antisymm (ssColSpan_le_iff.mpr fun u _ ↦ mem_rightColSpan R T u j)
    (rightColSpan_le_iff.mpr fun i ↦ h.2.1 i j)

/-- For any semistandard straightening basis, $A_{R, SS}(T) = A_R(T)$. -/
theorem ssBimoduleSpan_eq_bimoduleSpan (h : IsSemistandardBasis R T SS) :
    ssBimoduleSpan R T SS = bimoduleSpan R T := by
  refine le_antisymm (ssBimoduleSpan_le_iff.mpr fun u _ v _ ↦ mem_bimoduleSpan R T u v)
    (bimoduleSpan_le_iff.mpr fun i j ↦ ?_)
  refine ssRowSpan_le_iff.mpr (fun v hv ↦ ?_) (h.1 i j)
  exact ssColSpan_le_iff.mpr (fun u hu ↦ mem_ssBimoduleSpan R T SS hu hv) (h.2.1 i v)

/-- Row slice linear independence $(T(i, v))_{v \in SS}$ at $i \in SS$ for a semistandard
straightening basis. -/
theorem linearIndependent_ssRow (h : IsSemistandardBasis R T SS) (i : SS) :
    LinearIndependent R (fun v : SS ↦ T i.val v.val) :=
  h.2.2.comp (fun v : SS ↦ (i, v)) (fun _ _ heq ↦ (Prod.ext_iff.1 heq).2)

/-- Column slice linear independence $(T(u, j))_{u \in SS}$ at $j \in SS$ for a semistandard
straightening basis. -/
theorem linearIndependent_ssCol (h : IsSemistandardBasis R T SS) (j : SS) :
    LinearIndependent R (fun u : SS ↦ T u.val j.val) :=
  h.2.2.comp (fun u : SS ↦ (u, j)) (fun _ _ heq ↦ (Prod.ext_iff.1 heq).1)

/-- Canonical $R$-module basis of $D_{R, SS}(T, i)$ indexed by $SS$ for $i \in SS$. -/
noncomputable def ssRowBasis (h : IsSemistandardBasis R T SS) (i : SS) :
    Module.Basis SS R (ssRowSpan R T SS i.val) :=
  Module.Basis.span (linearIndependent_ssRow h i)

/-- Definitional unfolding of `SchurSuperalgebra.ssRowBasis`. -/
theorem ssRowBasis_def (h : IsSemistandardBasis R T SS) (i : SS) :
    ssRowBasis h i = Module.Basis.span (linearIndependent_ssRow h i) := rfl

/-- Coercion of `SchurSuperalgebra.ssRowBasis` applied to `v : SS`. -/
@[simp, grind =]
theorem ssRowBasis_coe_apply (h : IsSemistandardBasis R T SS) (i v : SS) :
    ((ssRowBasis h i v : ssRowSpan R T SS i.val) : A) = T i.val v.val := by
  rw [ssRowBasis_def]
  exact congr_arg Subtype.val (Module.Basis.span_apply (linearIndependent_ssRow h i) v)

/-- Canonical $R$-module basis of $D_{R, SS}^\circ(T, j)$ indexed by $SS$ for $j \in SS$. -/
noncomputable def ssColBasis (h : IsSemistandardBasis R T SS) (j : SS) :
    Module.Basis SS R (ssColSpan R T SS j.val) :=
  Module.Basis.span (linearIndependent_ssCol h j)

/-- Definitional unfolding of `SchurSuperalgebra.ssColBasis`. -/
theorem ssColBasis_def (h : IsSemistandardBasis R T SS) (j : SS) :
    ssColBasis h j = Module.Basis.span (linearIndependent_ssCol h j) := rfl

/-- Coercion of `SchurSuperalgebra.ssColBasis` applied to `u : SS`. -/
@[simp, grind =]
theorem ssColBasis_coe_apply (h : IsSemistandardBasis R T SS) (u j : SS) :
    ((ssColBasis h j u : ssColSpan R T SS j.val) : A) = T u.val j.val := by
  rw [ssColBasis_def]
  exact congr_arg Subtype.val (Module.Basis.span_apply (linearIndependent_ssCol h j) u)

/-- Canonical $R$-module basis of $A_{R, SS}(T)$ indexed by $SS \times SS$. -/
noncomputable def ssBimoduleBasis (h : IsSemistandardBasis R T SS) :
    Module.Basis (SS × SS) R (ssBimoduleSpan R T SS) :=
  Module.Basis.span h.2.2

/-- Definitional unfolding of `SchurSuperalgebra.ssBimoduleBasis`. -/
theorem ssBimoduleBasis_def (h : IsSemistandardBasis R T SS) :
    ssBimoduleBasis h = Module.Basis.span h.2.2 := rfl

/-- Coercion of `SchurSuperalgebra.ssBimoduleBasis` applied to `p : SS × SS`. -/
@[simp, grind =]
theorem ssBimoduleBasis_coe_apply (h : IsSemistandardBasis R T SS) (p : SS × SS) :
    ((ssBimoduleBasis h p : ssBimoduleSpan R T SS) : A) = T p.1.val p.2.val := by
  rw [ssBimoduleBasis_def]
  exact congr_arg Subtype.val (Module.Basis.span_apply h.2.2 p)

/-- Canonical $R$-module basis of $A_R(T)$ indexed by $SS \times SS$. -/
noncomputable def bimoduleBasis (h : IsSemistandardBasis R T SS) :
    Module.Basis (SS × SS) R (bimoduleSpan R T) :=
  (ssBimoduleBasis h).map (LinearEquiv.ofEq _ _ (ssBimoduleSpan_eq_bimoduleSpan h))

/-- Definitional unfolding of `SchurSuperalgebra.bimoduleBasis`. -/
theorem bimoduleBasis_def (h : IsSemistandardBasis R T SS) :
    bimoduleBasis h =
      (ssBimoduleBasis h).map (LinearEquiv.ofEq _ _ (ssBimoduleSpan_eq_bimoduleSpan h)) := rfl

/-- Coercion of `SchurSuperalgebra.bimoduleBasis` applied to `p : SS × SS`. -/
@[simp, grind =]
theorem bimoduleBasis_coe_apply (h : IsSemistandardBasis R T SS) (p : SS × SS) :
    ((bimoduleBasis h p : bimoduleSpan R T) : A) = T p.1.val p.2.val := by
  rw [bimoduleBasis_def, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    ssBimoduleBasis_coe_apply]

/-- Canonical $R$-linear isomorphism $D_{R, SS}(T, i_0) \simeq_R D_{R, SS}(T, i)$ sending
$T(i_0, v) \mapsto T(i, v)$ for $v \in SS$. -/
noncomputable def ssRowEquiv (h : IsSemistandardBasis R T SS) (i₀ i : SS) :
    ssRowSpan R T SS i₀.val ≃ₗ[R] ssRowSpan R T SS i.val :=
  (ssRowBasis h i₀).equiv (ssRowBasis h i) (Equiv.refl SS)

/-- Definitional unfolding of `SchurSuperalgebra.ssRowEquiv`. -/
theorem ssRowEquiv_def (h : IsSemistandardBasis R T SS) (i₀ i : SS) :
    ssRowEquiv h i₀ i = (ssRowBasis h i₀).equiv (ssRowBasis h i) (Equiv.refl SS) := rfl

/-- Forward evaluation of `SchurSuperalgebra.ssRowEquiv` on semistandard row basis elements. -/
@[simp, grind =]
theorem ssRowEquiv_apply (h : IsSemistandardBasis R T SS) (i₀ i v : SS) :
    ssRowEquiv h i₀ i (ssRowBasis h i₀ v) = ssRowBasis h i v := by simp [ssRowEquiv]

/-- Inverse evaluation of `SchurSuperalgebra.ssRowEquiv` on semistandard row basis elements. -/
@[simp, grind =]
theorem ssRowEquiv_symm_apply (h : IsSemistandardBasis R T SS) (i₀ i v : SS) :
    (ssRowEquiv h i₀ i).symm (ssRowBasis h i v) = ssRowBasis h i₀ v := by
  rw [← ssRowEquiv_apply h i₀ i v, LinearEquiv.symm_apply_apply]

/-- At identical row indices, `SchurSuperalgebra.ssRowEquiv` is the identity linear equivalence. -/
theorem ssRowEquiv_self (h : IsSemistandardBasis R T SS) (i : SS) :
    ssRowEquiv h i i = LinearEquiv.refl R (ssRowSpan R T SS i.val) := by
  apply LinearEquiv.toLinearMap_injective; exact (ssRowBasis h i).ext fun v ↦ by simp

/-- Transitivity of `SchurSuperalgebra.ssRowEquiv` across three semistandard row indices. -/
theorem ssRowEquiv_trans (h : IsSemistandardBasis R T SS) (i₀ i₁ i₂ : SS) :
    (ssRowEquiv h i₀ i₁).trans (ssRowEquiv h i₁ i₂) = ssRowEquiv h i₀ i₂ := by
  apply LinearEquiv.toLinearMap_injective; exact (ssRowBasis h i₀).ext fun v ↦ by simp

/-- Uniqueness of `SchurSuperalgebra.ssRowEquiv`: any $R$-linear map
$D_{R, SS}(T, i_0) \to D_{R, SS}(T, i)$ sending `SchurSuperalgebra.ssRowBasis` at $i_0$ to
`SchurSuperalgebra.ssRowBasis` at $i$ coincides with `SchurSuperalgebra.ssRowEquiv`. -/
theorem eq_ssRowEquiv_of_apply (h : IsSemistandardBasis R T SS) (i₀ i : SS)
    {f : ssRowSpan R T SS i₀.val →ₗ[R] ssRowSpan R T SS i.val}
    (hf : ∀ v : SS, f (ssRowBasis h i₀ v) = ssRowBasis h i v) :
    f = (ssRowEquiv h i₀ i).toLinearMap :=
  (ssRowBasis h i₀).ext fun v ↦ by rw [hf v, LinearEquiv.coe_toLinearMap, ssRowEquiv_apply]

/-- Canonical $R$-linear isomorphism $D_{R, SS}^\circ(T, j_0) \simeq_R D_{R, SS}^\circ(T, j)$
sending $T(u, j_0) \mapsto T(u, j)$ for $u \in SS$. -/
noncomputable def ssColEquiv (h : IsSemistandardBasis R T SS) (j₀ j : SS) :
    ssColSpan R T SS j₀.val ≃ₗ[R] ssColSpan R T SS j.val :=
  (ssColBasis h j₀).equiv (ssColBasis h j) (Equiv.refl SS)

/-- Definitional unfolding of `SchurSuperalgebra.ssColEquiv`. -/
theorem ssColEquiv_def (h : IsSemistandardBasis R T SS) (j₀ j : SS) :
    ssColEquiv h j₀ j = (ssColBasis h j₀).equiv (ssColBasis h j) (Equiv.refl SS) := rfl

/-- Forward evaluation of `SchurSuperalgebra.ssColEquiv` on semistandard column basis elements. -/
@[simp, grind =]
theorem ssColEquiv_apply (h : IsSemistandardBasis R T SS) (j₀ j u : SS) :
    ssColEquiv h j₀ j (ssColBasis h j₀ u) = ssColBasis h j u := by simp [ssColEquiv]

/-- Inverse evaluation of `SchurSuperalgebra.ssColEquiv` on semistandard column basis elements. -/
@[simp, grind =]
theorem ssColEquiv_symm_apply (h : IsSemistandardBasis R T SS) (j₀ j u : SS) :
    (ssColEquiv h j₀ j).symm (ssColBasis h j u) = ssColBasis h j₀ u := by
  rw [← ssColEquiv_apply h j₀ j u, LinearEquiv.symm_apply_apply]

/-- At identical column indices, `SchurSuperalgebra.ssColEquiv` is the identity linear
equivalence. -/
theorem ssColEquiv_self (h : IsSemistandardBasis R T SS) (j : SS) :
    ssColEquiv h j j = LinearEquiv.refl R (ssColSpan R T SS j.val) := by
  apply LinearEquiv.toLinearMap_injective; exact (ssColBasis h j).ext fun u ↦ by simp

/-- Transitivity of `SchurSuperalgebra.ssColEquiv` across three semistandard column indices. -/
theorem ssColEquiv_trans (h : IsSemistandardBasis R T SS) (j₀ j₁ j₂ : SS) :
    (ssColEquiv h j₀ j₁).trans (ssColEquiv h j₁ j₂) = ssColEquiv h j₀ j₂ := by
  apply LinearEquiv.toLinearMap_injective; exact (ssColBasis h j₀).ext fun u ↦ by simp

/-- Uniqueness of `SchurSuperalgebra.ssColEquiv`: any $R$-linear map
$D_{R, SS}^\circ(T, j_0) \to D_{R, SS}^\circ(T, j)$ sending `SchurSuperalgebra.ssColBasis` at $j_0$
to `SchurSuperalgebra.ssColBasis` at $j$ coincides with `SchurSuperalgebra.ssColEquiv`. -/
theorem eq_ssColEquiv_of_apply (h : IsSemistandardBasis R T SS) (j₀ j : SS)
    {f : ssColSpan R T SS j₀.val →ₗ[R] ssColSpan R T SS j.val}
    (hf : ∀ u : SS, f (ssColBasis h j₀ u) = ssColBasis h j u) :
    f = (ssColEquiv h j₀ j).toLinearMap :=
  (ssColBasis h j₀).ext fun u ↦ by rw [hf u, LinearEquiv.coe_toLinearMap, ssColEquiv_apply]

/-- Brini's canonical $R$-linear tensor product decomposition
$D_{R, SS}(T, l) \otimes_R D_{R, SS}^\circ(T, l) \simeq_R A_R(T)$ for any reference index
$l \in SS$. -/
noncomputable def bimoduleTensorDecomposition (h : IsSemistandardBasis R T SS) (l : SS) :
    ssRowSpan R T SS l.val ⊗[R] ssColSpan R T SS l.val ≃ₗ[R] bimoduleSpan R T :=
  ((ssRowBasis h l).tensorProduct (ssColBasis h l)).equiv (bimoduleBasis h) (Equiv.prodComm SS SS)

/-- Definitional unfolding of `SchurSuperalgebra.bimoduleTensorDecomposition`. -/
theorem bimoduleTensorDecomposition_def (h : IsSemistandardBasis R T SS) (l : SS) :
    bimoduleTensorDecomposition h l =
      ((ssRowBasis h l).tensorProduct (ssColBasis h l)).equiv (bimoduleBasis h)
        (Equiv.prodComm SS SS) := rfl

/-- Evaluation of `SchurSuperalgebra.bimoduleTensorDecomposition` on pure tensors of semistandard
row and column basis elements. -/
@[simp, grind =]
theorem bimoduleTensorDecomposition_tmul (h : IsSemistandardBasis R T SS) (l u v : SS) :
    bimoduleTensorDecomposition h l (ssRowBasis h l v ⊗ₜ[R] ssColBasis h l u) =
      bimoduleBasis h (u, v) := by
  rw [bimoduleTensorDecomposition_def, ← Module.Basis.tensorProduct_apply,
    Module.Basis.equiv_apply]
  rfl

/-- Inverse evaluation of `SchurSuperalgebra.bimoduleTensorDecomposition` on bimodule basis
elements. -/
@[simp, grind =]
theorem bimoduleTensorDecomposition_symm_apply (h : IsSemistandardBasis R T SS) (l : SS)
    (p : SS × SS) :
    (bimoduleTensorDecomposition h l).symm (bimoduleBasis h p) =
      ssRowBasis h l p.2 ⊗ₜ[R] ssColBasis h l p.1 := by
  rw [← bimoduleTensorDecomposition_tmul h l p.1 p.2, LinearEquiv.symm_apply_apply]

/-- Uniqueness of `SchurSuperalgebra.bimoduleTensorDecomposition`: any $R$-linear map
$D_{R, SS}(T, l) \otimes_R D_{R, SS}^\circ(T, l) \to A_R(T)$ sending pure tensors of semistandard
row and column basis elements $(v, u)$ to the $(u, v)$ basis element of $A_R(T)$ coincides with
`SchurSuperalgebra.bimoduleTensorDecomposition`. -/
theorem eq_bimoduleTensorDecomposition_of_tmul (h : IsSemistandardBasis R T SS) (l : SS)
    {f : ssRowSpan R T SS l.val ⊗[R] ssColSpan R T SS l.val →ₗ[R] bimoduleSpan R T}
    (hf : ∀ u v : SS, f (ssRowBasis h l v ⊗ₜ[R] ssColBasis h l u) = bimoduleBasis h (u, v)) :
    f = (bimoduleTensorDecomposition h l).toLinearMap :=
  ((ssRowBasis h l).tensorProduct (ssColBasis h l)).ext fun ⟨v, u⟩ ↦ by
    rw [Module.Basis.tensorProduct_apply, hf u v, LinearEquiv.coe_toLinearMap,
      bimoduleTensorDecomposition_tmul]

/-- Under `SchurSuperalgebra.HasUniformStraightening`, `SchurSuperalgebra.ssRowEquiv` sends
$T(i_0, a) \mapsto T(i, a)$ for every index $a : \iota$. -/
theorem ssRowEquiv_coe_of_hasUniformStraightening (h : IsSemistandardBasis R T SS)
    (hu : HasUniformStraightening R T SS) (i₀ i : SS) (a : ι) :
    ((ssRowEquiv h i₀ i ⟨T i₀.val a, h.1 i₀.val a⟩ : ssRowSpan R T SS i.val) : A) = T i.val a := by
  obtain ⟨rowCoeff, hrow⟩ := hu.1
  have hsub : (⟨T i₀.val a, h.1 i₀.val a⟩ : ssRowSpan R T SS i₀.val) =
      (rowCoeff a).sum (fun v c ↦ c • ssRowBasis h i₀ v) := by
    apply Subtype.ext
    simp only [Finsupp.sum, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower,
      ssRowBasis_coe_apply, hrow i₀.val a]
  rw [hsub, map_finsuppSum, hrow i.val a]; simp [Finsupp.sum]

/-- Under `SchurSuperalgebra.HasUniformStraightening`, `SchurSuperalgebra.ssColEquiv` sends
$T(b, j_0) \mapsto T(b, j)$ for every index $b : \iota$. -/
theorem ssColEquiv_coe_of_hasUniformStraightening (h : IsSemistandardBasis R T SS)
    (hu : HasUniformStraightening R T SS) (j₀ j : SS) (b : ι) :
    ((ssColEquiv h j₀ j ⟨T b j₀.val, h.2.1 b j₀.val⟩ : ssColSpan R T SS j.val) : A) =
      T b j.val := by
  obtain ⟨colCoeff, hcol⟩ := hu.2
  have hsub : (⟨T b j₀.val, h.2.1 b j₀.val⟩ : ssColSpan R T SS j₀.val) =
      (colCoeff b).sum (fun u c ↦ c • ssColBasis h j₀ u) := by
    apply Subtype.ext
    simp only [Finsupp.sum, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower,
      ssColBasis_coe_apply, hcol b j₀.val]
  rw [hsub, map_finsuppSum, hcol b j.val]; simp [Finsupp.sum]

end BriniBases

section BriniEquivariance

variable {R : Type*} [CommSemiring R] {ι A : Type*} [Fintype ι] [AddCommMonoid A] [Module R A]
  {leftAct rightAct : ι → ι → (A →ₗ[R] A)} {c : ι → ι → ι → ι → R} {T : ι → ι → A}
  {SS : Set ι}

/-- Every left row span $D_R(T, i)$ of a Schur-equivariant family is invariant under the left
operator family. -/
theorem leftRowSpan_stable_leftAct (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (u v i : ι) {x : A} (hx : x ∈ leftRowSpan R T i) : leftAct u v x ∈ leftRowSpan R T i :=
  (leftRowSpan_le_iff (p := (leftRowSpan R T i).comap (leftAct u v))).mpr
    (fun j ↦ by
      simp only [Submodule.mem_comap, hT.1 u v i j]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (mem_leftRowSpan R T i a)) hx

/-- Every right column span $D_R^\circ(T, j)$ of a Schur-equivariant family is invariant under the
right operator family. -/
theorem rightColSpan_stable_rightAct (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (u v j : ι) {x : A} (hx : x ∈ rightColSpan R T j) : rightAct u v x ∈ rightColSpan R T j :=
  (rightColSpan_le_iff (p := (rightColSpan R T j).comap (rightAct u v))).mpr
    (fun i ↦ by
      simp only [Submodule.mem_comap, hT.2 u v i j]
      exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (mem_rightColSpan R T b j)) hx

/-- The two-sided bimodule span $A_R(T)$ of a Schur-equivariant family is invariant under the left
operator family. -/
theorem bimoduleSpan_stable_leftAct (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (u v : ι) {x : A} (hx : x ∈ bimoduleSpan R T) : leftAct u v x ∈ bimoduleSpan R T :=
  (bimoduleSpan_le_iff (p := (bimoduleSpan R T).comap (leftAct u v))).mpr
    (fun i j ↦ by
      simp only [Submodule.mem_comap, hT.1 u v i j]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (mem_bimoduleSpan R T i a)) hx

/-- The two-sided bimodule span $A_R(T)$ of a Schur-equivariant family is invariant under the
right operator family. -/
theorem bimoduleSpan_stable_rightAct (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (u v : ι) {x : A} (hx : x ∈ bimoduleSpan R T) : rightAct u v x ∈ bimoduleSpan R T :=
  (bimoduleSpan_le_iff (p := (bimoduleSpan R T).comap (rightAct u v))).mpr
    (fun i j ↦ by
      simp only [Submodule.mem_comap, hT.2 u v i j]
      exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (mem_bimoduleSpan R T b j)) hx

/-- Stability of `SchurSuperalgebra.ssRowSpan` under the left operator family for a
Schur-equivariant semistandard straightening basis. -/
theorem ssRowSpan_stable_leftAct (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (h : IsSemistandardBasis R T SS) (u v i : ι) {x : A} (hx : x ∈ ssRowSpan R T SS i) :
    leftAct u v x ∈ ssRowSpan R T SS i := by
  rw [ssRowSpan_eq_leftRowSpan h i] at hx ⊢; exact leftRowSpan_stable_leftAct hT u v i hx

/-- Stability of `SchurSuperalgebra.ssColSpan` under the right operator family for a
Schur-equivariant semistandard straightening basis. -/
theorem ssColSpan_stable_rightAct (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (h : IsSemistandardBasis R T SS) (u v j : ι) {x : A} (hx : x ∈ ssColSpan R T SS j) :
    rightAct u v x ∈ ssColSpan R T SS j := by
  rw [ssColSpan_eq_rightColSpan h j] at hx ⊢; exact rightColSpan_stable_rightAct hT u v j hx

/-- Left equivariance of `SchurSuperalgebra.bimoduleTensorDecomposition` on pure tensors of
semistandard basis elements. -/
theorem bimoduleTensorDecomposition_leftAct_tmul
    (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (h : IsSemistandardBasis R T SS) (l u v : SS) (w z : ι) :
    ((bimoduleTensorDecomposition h l (ssRowEquiv h u l
      ⟨leftAct w z (ssRowBasis h u v),
        ssRowSpan_stable_leftAct hT h w z u.val (ssRowBasis h u v).property⟩ ⊗ₜ[R]
        ssColBasis h l u) : bimoduleSpan R T) : A) =
      leftAct w z (bimoduleTensorDecomposition h l (ssRowBasis h l v ⊗ₜ[R] ssColBasis h l u)) := by
  let f : ssRowSpan R T SS u.val →ₗ[R] A :=
    (bimoduleSpan R T).subtype.comp ((bimoduleTensorDecomposition h l).toLinearMap.comp
      (((TensorProduct.mk R _ _).flip (ssColBasis h l u)).comp (ssRowEquiv h u l).toLinearMap))
  have hf : f = (ssRowSpan R T SS u.val).subtype := (ssRowBasis h u).ext fun v' ↦ by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
      LinearMap.flip_apply, TensorProduct.mk_apply, ssRowEquiv_apply,
      bimoduleTensorDecomposition_tmul, bimoduleBasis_coe_apply, ssRowBasis_coe_apply]
  simpa [f] using LinearMap.congr_fun hf
    ⟨leftAct w z (ssRowBasis h u v),
      ssRowSpan_stable_leftAct hT h w z u.val (ssRowBasis h u v).property⟩

/-- Right equivariance of `SchurSuperalgebra.bimoduleTensorDecomposition` on pure tensors of
semistandard basis elements. -/
theorem bimoduleTensorDecomposition_tmul_rightAct
    (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (h : IsSemistandardBasis R T SS) (l u v : SS) (w z : ι) :
    ((bimoduleTensorDecomposition h l (ssRowBasis h l v ⊗ₜ[R] ssColEquiv h v l
      ⟨rightAct w z (ssColBasis h v u),
        ssColSpan_stable_rightAct hT h w z v.val (ssColBasis h v u).property⟩) : bimoduleSpan R T)
          : A) =
      rightAct w z (bimoduleTensorDecomposition h l (ssRowBasis h l v ⊗ₜ[R] ssColBasis h l u)) := by
  let g : ssColSpan R T SS v.val →ₗ[R] A :=
    (bimoduleSpan R T).subtype.comp ((bimoduleTensorDecomposition h l).toLinearMap.comp
      ((TensorProduct.mk R _ _ (ssRowBasis h l v)).comp (ssColEquiv h v l).toLinearMap))
  have hg : g = (ssColSpan R T SS v.val).subtype := (ssColBasis h v).ext fun u' ↦ by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
      TensorProduct.mk_apply, ssColEquiv_apply, bimoduleTensorDecomposition_tmul,
      bimoduleBasis_coe_apply, ssColBasis_coe_apply]
  simpa [g] using LinearMap.congr_fun hg
    ⟨rightAct w z (ssColBasis h v u),
      ssColSpan_stable_rightAct hT h w z v.val (ssColBasis h v u).property⟩

/-- Left module equivariance of `SchurSuperalgebra.ssRowEquiv` under
`SchurSuperalgebra.HasUniformStraightening`. -/
theorem ssRowEquiv_leftAct (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (h : IsSemistandardBasis R T SS) (hu : HasUniformStraightening R T SS)
    (i₀ i : SS) (w z : ι) (x : ssRowSpan R T SS i₀.val) :
    ((ssRowEquiv h i₀ i ⟨leftAct w z x.val, ssRowSpan_stable_leftAct hT h w z i₀.val x.property⟩ :
      ssRowSpan R T SS i.val) : A) = leftAct w z (ssRowEquiv h i₀ i x).val := by
  let act₀ := (leftAct w z).restrict (fun y hy ↦ ssRowSpan_stable_leftAct hT h w z i₀.val hy)
  let lhsMap := (ssRowSpan R T SS i.val).subtype.comp ((ssRowEquiv h i₀ i).toLinearMap.comp act₀)
  let rhsMap := (leftAct w z).comp ((ssRowSpan R T SS i.val).subtype.comp
    (ssRowEquiv h i₀ i).toLinearMap)
  have heq : lhsMap = rhsMap := (ssRowBasis h i₀).ext fun v ↦ by
    have hact : act₀ (ssRowBasis h i₀ v) =
        ∑ a : ι, c w z a v.val • (⟨T i₀.val a, h.1 i₀.val a⟩ : ssRowSpan R T SS i₀.val) := by
      apply Subtype.ext; simp [act₀, hT.1 w z i₀.val v.val]
    simp only [lhsMap, rhsMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hact, map_sum,
      map_smul, Submodule.coe_subtype, ssRowEquiv_coe_of_hasUniformStraightening h hu i₀ i,
      ssRowEquiv_apply, ssRowBasis_coe_apply, hT.1 w z i.val v.val]
  exact LinearMap.congr_fun heq x

/-- Right module equivariance of `SchurSuperalgebra.ssColEquiv` under
`SchurSuperalgebra.HasUniformStraightening`. -/
theorem ssColEquiv_rightAct (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (h : IsSemistandardBasis R T SS) (hu : HasUniformStraightening R T SS)
    (j₀ j : SS) (w z : ι) (y : ssColSpan R T SS j₀.val) :
    ((ssColEquiv h j₀ j ⟨rightAct w z y.val, ssColSpan_stable_rightAct hT h w z j₀.val y.property⟩ :
      ssColSpan R T SS j.val) : A) = rightAct w z (ssColEquiv h j₀ j y).val := by
  let act₀ := (rightAct w z).restrict (fun x hx ↦ ssColSpan_stable_rightAct hT h w z j₀.val hx)
  let lhsMap := (ssColSpan R T SS j.val).subtype.comp ((ssColEquiv h j₀ j).toLinearMap.comp act₀)
  let rhsMap := (rightAct w z).comp ((ssColSpan R T SS j.val).subtype.comp
    (ssColEquiv h j₀ j).toLinearMap)
  have heq : lhsMap = rhsMap := (ssColBasis h j₀).ext fun u ↦ by
    have hact : act₀ (ssColBasis h j₀ u) =
        ∑ b : ι, c w z u.val b • (⟨T b j₀.val, h.2.1 b j₀.val⟩ : ssColSpan R T SS j₀.val) := by
      apply Subtype.ext; simp [act₀, hT.2 w z u.val j₀.val]
    simp only [lhsMap, rhsMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hact, map_sum,
      map_smul, Submodule.coe_subtype, ssColEquiv_coe_of_hasUniformStraightening h hu j₀ j,
      ssColEquiv_apply, ssColBasis_coe_apply, hT.2 w z u.val j.val]
  exact LinearMap.congr_fun heq y

/-- Left bimodule equivariance of `SchurSuperalgebra.bimoduleTensorDecomposition` under
`SchurSuperalgebra.HasUniformStraightening`. -/
theorem bimoduleTensorDecomposition_leftAct
    (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (h : IsSemistandardBasis R T SS) (hu : HasUniformStraightening R T SS)
    (l : SS) (w z : ι) (x : ssRowSpan R T SS l.val) (y : ssColSpan R T SS l.val) :
    ((bimoduleTensorDecomposition h l
      (⟨leftAct w z x.val, ssRowSpan_stable_leftAct hT h w z l.val x.property⟩ ⊗ₜ[R] y) :
      bimoduleSpan R T) : A) =
      leftAct w z (bimoduleTensorDecomposition h l (x ⊗ₜ[R] y)).val := by
  let actL := (leftAct w z).restrict (fun x' hx' ↦ ssRowSpan_stable_leftAct hT h w z l.val hx')
  let lhsMap := (bimoduleSpan R T).subtype.comp ((bimoduleTensorDecomposition h l).toLinearMap.comp
    (TensorProduct.map actL LinearMap.id))
  let rhsMap := (leftAct w z).comp ((bimoduleSpan R T).subtype.comp
    (bimoduleTensorDecomposition h l).toLinearMap)
  have heq : lhsMap = rhsMap :=
    ((ssRowBasis h l).tensorProduct (ssColBasis h l)).ext fun ⟨v, u⟩ ↦ by
      have htr : actL (ssRowBasis h l v) =
          ssRowEquiv h u l ⟨leftAct w z (ssRowBasis h u v).val,
            ssRowSpan_stable_leftAct hT h w z u.val (ssRowBasis h u v).property⟩ := by
        apply Subtype.ext
        have h1 := ssRowEquiv_leftAct hT h hu u l w z (ssRowBasis h u v)
        rw [ssRowEquiv_apply] at h1; exact h1.symm
      simp only [lhsMap, rhsMap, Module.Basis.tensorProduct_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
          Submodule.coe_subtype, htr]
      exact bimoduleTensorDecomposition_leftAct_tmul hT h l u v w z
  exact LinearMap.congr_fun heq (x ⊗ₜ[R] y)

/-- Right bimodule equivariance of `SchurSuperalgebra.bimoduleTensorDecomposition` under
`SchurSuperalgebra.HasUniformStraightening`. -/
theorem bimoduleTensorDecomposition_rightAct
    (hT : IsSchurEquivariantFamily R leftAct rightAct c T)
    (h : IsSemistandardBasis R T SS) (hu : HasUniformStraightening R T SS)
    (l : SS) (w z : ι) (x : ssRowSpan R T SS l.val) (y : ssColSpan R T SS l.val) :
    ((bimoduleTensorDecomposition h l
      (x ⊗ₜ[R] ⟨rightAct w z y.val, ssColSpan_stable_rightAct hT h w z l.val y.property⟩) :
      bimoduleSpan R T) : A) =
      rightAct w z (bimoduleTensorDecomposition h l (x ⊗ₜ[R] y)).val := by
  let actR := (rightAct w z).restrict (fun y' hy' ↦ ssColSpan_stable_rightAct hT h w z l.val hy')
  let lhsMap := (bimoduleSpan R T).subtype.comp ((bimoduleTensorDecomposition h l).toLinearMap.comp
    (TensorProduct.map LinearMap.id actR))
  let rhsMap := (rightAct w z).comp ((bimoduleSpan R T).subtype.comp
    (bimoduleTensorDecomposition h l).toLinearMap)
  have heq : lhsMap = rhsMap :=
    ((ssRowBasis h l).tensorProduct (ssColBasis h l)).ext fun ⟨v, u⟩ ↦ by
      have htr : actR (ssColBasis h l u) =
          ssColEquiv h v l ⟨rightAct w z (ssColBasis h v u).val,
            ssColSpan_stable_rightAct hT h w z v.val (ssColBasis h v u).property⟩ := by
        apply Subtype.ext
        have h1 := ssColEquiv_rightAct hT h hu v l w z (ssColBasis h v u)
        rw [ssColEquiv_apply] at h1; exact h1.symm
      simp only [lhsMap, rhsMap, Module.Basis.tensorProduct_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
          Submodule.coe_subtype, htr]
      exact bimoduleTensorDecomposition_tmul_rightAct hT h l u v w z
  exact LinearMap.congr_fun heq (x ⊗ₜ[R] y)

end BriniEquivariance

section Witnesses

private def fin2Zero : Fin 2 → Fin 2 := fun _ ↦ 0

private def fin2One : Fin 2 → Fin 2 := fun _ ↦ 1

private lemma fin2Zero_ne_fin2One : fin2Zero ≠ fin2One := fun h ↦
  (by decide : (0 : Fin 2) ≠ 1) (congr_fun h 0)

private lemma stdChi_int_ne_zero :
    (stdChi ℤ : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2) ≠ 0 := by
  intro h
  have hval := congr_arg (fun x : MatrixCoalgebra ℤ (Fin 2) 2 ↦ x (fin2Zero, fin2Zero))
    (congr_fun (congr_fun h fin2Zero) fin2Zero)
  simp [stdChi] at hval

private lemma univ_fin2_nontrivial : (Set.univ : Set (Fin 2 → Fin 2)).Nontrivial :=
  ⟨fin2Zero, trivial, fin2One, trivial, fin2Zero_ne_fin2One⟩

private lemma isSemistandardBasis_stdChi_univ :
    IsSemistandardBasis ℤ
      (stdChi ℤ : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2) Set.univ := by
  refine ⟨fun i j ↦ mem_ssRowSpan ℤ (stdChi ℤ) Set.univ i trivial,
    fun i j ↦ mem_ssColSpan ℤ (stdChi ℤ) Set.univ j trivial, ?_⟩
  rw [Fintype.linearIndependent_iff]; intro g hg p
  have heval := congr_arg (fun x : MatrixCoalgebra ℤ (Fin 2) 2 ↦ x (p.1.val, p.2.val)) hg
  simp only [sum_apply, smul_apply, FunLike.coe_zero, Pi.zero_apply,
    smul_eq_mul, stdChi, Finsupp.single_apply] at heval
  rw [Finset.sum_eq_single p] at heval
  · simpa using heval
  · intro q _ hqp
    have hne : (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) := fun h ↦
      hqp.symm (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
    simp [hne]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma hasUniformStraightening_stdChi_univ :
    HasUniformStraightening ℤ
      (stdChi ℤ : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2) Set.univ := by
  refine ⟨⟨fun j ↦ Finsupp.single ⟨j, trivial⟩ 1, fun i j ↦ ?_⟩,
    ⟨fun i ↦ Finsupp.single ⟨i, trivial⟩ 1, fun i j ↦ ?_⟩⟩ <;> simp

/-- Non-vacuity witness for `SchurSuperalgebra.IsSchurEquivariantFamily` over $\mathbb{Z}$. -/
theorem exists_isSchurEquivariantFamily :
    ∃ T : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2,
      T ≠ 0 ∧ IsSchurEquivariantFamily ℤ (stdLeftAct ℤ) (stdRightAct ℤ) (stdCoeff ℤ) T :=
  ⟨stdChi ℤ, stdChi_int_ne_zero, isSchurEquivariantFamily_stdChi ℤ⟩

/-- Non-tautology witness for `SchurSuperalgebra.IsSchurEquivariantFamily` over $\mathbb{Z}$. -/
theorem exists_not_isSchurEquivariantFamily :
    ∃ T : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2,
      T ≠ 0 ∧ ¬ IsSchurEquivariantFamily ℤ (stdLeftAct ℤ) (stdRightAct ℤ) (stdCoeff ℤ) T := by
  have hne : (fun _ _ : Fin 2 → Fin 2 ↦ stdChi ℤ fin2Zero fin2Zero) ≠ 0 := fun h ↦ by
    have hv := congr_arg (fun x : MatrixCoalgebra ℤ (Fin 2) 2 ↦ x (fin2Zero, fin2Zero))
      (congr_fun (congr_fun h fin2Zero) fin2Zero)
    simp [stdChi] at hv
  refine ⟨fun _ _ ↦ stdChi ℤ fin2Zero fin2Zero, hne, fun h ↦ ?_⟩
  have h1 := congr_arg (fun x : MatrixCoalgebra ℤ (Fin 2) 2 ↦ x (fin2Zero, fin2Zero))
    (h.1 fin2Zero fin2One fin2Zero fin2One)
  simp [stdLeftAct, stdChi, stdCoeff, fin2Zero_ne_fin2One.symm] at h1

/-- Non-vacuity witness for `SchurSuperalgebra.IsSemistandardBasis` over $\mathbb{Z}$. -/
theorem exists_isSemistandardBasis :
    ∃ (T : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2)
      (SS : Set (Fin 2 → Fin 2)),
      T ≠ 0 ∧ SS.Nontrivial ∧ IsSemistandardBasis ℤ T SS :=
  ⟨stdChi ℤ, Set.univ, stdChi_int_ne_zero, univ_fin2_nontrivial, isSemistandardBasis_stdChi_univ⟩

/-- Non-tautology witness for `SchurSuperalgebra.IsSemistandardBasis` over $\mathbb{Z}$. -/
theorem exists_not_isSemistandardBasis :
    ∃ (T : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2)
      (SS : Set (Fin 2 → Fin 2)),
      T ≠ 0 ∧ SS.Nonempty ∧ ¬ IsSemistandardBasis ℤ T SS := by
  refine ⟨stdChi ℤ, {fin2Zero}, stdChi_int_ne_zero, Set.singleton_nonempty fin2Zero, fun h ↦ ?_⟩
  let eval01 : MatrixCoalgebra ℤ (Fin 2) 2 →ₗ[ℤ] ℤ :=
    FunLike.evalLinearMap ℤ (MatrixCoalgebra ℤ (Fin 2) 2) (fin2Zero, fin2One)
  have hker : ssRowSpan ℤ (stdChi ℤ) {fin2Zero} fin2Zero ≤ LinearMap.ker eval01 := by
    rw [ssRowSpan_le_iff]; intro v hv; rw [Set.mem_singleton_iff] at hv; subst hv
    simp [eval01, stdChi, fin2Zero_ne_fin2One]
  have hmem := hker (h.1 fin2Zero fin2One)
  simp [eval01, stdChi] at hmem

/-- Non-vacuity witness for `SchurSuperalgebra.HasUniformStraightening` over $\mathbb{Z}$. -/
theorem exists_hasUniformStraightening :
    ∃ (T : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2)
      (SS : Set (Fin 2 → Fin 2)),
      T ≠ 0 ∧ SS.Nontrivial ∧ HasUniformStraightening ℤ T SS :=
  ⟨stdChi ℤ, Set.univ, stdChi_int_ne_zero, univ_fin2_nontrivial,
    hasUniformStraightening_stdChi_univ⟩

/-- Non-tautology witness for `SchurSuperalgebra.HasUniformStraightening` over $\mathbb{Z}$. -/
theorem exists_not_hasUniformStraightening :
    ∃ (T : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2)
      (SS : Set (Fin 2 → Fin 2)),
      T ≠ 0 ∧ SS.Nonempty ∧ ¬ HasUniformStraightening ℤ T SS := by
  refine ⟨stdChi ℤ, {fin2Zero}, stdChi_int_ne_zero, Set.singleton_nonempty fin2Zero,
    fun ⟨⟨rowCoeff, hrow⟩, _⟩ ↦ ?_⟩
  have hval := congr_arg (fun x : MatrixCoalgebra ℤ (Fin 2) 2 ↦ x (fin2Zero, fin2One))
    (hrow fin2Zero fin2One)
  simp only [stdChi, Finsupp.single_eq_same, Finsupp.sum, sum_apply,
    smul_apply, smul_eq_mul] at hval
  have hsum : (∑ v ∈ (rowCoeff fin2One).support,
      rowCoeff fin2One v * (Finsupp.single (fin2Zero, v.val) (1 : ℤ) :
        MatrixCoalgebra ℤ (Fin 2) 2) (fin2Zero, fin2One)) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [v.property]; simp [fin2Zero_ne_fin2One]
  omega

/-- Joint satisfiability witness for `SchurSuperalgebra.IsSchurEquivariantFamily`,
`SchurSuperalgebra.IsSemistandardBasis`, and `SchurSuperalgebra.HasUniformStraightening` on the
nontrivial $\mathbb{Z}$-module `SchurSuperalgebra.MatrixCoalgebra ℤ (Fin 2) 2`. -/
theorem exists_schurEquivariant_semistandard_uniformStraightening :
    Nontrivial (MatrixCoalgebra ℤ (Fin 2) 2) ∧
      ∃ (leftAct rightAct : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) →
          (MatrixCoalgebra ℤ (Fin 2) 2 →ₗ[ℤ] MatrixCoalgebra ℤ (Fin 2) 2))
        (c : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℤ)
        (T : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → MatrixCoalgebra ℤ (Fin 2) 2)
        (SS : Set (Fin 2 → Fin 2)),
        T ≠ 0 ∧ SS.Nontrivial ∧
          IsSchurEquivariantFamily ℤ leftAct rightAct c T ∧
          IsSemistandardBasis ℤ T SS ∧
          HasUniformStraightening ℤ T SS :=
  ⟨⟨0, stdChi ℤ fin2Zero fin2Zero, fun h ↦ by
      have hv := congr_arg (fun x : MatrixCoalgebra ℤ (Fin 2) 2 ↦ x (fin2Zero, fin2Zero)) h
      simp [stdChi] at hv⟩,
    stdLeftAct ℤ, stdRightAct ℤ, stdCoeff ℤ, stdChi ℤ, Set.univ, stdChi_int_ne_zero,
    univ_fin2_nontrivial, isSchurEquivariantFamily_stdChi ℤ, isSemistandardBasis_stdChi_univ,
    hasUniformStraightening_stdChi_univ⟩

end Witnesses

end SchurSuperalgebra
