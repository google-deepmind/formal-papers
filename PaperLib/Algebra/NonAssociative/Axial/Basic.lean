module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Fusion Laws, Primitive Axes, Miyamoto Involutions, and Frobenius Forms

Foundational theory of fusion laws, $\mathbb{Z}/2\mathbb{Z}$-graded fusion laws, the Jordan-type
fusion law $\mathcal{J}(\eta)$, eigenspace decompositions, primitive axes, axis projection
functionals, Miyamoto involutions, and Frobenius bilinear forms on commutative nonassociative
algebras.

## Main declarations

- `AxialAlgebra.FusionLaw`, `AxialAlgebra.GradedFusionLaw`, `AxialAlgebra.jordanFusionLaw`
- `AxialAlgebra.eigenspace`, `AxialAlgebra.eigenspaceSum`, `AxialAlgebra.eigenspace_iSupIndep`,
  `AxialAlgebra.IsPrimitiveAxis`, `AxialAlgebra.axisProj`, `AxialAlgebra.posSubspace`,
  `AxialAlgebra.negSubspace`, `AxialAlgebra.miyamoto`
- `AxialAlgebra.IsFrobeniusForm`, `AxialAlgebra.frobeniusRadical`,
  `AxialAlgebra.frobeniusRadical_mul_mem_left`, `AxialAlgebra.frobenius_orthogonal_eigenspace`,
  `AxialAlgebra.frobenius_miyamoto`, `AxialAlgebra.frobenius_axis_apply`

## References

* Daniel J. F. Fox, Vladimir G. Tkachev, *On the Peirce spectral rigidity of decorated incidence
  algebras*, arXiv:2609.25353 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace AxialAlgebra

/-! ### 1. Fusion laws, $\mathbb{Z}/2\mathbb{Z}$-gradings, and the Jordan-type fusion law -/
/-- A fusion law $\mathcal{F} = (S, \star)$ over `K`, consisting of `carrier : Set K` and a
symmetric map `star : K → K → Set K` valued in subsets of `carrier` and vanishing outside it. -/
@[ext]
structure FusionLaw (K : Type*) where
  /-- The eigenvalue carrier set $S \subseteq K$. -/
  carrier : Set K
  /-- The binary fusion map $\star : K \times K \to 2^K$. -/
  star : K → K → Set K
  /-- Symmetry $\mu \star \nu = \nu \star \mu$ of the fusion map. -/
  star_symm : ∀ μ ν, star μ ν = star ν μ
  /-- Fusion closure $\mu \star \nu \subseteq S$. -/
  star_subset_carrier : ∀ μ ν, star μ ν ⊆ carrier
  /-- Vanishing $\mu \star \nu = \emptyset$ whenever $\mu \notin S$. -/
  star_eq_empty_of_notMem_left : ∀ μ ν, μ ∉ carrier → star μ ν = ∅
namespace FusionLaw
variable {K : Type*} (F : FusionLaw K)
/-- Fusion sets vanish when the left eigenvalue lies outside `F.carrier`. -/
@[simp, grind =] theorem star_eq_empty_of_notMem_left' {μ : K} (hμ : μ ∉ F.carrier) (ν : K) :
    F.star μ ν = ∅ := F.star_eq_empty_of_notMem_left μ ν hμ

/-- Fusion sets vanish when the right eigenvalue lies outside `F.carrier`. -/
@[simp, grind =] theorem star_eq_empty_of_notMem_right (μ : K) {ν : K} (hν : ν ∉ F.carrier) :
    F.star μ ν = ∅ := F.star_symm μ ν ▸ F.star_eq_empty_of_notMem_left ν μ hν

/-- If $\omega \in \mu \star \nu$, then $\omega$, $\mu$, and $\nu$ all belong to `F.carrier`. -/
theorem mem_carrier_of_mem_star {μ ν ω : K} (hω : ω ∈ F.star μ ν) :
    ω ∈ F.carrier ∧ μ ∈ F.carrier ∧ ν ∈ F.carrier :=
  ⟨F.star_subset_carrier μ ν hω,
    by by_contra hμ; rw [F.star_eq_empty_of_notMem_left' hμ] at hω; exact hω,
    by by_contra hν; rw [F.star_eq_empty_of_notMem_right μ hν] at hω; exact hω⟩
end FusionLaw
/-- A $\mathbb{Z}/2\mathbb{Z}$-graded fusion law $\mathcal{F} = (S_+ \sqcup S_-, \star)$ over `K`,
partitioning `carrier` into disjoint subsets `pos` and `neg` compatible with the sign rule. -/
@[ext]
structure GradedFusionLaw (K : Type*) extends FusionLaw K where
  /-- Positive eigenvalue part $S_+ \subseteq S$. -/
  pos : Set K
  /-- Negative eigenvalue part $S_- \subseteq S$. -/
  neg : Set K
  /-- Partition union $S_+ \cup S_- = S$. -/
  pos_union_neg : pos ∪ neg = carrier
  /-- Partition disjointness $S_+ \cap S_- = \emptyset$. -/
  disjoint_pos_neg : Disjoint pos neg
  /-- Even-even fusion closure $S_+ \star S_+ \subseteq S_+$. -/
  star_pos_pos : ∀ ⦃μ ν⦄, μ ∈ pos → ν ∈ pos → star μ ν ⊆ pos
  /-- Odd-odd fusion closure $S_- \star S_- \subseteq S_+$. -/
  star_neg_neg : ∀ ⦃μ ν⦄, μ ∈ neg → ν ∈ neg → star μ ν ⊆ pos
  /-- Even-odd fusion closure $S_+ \star S_- \subseteq S_-$. -/
  star_pos_neg : ∀ ⦃μ ν⦄, μ ∈ pos → ν ∈ neg → star μ ν ⊆ neg
namespace GradedFusionLaw
variable {K : Type*} (G : GradedFusionLaw K)
/-- The positive part $S_+$ of a graded fusion law is contained in its carrier $S$. -/
theorem pos_subset_carrier : G.pos ⊆ G.carrier := G.pos_union_neg ▸ Set.subset_union_left

/-- The negative part $S_-$ of a graded fusion law is contained in its carrier $S$. -/
theorem neg_subset_carrier : G.neg ⊆ G.carrier := G.pos_union_neg ▸ Set.subset_union_right

/-- Odd-even fusion closure $S_- \star S_+ \subseteq S_-$. -/
theorem star_neg_pos ⦃μ ν : K⦄ (hμ : μ ∈ G.neg) (hν : ν ∈ G.pos) : G.star μ ν ⊆ G.neg :=
  G.star_symm μ ν ▸ G.star_pos_neg hν hμ
end GradedFusionLaw
section JordanFusionLaw
private def jordanStar {K : Type*} [Zero K] [One K] (η μ ν : K) : Set K :=
  {ω | (μ = 1 ∧ ν = 1 ∧ ω = 1) ∨ (μ = 0 ∧ ν = 0 ∧ ω = 0) ∨
       (((μ = 1 ∨ μ = 0) ∧ ν = η ∨ μ = η ∧ (ν = 1 ∨ ν = 0)) ∧ ω = η) ∨
       (μ = η ∧ ν = η ∧ (ω = 1 ∨ ω = 0))}

/-- The $\mathbb{Z}/2\mathbb{Z}$-graded Jordan-type fusion law $\mathcal{J}(\eta)$ for
$\eta \in K \setminus \{0, 1\}$, with $S_+ = \{1, 0\}$, $S_- = \{\eta\}$, $1 \star 1 = \{1\}$,
$0 \star 0 = \{0\}$, $1 \star 0 = \emptyset$, $1 \star \eta = 0 \star \eta = \{\eta\}$, and
$\eta \star \eta = \{1, 0\}$. -/
def jordanFusionLaw {K : Type*} [Zero K] [One K] (η : K)
    (hη0 : η ≠ 0) (hη1 : η ≠ 1) : GradedFusionLaw K where
  carrier := {1, 0, η}
  star := jordanStar η
  star_symm _ _ := by ext; simp only [jordanStar, Set.mem_ofPred_eq]; tauto
  star_subset_carrier _ _ _ hω := by
    simp only [jordanStar, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hω ⊢
    tauto
  star_eq_empty_of_notMem_left _ _ hμ := by
    ext; simp only [jordanStar, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hμ; tauto
  pos := {1, 0}
  neg := {η}
  pos_union_neg := by
    ext; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  disjoint_pos_neg := Set.disjoint_iff.mpr fun _ ⟨hp, hn⟩ ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hn; grind
  star_pos_pos _ _ hμ hν _ hω := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν ⊢
    simp only [jordanStar, Set.mem_ofPred_eq] at hω; grind
  star_neg_neg _ _ hμ hν _ hω := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν ⊢
    simp only [jordanStar, Set.mem_ofPred_eq] at hω; grind
  star_pos_neg _ _ hμ hν _ hω := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν ⊢
    simp only [jordanStar, Set.mem_ofPred_eq] at hω; grind
section JordanBasic
variable {K : Type*} [Zero K] [One K] {η : K} (hη0 : η ≠ 0) (hη1 : η ≠ 1)
/-- The carrier set of the Jordan-type fusion law $\mathcal{J}(\eta)$ is $\{1, 0, \eta\}$. -/
@[simp, grind =] theorem jordanFusionLaw_carrier :
    (jordanFusionLaw η hη0 hη1).carrier = {1, 0, η} := by rfl

/-- The positive part of the Jordan-type fusion law $\mathcal{J}(\eta)$ is $\{1, 0\}$. -/
@[simp, grind =] theorem jordanFusionLaw_pos :
    (jordanFusionLaw η hη0 hη1).pos = {1, 0} := by rfl

/-- The negative part of the Jordan-type fusion law $\mathcal{J}(\eta)$ is $\{\eta\}$. -/
@[simp, grind =] theorem jordanFusionLaw_neg :
    (jordanFusionLaw η hη0 hη1).neg = {η} := by rfl

/-- Fusion entry $\eta \star \eta = \{1, 0\}$ in $\mathcal{J}(\eta)$. -/
@[simp, grind =] theorem jordanFusionLaw_star_eta_eta :
    (jordanFusionLaw η hη0 hη1).star η η = {1, 0} := by
  ext; simp only [jordanFusionLaw, jordanStar, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]; grind
end JordanBasic
section JordanNontrivial
variable {K : Type*} [MulZeroOneClass K] [Nontrivial K] {η : K} (hη0 : η ≠ 0) (hη1 : η ≠ 1)
/-- Fusion entry $1 \star 1 = \{1\}$ in $\mathcal{J}(\eta)$. -/
@[simp, grind =] theorem jordanFusionLaw_star_one_one :
    (jordanFusionLaw η hη0 hη1).star 1 1 = {1} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [jordanFusionLaw, jordanStar]; grind

/-- Fusion entry $0 \star 0 = \{0\}$ in $\mathcal{J}(\eta)$. -/
@[simp, grind =] theorem jordanFusionLaw_star_zero_zero :
    (jordanFusionLaw η hη0 hη1).star 0 0 = {0} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [jordanFusionLaw, jordanStar]; grind

/-- Fusion entry $1 \star 0 = \emptyset$ in $\mathcal{J}(\eta)$. -/
@[simp, grind =] theorem jordanFusionLaw_star_one_zero :
    (jordanFusionLaw η hη0 hη1).star 1 0 = ∅ := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [jordanFusionLaw, jordanStar]; grind

/-- Fusion entry $0 \star 1 = \emptyset$ in $\mathcal{J}(\eta)$. -/
@[simp, grind =] theorem jordanFusionLaw_star_zero_one :
    (jordanFusionLaw η hη0 hη1).star 0 1 = ∅ := by
  rw [(jordanFusionLaw η hη0 hη1).star_symm, jordanFusionLaw_star_one_zero]

/-- Fusion entry $1 \star \eta = \{\eta\}$ in $\mathcal{J}(\eta)$. -/
@[simp, grind =] theorem jordanFusionLaw_star_one_eta :
    (jordanFusionLaw η hη0 hη1).star 1 η = {η} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [jordanFusionLaw, jordanStar]; grind

/-- Fusion entry $\eta \star 1 = \{\eta\}$ in $\mathcal{J}(\eta)$. -/
@[simp, grind =] theorem jordanFusionLaw_star_eta_one :
    (jordanFusionLaw η hη0 hη1).star η 1 = {η} := by
  rw [(jordanFusionLaw η hη0 hη1).star_symm, jordanFusionLaw_star_one_eta]

/-- Fusion entry $0 \star \eta = \{\eta\}$ in $\mathcal{J}(\eta)$. -/
@[simp, grind =] theorem jordanFusionLaw_star_zero_eta :
    (jordanFusionLaw η hη0 hη1).star 0 η = {η} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [jordanFusionLaw, jordanStar]; grind

/-- Fusion entry $\eta \star 0 = \{\eta\}$ in $\mathcal{J}(\eta)$. -/
@[simp, grind =] theorem jordanFusionLaw_star_eta_zero :
    (jordanFusionLaw η hη0 hη1).star η 0 = {η} := by
  rw [(jordanFusionLaw η hη0 hη1).star_symm, jordanFusionLaw_star_zero_eta]

/-- $\mathcal{J}(\eta)$ satisfies Seress's fusion hypothesis $0 \star \mu \subseteq \{\mu\}$. -/
theorem jordanFusionLaw_star_zero_subset_singleton {μ : K}
    (hμ : μ ∈ (jordanFusionLaw η hη0 hη1).carrier) :
    (jordanFusionLaw η hη0 hη1).star 0 μ ⊆ {μ} := by
  simp only [jordanFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl | rfl <;> simp
end JordanNontrivial
end JordanFusionLaw

/-! ### 2. Eigenspaces, primitive axes, projections, Miyamoto involutions, and Frobenius forms -/
section Eigenspaces
variable (K : Type*) {A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]
/-- The $\mu$-eigenspace $A_\mu(a) = \{x \in A : a x = \mu x\}$ of left multiplication by `a`. -/
def eigenspace (a : A) (μ : K) : Submodule K A :=
  Module.End.eigenspace (LinearMap.mulLeft K a) μ

/-- Definition of `AxialAlgebra.eigenspace` as `Module.End.eigenspace (LinearMap.mulLeft K a)`. -/
theorem eigenspace_def (a : A) (μ : K) :
    eigenspace K a μ = Module.End.eigenspace (LinearMap.mulLeft K a) μ := by rfl

/-- Membership characterization for the $\mu$-eigenspace $A_\mu(a)$. -/
@[simp, grind =] theorem mem_eigenspace_iff {a x : A} {μ : K} :
    x ∈ eigenspace K a μ ↔ a * x = μ • x := Module.End.mem_eigenspace_iff

/-- The sum $\bigoplus_{\mu \in T} A_\mu(a)$ of eigenspaces of `a` over `T : Set K`. -/
def eigenspaceSum (a : A) (T : Set K) : Submodule K A := ⨆ μ ∈ T, eigenspace K a μ

/-- Supremum definition of `AxialAlgebra.eigenspaceSum`. -/
theorem eigenspaceSum_def (a : A) (T : Set K) :
    eigenspaceSum K a T = ⨆ μ ∈ T, eigenspace K a μ := by rfl

/-- The eigenspace sum over the empty set is `⊥`. -/
@[simp, grind =] theorem eigenspaceSum_empty (a : A) : eigenspaceSum K a ∅ = ⊥ := by
  simp [eigenspaceSum]

/-- The eigenspace sum over a singleton `{\mu}` is the single eigenspace $A_\mu(a)$. -/
@[simp, grind =] theorem eigenspaceSum_singleton (a : A) (μ : K) :
    eigenspaceSum K a {μ} = eigenspace K a μ := iSup_singleton

/-- The eigenspace sum over `insert μ T` splits as $A_\mu(a) \sqcup \bigoplus_{\nu \in T}
A_\nu(a)$. -/
theorem eigenspaceSum_insert (a : A) (μ : K) (T : Set K) :
    eigenspaceSum K a (insert μ T) = eigenspace K a μ ⊔ eigenspaceSum K a T := iSup_insert

/-- The eigenspace sum over a union splits as the supremum of the two eigenspace sums. -/
theorem eigenspaceSum_union (a : A) (S T : Set K) :
    eigenspaceSum K a (S ∪ T) = eigenspaceSum K a S ⊔ eigenspaceSum K a T := iSup_union

/-- Monotonicity of `AxialAlgebra.eigenspaceSum` in the eigenvalue index set. -/
theorem eigenspaceSum_mono {a : A} {S T : Set K} (h : S ⊆ T) :
    eigenspaceSum K a S ≤ eigenspaceSum K a T := biSup_mono h

/-- Every element of $A_\mu(a)$ with $\mu \in T$ lies in the eigenspace sum over `T`. -/
theorem mem_eigenspaceSum_of_mem {a x : A} {T : Set K} {μ : K}
    (hμ : μ ∈ T) (hx : x ∈ eigenspace K a μ) : x ∈ eigenspaceSum K a T :=
  le_biSup (eigenspace K a) hμ hx

/-- Induction principle for elements of `AxialAlgebra.eigenspaceSum K a T`. -/
theorem eigenspaceSum_induction {a : A} {T : Set K} {motive : A → Prop}
    {x : A} (hx : x ∈ eigenspaceSum K a T)
    (mem : ∀ μ ∈ T, ∀ y ∈ eigenspace K a μ, motive y)
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y + z)) : motive x := by
  refine Submodule.iSup_induction (p := fun μ ↦ ⨆ (_ : μ ∈ T), eigenspace K a μ)
    (motive := motive) hx (fun μ y hy ↦ ?_) zero add
  by_cases hμ : μ ∈ T
  · simp only [iSup_pos hμ] at hy; exact mem μ hμ y hy
  · simp only [iSup_neg hμ, Submodule.mem_bot] at hy; subst hy; exact zero
end Eigenspaces
section PrimitiveAxes
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]
/-- Distinct eigenspaces $A_\mu(a)$ of any element `a : A` over a field `K` form an independent
family of `K`-subspaces (`iSupIndep`). -/
theorem eigenspace_iSupIndep (a : A) : iSupIndep (eigenspace K a) :=
  Module.End.eigenspaces_iSupIndep (LinearMap.mulLeft K a : Module.End K A)

/-- Eigenspace sums over disjoint eigenvalue sets `S` and `T` are disjoint. -/
theorem disjoint_eigenspaceSum {a : A} {S T : Set K} (h : Disjoint S T) :
    Disjoint (eigenspaceSum K a S) (eigenspaceSum K a T) :=
  (eigenspace_iSupIndep (a := a)).disjoint_biSup_biSup h

/-- Eigenspaces for distinct eigenvalues $\mu \ne \nu$ are disjoint. -/
theorem disjoint_eigenspace {a : A} {μ ν : K} (h : μ ≠ ν) :
    Disjoint (eigenspace K a μ) (eigenspace K a ν) := by
  rw [← eigenspaceSum_singleton K a μ, ← eigenspaceSum_singleton K a ν]
  exact disjoint_eigenspaceSum (Set.disjoint_singleton.mpr h)

/-- An element `a : A` is a primitive $\mathcal{F}$-axis if $1 \in S$, $a \ne 0$, $a^2 = a$,
$A_1(a) = K a$, $A = \bigoplus_{\mu \in S} A_\mu(a)$, and $A_\mu(a) A_\nu(a) \subseteq
\bigoplus_{\omega \in \mu \star \nu} A_\omega(a)$ for all $\mu, \nu \in S$. -/
def IsPrimitiveAxis (F : FusionLaw K) (a : A) : Prop :=
  (1 : K) ∈ F.carrier ∧ a ≠ 0 ∧ a * a = a ∧ eigenspace K a 1 = K ∙ a ∧
  eigenspaceSum K a F.carrier = ⊤ ∧
  ∀ ⦃μ⦄, μ ∈ F.carrier → ∀ ⦃ν⦄, ν ∈ F.carrier →
    ∀ ⦃x⦄, x ∈ eigenspace K a μ → ∀ ⦃y⦄, y ∈ eigenspace K a ν →
      x * y ∈ eigenspaceSum K a (F.star μ ν)

/-- Characterization of `AxialAlgebra.IsPrimitiveAxis` by its six defining conditions. -/
@[simp, grind =] theorem isPrimitiveAxis_iff {F : FusionLaw K} {a : A} :
    IsPrimitiveAxis F a ↔
      (1 : K) ∈ F.carrier ∧ a ≠ 0 ∧ a * a = a ∧ eigenspace K a 1 = K ∙ a ∧
      eigenspaceSum K a F.carrier = ⊤ ∧
      ∀ ⦃μ⦄, μ ∈ F.carrier → ∀ ⦃ν⦄, ν ∈ F.carrier →
        ∀ ⦃x⦄, x ∈ eigenspace K a μ → ∀ ⦃y⦄, y ∈ eigenspace K a ν →
          x * y ∈ eigenspaceSum K a (F.star μ ν) := Iff.rfl

/-- For a primitive $\mathcal{F}$-axis `a`, the eigenvalue `1` belongs to `F.carrier`. -/
theorem IsPrimitiveAxis.one_mem {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) :
    (1 : K) ∈ F.carrier := ha.1

/-- Every primitive $\mathcal{F}$-axis is nonzero. -/
theorem IsPrimitiveAxis.ne_zero {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) :
    a ≠ 0 := ha.2.1

/-- Every primitive $\mathcal{F}$-axis is idempotent: $a^2 = a$. -/
theorem IsPrimitiveAxis.mul_self {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) :
    a * a = a := ha.2.2.1

/-- Every primitive $\mathcal{F}$-axis satisfies `IsIdempotentElem a`. -/
theorem IsPrimitiveAxis.isIdempotentElem {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) :
    IsIdempotentElem a := ha.2.2.1

/-- Primitivity of an $\mathcal{F}$-axis `a`: its $1$-eigenspace is $K a$. -/
theorem IsPrimitiveAxis.eigenspace_one {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) :
    eigenspace K a 1 = K ∙ a := ha.2.2.2.1

/-- Semisimplicity of a primitive $\mathcal{F}$-axis `a`: the eigenspaces over `F.carrier` span
`A`. -/
theorem IsPrimitiveAxis.eigenspaceSum_eq_top {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) : eigenspaceSum K a F.carrier = ⊤ := ha.2.2.2.2.1

/-- Fusion rule $A_\mu(a) A_\nu(a) \subseteq \bigoplus_{\omega \in \mu \star \nu} A_\omega(a)$ for
a primitive $\mathcal{F}$-axis `a`. -/
theorem IsPrimitiveAxis.mul_mem_eigenspaceSum {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) {μ ν : K} (hμ : μ ∈ F.carrier) (hν : ν ∈ F.carrier)
    {x y : A} (hx : x ∈ eigenspace K a μ) (hy : y ∈ eigenspace K a ν) :
    x * y ∈ eigenspaceSum K a (F.star μ ν) := ha.2.2.2.2.2 hμ hν hx hy

/-- Every primitive $\mathcal{F}$-axis `a` lies in its own $1$-eigenspace $A_1(a)$. -/
theorem IsPrimitiveAxis.self_mem_eigenspace_one {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) : a ∈ eigenspace K a 1 := by
  rw [mem_eigenspace_iff, ha.mul_self, one_smul]

/-- Set-level fusion closure: if $\mu \star \nu \subseteq U$ for all $\mu \in S$ and $\nu \in T$,
then $A_S(a) A_T(a) \subseteq A_U(a)$. -/
theorem IsPrimitiveAxis.mul_mem_eigenspaceSum_of_subset {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) {S T U : Set K} (hS : S ⊆ F.carrier) (hT : T ⊆ F.carrier)
    (hstar : ∀ ⦃μ ν⦄, μ ∈ S → ν ∈ T → F.star μ ν ⊆ U)
    {x y : A} (hx : x ∈ eigenspaceSum K a S) (hy : y ∈ eigenspaceSum K a T) :
    x * y ∈ eigenspaceSum K a U :=
  eigenspaceSum_induction K (motive := fun z ↦ z * y ∈ eigenspaceSum K a U) hx
    (fun _ hμ x' hx' ↦ eigenspaceSum_induction K (motive := fun z ↦ x' * z ∈ eigenspaceSum K a U) hy
      (fun _ hν _ hy' ↦ eigenspaceSum_mono K (hstar hμ hν)
        (ha.mul_mem_eigenspaceSum (hS hμ) (hT hν) hx' hy'))
      (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv))
    (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)

/-- Internal direct-sum decomposition $A = K a \oplus \bigoplus_{\mu \in S \setminus \{1\}}
A_\mu(a)$ for a primitive $\mathcal{F}$-axis `a`. -/
theorem isCompl_span_axis_eigenspaceSum {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) :
    IsCompl (K ∙ a) (eigenspaceSum K a (F.carrier \ {1})) := by
  rw [← ha.eigenspace_one]
  refine IsCompl.mk (eigenspaceSum_singleton K a 1 ▸
    disjoint_eigenspaceSum (by rw [Set.disjoint_singleton_left]; simp)) ?_
  rw [codisjoint_iff, ← eigenspaceSum_insert, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem ha.one_mem, ha.eigenspaceSum_eq_top]

private lemma toSpanSingleton_inj {E : Type*} [AddCommGroup E] [Module K E] {a : E} (ha : a ≠ 0) :
    Function.Injective (LinearMap.toSpanSingleton K E a) := fun _ _ hrs ↦
  sub_eq_zero.mp <| (smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr hrs)).resolve_right ha

private lemma isCompl_range_toSpanSingleton_axis {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) :
    IsCompl (LinearMap.range (LinearMap.toSpanSingleton K A a))
      (eigenspaceSum K a (F.carrier \ {1})) := by
  rw [LinearMap.range_toSpanSingleton]; exact isCompl_span_axis_eigenspaceSum ha

/-- The unique `K`-linear axis projection functional $\varphi_a : A \to K$ satisfying
$x - \varphi_a(x) a \in \bigoplus_{\mu \in S \setminus \{1\}} A_\mu(a)$. -/
noncomputable def axisProj {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) : A →ₗ[K] K :=
  LinearMap.linearProjOfIsCompl (eigenspaceSum K a (F.carrier \ {1}))
    (LinearMap.toSpanSingleton K A a) (toSpanSingleton_inj ha.ne_zero)
    (isCompl_range_toSpanSingleton_axis ha)

/-- The axis projection functional sends the axis `a` to `1`: $\varphi_a(a) = 1$. -/
@[simp, grind =] theorem axisProj_self {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) :
    axisProj ha a = 1 := by
  simpa only [axisProj, LinearMap.toSpanSingleton_apply, one_smul] using
    LinearMap.linearProjOfIsCompl_apply_left (q := eigenspaceSum K a (F.carrier \ {1}))
      (LinearMap.toSpanSingleton K A a) (toSpanSingleton_inj ha.ne_zero)
      (isCompl_range_toSpanSingleton_axis ha) (1 : K)

/-- The axis projection functional `axisProj ha` vanishes on
$\bigoplus_{\mu \in S \setminus \{1\}} A_\mu(a)$. -/
theorem axisProj_eq_zero_of_mem_eigenspaceSum {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) {x : A}
    (hx : x ∈ eigenspaceSum K a (F.carrier \ {1})) : axisProj ha x = 0 :=
  LinearMap.linearProjOfIsCompl_apply_right' (q := eigenspaceSum K a (F.carrier \ {1}))
    (LinearMap.toSpanSingleton K A a) (toSpanSingleton_inj ha.ne_zero)
    (isCompl_range_toSpanSingleton_axis ha) x hx

/-- `axisProj ha` vanishes on every eigenspace $A_\mu(a)$ with $\mu \in S$ and $\mu \ne 1$. -/
theorem axisProj_eq_zero_of_mem_eigenspace {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) {μ : K} (hμ : μ ∈ F.carrier) (hμ1 : μ ≠ 1)
    {x : A} (hx : x ∈ eigenspace K a μ) : axisProj ha x = 0 :=
  axisProj_eq_zero_of_mem_eigenspaceSum ha (mem_eigenspaceSum_of_mem K ⟨hμ, hμ1⟩ hx)

/-- Defining decomposition property $x - \varphi_a(x) a \in \bigoplus_{\mu \in S \setminus \{1\}}
A_\mu(a)$ of `AxialAlgebra.axisProj`. -/
theorem sub_axisProj_smul_mem {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) (x : A) :
    x - axisProj ha x • a ∈ eigenspaceSum K a (F.carrier \ {1}) := by
  obtain ⟨u, v, huv, -⟩ := Submodule.existsUnique_add_of_isCompl
    (isCompl_range_toSpanSingleton_axis ha) x
  obtain ⟨r, hr⟩ := LinearMap.mem_range.mp u.property
  have hx : x = r • a + v := by rw [← huv, ← hr, LinearMap.toSpanSingleton_apply]
  have h1 : axisProj ha x = r := by
    rw [hx, map_add, map_smul, axisProj_self, smul_eq_mul, mul_one,
      axisProj_eq_zero_of_mem_eigenspaceSum ha v.property, add_zero]
  rw [h1, hx, add_sub_cancel_left]; exact v.property

/-- Pointwise characterization of `axisProj ha x`: if $x - r a \in \bigoplus_{\mu \in S \setminus
\{1\}} A_\mu(a)$, then $\varphi_a(x) = r$. -/
theorem axisProj_eq_of_sub_smul_mem {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a)
    {x : A} {r : K} (hr : x - r • a ∈ eigenspaceSum K a (F.carrier \ {1})) :
    axisProj ha x = r := by
  have h0 := axisProj_eq_zero_of_mem_eigenspaceSum ha hr
  rw [map_sub, map_smul, axisProj_self, smul_eq_mul, mul_one, sub_eq_zero] at h0; exact h0

/-- Uniqueness of the linear functional $\varphi_a : A \to K$. -/
theorem axisProj_unique {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) {φ : A →ₗ[K] K}
    (hφ : ∀ x, x - φ x • a ∈ eigenspaceSum K a (F.carrier \ {1})) : φ = axisProj ha :=
  LinearMap.ext fun x ↦ (axisProj_eq_of_sub_smul_mem ha (hφ x)).symm

/-- The positive subspace $A_+(a) = \bigoplus_{\mu \in S_+} A_\mu(a)$ of `G`. -/
def posSubspace (G : GradedFusionLaw K) (a : A) : Submodule K A := eigenspaceSum K a G.pos

/-- Definition of `AxialAlgebra.posSubspace` as `eigenspaceSum K a G.pos`. -/
theorem posSubspace_def (G : GradedFusionLaw K) (a : A) :
    posSubspace G a = eigenspaceSum K a G.pos := by rfl

/-- The negative subspace $A_-(a) = \bigoplus_{\mu \in S_-} A_\mu(a)$ of `G`. -/
def negSubspace (G : GradedFusionLaw K) (a : A) : Submodule K A := eigenspaceSum K a G.neg

/-- Definition of `AxialAlgebra.negSubspace` as `eigenspaceSum K a G.neg`. -/
theorem negSubspace_def (G : GradedFusionLaw K) (a : A) :
    negSubspace G a = eigenspaceSum K a G.neg := by rfl

/-- The positive and negative subspaces $A_+(a)$ and $A_-(a)$ are disjoint. -/
theorem disjoint_posSubspace_negSubspace (G : GradedFusionLaw K) (a : A) :
    Disjoint (posSubspace G a) (negSubspace G a) := disjoint_eigenspaceSum G.disjoint_pos_neg

/-- For a primitive axis `a` of a graded fusion law `G`, $A_+(a) \sqcup A_-(a) = \top$. -/
theorem posSubspace_sup_negSubspace {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) : posSubspace G a ⊔ negSubspace G a = ⊤ := by
  rw [posSubspace, negSubspace, ← eigenspaceSum_union, G.pos_union_neg, ha.eigenspaceSum_eq_top]

/-- Complementarity `IsCompl (posSubspace G a) (negSubspace G a)` for a primitive axis `a`. -/
theorem isCompl_posSubspace_negSubspace {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) : IsCompl (posSubspace G a) (negSubspace G a) :=
  IsCompl.mk (disjoint_posSubspace_negSubspace G a)
    (codisjoint_iff.mpr (posSubspace_sup_negSubspace ha))

/-- Grading multiplication rule $A_+(a) A_+(a) \subseteq A_+(a)$. -/
theorem mul_mem_posSubspace_of_pos_pos {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) {x y : A}
    (hx : x ∈ posSubspace G a) (hy : y ∈ posSubspace G a) : x * y ∈ posSubspace G a :=
  ha.mul_mem_eigenspaceSum_of_subset G.pos_subset_carrier G.pos_subset_carrier G.star_pos_pos hx hy

/-- Grading multiplication rule $A_-(a) A_-(a) \subseteq A_+(a)$. -/
theorem mul_mem_posSubspace_of_neg_neg {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) {x y : A}
    (hx : x ∈ negSubspace G a) (hy : y ∈ negSubspace G a) : x * y ∈ posSubspace G a :=
  ha.mul_mem_eigenspaceSum_of_subset G.neg_subset_carrier G.neg_subset_carrier G.star_neg_neg hx hy

/-- Grading multiplication rule $A_+(a) A_-(a) \subseteq A_-(a)$. -/
theorem mul_mem_negSubspace_of_pos_neg {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) {x y : A}
    (hx : x ∈ posSubspace G a) (hy : y ∈ negSubspace G a) : x * y ∈ negSubspace G a :=
  ha.mul_mem_eigenspaceSum_of_subset G.pos_subset_carrier G.neg_subset_carrier G.star_pos_neg hx hy

/-- Grading multiplication rule $A_-(a) A_+(a) \subseteq A_-(a)$. -/
theorem mul_mem_negSubspace_of_neg_pos {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) {x y : A}
    (hx : x ∈ negSubspace G a) (hy : y ∈ posSubspace G a) : x * y ∈ negSubspace G a :=
  ha.mul_mem_eigenspaceSum_of_subset G.neg_subset_carrier G.pos_subset_carrier G.star_neg_pos hx hy

private noncomputable def miyamotoEnd {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) : Module.End K A :=
  LinearMap.ofIsCompl (isCompl_posSubspace_negSubspace ha)
    (posSubspace G a).subtype (-(negSubspace G a).subtype)

private lemma miyamotoEnd_apply_pos {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) {x : A} (hx : x ∈ posSubspace G a) :
    miyamotoEnd ha x = x := by
  simpa only [miyamotoEnd, Submodule.coe_subtype] using
    LinearMap.ofIsCompl_apply_left (isCompl_posSubspace_negSubspace ha)
      (φ := (posSubspace G a).subtype) (ψ := -(negSubspace G a).subtype) ⟨x, hx⟩

private lemma miyamotoEnd_apply_neg {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) {x : A} (hx : x ∈ negSubspace G a) :
    miyamotoEnd ha x = -x := by
  simpa only [miyamotoEnd, LinearMap.neg_apply, Submodule.coe_subtype] using
    LinearMap.ofIsCompl_apply_right (isCompl_posSubspace_negSubspace ha)
      (φ := (posSubspace G a).subtype) (ψ := -(negSubspace G a).subtype) ⟨x, hx⟩

private lemma miyamotoEnd_involutive {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) : Function.Involutive (miyamotoEnd ha) := fun x ↦ by
  obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl
    (isCompl_posSubspace_negSubspace ha) x
  rw [map_add, miyamotoEnd_apply_pos ha u.property, miyamotoEnd_apply_neg ha v.property,
    map_add, map_neg, miyamotoEnd_apply_pos ha u.property, miyamotoEnd_apply_neg ha v.property,
      neg_neg]

/-- The Miyamoto involution $\tau_a : A \simeq_K A$ associated to a primitive axis `a` of a
$\mathbb{Z}/2\mathbb{Z}$-graded fusion law `G`, acting as $+1$ on $A_+(a)$ and $-1$ on $A_-(a)$. -/
noncomputable def miyamoto {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) : A ≃ₗ[K] A :=
  LinearEquiv.ofInvolutive (miyamotoEnd ha) (miyamotoEnd_involutive ha)

/-- The Miyamoto involution $\tau_a$ fixes every element of $A_+(a)$. -/
theorem miyamoto_apply_of_mem_posSubspace {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) {x : A} (hx : x ∈ posSubspace G a) :
    miyamoto ha x = x := miyamotoEnd_apply_pos ha hx

/-- The Miyamoto involution $\tau_a$ negates every element of $A_-(a)$. -/
theorem miyamoto_apply_of_mem_negSubspace {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) {x : A} (hx : x ∈ negSubspace G a) :
    miyamoto ha x = -x := miyamotoEnd_apply_neg ha hx

/-- The Miyamoto involution $\tau_a$ is involutive: $\tau_a(\tau_a(x)) = x$. -/
@[simp, grind =] theorem miyamoto_involutive {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (x : A) :
    miyamoto ha (miyamoto ha x) = x := miyamotoEnd_involutive ha x

/-- The inverse of the Miyamoto involution $\tau_a$ is $\tau_a$ itself. -/
@[simp] theorem miyamoto_symm {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) : (miyamoto ha).symm = miyamoto ha :=
  LinearEquiv.ext fun _ ↦ rfl

/-- When $1 \in S_+$, the Miyamoto involution $\tau_a$ fixes the axis `a`. -/
theorem miyamoto_self {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (h1 : (1 : K) ∈ G.pos) : miyamoto ha a = a :=
  miyamoto_apply_of_mem_posSubspace ha (mem_eigenspaceSum_of_mem K h1 ha.self_mem_eigenspace_one)

/-- The Miyamoto involution $\tau_a$ is a `K`-algebra automorphism:
$\tau_a(x y) = \tau_a(x) \tau_a(y)$. -/
@[simp, grind =] theorem miyamoto_mul {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (x y : A) :
    miyamoto ha (x * y) = miyamoto ha x * miyamoto ha y := by
  obtain ⟨u₁, u₂, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl
    (isCompl_posSubspace_negSubspace ha) x
  obtain ⟨v₁, v₂, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl
    (isCompl_posSubspace_negSubspace ha) y
  simp only [add_mul, mul_add, map_add, miyamoto_apply_of_mem_posSubspace ha u₁.property,
    miyamoto_apply_of_mem_negSubspace ha u₂.property,
      miyamoto_apply_of_mem_posSubspace ha v₁.property,
    miyamoto_apply_of_mem_negSubspace ha v₂.property,
    miyamoto_apply_of_mem_posSubspace ha
      (mul_mem_posSubspace_of_pos_pos ha u₁.property v₁.property),
    miyamoto_apply_of_mem_posSubspace ha
      (mul_mem_posSubspace_of_neg_neg ha u₂.property v₂.property),
    miyamoto_apply_of_mem_negSubspace ha
      (mul_mem_negSubspace_of_pos_neg ha u₁.property v₂.property),
    miyamoto_apply_of_mem_negSubspace ha
      (mul_mem_negSubspace_of_neg_pos ha u₂.property v₁.property),
    neg_mul, mul_neg]
  abel

/-- Every `K`-linear equivalence preserving multiplication maps primitive $\mathcal{F}$-axes to
primitive $\mathcal{F}$-axes. -/
theorem IsPrimitiveAxis.map_equiv {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) (e : A ≃ₗ[K] A) (hmul : ∀ x y, e (x * y) = e x * e y) :
    IsPrimitiveAxis F (e a) := by
  have heig : ∀ μ : K, eigenspace K (e a) μ = (eigenspace K a μ).map (e : A →ₗ[K] A) := fun μ ↦ by
    ext y; refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · change e.symm y ∈ eigenspace K a μ; rw [mem_eigenspace_iff]
      apply e.injective
      rw [hmul, e.apply_symm_apply, map_smul, e.apply_symm_apply, (mem_eigenspace_iff K).mp hy]
    · rintro ⟨x, hx, rfl⟩
      change x ∈ eigenspace K a μ at hx; rw [mem_eigenspace_iff] at hx ⊢
      change e a * e x = μ • e x; rw [← hmul, hx, map_smul]
  have hsum : ∀ T : Set K, eigenspaceSum K (e a) T = (eigenspaceSum K a T).map (e : A →ₗ[K] A) :=
    fun T ↦ by simp only [eigenspaceSum, heig, Submodule.map_iSup]
  refine ⟨ha.one_mem, fun h0 ↦ ha.ne_zero (e.injective (by rw [h0, map_zero])),
    by rw [← hmul, ha.mul_self], ?_, ?_, fun μ hμ ν hν x hx y hy ↦ ?_⟩
  · rw [heig 1, ha.eigenspace_one, Submodule.map_span, Set.image_singleton]; rfl
  · rw [hsum, ha.eigenspaceSum_eq_top, Submodule.map_top, LinearEquiv.range]
  · rw [heig μ] at hx; rw [heig ν] at hy; rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩; rw [hsum]
    exact ⟨x₀ * y₀, ha.mul_mem_eigenspaceSum hμ hν hx₀ hy₀, hmul x₀ y₀⟩

/-- The Miyamoto involution $\tau_a$ sends any primitive $\mathcal{F}$-axis `b` to a primitive
$\mathcal{F}$-axis $\tau_a(b)$. -/
theorem IsPrimitiveAxis.miyamoto {G : GradedFusionLaw K} {a b : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (hb : IsPrimitiveAxis G.toFusionLaw b) :
    IsPrimitiveAxis G.toFusionLaw (AxialAlgebra.miyamoto ha b) :=
  hb.map_equiv (AxialAlgebra.miyamoto ha) (miyamoto_mul ha)

/-- Conjugating a Miyamoto involution by any algebra automorphism `e` mapping `a` to `b`. -/
theorem miyamoto_conj_equiv {G : GradedFusionLaw K} {a b : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (hb : IsPrimitiveAxis G.toFusionLaw b)
    (e : A ≃ₗ[K] A) (hmul : ∀ x y, e (x * y) = e x * e y) (heab : e a = b) (x : A) :
    miyamoto hb (e x) = e (miyamoto ha x) := by
  subst heab
  have hmap : ∀ {S : Set K} {z : A}, z ∈ eigenspaceSum K a S → e z ∈ eigenspaceSum K (e a) S :=
    fun {S z} hz ↦ eigenspaceSum_induction K (motive := fun w ↦ e w ∈ eigenspaceSum K (e a) S) hz
      (fun μ hμ w hw ↦ mem_eigenspaceSum_of_mem K hμ <| (mem_eigenspace_iff K).mpr
        (by rw [← hmul, (mem_eigenspace_iff K).mp hw, map_smul]))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
  obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl
    (isCompl_posSubspace_negSubspace ha) x
  rw [e.map_add, (miyamoto hb).map_add, (miyamoto ha).map_add,
    miyamoto_apply_of_mem_posSubspace hb (hmap u.property),
    miyamoto_apply_of_mem_negSubspace hb (hmap v.property),
    miyamoto_apply_of_mem_posSubspace ha u.property,
      miyamoto_apply_of_mem_negSubspace ha v.property,
    e.map_add, map_neg e]
end PrimitiveAxes
section FrobeniusForms
/-- A Frobenius form on a commutative `K`-algebra `A` is a symmetric `K`-bilinear form `B`
satisfying $(x y, z) = (x, y z)$ for all `x, y, z : A`. -/
def IsFrobeniusForm {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A] [Module K A]
    (B : LinearMap.BilinForm K A) : Prop :=
  B.IsSymm ∧ ∀ x y z : A, B (x * y) z = B x (y * z)

/-- Characterization of `AxialAlgebra.IsFrobeniusForm` as symmetry and associativity with the
product. -/
@[simp, grind =] theorem isFrobeniusForm_iff {K A : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] {B : LinearMap.BilinForm K A} :
    IsFrobeniusForm B ↔ B.IsSymm ∧ ∀ x y z : A, B (x * y) z = B x (y * z) := Iff.rfl

/-- Every Frobenius form is symmetric. -/
theorem IsFrobeniusForm.isSymm {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A]
    [Module K A] {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) : B.IsSymm := hB.1

/-- Associativity $(x y, z) = (x, y z)$ of a Frobenius form with algebra multiplication. -/
theorem IsFrobeniusForm.mul_left {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A]
    [Module K A] {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) (x y z : A) :
    B (x * y) z = B x (y * z) := hB.2 x y z

/-- The radical $A^\perp = \{u \in A : \forall y \in A, B(u, y) = 0\}$ of a bilinear form `B`. -/
def frobeniusRadical {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (B : LinearMap.BilinForm K A) : Submodule K A := LinearMap.ker B

/-- Kernel definition of `AxialAlgebra.frobeniusRadical`. -/
theorem frobeniusRadical_def {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (B : LinearMap.BilinForm K A) : frobeniusRadical B = LinearMap.ker B := by rfl

/-- Membership characterization for the radical $A^\perp$ of a bilinear form `B`. -/
@[simp, grind =] theorem mem_frobeniusRadical_iff {K A : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] {B : LinearMap.BilinForm K A} {u : A} :
    u ∈ frobeniusRadical B ↔ ∀ y : A, B u y = 0 := by simp [frobeniusRadical, LinearMap.ext_iff]

/-- The radical $A^\perp$ of any Frobenius form is closed under right multiplication. -/
theorem frobeniusRadical_mul_mem_left {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A]
    [Module K A] {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {u : A} (hu : u ∈ frobeniusRadical B) (y : A) : u * y ∈ frobeniusRadical B := by
  rw [mem_frobeniusRadical_iff] at hu ⊢; intro z; rw [hB.mul_left, hu (y * z)]

/-- The radical $A^\perp$ of any Frobenius form is closed under left multiplication. -/
theorem frobeniusRadical_mul_mem_right {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A]
    [Module K A] {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    (x : A) {u : A} (hu : u ∈ frobeniusRadical B) : x * u ∈ frobeniusRadical B :=
  mul_comm x u ▸ frobeniusRadical_mul_mem_left hB hu x
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
/-- Distinct eigenspaces of any element `a : A` are mutually orthogonal under any Frobenius form:
$(A_\mu(a), A_\nu(a)) = 0$ for $\mu \ne \nu$. -/
theorem frobenius_orthogonal_eigenspace {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a x y : A} {μ ν : K} (hμν : μ ≠ ν)
    (hx : x ∈ eigenspace K a μ) (hy : y ∈ eigenspace K a ν) : B x y = 0 := by
  have h1 : B (a * x) y = μ * B x y := by
    rw [(mem_eigenspace_iff K).mp hx, LinearMap.map_smul₂, smul_eq_mul]
  have h2 : B (a * x) y = ν * B x y := by
    rw [mul_comm a x, hB.mul_left, (mem_eigenspace_iff K).mp hy, map_smul, smul_eq_mul]
  exact (mul_eq_zero.mp (by rw [sub_mul, ← h1, ← h2, sub_self] : (μ - ν) * B x y = 0)).resolve_left
    (sub_ne_zero.mpr hμν)

/-- Eigenspace sums over disjoint eigenvalue sets `S` and `T` are orthogonal under any Frobenius
form `B`. -/
theorem frobenius_orthogonal_eigenspaceSum {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} {S T : Set K} (hST : Disjoint S T)
    {x y : A} (hx : x ∈ eigenspaceSum K a S) (hy : y ∈ eigenspaceSum K a T) : B x y = 0 :=
  eigenspaceSum_induction K (motive := fun z ↦ B z y = 0) hx
    (fun _ hμ x' hx' ↦ eigenspaceSum_induction K (motive := fun z ↦ B x' z = 0) hy
      (fun _ hν _ hy' ↦ frobenius_orthogonal_eigenspace hB
        (fun h ↦ Set.disjoint_left.mp hST hμ (by rwa [h])) hx' hy')
      (by simp) (fun _ _ hu hv ↦ by simp [hu, hv]))
    (by simp) (fun _ _ hu hv ↦ by simp [hu, hv])

/-- Every Miyamoto involution $\tau_a$ is an isometry of any Frobenius form `B`. -/
theorem frobenius_miyamoto {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {G : GradedFusionLaw K} {a : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (x y : A) :
    B (miyamoto ha x) (miyamoto ha y) = B x y := by
  obtain ⟨u₁, u₂, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl
    (isCompl_posSubspace_negSubspace ha) x
  obtain ⟨v₁, v₂, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl
    (isCompl_posSubspace_negSubspace ha) y
  simp only [map_add, miyamoto_apply_of_mem_posSubspace ha u₁.property,
    miyamoto_apply_of_mem_negSubspace ha u₂.property,
      miyamoto_apply_of_mem_posSubspace ha v₁.property,
    miyamoto_apply_of_mem_negSubspace ha v₂.property, LinearMap.add_apply, map_neg,
      LinearMap.neg_apply,
    frobenius_orthogonal_eigenspaceSum hB G.disjoint_pos_neg u₁.property v₂.property,
    frobenius_orthogonal_eigenspaceSum hB G.disjoint_pos_neg.symm u₂.property v₁.property, neg_zero]
  ring

/-- Projection pairing formula $(a, x) = \varphi_a(x) (a, a)$ for any Frobenius form `B` and
primitive $\mathcal{F}$-axis `a`. -/
theorem frobenius_axis_apply {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) (x : A) : B a x = axisProj ha x * B a a := by
  have hx : x = axisProj ha x • a + (x - axisProj ha x • a) := by abel
  have ho : B a (x - axisProj ha x • a) = 0 :=
    frobenius_orthogonal_eigenspaceSum hB (by rw [Set.disjoint_singleton_left]; simp)
      (mem_eigenspaceSum_of_mem K (Set.mem_singleton 1) ha.self_mem_eigenspace_one)
      (sub_axisProj_smul_mem ha x)
  nth_rw 1 [hx]; rw [map_add, map_smul, smul_eq_mul, ho, add_zero]
end FrobeniusForms

end AxialAlgebra
