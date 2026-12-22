module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Topology.ContinuousMap.Bounded.Basic


/-!
# Partitioned-Domain Read–Bajraktarević Operators and Skew-Product Graph Attractors

This module develops partitioned-domain Read–Bajraktarević (RB) functional operators over compact
subsets $D \subseteq X$ taking values in real normed and Banach spaces $E$, Banach contraction on
closed affine interpolation subspaces of bounded continuous functions $C_b(D, E)$, concrete
two-branch positive and bidirectional independence witnesses on $[0, 2] \subseteq \mathbb{R}$, and
skew-product graph invariance and weighted attractor identifications on $X \times_\theta E$.

## Main declarations

- `Dynamics.rbVerticalMap`, `Dynamics.rbSkewMap`, `Dynamics.rbBranch`, `Dynamics.rbOperator`,
  `Dynamics.IsRBVerticallyContractive`, `Dynamics.rbMaxScale`, `Dynamics.IsRBCompatible`.
- `Dynamics.IsRBCompatible.rbOperator_eq_rbBranch`, `Dynamics.IsRBCompatible.rbOperator_domainMap`,
  `Dynamics.IsRBCompatible.rbOperator_interp`, `Dynamics.IsRBCompatible.continuousOn_rbOperator`.
- `Dynamics.rbInterpSpace`, `Dynamics.rbExtendInterp`, `Dynamics.IsRBCompatible.restrictedOp`,
  `Dynamics.IsRBCompatible.lipschitzWith_restrictedOp`,
  `Dynamics.IsRBCompatible.contractingWith_restrictedOp`, `Dynamics.IsRBCompatible.fixedPoint`,
  `Dynamics.IsRBCompatible.existsUnique_fixedPoint`, `Dynamics.IsRBCompatible.fif`,
  `Dynamics.IsRBCompatible.eqOn_fif_iff`.
- `Dynamics.isRBCompatible_rbTwoBranch`, `Dynamics.isRBVerticallyContractive_rbTwoBranch`,
  `Dynamics.fif_rbTwoBranch_eq_self`, `Dynamics.isRBCompatible_rbTwoBranchExpanding`,
  `Dynamics.not_isRBVerticallyContractive_rbTwoBranchExpanding`,
  `Dynamics.not_isRBCompatible_rbTwoBranchShifted`,
  `Dynamics.exists_isRBCompatible_and_not_isRBVerticallyContractive`,
  `Dynamics.exists_isRBVerticallyContractive_and_not_isRBCompatible`.
- `Dynamics.IsRBCompatible.fifGraph`, `Dynamics.IsRBCompatible.iUnion_rbSkewMap_fifGraph_eq`,
  `Dynamics.IsRBCompatible.graphCompacts`, `Dynamics.IsRBCompatible.graphCompacts_eq_attractor`,
  `Dynamics.IsRBCompatible.map_symm_graphCompacts_eq_attractor`,
  `Dynamics.IsRBCompatible.image_attractor_eq_fifGraph`, `Dynamics.rbWeightedSkewMap`,
  `Dynamics.isHyperbolicIFSWith_weightedSkewMap`, `Dynamics.isHyperbolicIFS_weightedSkewMap`,
  `Dynamics.IsRBCompatible.weightedGraphCompacts_eq_attractor`,
  `Dynamics.IsRBCompatible.toProd_image_attractor_eq_fifGraph`.

## Source correspondence

- `sec:read-bajraktarevic`: module overview
- `def:read-bajraktarevic-operator`: `Dynamics.rbVerticalMap`, `Dynamics.rbSkewMap`,
  `Dynamics.rbBranch`, `Dynamics.rbOperator`, `Dynamics.IsRBVerticallyContractive`,
  `Dynamics.IsRBCompatible`, and their `_def` / `_apply` / `_iff` / accessor APIs
- `lem:read-bajraktarevic-gluing`: `Dynamics.IsRBCompatible.nonempty_index`,
  `Dynamics.IsRBCompatible.subdomain_subset_domain`,
  `Dynamics.IsRBCompatible.domainMap_mem_domain`,
  `Dynamics.IsRBCompatible.domainInvMap_mem_domain`,
  `Dynamics.IsRBCompatible.isCompact_subdomain`,
  `Dynamics.IsRBCompatible.rbOperator_eq_rbBranch`,
  `Dynamics.IsRBCompatible.rbOperator_domainMap`, `Dynamics.IsRBCompatible.rbOperator_interp`,
  `Dynamics.IsRBCompatible.continuousOn_rbOperator`
- `thm:read-bajraktarevic-contraction`: `Dynamics.rbMaxScale`, `Dynamics.abs_le_rbMaxScale`,
  `Dynamics.rbMaxScale_lt_one`, `Dynamics.rbInterpSpace`, `Dynamics.isClosed_rbInterpSpace`,
  `Dynamics.completeSpace_rbInterpSpace`, `Dynamics.rbExtendInterp`,
  `Dynamics.IsRBCompatible.nonempty_rbInterpSpace`, `Dynamics.IsRBCompatible.restrictedOp`,
  `Dynamics.IsRBCompatible.lipschitzWith_restrictedOp`,
  `Dynamics.IsRBCompatible.contractingWith_restrictedOp`, `Dynamics.IsRBCompatible.fixedPoint`,
  `Dynamics.IsRBCompatible.existsUnique_fixedPoint`, `Dynamics.IsRBCompatible.fif`,
  `Dynamics.IsRBCompatible.continuousOn_fif`, `Dynamics.IsRBCompatible.fif_interp`,
  `Dynamics.IsRBCompatible.rbOperator_fif_eq`, `Dynamics.IsRBCompatible.fif_domainMap_eq`,
  `Dynamics.IsRBCompatible.fif_eq_on_subdomain`, `Dynamics.IsRBCompatible.eqOn_fif_iff`
- `ex:read-bajraktarevic-witnesses`: `Dynamics.rbTwoBranchMap`,
  `Dynamics.rbTwoBranchInvMap`, `Dynamics.rbTwoBranchInterpSet`,
  `Dynamics.isRBCompatible_rbTwoBranch`, `Dynamics.isRBVerticallyContractive_rbTwoBranch`,
  `Dynamics.fif_rbTwoBranch_eq_self`,
  `Dynamics.exists_isRBCompatible_and_isRBVerticallyContractive`,
  `Dynamics.exists_isRBCompatible_and_not_isRBVerticallyContractive`,
  `Dynamics.exists_isRBVerticallyContractive_and_not_isRBCompatible`
- `thm:read-bajraktarevic-graph-attractor`: `Dynamics.IsRBCompatible.fifGraph`,
  `Dynamics.IsRBCompatible.isCompact_fifGraph`, `Dynamics.IsRBCompatible.nonempty_fifGraph`,
  `Dynamics.IsRBCompatible.iUnion_rbSkewMap_fifGraph_eq`, `Dynamics.IsRBCompatible.graphCompacts`,
  `Dynamics.IsRBCompatible.graphCompacts_eq_attractor`,
  `Dynamics.IsRBCompatible.attractor_rbSkewMap_eq`,
  `Dynamics.IsRBCompatible.map_symm_graphCompacts_eq_attractor`,
  `Dynamics.IsRBCompatible.image_attractor_eq_fifGraph`, `Dynamics.rbWeightedSkewMap`,
  `Dynamics.isHyperbolicIFSWith_weightedSkewMap`, `Dynamics.isHyperbolicIFS_weightedSkewMap`,
  `Dynamics.IsRBCompatible.weightedGraphCompacts`,
  `Dynamics.IsRBCompatible.weightedGraphCompacts_eq_attractor`,
  `Dynamics.IsRBCompatible.toProd_image_attractor_eq_fifGraph`
-/

@[expose] public section

namespace Dynamics

section OperatorsAndVerticalContractivity

open Set
open scoped NNReal

variable {ι X E : Type*}

/-- The affine-vertical coupling $(u, z) \mapsto \alpha \cdot z + Q(u)$ on $X \times E$. -/
def rbVerticalMap [Add E] [SMul ℝ E] (α : ℝ) (Q : X → E) (u : X) (z : E) : E := α • z + Q u

lemma rbVerticalMap_def [Add E] [SMul ℝ E] (α : ℝ) (Q : X → E) :
    rbVerticalMap α Q = fun u z ↦ α • z + Q u := rfl

@[simp, grind =] lemma rbVerticalMap_apply [Add E] [SMul ℝ E] (α : ℝ) (Q : X → E) (u : X) (z : E) :
    rbVerticalMap α Q u z = α • z + Q u := rfl

/-- The affine-vertical skew-product map $w(u, z) := (L(u), \alpha \cdot z + Q(u))$. -/
def rbSkewMap [Add E] [SMul ℝ E] (L : X → X) (α : ℝ) (Q : X → E) (p : X × E) : X × E :=
  (L p.1, rbVerticalMap α Q p.1 p.2)

lemma rbSkewMap_def [Add E] [SMul ℝ E] (L : X → X) (α : ℝ) (Q : X → E) :
    rbSkewMap L α Q = fun p ↦ (L p.1, rbVerticalMap α Q p.1 p.2) := rfl

@[simp, grind =] lemma rbSkewMap_apply [Add E] [SMul ℝ E] (L : X → X) (α : ℝ) (Q : X → E)
    (p : X × E) : rbSkewMap L α Q p = (L p.1, rbVerticalMap α Q p.1 p.2) := rfl

/-- Local Read–Bajraktarević branch $(T_i f)(x) := \alpha \cdot f(L^{-1}(x)) + Q(L^{-1}(x))$. -/
def rbBranch [Add E] [SMul ℝ E] (Linv : X → X) (α : ℝ) (Q : X → E) (f : X → E) (x : X) : E :=
  rbVerticalMap α Q (Linv x) (f (Linv x))

lemma rbBranch_def [Add E] [SMul ℝ E] (Linv : X → X) (α : ℝ) (Q : X → E) (f : X → E) :
    rbBranch Linv α Q f = fun x ↦ rbVerticalMap α Q (Linv x) (f (Linv x)) := rfl

@[simp, grind =] lemma rbBranch_apply [Add E] [SMul ℝ E] (Linv : X → X) (α : ℝ) (Q : X → E)
    (f : X → E) (x : X) :
    rbBranch Linv α Q f x = rbVerticalMap α Q (Linv x) (f (Linv x)) := rfl

/-- Global Read–Bajraktarević operator $Tf : X \to E$ gluing `Dynamics.rbBranch` across $L_i(D)$ via
`Set.piecewiseCover` with fallback $f$ outside $\bigcup_{i \in \iota} L_i(D)$. -/
noncomputable def rbOperator [Add E] [SMul ℝ E] (D : Set X) (L Linv : ι → X → X) (α : ι → ℝ)
    (Q : ι → X → E) (f : X → E) (x : X) : E :=
  Set.piecewiseCover (fun i ↦ L i '' D) (fun i ↦ rbBranch (Linv i) (α i) (Q i) f) f x

lemma rbOperator_def [Add E] [SMul ℝ E] (D : Set X) (L Linv : ι → X → X) (α : ι → ℝ)
    (Q : ι → X → E) (f : X → E) (x : X) :
    rbOperator D L Linv α Q f x =
      Set.piecewiseCover (fun i ↦ L i '' D) (fun i ↦ rbBranch (Linv i) (α i) (Q i) f) f x := rfl

/-- Strict vertical contractivity $|\alpha_i| < 1$ for every index $i \in \iota$. -/
def IsRBVerticallyContractive (α : ι → ℝ) : Prop := ∀ i : ι, |α i| < 1

lemma isRBVerticallyContractive_def (α : ι → ℝ) :
    IsRBVerticallyContractive α = ∀ i : ι, |α i| < 1 := rfl

@[simp, grind =] lemma isRBVerticallyContractive_iff {α : ι → ℝ} :
    IsRBVerticallyContractive α ↔ ∀ i : ι, |α i| < 1 := Iff.rfl

lemma IsRBVerticallyContractive.abs_lt_one {α : ι → ℝ} (hα : IsRBVerticallyContractive α) (i : ι) :
    |α i| < 1 := hα i

/-- Maximum vertical scaling factor $\alpha_{\max} := \sup_{i \in \iota} |\alpha_i| \in
\mathbb{R}_{\ge 0}$ over a finite index type $\iota$. -/
noncomputable def rbMaxScale [Finite ι] (α : ι → ℝ) : ℝ≥0 :=
  let : Fintype ι := Fintype.ofFinite ι
  Finset.univ.sup fun i : ι ↦ ⟨|α i|, abs_nonneg (α i)⟩

lemma rbMaxScale_def [Finite ι] (α : ι → ℝ) :
    rbMaxScale α =
      let : Fintype ι := Fintype.ofFinite ι
      Finset.univ.sup fun i : ι ↦ ⟨|α i|, abs_nonneg (α i)⟩ := rfl

@[simp] lemma rbMaxScale_of_isEmpty [IsEmpty ι] (α : ι → ℝ) : rbMaxScale α = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  change Finset.univ.sup (fun i : ι ↦ (⟨|α i|, abs_nonneg (α i)⟩ : ℝ≥0)) = 0
  rw [Finset.univ_eq_empty, Finset.sup_empty]
  rfl

/-- Each vertical scaling factor $|\alpha_i|$ is bounded above by `Dynamics.rbMaxScale α`. -/
lemma abs_le_rbMaxScale [Finite ι] (α : ι → ℝ) (i : ι) : |α i| ≤ (rbMaxScale α : ℝ) := by
  let : Fintype ι := Fintype.ofFinite ι
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j : ι ↦ (⟨|α j|, abs_nonneg (α j)⟩ : ℝ≥0)) (Finset.mem_univ i))

/-- Over a finite index type $\iota$, `Dynamics.IsRBVerticallyContractive α` implies
`Dynamics.rbMaxScale α < 1`. -/
lemma rbMaxScale_lt_one [Finite ι] {α : ι → ℝ} (hα : IsRBVerticallyContractive α) :
    rbMaxScale α < 1 := by
  let : Fintype ι := Fintype.ofFinite ι
  exact (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun i _ ↦
    NNReal.coe_lt_coe.mp (hα i)

end OperatorsAndVerticalContractivity

section CompatibilityAndGluing

open Set

variable {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [Add E] [SMul ℝ E]

/-- Read–Bajraktarević topological partition and interpolation compatibility of
$(D, L, L^{-1}, R, z_0, \alpha, Q)$: $D$ is nonempty and compact, $R \subseteq D$, there exists
$f_0 : X \to E$ continuous on $D$ matching $z_0$ on $R$, $\bigcup_{i \in \iota} L_i(D) = D$, each
$L_i$ is continuous on $D$, each $L_i^{-1}$ is continuous on $L_i(D)$ with $L_i^{-1}(L_i(u)) = u$
on $D$, each $Q_i$ is continuous on $D$, and for every $f : X \to E$ matching $z_0$ on $R$ the
branches `Dynamics.rbBranch (Linv i) (α i) (Q i) f` agree on $L_i(D) \cap L_j(D)$ and preserve
$z_0$ on $R \cap L_i(D)$. -/
def IsRBCompatible (D : Set X) (L Linv : ι → X → X) (R : Set X) (z₀ : X → E) (α : ι → ℝ)
    (Q : ι → X → E) : Prop :=
  D.Nonempty ∧ IsCompact D ∧ R ⊆ D ∧
  (∃ f₀ : X → E, ContinuousOn f₀ D ∧ ∀ p ∈ R, f₀ p = z₀ p) ∧
  (⋃ i : ι, L i '' D) = D ∧ (∀ i : ι, ContinuousOn (L i) D) ∧
  (∀ i : ι, ContinuousOn (Linv i) (L i '' D)) ∧ (∀ i : ι, ∀ u ∈ D, Linv i (L i u) = u) ∧
  (∀ i : ι, ContinuousOn (Q i) D) ∧
  (∀ f : X → E, (∀ p ∈ R, f p = z₀ p) → ∀ i j : ι, ∀ x ∈ L i '' D, x ∈ L j '' D →
    rbBranch (Linv i) (α i) (Q i) f x = rbBranch (Linv j) (α j) (Q j) f x) ∧
  (∀ f : X → E, (∀ p ∈ R, f p = z₀ p) → ∀ i : ι, ∀ p ∈ R, p ∈ L i '' D →
    rbBranch (Linv i) (α i) (Q i) f p = z₀ p)

lemma isRBCompatible_def (D : Set X) (L Linv : ι → X → X) (R : Set X) (z₀ : X → E) (α : ι → ℝ)
    (Q : ι → X → E) :
    IsRBCompatible D L Linv R z₀ α Q =
      (D.Nonempty ∧ IsCompact D ∧ R ⊆ D ∧
        (∃ f₀ : X → E, ContinuousOn f₀ D ∧ ∀ p ∈ R, f₀ p = z₀ p) ∧
        (⋃ i : ι, L i '' D) = D ∧ (∀ i : ι, ContinuousOn (L i) D) ∧
        (∀ i : ι, ContinuousOn (Linv i) (L i '' D)) ∧ (∀ i : ι, ∀ u ∈ D, Linv i (L i u) = u) ∧
        (∀ i : ι, ContinuousOn (Q i) D) ∧
        (∀ f : X → E, (∀ p ∈ R, f p = z₀ p) → ∀ i j : ι, ∀ x ∈ L i '' D, x ∈ L j '' D →
          rbBranch (Linv i) (α i) (Q i) f x = rbBranch (Linv j) (α j) (Q j) f x) ∧
        (∀ f : X → E, (∀ p ∈ R, f p = z₀ p) → ∀ i : ι, ∀ p ∈ R, p ∈ L i '' D →
          rbBranch (Linv i) (α i) (Q i) f p = z₀ p)) := rfl

@[simp, grind =] lemma isRBCompatible_iff {D : Set X} {L Linv : ι → X → X} {R : Set X}
    {z₀ : X → E} {α : ι → ℝ} {Q : ι → X → E} :
    IsRBCompatible D L Linv R z₀ α Q ↔
      D.Nonempty ∧ IsCompact D ∧ R ⊆ D ∧
      (∃ f₀ : X → E, ContinuousOn f₀ D ∧ ∀ p ∈ R, f₀ p = z₀ p) ∧
      (⋃ i : ι, L i '' D) = D ∧ (∀ i : ι, ContinuousOn (L i) D) ∧
      (∀ i : ι, ContinuousOn (Linv i) (L i '' D)) ∧ (∀ i : ι, ∀ u ∈ D, Linv i (L i u) = u) ∧
      (∀ i : ι, ContinuousOn (Q i) D) ∧
      (∀ f : X → E, (∀ p ∈ R, f p = z₀ p) → ∀ i j : ι, ∀ x ∈ L i '' D, x ∈ L j '' D →
        rbBranch (Linv i) (α i) (Q i) f x = rbBranch (Linv j) (α j) (Q j) f x) ∧
      (∀ f : X → E, (∀ p ∈ R, f p = z₀ p) → ∀ i : ι, ∀ p ∈ R, p ∈ L i '' D →
        rbBranch (Linv i) (α i) (Q i) f p = z₀ p) := Iff.rfl

namespace IsRBCompatible

variable {D : Set X} {L Linv : ι → X → X} {R : Set X} {z₀ : X → E} {α : ι → ℝ} {Q : ι → X → E}

lemma domain_nonempty (h : IsRBCompatible D L Linv R z₀ α Q) : D.Nonempty := h.1

lemma isCompact_domain (h : IsRBCompatible D L Linv R z₀ α Q) : IsCompact D := h.2.1

lemma compactSpace_domain (h : IsRBCompatible D L Linv R z₀ α Q) : CompactSpace D :=
  isCompact_iff_compactSpace.mp h.isCompact_domain

lemma interpSet_subset (h : IsRBCompatible D L Linv R z₀ α Q) : R ⊆ D := h.2.2.1

lemma exists_continuousOn_interp (h : IsRBCompatible D L Linv R z₀ α Q) :
    ∃ f₀ : X → E, ContinuousOn f₀ D ∧ ∀ p ∈ R, f₀ p = z₀ p := h.2.2.2.1

/-- Chosen map $X \to E$ continuous on $D$ and matching $z_0$ on $R$. -/
noncomputable def interpFun (h : IsRBCompatible D L Linv R z₀ α Q) : X → E :=
  h.exists_continuousOn_interp.choose

lemma interpFun_def (h : IsRBCompatible D L Linv R z₀ α Q) :
    h.interpFun = h.exists_continuousOn_interp.choose := rfl

lemma continuousOn_interpFun (h : IsRBCompatible D L Linv R z₀ α Q) :
    ContinuousOn h.interpFun D := h.exists_continuousOn_interp.choose_spec.1

lemma interpFun_eq_interpVal (h : IsRBCompatible D L Linv R z₀ α Q) {p : X} (hp : p ∈ R) :
    h.interpFun p = z₀ p := h.exists_continuousOn_interp.choose_spec.2 p hp

lemma iUnion_subdomain_eq (h : IsRBCompatible D L Linv R z₀ α Q) : (⋃ i : ι, L i '' D) = D :=
  h.2.2.2.2.1

/-- For a compatible Read–Bajraktarević tuple, the index type $\iota$ is nonempty. -/
lemma nonempty_index (h : IsRBCompatible D L Linv R z₀ α Q) : Nonempty ι := by
  obtain ⟨x, hx⟩ := h.domain_nonempty
  rw [← h.iUnion_subdomain_eq, mem_iUnion] at hx
  exact ⟨hx.choose⟩

lemma continuousOn_domainMap (h : IsRBCompatible D L Linv R z₀ α Q) (i : ι) :
    ContinuousOn (L i) D := h.2.2.2.2.2.1 i

lemma continuousOn_domainInvMap (h : IsRBCompatible D L Linv R z₀ α Q) (i : ι) :
    ContinuousOn (Linv i) (L i '' D) := h.2.2.2.2.2.2.1 i

lemma domainInvMap_domainMap (h : IsRBCompatible D L Linv R z₀ α Q) (i : ι) {u : X} (hu : u ∈ D) :
    Linv i (L i u) = u := h.2.2.2.2.2.2.2.1 i u hu

lemma continuousOn_perturb (h : IsRBCompatible D L Linv R z₀ α Q) (i : ι) :
    ContinuousOn (Q i) D := h.2.2.2.2.2.2.2.2.1 i

lemma branch_overlap (h : IsRBCompatible D L Linv R z₀ α Q) {f : X → E}
    (hf : ∀ p ∈ R, f p = z₀ p) {i j : ι} {x : X} (hi : x ∈ L i '' D) (hj : x ∈ L j '' D) :
    rbBranch (Linv i) (α i) (Q i) f x = rbBranch (Linv j) (α j) (Q j) f x :=
  h.2.2.2.2.2.2.2.2.2.1 f hf i j x hi hj

lemma branch_interp (h : IsRBCompatible D L Linv R z₀ α Q) {f : X → E}
    (hf : ∀ p ∈ R, f p = z₀ p) {i : ι} {p : X} (hp : p ∈ R) (hi : p ∈ L i '' D) :
    rbBranch (Linv i) (α i) (Q i) f p = z₀ p :=
  h.2.2.2.2.2.2.2.2.2.2 f hf i p hp hi

/-- Every subdomain $L_i(D)$ is contained in the base domain $D$. -/
lemma subdomain_subset_domain (h : IsRBCompatible D L Linv R z₀ α Q) (i : ι) : L i '' D ⊆ D :=
  (subset_iUnion (fun j ↦ L j '' D) i).trans_eq h.iUnion_subdomain_eq

/-- Each subdomain map $L_i$ sends every point $u \in D$ into $D$. -/
lemma domainMap_mem_domain (h : IsRBCompatible D L Linv R z₀ α Q) (i : ι) {u : X} (hu : u ∈ D) :
    L i u ∈ D :=
  h.subdomain_subset_domain i (mem_image_of_mem (L i) hu)

/-- Each left inverse $L_i^{-1}$ sends every point $x \in L_i(D)$ back into $D$. -/
lemma domainInvMap_mem_domain (h : IsRBCompatible D L Linv R z₀ α Q) (i : ι) {x : X}
    (hx : x ∈ L i '' D) : Linv i x ∈ D := by
  rcases hx with ⟨u, hu, rfl⟩
  exact (h.domainInvMap_domainMap i hu).symm ▸ hu

/-- Every subdomain $L_i(D)$ is compact. -/
lemma isCompact_subdomain (h : IsRBCompatible D L Linv R z₀ α Q) (i : ι) : IsCompact (L i '' D) :=
  h.isCompact_domain.image_of_continuousOn (h.continuousOn_domainMap i)

/-- On $L_i(D)$, `Dynamics.rbOperator` agrees with `Dynamics.rbBranch (Linv i) (α i) (Q i) f`
whenever $f$ matches $z_0$ on $R$. -/
theorem rbOperator_eq_rbBranch (h : IsRBCompatible D L Linv R z₀ α Q) {f : X → E}
    (hf : ∀ p ∈ R, f p = z₀ p) {i : ι} {x : X} (hx : x ∈ L i '' D) :
    rbOperator D L Linv α Q f x = rbBranch (Linv i) (α i) (Q i) f x :=
  Set.piecewiseCover_of_mem (S := fun j ↦ L j '' D)
    (g := fun j ↦ rbBranch (Linv j) (α j) (Q j) f)
    (fun _ _ _ hm hn ↦ h.branch_overlap hf hm hn) hx

/-- Domain functional equation $(Tf)(L_i(u)) = \alpha_i \cdot f(u) + Q_i(u)$ for $u \in D$ whenever
$f$ matches $z_0$ on $R$. -/
theorem rbOperator_domainMap (h : IsRBCompatible D L Linv R z₀ α Q) {f : X → E}
    (hf : ∀ p ∈ R, f p = z₀ p) (i : ι) {u : X} (hu : u ∈ D) :
    rbOperator D L Linv α Q f (L i u) = α i • f u + Q i u := by
  rw [h.rbOperator_eq_rbBranch hf (mem_image_of_mem (L i) hu)]
  simp [h.domainInvMap_domainMap i hu]

/-- Interpolation preservation $(Tf)(p) = z_0(p)$ for all $p \in R$ whenever $f$ matches $z_0$ on
$R$. -/
theorem rbOperator_interp (h : IsRBCompatible D L Linv R z₀ α Q) {f : X → E}
    (hf : ∀ p ∈ R, f p = z₀ p) {p : X} (hp : p ∈ R) :
    rbOperator D L Linv α Q f p = z₀ p := by
  have hp_u : p ∈ ⋃ i : ι, L i '' D := h.iUnion_subdomain_eq.symm ▸ h.interpSet_subset hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp_u
  exact (h.rbOperator_eq_rbBranch hf hi).trans (h.branch_interp hf hp hi)

/-- On a Hausdorff space $X$ with finite index type $\iota$ and continuous addition and real scalar
multiplication on $E$, if $f$ is continuous on $D$ and matches $z_0$ on $R$, then
`Dynamics.rbOperator D L Linv α Q f` is continuous on $D$. -/
theorem continuousOn_rbOperator [T2Space X] [ContinuousAdd E] [ContinuousConstSMul ℝ E] [Finite ι]
    (h : IsRBCompatible D L Linv R z₀ α Q) {f : X → E} (hf_cont : ContinuousOn f D)
    (hf_interp : ∀ p ∈ R, f p = z₀ p) :
    ContinuousOn (rbOperator D L Linv α Q f) D := by
  have hcov : ContinuousOn
      (Set.piecewiseCover (fun j ↦ L j '' D) (fun j ↦ rbBranch (Linv j) (α j) (Q j) f) f)
      (⋃ j : ι, L j '' D) := by
    refine Set.continuousOn_piecewiseCover_iUnion (S := fun j ↦ L j '' D)
      (g := fun j ↦ rbBranch (Linv j) (α j) (Q j) f)
      (fun i ↦ (h.isCompact_subdomain i).isClosed)
      (fun _ _ _ hm hn ↦ h.branch_overlap hf_interp hm hn) fun i ↦ ?_
    have h_maps : MapsTo (Linv i) (L i '' D) D := fun _ hx ↦ h.domainInvMap_mem_domain i hx
    exact ((hf_cont.comp (h.continuousOn_domainInvMap i) h_maps).const_smul (α i)).add
      ((h.continuousOn_perturb i).comp (h.continuousOn_domainInvMap i) h_maps)
  change ContinuousOn (Set.piecewiseCover (fun j ↦ L j '' D)
    (fun j ↦ rbBranch (Linv j) (α j) (Q j) f) f) D
  simpa only [h.iUnion_subdomain_eq] using hcov

end IsRBCompatible

end CompatibilityAndGluing

section InterpSpacePseudoMetric

open Set BoundedContinuousFunction

variable {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]

/-- The affine interpolation subset $\mathbb{F}_{D, R, z_0} := \{f \in C_b(D, E) \mid \forall p \in
D,\, p \in R \implies f(p) = z_0(p)\}$ of bounded continuous functions on $D$ matching $z_0$ on
$R$. -/
def rbInterpSpace (D R : Set X) (z₀ : X → E) : Set (D →ᵇ E) :=
  {f : D →ᵇ E | ∀ p : D, p.val ∈ R → f p = z₀ p.val}

lemma rbInterpSpace_def (D R : Set X) (z₀ : X → E) :
    rbInterpSpace D R z₀ = {f : D →ᵇ E | ∀ p : D, p.val ∈ R → f p = z₀ p.val} := rfl

@[simp, grind =] lemma mem_rbInterpSpace_iff {D R : Set X} {z₀ : X → E} {f : D →ᵇ E} :
    f ∈ rbInterpSpace D R z₀ ↔ ∀ p : D, p.val ∈ R → f p = z₀ p.val := Iff.rfl

/-- Extend $f \in \mathbb{F}_{D, R, z_0}$ from $D$ to $X$ by $z_0$ outside $D$. -/
noncomputable def rbExtendInterp (D : Set X) {R : Set X} (z₀ : X → E)
    (f : rbInterpSpace D R z₀) (x : X) : E := by
  classical exact if hx : x ∈ D then f.val ⟨x, hx⟩ else z₀ x

lemma rbExtendInterp_def (D : Set X) {R : Set X} (z₀ : X → E) (f : rbInterpSpace D R z₀) (x : X) :
    rbExtendInterp D z₀ f x =
      @dite E (x ∈ D) (Classical.propDecidable _) (fun hx ↦ f.val ⟨x, hx⟩) (fun _ ↦ z₀ x) := rfl

@[simp] lemma rbExtendInterp_of_mem {D R : Set X} {z₀ : X → E} (f : rbInterpSpace D R z₀) {x : X}
    (hx : x ∈ D) : rbExtendInterp D z₀ f x = f.val ⟨x, hx⟩ := by classical simp [rbExtendInterp, hx]

@[simp] lemma rbExtendInterp_of_notMem {D R : Set X} {z₀ : X → E} (f : rbInterpSpace D R z₀)
    {x : X} (hx : x ∉ D) : rbExtendInterp D z₀ f x = z₀ x := by classical simp [rbExtendInterp, hx]

/-- For every $f \in \mathbb{F}_{D, R, z_0}$, `Dynamics.rbExtendInterp D z₀ f` is continuous on
$D$. -/
lemma continuousOn_rbExtendInterp {D R : Set X} {z₀ : X → E} (f : rbInterpSpace D R z₀) :
    ContinuousOn (rbExtendInterp D z₀ f) D := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h_eq : D.domRestrict (rbExtendInterp D z₀ f) = fun x : D ↦ f.val x :=
    funext fun x ↦ rbExtendInterp_of_mem f x.property
  exact h_eq ▸ f.val.continuous

end InterpSpacePseudoMetric

section InterpSpaceMetric

open Set BoundedContinuousFunction

variable {X E : Type*} [TopologicalSpace X] [MetricSpace E]

/-- When $E$ is a metric space, `Dynamics.rbInterpSpace D R z₀` is closed in `D →ᵇ E`. -/
theorem isClosed_rbInterpSpace (D R : Set X) (z₀ : X → E) : IsClosed (rbInterpSpace D R z₀) := by
  have h_eq : rbInterpSpace D R z₀ = ⋂ p ∈ {q : D | q.val ∈ R}, {f : D →ᵇ E | f p = z₀ p.val} := by
    ext f; simp [rbInterpSpace]
  rw [h_eq]
  exact isClosed_biInter fun p _ ↦
    isClosed_eq (continuous_eval_const (F := D →ᵇ E) p) continuous_const

/-- When $E$ is a complete metric space, `Dynamics.rbInterpSpace D R z₀` is complete. -/
instance completeSpace_rbInterpSpace [CompleteSpace E] (D R : Set X) (z₀ : X → E) :
    CompleteSpace (rbInterpSpace D R z₀) :=
  (isClosed_rbInterpSpace D R z₀).completeSpace_coe

end InterpSpaceMetric

section BanachContractionAndFIF

open Set BoundedContinuousFunction
open scoped NNReal

namespace IsRBCompatible

section InterpNonempty

variable {ι X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set X} {L Linv : ι → X → X} {R : Set X} {z₀ : X → E} {α : ι → ℝ} {Q : ι → X → E}

/-- For a compatible Read–Bajraktarević tuple, `Dynamics.rbInterpSpace D R z₀` is nonempty. -/
lemma nonempty_rbInterpSpace (h : IsRBCompatible D L Linv R z₀ α Q) :
    Nonempty (rbInterpSpace D R z₀) := by
  let : CompactSpace D := h.compactSpace_domain
  exact ⟨⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun x : D ↦ h.interpFun x.val, h.continuousOn_interpFun.domRestrict⟩,
    fun _ hp ↦ h.interpFun_eq_interpVal hp⟩⟩

lemma rbExtendInterp_interp (h : IsRBCompatible D L Linv R z₀ α Q) (f : rbInterpSpace D R z₀)
    {p : X} (hp : p ∈ R) : rbExtendInterp D z₀ f p = z₀ p := by
  have hp_dom : p ∈ D := h.interpSet_subset hp
  exact (rbExtendInterp_of_mem f hp_dom).trans (f.property ⟨p, hp_dom⟩ hp)

end InterpNonempty

section RestrictedOperator

variable {ι X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Finite ι] {D : Set X} {L Linv : ι → X → X} {R : Set X} {z₀ : X → E} {α : ι → ℝ} {Q : ι → X → E}

/-- Restricted Read–Bajraktarević operator $\mathcal{T} : \mathbb{F}_{D, R, z_0} \to
\mathbb{F}_{D, R, z_0}$ sending $f$ to $(T f_{\mathrm{ext}})|_D$. -/
noncomputable def restrictedOp (h : IsRBCompatible D L Linv R z₀ α Q)
    (f : rbInterpSpace D R z₀) : rbInterpSpace D R z₀ :=
  let : CompactSpace D := h.compactSpace_domain
  ⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun x : D ↦ rbOperator D L Linv α Q (rbExtendInterp D z₀ f) x.val,
      (h.continuousOn_rbOperator (continuousOn_rbExtendInterp f)
        (fun _ hp ↦ h.rbExtendInterp_interp f hp)).domRestrict⟩,
    fun _ hp ↦ h.rbOperator_interp (fun _ hq ↦ h.rbExtendInterp_interp f hq) hp⟩

lemma restrictedOp_def (h : IsRBCompatible D L Linv R z₀ α Q) (f : rbInterpSpace D R z₀) :
    h.restrictedOp f =
      let : CompactSpace D := h.compactSpace_domain
      ⟨BoundedContinuousFunction.mkOfCompact
        ⟨fun x : D ↦ rbOperator D L Linv α Q (rbExtendInterp D z₀ f) x.val,
          (h.continuousOn_rbOperator (continuousOn_rbExtendInterp f)
            (fun _ hp ↦ h.rbExtendInterp_interp f hp)).domRestrict⟩,
        fun _ hp ↦ h.rbOperator_interp (fun _ hq ↦ h.rbExtendInterp_interp f hq) hp⟩ := rfl

@[simp, grind =] lemma restrictedOp_apply (h : IsRBCompatible D L Linv R z₀ α Q)
    (f : rbInterpSpace D R z₀) (x : D) :
    (h.restrictedOp f).val x = rbOperator D L Linv α Q (rbExtendInterp D z₀ f) x.val := rfl

/-- Uniform Lipschitz distance bound for `h.restrictedOp` on `Dynamics.rbInterpSpace D R z₀` with
constant `Dynamics.rbMaxScale α`. -/
theorem dist_restrictedOp_le (h : IsRBCompatible D L Linv R z₀ α Q)
    (f₁ f₂ : rbInterpSpace D R z₀) :
    dist (h.restrictedOp f₁) (h.restrictedOp f₂) ≤ rbMaxScale α * dist f₁ f₂ := by
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (BoundedContinuousFunction.dist_le
    (mul_nonneg (rbMaxScale α).coe_nonneg dist_nonneg)).mpr fun x ↦ ?_
  have hx_u : x.val ∈ ⋃ i : ι, L i '' D := h.iUnion_subdomain_eq.symm ▸ x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx_u
  have hinv_mem : Linv i x.val ∈ D := h.domainInvMap_mem_domain i hi
  rw [h.restrictedOp_apply, h.restrictedOp_apply,
    h.rbOperator_eq_rbBranch (fun _ hp ↦ h.rbExtendInterp_interp f₁ hp) hi,
    h.rbOperator_eq_rbBranch (fun _ hp ↦ h.rbExtendInterp_interp f₂ hp) hi]
  simp only [rbBranch_apply, rbVerticalMap_apply, rbExtendInterp_of_mem f₁ hinv_mem,
    rbExtendInterp_of_mem f₂ hinv_mem]
  rw [dist_add_right, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _)
    (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (abs_le_rbMaxScale α i) dist_nonneg)

/-- Over a Hausdorff base space and finite index type, `h.restrictedOp` is
`Dynamics.rbMaxScale α`-Lipschitz on `Dynamics.rbInterpSpace D R z₀`. -/
theorem lipschitzWith_restrictedOp (h : IsRBCompatible D L Linv R z₀ α Q) :
    LipschitzWith (rbMaxScale α) h.restrictedOp :=
  LipschitzWith.of_dist_le_mul h.dist_restrictedOp_le

/-- When $\alpha$ is also vertically contractive, `h.restrictedOp` is a strict contraction on
`Dynamics.rbInterpSpace D R z₀` with factor `Dynamics.rbMaxScale α < 1`. -/
theorem contractingWith_restrictedOp (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : ContractingWith (rbMaxScale α) h.restrictedOp :=
  ⟨rbMaxScale_lt_one hα, h.lipschitzWith_restrictedOp⟩

end RestrictedOperator

section FixedPointAndFIF

variable {ι X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Finite ι] {D : Set X} {L Linv : ι → X → X} {R : Set X} {z₀ : X → E}
  {α : ι → ℝ} {Q : ι → X → E}

/-- Unique Banach fixed point $f^\star \in \mathbb{F}_{D, R, z_0}$ of `h.restrictedOp`. -/
noncomputable def fixedPoint (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : rbInterpSpace D R z₀ :=
  let : Nonempty (rbInterpSpace D R z₀) := h.nonempty_rbInterpSpace
  ContractingWith.fixedPoint h.restrictedOp (h.contractingWith_restrictedOp hα)

lemma fixedPoint_def (h : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α) :
    h.fixedPoint hα =
      let : Nonempty (rbInterpSpace D R z₀) := h.nonempty_rbInterpSpace
      ContractingWith.fixedPoint h.restrictedOp (h.contractingWith_restrictedOp hα) := rfl

/-- The Banach fixed point `h.fixedPoint hα` is fixed by the restricted Read–Bajraktarević
operator `h.restrictedOp`. -/
@[simp, grind =] theorem restrictedOp_fixedPoint (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : h.restrictedOp (h.fixedPoint hα) = h.fixedPoint hα := by
  have : Nonempty (rbInterpSpace D R z₀) := h.nonempty_rbInterpSpace
  exact ContractingWith.fixedPoint_isFixedPt (h.contractingWith_restrictedOp hα)

/-- Existence and uniqueness of the fixed point of `h.restrictedOp` in
`Dynamics.rbInterpSpace D R z₀`. -/
theorem existsUnique_fixedPoint (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : ∃! f : rbInterpSpace D R z₀, h.restrictedOp f = f := by
  have : Nonempty (rbInterpSpace D R z₀) := h.nonempty_rbInterpSpace
  exact ⟨h.fixedPoint hα, h.restrictedOp_fixedPoint hα,
    fun _ hf ↦ ContractingWith.fixedPoint_unique (h.contractingWith_restrictedOp hα) hf⟩

/-- Fractal interpolation function extending `h.fixedPoint hα` by $z_0$ outside $D$. -/
noncomputable def fif (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : X → E :=
  rbExtendInterp D z₀ (h.fixedPoint hα)

lemma fif_def (h : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α) :
    h.fif hα = rbExtendInterp D z₀ (h.fixedPoint hα) := rfl

@[simp, grind =] lemma fif_coe (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) (x : D) : h.fif hα x.val = (h.fixedPoint hα).val x :=
  rbExtendInterp_of_mem (h.fixedPoint hα) x.property

lemma fif_eq_fixedPoint (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) {x : X} (hx : x ∈ D) :
    h.fif hα x = (h.fixedPoint hα).val ⟨x, hx⟩ :=
  rbExtendInterp_of_mem (h.fixedPoint hα) hx

@[simp] lemma fif_of_notMem (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) {x : X} (hx : x ∉ D) : h.fif hα x = z₀ x :=
  rbExtendInterp_of_notMem (h.fixedPoint hα) hx

/-- The fractal interpolation function `h.fif hα` is continuous on $D$. -/
theorem continuousOn_fif (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : ContinuousOn (h.fif hα) D :=
  continuousOn_rbExtendInterp (h.fixedPoint hα)

/-- The fractal interpolation function `h.fif hα` matches $z_0$ at every point of $R$. -/
theorem fif_interp (h : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α)
    {p : X} (hp : p ∈ R) : h.fif hα p = z₀ p :=
  h.rbExtendInterp_interp (h.fixedPoint hα) hp

/-- On $D$, `h.fif hα` is a fixed point of `Dynamics.rbOperator`: $(Tf)(x) = f(x)$ for $x \in D$. -/
theorem rbOperator_fif_eq (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) {x : X} (hx : x ∈ D) :
    rbOperator D L Linv α Q (h.fif hα) x = h.fif hα x := by
  have hval := congr_arg (fun g : rbInterpSpace D R z₀ ↦ g.val ⟨x,
    hx⟩) (h.restrictedOp_fixedPoint hα)
  simpa only [h.restrictedOp_apply, fif_def, rbExtendInterp_of_mem _ hx] using hval

/-- Domain functional equation $f(L_i(u)) = \alpha_i \cdot f(u) + Q_i(u)$ on $D$. -/
theorem fif_domainMap_eq (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) (i : ι) {u : X} (hu : u ∈ D) :
    h.fif hα (L i u) = α i • h.fif hα u + Q i u := by
  rw [← h.rbOperator_fif_eq hα (h.domainMap_mem_domain i hu),
    h.rbOperator_domainMap (fun _ hp ↦ h.fif_interp hα hp) i hu]

/-- Subdomain functional equation $f(x) = \alpha_i \cdot f(L_i^{-1}(x)) + Q_i(L_i^{-1}(x))$ on
$L_i(D)$. -/
theorem fif_eq_on_subdomain (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) (i : ι) {x : X} (hx : x ∈ L i '' D) :
    h.fif hα x = α i • h.fif hα (Linv i x) + Q i (Linv i x) := by
  rw [← h.rbOperator_fif_eq hα (h.subdomain_subset_domain i hx),
    h.rbOperator_eq_rbBranch (fun _ hp ↦ h.fif_interp hα hp) hx]
  rfl

/-- Uniqueness of the fractal interpolation function on $D$: any $\phi : X \to E$ continuous on $D$,
matching $z_0$ on $R$, and satisfying $\phi(L_i(u)) = \alpha_i \cdot \phi(u) + Q_i(u)$ on $D$ agrees
with `h.fif hα` on $D$. -/
theorem eqOn_fif_of_functional_eq (h : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) {φ : X → E} (hφ : ContinuousOn φ D)
    (hφ_interp : ∀ p ∈ R, φ p = z₀ p)
    (hfunc : ∀ i : ι, ∀ u ∈ D, φ (L i u) = α i • φ u + Q i u) : EqOn φ (h.fif hα) D := by
  have : CompactSpace D := h.compactSpace_domain
  have : Nonempty (rbInterpSpace D R z₀) := h.nonempty_rbInterpSpace
  let φ_int : rbInterpSpace D R z₀ :=
    ⟨BoundedContinuousFunction.mkOfCompact ⟨fun x : D ↦ φ x.val, hφ.domRestrict⟩,
      fun p hp ↦ hφ_interp p.val hp⟩
  have hφ_int_apply (y : D) : φ_int.val y = φ y.val := rfl
  have hfix : h.restrictedOp φ_int = φ_int := by
    ext x
    have hx_u : x.val ∈ ⋃ i : ι, L i '' D := h.iUnion_subdomain_eq.symm ▸ x.property
    obtain ⟨i, u, hu, hux⟩ := mem_iUnion.mp hx_u
    have hinv_eq : Linv i x.val = u := by rw [← hux, h.domainInvMap_domainMap i hu]
    rw [h.restrictedOp_apply,
      h.rbOperator_eq_rbBranch (fun _ hp ↦ h.rbExtendInterp_interp φ_int hp) ⟨u, hu, hux⟩]
    simp only [rbBranch_apply, rbVerticalMap_apply, hinv_eq, rbExtendInterp_of_mem φ_int hu,
      hφ_int_apply]
    simpa [hux] using (hfunc i u hu).symm
  have heq : φ_int = h.fixedPoint hα :=
    ContractingWith.fixedPoint_unique (h.contractingWith_restrictedOp hα) hfix
  intro x hx
  simpa only [hφ_int_apply, h.fif_eq_fixedPoint hα hx] using
    congr_arg (fun g : rbInterpSpace D R z₀ ↦ g.val ⟨x, hx⟩) heq

/-- Characterization of `h.fif hα` on $D$: a map $\phi : X \to E$ continuous on $D$ agrees with
`h.fif hα` on $D$ if and only if it matches $z_0$ on $R$ and satisfies
$\phi(L_i(u)) = \alpha_i \cdot \phi(u) + Q_i(u)$ for all $i \in \iota$ and $u \in D$. -/
theorem eqOn_fif_iff (h : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α)
    {φ : X → E} (hφ : ContinuousOn φ D) :
    EqOn φ (h.fif hα) D ↔
      (∀ p ∈ R, φ p = z₀ p) ∧ (∀ i : ι, ∀ u ∈ D, φ (L i u) = α i • φ u + Q i u) :=
  ⟨fun heq ↦ ⟨fun _ hp ↦ (heq (h.interpSet_subset hp)).trans (h.fif_interp hα hp),
      fun i u hu ↦ by rw [heq (h.domainMap_mem_domain i hu), heq hu, h.fif_domainMap_eq hα i hu]⟩,
    fun ⟨hφ_interp, hfunc⟩ ↦ h.eqOn_fif_of_functional_eq hα hφ hφ_interp hfunc⟩

end FixedPointAndFIF

end IsRBCompatible

end BanachContractionAndFIF

section TwoBranchWitnesses

open Set

/-- Two-branch affine subdomain maps $L_i(u) = \frac{1}{2} u + i$ ($i \in \{0, 1\}$) on $[0, 2]$. -/
noncomputable def rbTwoBranchMap (i : Fin 2) (u : ℝ) : ℝ := (1 / 2 : ℝ) * u + (i : ℝ)

lemma rbTwoBranchMap_def :
    rbTwoBranchMap = fun (i : Fin 2) (u : ℝ) ↦ (1 / 2 : ℝ) * u + (i : ℝ) := rfl

@[simp, grind =] lemma rbTwoBranchMap_apply (i : Fin 2) (u : ℝ) :
    rbTwoBranchMap i u = (1 / 2 : ℝ) * u + (i : ℝ) := rfl

/-- Inverse maps $L_i^{-1}(x) = 2(x - i)$ ($i \in \{0, 1\}$) for `Dynamics.rbTwoBranchMap`. -/
def rbTwoBranchInvMap (i : Fin 2) (x : ℝ) : ℝ := 2 * (x - (i : ℝ))

lemma rbTwoBranchInvMap_def :
    rbTwoBranchInvMap = fun (i : Fin 2) (x : ℝ) ↦ 2 * (x - (i : ℝ)) := rfl

@[simp, grind =] lemma rbTwoBranchInvMap_apply (i : Fin 2) (x : ℝ) :
    rbTwoBranchInvMap i x = 2 * (x - (i : ℝ)) := rfl

/-- Three-node interpolation locus $R = \{0, 1, 2\} \subseteq [0, 2]$. -/
def rbTwoBranchInterpSet : Set ℝ := {p : ℝ | p = 0 ∨ p = 1 ∨ p = 2}

lemma rbTwoBranchInterpSet_def : rbTwoBranchInterpSet = {p : ℝ | p = 0 ∨ p = 1 ∨ p = 2} := rfl

@[simp, grind =] lemma mem_rbTwoBranchInterpSet_iff {p : ℝ} :
    p ∈ rbTwoBranchInterpSet ↔ p = 0 ∨ p = 1 ∨ p = 2 := Iff.rfl

private lemma rbTwoBranch_branch_eq_self {α : Fin 2 → ℝ} {Q : Fin 2 → ℝ → ℝ}
    (hQ : ∀ i u, α i * u + Q i u = (1 / 2 : ℝ) * u + (i : ℝ)) {f : ℝ → ℝ}
    (hf : ∀ p ∈ rbTwoBranchInterpSet, f p = p) (i : Fin 2) {x : ℝ}
    (hx_int : x ∈ rbTwoBranchInterpSet) (hx_sub : x ∈ rbTwoBranchMap i '' Icc (0 : ℝ) 2) :
    rbBranch (rbTwoBranchInvMap i) (α i) (Q i) f x = x := by
  rcases hx_sub with ⟨u, ⟨hu0, hu2⟩, hux⟩
  rw [rbTwoBranchMap_apply] at hux
  have hinv : rbTwoBranchInvMap i x = u := by rw [rbTwoBranchInvMap_apply]; linarith
  have hu_int : u ∈ rbTwoBranchInterpSet := by
    rw [mem_rbTwoBranchInterpSet_iff] at hx_int ⊢
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at hux
    · rcases hx_int with h0 | h1 | h2 <;>
        [exact Or.inl (by linarith); exact Or.inr (Or.inr (by linarith)); linarith]
    · rcases hx_int with h0 | h1 | h2 <;>
        [linarith; exact Or.inl (by linarith); exact Or.inr (Or.inr (by linarith))]
  simp only [rbBranch_apply, rbVerticalMap_apply, hinv, hf u hu_int, smul_eq_mul]
  linarith [hQ i u]

private lemma isRBCompatible_rbTwoBranch_of_eq {α : Fin 2 → ℝ} {Q : Fin 2 → ℝ → ℝ}
    (hQ_cont : ∀ i, ContinuousOn (Q i) (Icc (0 : ℝ) 2))
    (hQ : ∀ i u, α i * u + Q i u = (1 / 2 : ℝ) * u + (i : ℝ)) :
    IsRBCompatible (Icc (0 : ℝ) 2) rbTwoBranchMap rbTwoBranchInvMap rbTwoBranchInterpSet id α
      Q := by
  refine ⟨⟨0, by norm_num⟩, isCompact_Icc, ?_, ⟨id, continuousOn_id, fun _ _ ↦ rfl⟩,
    ?_, fun _ ↦ by rw [rbTwoBranchMap_def]; fun_prop,
    fun _ ↦ by rw [rbTwoBranchInvMap_def]; fun_prop,
    fun _ _ _ ↦ by simp only [rbTwoBranchMap_apply, rbTwoBranchInvMap_apply]; ring, hQ_cont,
    ?_, fun _ hf i _ hp hi ↦ rbTwoBranch_branch_eq_self hQ hf i hp hi⟩
  · rintro p (rfl | rfl | rfl) <;> exact ⟨by norm_num, by norm_num⟩
  · ext x
    simp only [mem_iUnion, mem_image, mem_Icc, rbTwoBranchMap_apply]
    refine ⟨?_, fun ⟨hx0, hx2⟩ ↦ ?_⟩
    · rintro ⟨i, u, ⟨hu0, hu2⟩, rfl⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] <;>
        exact ⟨by linarith, by linarith⟩
    · by_cases hx1 : x ≤ 1
      · exact ⟨0, 2 * x, ⟨by linarith, by linarith⟩, by
          simp only [Fin.val_zero, Nat.cast_zero]; ring⟩
      · exact ⟨1, 2 * (x - 1), ⟨by linarith, by linarith⟩, by
          simp only [Fin.val_one, Nat.cast_one]; ring⟩
  · intro f hf i j x hi hj
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have hx_int : x ∈ rbTwoBranchInterpSet := by
        rcases hi with ⟨u, ⟨hu0, hu2⟩, hux⟩
        rcases hj with ⟨v, ⟨hv0, hv2⟩, hvx⟩
        rw [rbTwoBranchMap_apply] at hux hvx
        refine Or.inr (Or.inl ?_)
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
        · exact absurd rfl hij
        · simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at hux hvx; linarith
        · simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at hux hvx; linarith
        · exact absurd rfl hij
      rw [rbTwoBranch_branch_eq_self hQ hf i hx_int hi,
        rbTwoBranch_branch_eq_self hQ hf j hx_int hj]

/-- Positive witness: on $D = [0, 2]$ with $R = \{0, 1, 2\}$, $z_0 = \mathrm{id}$, $\alpha_i = 1/2$,
and $Q_i(u) = i$, the two-branch tuple satisfies `Dynamics.IsRBCompatible`. -/
theorem isRBCompatible_rbTwoBranch :
    IsRBCompatible (Icc (0 : ℝ) 2) rbTwoBranchMap rbTwoBranchInvMap rbTwoBranchInterpSet id
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun (i : Fin 2) (_ : ℝ) ↦ (i : ℝ)) :=
  isRBCompatible_rbTwoBranch_of_eq (fun _ ↦ continuousOn_const) (fun _ _ ↦ rfl)

/-- Positive witness: the constant scaling $\alpha_i = 1 / 2$ on $\mathrm{Fin}\,2$ satisfies
`Dynamics.IsRBVerticallyContractive`. -/
theorem isRBVerticallyContractive_rbTwoBranch :
    IsRBVerticallyContractive (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := fun _ ↦ by norm_num

/-- On $[0, 2]$, the fractal interpolation function of the positive two-branch witness equals the
identity map $x \mapsto x$. -/
theorem fif_rbTwoBranch_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    isRBCompatible_rbTwoBranch.fif isRBVerticallyContractive_rbTwoBranch x = x :=
  (isRBCompatible_rbTwoBranch.eqOn_fif_of_functional_eq isRBVerticallyContractive_rbTwoBranch
    continuousOn_id (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)).symm hx

/-- Joint non-vacuity witness on $(\mathrm{Fin}\,2, \mathbb{R}, \mathbb{R})$ satisfying both
`Dynamics.IsRBCompatible` and `Dynamics.IsRBVerticallyContractive`. -/
theorem exists_isRBCompatible_and_isRBVerticallyContractive :
    ∃ (D : Set ℝ) (L Linv : Fin 2 → ℝ → ℝ) (R : Set ℝ) (z₀ : ℝ → ℝ) (α : Fin 2 → ℝ)
      (Q : Fin 2 → ℝ → ℝ), IsRBCompatible D L Linv R z₀ α Q ∧ IsRBVerticallyContractive α :=
  ⟨Icc 0 2, rbTwoBranchMap, rbTwoBranchInvMap, rbTwoBranchInterpSet, id, _, _,
    isRBCompatible_rbTwoBranch, isRBVerticallyContractive_rbTwoBranch⟩

/-- Independence witness: on $D = [0, 2]$, setting $\alpha_i = 2$ and $Q_i(u) = -\frac{3}{2} u + i$
satisfies `Dynamics.IsRBCompatible`. -/
theorem isRBCompatible_rbTwoBranchExpanding :
    IsRBCompatible (Icc (0 : ℝ) 2) rbTwoBranchMap rbTwoBranchInvMap rbTwoBranchInterpSet id
      (fun _ : Fin 2 ↦ (2 : ℝ)) (fun (i : Fin 2) (u : ℝ) ↦ -(3 / 2 : ℝ) * u + (i : ℝ)) :=
  isRBCompatible_rbTwoBranch_of_eq (fun _ ↦ by fun_prop) (fun _ _ ↦ by ring)

/-- Negative witness: $\alpha_i = 2$ on $\mathrm{Fin}\,2$ fails `Dynamics.IsRBVerticallyContractive`
($|\alpha_0| = 2 \not< 1$). -/
theorem not_isRBVerticallyContractive_rbTwoBranchExpanding :
    ¬ IsRBVerticallyContractive (fun _ : Fin 2 ↦ (2 : ℝ)) := fun h ↦ by
  have h0 := h 0; norm_num at h0

/-- Independence witness: `Dynamics.IsRBCompatible` does not imply
`Dynamics.IsRBVerticallyContractive` on $(\mathrm{Fin}\,2, \mathbb{R}, \mathbb{R})$. -/
theorem exists_isRBCompatible_and_not_isRBVerticallyContractive :
    ∃ (D : Set ℝ) (L Linv : Fin 2 → ℝ → ℝ) (R : Set ℝ) (z₀ : ℝ → ℝ) (α : Fin 2 → ℝ)
      (Q : Fin 2 → ℝ → ℝ), IsRBCompatible D L Linv R z₀ α Q ∧ ¬ IsRBVerticallyContractive α :=
  ⟨Icc 0 2, rbTwoBranchMap, rbTwoBranchInvMap, rbTwoBranchInterpSet, id, _, _,
    isRBCompatible_rbTwoBranchExpanding, not_isRBVerticallyContractive_rbTwoBranchExpanding⟩

/-- Negative witness: shifting $Q_i(u) = i + 1$ with $\alpha_i = 1 / 2$ violates
`Dynamics.IsRBCompatible` because the $0$-th branch evaluates to $1 \ne 0$ at $0 \in R \cap D_0$. -/
theorem not_isRBCompatible_rbTwoBranchShifted :
    ¬ IsRBCompatible (Icc (0 : ℝ) 2) rbTwoBranchMap rbTwoBranchInvMap rbTwoBranchInterpSet id
        (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun (i : Fin 2) (_ : ℝ) ↦ (i : ℝ) + 1) := fun h ↦ by
  have h0_sub : (0 : ℝ) ∈ rbTwoBranchMap 0 '' Icc (0 : ℝ) 2 :=
    ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
  have hval := h.branch_interp (f := id) (fun _ _ ↦ rfl) (Or.inl rfl) h0_sub
  norm_num [rbBranch_apply, rbVerticalMap_apply] at hval

/-- Independence witness: `Dynamics.IsRBVerticallyContractive` does not imply
`Dynamics.IsRBCompatible` on $(\mathrm{Fin}\,2, \mathbb{R}, \mathbb{R})$. -/
theorem exists_isRBVerticallyContractive_and_not_isRBCompatible :
    ∃ (D : Set ℝ) (L Linv : Fin 2 → ℝ → ℝ) (R : Set ℝ) (z₀ : ℝ → ℝ) (α : Fin 2 → ℝ)
      (Q : Fin 2 → ℝ → ℝ), IsRBVerticallyContractive α ∧ ¬ IsRBCompatible D L Linv R z₀ α Q :=
  ⟨Icc 0 2, rbTwoBranchMap, rbTwoBranchInvMap, rbTwoBranchInterpSet, id, _, _,
    isRBVerticallyContractive_rbTwoBranch, not_isRBCompatible_rbTwoBranchShifted⟩

end TwoBranchWitnesses

section GraphAttractor

open Set TopologicalSpace
open scoped NNReal

namespace IsRBCompatible

section GraphInvariance

variable {ι X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Finite ι] {D : Set X} {L Linv : ι → X → X} {R : Set X} {z₀ : X → E}
  {α : ι → ℝ} {Q : ι → X → E}

/-- The graph $G := \{(u, f(u)) \in X \times E \mid u \in D\}$ of `hcompat.fif hα`. -/
noncomputable def fifGraph (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : Set (X × E) :=
  (fun u : X ↦ (u, hcompat.fif hα u)) '' D

lemma fifGraph_def (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) :
    hcompat.fifGraph hα = (fun u : X ↦ (u, hcompat.fif hα u)) '' D := rfl

@[simp, grind =] lemma mem_fifGraph_iff (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) {p : X × E} :
    p ∈ hcompat.fifGraph hα ↔ ∃ u ∈ D, (u, hcompat.fif hα u) = p := mem_image _ _ _

/-- The graph `hcompat.fifGraph hα` is compact in $X \times E$. -/
theorem isCompact_fifGraph (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : IsCompact (hcompat.fifGraph hα) :=
  hcompat.isCompact_domain.image_of_continuousOn
    (continuousOn_id.prodMk (hcompat.continuousOn_fif hα))

/-- The graph `hcompat.fifGraph hα` is nonempty. -/
theorem nonempty_fifGraph (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : (hcompat.fifGraph hα).Nonempty :=
  hcompat.domain_nonempty.image _

/-- Self-referential skew-product union invariance $\bigcup_{i \in \iota} w_i(G) = G$. -/
theorem iUnion_rbSkewMap_fifGraph_eq (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) :
    (⋃ i : ι, rbSkewMap (L i) (α i) (Q i) '' hcompat.fifGraph hα) = hcompat.fifGraph hα := by
  ext ⟨x, z⟩
  simp only [mem_iUnion, mem_image, fifGraph_def, rbSkewMap_apply, rbVerticalMap_apply,
    Prod.exists, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, _, ⟨u, hu, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨L i u, hcompat.domainMap_mem_domain i hu, rfl, hcompat.fif_domainMap_eq hα i hu⟩
  · rintro ⟨u, hu, rfl, rfl⟩
    have hu_u : u ∈ ⋃ i : ι, L i '' D := hcompat.iUnion_subdomain_eq.symm ▸ hu
    obtain ⟨i, a, ha, hmap⟩ := mem_iUnion.mp hu_u
    exact ⟨i, a, hcompat.fif hα a, ⟨a, ha, rfl, rfl⟩, hmap,
      (hcompat.fif_domainMap_eq hα i ha).symm.trans (congrArg (hcompat.fif hα) hmap)⟩

/-- The compact graph `hcompat.fifGraph hα` bundled in `NonemptyCompacts (X × E)`. -/
noncomputable def graphCompacts (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : NonemptyCompacts (X × E) :=
  ⟨⟨hcompat.fifGraph hα, hcompat.isCompact_fifGraph hα⟩, hcompat.nonempty_fifGraph hα⟩

lemma graphCompacts_def (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) :
    hcompat.graphCompacts hα =
      ⟨⟨hcompat.fifGraph hα, hcompat.isCompact_fifGraph hα⟩, hcompat.nonempty_fifGraph hα⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_graphCompacts (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) :
    (hcompat.graphCompacts hα : Set (X × E)) = hcompat.fifGraph hα := rfl

/-- Homeomorphic graph-attractor lifting: if $e : Z \simeq_t X \times E$ is a homeomorphism from a
nonempty complete metric space $Z$ onto $X \times E$ and $g : \iota \to Z \to Z$ is a hyperbolic IFS
satisfying $e(g_i(y)) = w_i(e(y))$, then `(hcompat.graphCompacts hα).map e.symm e.symm.continuous`
equals `hg.attractor`. -/
theorem map_symm_graphCompacts_eq_attractor {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [Nonempty Z] [Nonempty ι] (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) (e : Z ≃ₜ X × E) {g : ι → Z → Z}
    (hg_conj : ∀ i y, e (g i y) = rbSkewMap (L i) (α i) (Q i) (e y)) (hg : IsHyperbolicIFS g) :
    (hcompat.graphCompacts hα).map e.symm e.symm.continuous = hg.attractor :=
  map_homeomorph_attractor_eq e.symm (hcompat.iUnion_rbSkewMap_fifGraph_eq hα)
    (fun i y ↦ e.injective ((e.apply_symm_apply _).symm ▸ hg_conj i y)) hg

/-- Homeomorphic graph-attractor projection: under the hypotheses of
`Dynamics.IsRBCompatible.map_symm_graphCompacts_eq_attractor`, projecting `hg.attractor` along $e$
recovers `hcompat.fifGraph hα`. -/
theorem image_attractor_eq_fifGraph {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
    [Nonempty ι] (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) (e : Z ≃ₜ X × E) {g : ι → Z → Z}
    (hg_conj : ∀ i y, e (g i y) = rbSkewMap (L i) (α i) (Q i) (e y)) (hg : IsHyperbolicIFS g) :
    e '' (hg.attractor : Set Z) = hcompat.fifGraph hα :=
  symm_image_attractor_eq (e := e.symm) (K := hcompat.graphCompacts hα)
    (hcompat.iUnion_rbSkewMap_fifGraph_eq hα)
    (fun i y ↦ e.injective ((e.apply_symm_apply _).symm ▸ hg_conj i y)) hg

end GraphInvariance

section DirectProductAttractor

variable {ι X E : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [Finite ι] [Nonempty ι] {D : Set X} {L Linv : ι → X → X}
  {R : Set X} {z₀ : X → E} {α : ι → ℝ} {Q : ι → X → E}

/-- Whenever a hyperbolic IFS $w$ on $X \times E$ agrees pointwise with
`Dynamics.rbSkewMap (L i) (α i) (Q i)`, `hcompat.graphCompacts hα` equals `hw.attractor`. -/
theorem graphCompacts_eq_attractor (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) {w : ι → X × E → X × E}
    (hw_eq : ∀ i u, w i u = rbSkewMap (L i) (α i) (Q i) u) (hw : IsHyperbolicIFS w) :
    hcompat.graphCompacts hα = hw.attractor := by
  refine eq_attractor_of_iUnion_image_eq hw ?_
  have hcongr (i : ι) :
      w i '' hcompat.fifGraph hα = rbSkewMap (L i) (α i) (Q i) '' hcompat.fifGraph hα :=
    image_congr fun u _ ↦ hw_eq i u
  simp_rw [coe_graphCompacts, hcongr, hcompat.iUnion_rbSkewMap_fifGraph_eq hα]

/-- When `fun i ↦ rbSkewMap (L i) (α i) (Q i)` is hyperbolic on $X \times E$, its attractor equals
`hcompat.graphCompacts hα`. -/
theorem attractor_rbSkewMap_eq (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α)
    (hw : IsHyperbolicIFS (fun i ↦ rbSkewMap (L i) (α i) (Q i))) :
    hw.attractor = hcompat.graphCompacts hα :=
  (hcompat.graphCompacts_eq_attractor hα (fun _ _ ↦ rfl) hw).symm

end DirectProductAttractor

end IsRBCompatible

/-- Lift of `Dynamics.rbSkewMap L α Q` to `Dynamics.WeightedSkewProd X E θ`. -/
def rbWeightedSkewMap {X E : Type*} [Add E] [SMul ℝ E] (θ : ℝ) (L : X → X) (α : ℝ) (Q : X → E)
    (u : WeightedSkewProd X E θ) : WeightedSkewProd X E θ :=
  WeightedSkewProd.ofProd (rbSkewMap L α Q u.toProd)

lemma rbWeightedSkewMap_def {X E : Type*} [Add E] [SMul ℝ E] (θ : ℝ) (L : X → X) (α : ℝ)
    (Q : X → E) :
    rbWeightedSkewMap θ L α Q = fun u ↦ WeightedSkewProd.ofProd (rbSkewMap L α Q u.toProd) := rfl

@[simp, grind =] lemma rbWeightedSkewMap_apply {X E : Type*} [Add E] [SMul ℝ E] (θ : ℝ)
    (L : X → X) (α : ℝ) (Q : X → E) (u : WeightedSkewProd X E θ) :
    rbWeightedSkewMap θ L α Q u = WeightedSkewProd.ofProd (rbSkewMap L α Q u.toProd) := rfl

/-- Over a finite index type $\iota$ with $\theta > 0$, if $\alpha$ is vertically contractive, each
$L_i$ is $c_i$-Lipschitz, each $Q_i$ is $K_i$-Lipschitz, and $c_i + \theta K_i < 1$ for all
$i \in \iota$, then `fun i ↦ rbWeightedSkewMap θ (L i) (α i) (Q i)` satisfies
`Dynamics.IsHyperbolicIFSWith` on `Dynamics.WeightedSkewProd X E θ` with contraction factor
$\sup_{i \in \iota} \kappa(c_i, \alpha_i, \theta, K_i) < 1$. -/
theorem isHyperbolicIFSWith_weightedSkewMap {ι X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {L : ι → X → X} {α : ι → ℝ} {Q : ι → X → E} {θ : ℝ}
    [Fact (0 < θ)] {c K : ι → ℝ} (hc : ∀ i, c i + θ * K i < 1) (hα : IsRBVerticallyContractive α)
    (hL : ∀ i x₁ x₂, dist (L i x₁) (L i x₂) ≤ c i * dist x₁ x₂)
    (hQ : ∀ i x₁ x₂, dist (Q i x₁) (Q i x₂) ≤ K i * dist x₁ x₂) :
    IsHyperbolicIFSWith
      (Finset.univ.sup fun i : ι ↦
        ⟨skewContractionFactor (c i) (α i) θ (K i),
          skewContractionFactor_nonneg (c i) (α i) θ (K i)⟩)
      (fun i ↦ rbWeightedSkewMap θ (L i) (α i) (Q i)) := by
  let factor : ι → ℝ≥0 := fun i ↦
    ⟨skewContractionFactor (c i) (α i) θ (K i),
      skewContractionFactor_nonneg (c i) (α i) θ (K i)⟩
  rw [isHyperbolicIFSWith_iff]
  refine ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun i _ ↦
      NNReal.coe_lt_coe.mp (skewContractionFactor_lt_one (hc i) (hα i)), fun i ↦
    (WeightedSkewProd.lipschitzWith_skewMap (hL i) (hQ i)).weaken
      (Finset.le_sup (f := factor) (Finset.mem_univ i))⟩

/-- Over a finite index type $\iota$ with $\theta > 0$, if $\alpha$ is vertically contractive, each
$L_i$ is $c_i$-Lipschitz, each $Q_i$ is $K_i$-Lipschitz, and $c_i + \theta K_i < 1$, then
`fun i ↦ rbWeightedSkewMap θ (L i) (α i) (Q i)` satisfies `Dynamics.IsHyperbolicIFS`. -/
theorem isHyperbolicIFS_weightedSkewMap {ι X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] {L : ι → X → X} {α : ι → ℝ} {Q : ι → X → E} {θ : ℝ}
    [Fact (0 < θ)] {c K : ι → ℝ} (hc : ∀ i, c i + θ * K i < 1) (hα : IsRBVerticallyContractive α)
    (hL : ∀ i x₁ x₂, dist (L i x₁) (L i x₂) ≤ c i * dist x₁ x₂)
    (hQ : ∀ i x₁ x₂, dist (Q i x₁) (Q i x₂) ≤ K i * dist x₁ x₂) :
    IsHyperbolicIFS (fun i ↦ rbWeightedSkewMap θ (L i) (α i) (Q i)) := by
  cases nonempty_fintype ι
  exact (isHyperbolicIFSWith_weightedSkewMap hc hα hL hQ).isHyperbolicIFS

namespace IsRBCompatible

variable {ι X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Finite ι] {D : Set X} {L Linv : ι → X → X} {R : Set X} {z₀ : X → E}
  {α : ι → ℝ} {Q : ι → X → E}

/-- The compact graph `hcompat.fifGraph hα` lifted to `Dynamics.WeightedSkewProd X E θ` for
$\theta > 0$. -/
noncomputable def weightedGraphCompacts (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) (θ : ℝ) [Fact (0 < θ)] :
    NonemptyCompacts (WeightedSkewProd X E θ) :=
  (hcompat.graphCompacts hα).map (WeightedSkewProd.homeomorphProd X E θ).symm
    (WeightedSkewProd.homeomorphProd X E θ).symm.continuous

lemma weightedGraphCompacts_def (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) (θ : ℝ) [Fact (0 < θ)] :
    hcompat.weightedGraphCompacts hα θ =
      (hcompat.graphCompacts hα).map (WeightedSkewProd.homeomorphProd X E θ).symm
        (WeightedSkewProd.homeomorphProd X E θ).symm.continuous := rfl

@[simp, norm_cast, grind =] lemma coe_weightedGraphCompacts
    (hcompat : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α) (θ : ℝ)
    [Fact (0 < θ)] :
    (hcompat.weightedGraphCompacts hα θ : Set (WeightedSkewProd X E θ)) =
      WeightedSkewProd.ofProd '' hcompat.fifGraph hα := rfl

/-- When `fun i ↦ rbWeightedSkewMap θ (L i) (α i) (Q i)` is hyperbolic on
`Dynamics.WeightedSkewProd X E θ`, its attractor equals `hcompat.weightedGraphCompacts hα θ`. -/
theorem weightedGraphCompacts_eq_attractor [CompleteSpace X] [Nonempty X] [Nonempty ι]
    (hcompat : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α)
    {θ : ℝ} [Fact (0 < θ)]
    (hw : IsHyperbolicIFS (fun i ↦ rbWeightedSkewMap θ (L i) (α i) (Q i))) :
    hcompat.weightedGraphCompacts hα θ = hw.attractor :=
  hcompat.map_symm_graphCompacts_eq_attractor hα (WeightedSkewProd.homeomorphProd X E θ)
    (fun _ _ ↦ by simp) hw

/-- When `fun i ↦ rbWeightedSkewMap θ (L i) (α i) (Q i)` is hyperbolic on
`Dynamics.WeightedSkewProd X E θ`, projecting its attractor via `WeightedSkewProd.toProd` recovers
`hcompat.fifGraph hα`. -/
theorem toProd_image_attractor_eq_fifGraph [CompleteSpace X] [Nonempty X] [Nonempty ι]
    (hcompat : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α)
    {θ : ℝ} [Fact (0 < θ)]
    (hw : IsHyperbolicIFS (fun i ↦ rbWeightedSkewMap θ (L i) (α i) (Q i))) :
    WeightedSkewProd.toProd '' (hw.attractor : Set (WeightedSkewProd X E θ)) =
      hcompat.fifGraph hα :=
  hcompat.image_attractor_eq_fifGraph hα (WeightedSkewProd.homeomorphProd X E θ)
    (fun _ _ ↦ by simp) hw

end IsRBCompatible

end GraphAttractor

end Dynamics

