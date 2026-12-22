module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import TauCeti.GroupTheory.SurfaceGroup.Basic

/-!
# Punctured Surface Group Presentations and Free-Rank Elimination

This module develops the discrete one-relator presentation
`PaperLib.PresentedGroup.PuncturedSurfaceGroup` for an orientable surface of genus $g$ with $n$
boundary punctures and $m$ interior punctures modulo
$\prod_{i=1}^g [a_i, b_i] \prod_{j=1}^n \sigma_j \prod_{t=1}^m \tau_t = 1$ with
$[a_i, b_i] = a_i b_i a_i^{-1} b_i^{-1}$. Every
`PaperLib.PresentedGroup.PuncturedSurfaceGroup g n m` is finitely presented
(`Group.IsFinitelyPresented`), canonically isomorphic via
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable` to
`TauCeti.SurfaceGroup.Orientable g (n + m)`, and satisfies the universal bijection
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv` with solutions of
`PaperLib.PresentedGroup.SatisfiesSurfaceRelation`, witnessed non-abelianly in `Equiv.Perm (Fin 3)`.
When $n = n_0 + 1$, eliminating the last boundary generator yields
`PaperLib.PresentedGroup.surfaceRelationSolutionsEquiv` and the canonical group isomorphism
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv` with the free group of rank
$2g + n_0 + m$, compatibly with universal bijections and characterizing nontriviality by positive
free rank.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.PresentedGroup.puncturedSurfaceGenCount`,
  `PaperLib.PresentedGroup.puncturedSurfaceFreeRank`,
  `PaperLib.PresentedGroup.orderedTupleProd`, `PaperLib.PresentedGroup.surfaceCommutatorProd`,
  `PaperLib.PresentedGroup.surfaceRelationLHS`,
  `PaperLib.PresentedGroup.SatisfiesSurfaceRelation`: generator counts,
  free rank, ordered tuple and commutator products, and the surface relation predicate.
- `PaperLib.PresentedGroup.PuncturedSurfaceGroup`,
  `PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable`,
  `PaperLib.PresentedGroup.PuncturedSurfaceGroup.instIsFinitelyPresented`,
  `PaperLib.PresentedGroup.PuncturedSurfaceGroup.lift`,
  `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv`,
  `PaperLib.PresentedGroup.PuncturedSurfaceGroup.instNontrivialOne`: one-relator presented surface
  group,
  `TauCeti.SurfaceGroup.Orientable` isomorphism, finite presentation, universal lift, and
  $(1, 1, 1)$ nontriviality.
- `PaperLib.PresentedGroup.lastBoundaryGenerator`,
  `PaperLib.PresentedGroup.surfaceRelationSolutionsEquiv`,
  `PaperLib.PresentedGroup.surfaceRelationDiscEquiv`,
  `PaperLib.PresentedGroup.surfaceRelationAnnulusEquiv`,
  `PaperLib.PresentedGroup.freeBasisIndexEquiv`, `PaperLib.PresentedGroup.freeGroupBasisIndexEquiv`,
  `PaperLib.PresentedGroup.surfacePresentationHomEquiv`,
  `PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`,
  `PaperLib.PresentedGroup.PuncturedSurfaceGroup.nontrivial_of_freeRank_pos`: boundary-generator
  elimination, solution bijections (general, disc, and annulus), free-basis reindexing, free-group
  isomorphism, and free-rank nontriviality.

## References

- H. Zieschang, E. Vogt, and H.-D. Coldewey, *Surfaces and Planar Discontinuous Groups*,
  Springer-Verlag, Berlin, 1980, doi:10.1007/bfb0089692.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*,
  Princeton University Press, 2011, doi:10.1515/9781400839049.
- J. Stillwell, *Classical Topology and Combinatorial Group Theory*,
  Springer-Verlag, New York, 1993, doi:10.1007/978-1-4612-4372-4.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*,
  Springer-Verlag, Berlin, 2001, doi:10.1007/978-3-642-61896-3.
-/

public section

namespace PaperLib

namespace PresentedGroup

section Counts

/-- Total generator count $2g + n + m$ of an orientable genus-$g$ surface presentation with $n$
boundary punctures and $m$ interior punctures. -/
@[expose]
def puncturedSurfaceGenCount (g n m : ℕ) : ℕ := 2 * g + n + m

/-- Definitional unfolding of `PaperLib.PresentedGroup.puncturedSurfaceGenCount`. -/
lemma puncturedSurfaceGenCount_def (g n m : ℕ) :
    puncturedSurfaceGenCount g n m = 2 * g + n + m := rfl

/-- Free rank $2g + n_0 + m$ of an orientable genus-$g$ surface punctured at $n_0 + 1$ boundary
points and $m$ interior points. -/
@[expose]
def puncturedSurfaceFreeRank (g n₀ m : ℕ) : ℕ := 2 * g + n₀ + m

/-- Definitional unfolding of `PaperLib.PresentedGroup.puncturedSurfaceFreeRank`. -/
lemma puncturedSurfaceFreeRank_def (g n₀ m : ℕ) :
    puncturedSurfaceFreeRank g n₀ m = 2 * g + n₀ + m := rfl

/-- For $n = n_0 + 1$ boundary punctures, $2g + (n_0 + 1) + m = (2g + n_0 + m) + 1$. -/
theorem puncturedSurfaceGenCount_succ (g n₀ m : ℕ) :
    puncturedSurfaceGenCount g (n₀ + 1) m = puncturedSurfaceFreeRank g n₀ m + 1 := by
  rw [puncturedSurfaceGenCount_def, puncturedSurfaceFreeRank_def]; omega

/-- Free rank $m$ for the $m$-punctured disc ($g = 0$ and $n_0 + 1 = 1$ boundary puncture). -/
@[simp, grind =] theorem puncturedSurfaceFreeRank_disc (m : ℕ) :
    puncturedSurfaceFreeRank 0 0 m = m := by rw [puncturedSurfaceFreeRank_def]; omega

/-- Generator count $m + 1$ for the $m$-punctured disc ($g = 0$ and $n = 1$ boundary puncture). -/
@[simp, grind =] theorem puncturedSurfaceGenCount_disc (m : ℕ) :
    puncturedSurfaceGenCount 0 1 m = m + 1 := by rw [puncturedSurfaceGenCount_def]; omega

/-- Free rank $m + 1$ for the $m$-punctured annulus ($g = 0$ and $n_0 + 1 = 2$ boundary points). -/
@[simp, grind =] theorem puncturedSurfaceFreeRank_annulus (m : ℕ) :
    puncturedSurfaceFreeRank 0 1 m = m + 1 := by rw [puncturedSurfaceFreeRank_def]; omega

/-- Generator count $m + 2$ for the $m$-punctured annulus ($g = 0$ and $n = 2$ boundary points). -/
@[simp, grind =] theorem puncturedSurfaceGenCount_annulus (m : ℕ) :
    puncturedSurfaceGenCount 0 2 m = m + 2 := by rw [puncturedSurfaceGenCount_def]; omega

end Counts

section OrderedTupleProd

variable {M N : Type*} [Monoid M] [Monoid N]

/-- Ordered product $\prod_{j=1}^n \sigma_j$ of a `Fin`-indexed tuple in a monoid $M$. -/
@[expose]
def orderedTupleProd {n : ℕ} (σ : Fin n → M) : M := (List.ofFn σ).prod

/-- Definitional unfolding of `PaperLib.PresentedGroup.orderedTupleProd`. -/
lemma orderedTupleProd_def {n : ℕ} (σ : Fin n → M) : orderedTupleProd σ = (List.ofFn σ).prod := rfl

/-- The ordered product of an empty tuple in a monoid equals $1$. -/
@[simp, grind =] lemma orderedTupleProd_zero (σ : Fin 0 → M) : orderedTupleProd σ = 1 := rfl

/-- The ordered product of a length-1 tuple `σ : Fin 1 → M` equals `σ 0`. -/
@[simp, grind =] lemma orderedTupleProd_finOne (σ : Fin 1 → M) : orderedTupleProd σ = σ 0 := by
  rw [orderedTupleProd_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one]

/-- The ordered product of a length-2 tuple `σ : Fin 2 → M` equals `σ 0 * σ 1`. -/
@[simp, grind =] lemma orderedTupleProd_finTwo (σ : Fin 2 → M) :
    orderedTupleProd σ = σ 0 * σ 1 := by
  rw [orderedTupleProd_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- The ordered product of the constant identity tuple $1 : \mathrm{Fin}\,n \to M$ equals $1$. -/
@[simp, grind =] lemma orderedTupleProd_one (n : ℕ) : orderedTupleProd (1 : Fin n → M) = 1 := by
  rw [orderedTupleProd_def]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, Pi.one_apply, one_mul]; exact ih

/-- Splitting off the last factor from `PaperLib.PresentedGroup.orderedTupleProd`. -/
theorem orderedTupleProd_succ_eq_init_mul_last {n₀ : ℕ} (σ : Fin (n₀ + 1) → M) :
    orderedTupleProd σ = orderedTupleProd (Fin.init σ) * σ (Fin.last n₀) := by
  rw [orderedTupleProd_def, orderedTupleProd_def, List.ofFn_succ', List.prod_concat]; rfl

/-- Appending an element $x \in M$ at the end of $\sigma_0$ multiplies `orderedTupleProd` on the
right by $x$. -/
@[simp, grind =] lemma orderedTupleProd_snoc {n₀ : ℕ} (σ₀ : Fin n₀ → M) (x : M) :
    orderedTupleProd (Fin.snoc σ₀ x) = orderedTupleProd σ₀ * x := by
  rw [orderedTupleProd_succ_eq_init_mul_last, Fin.init_snoc, Fin.snoc_last]

/-- Monoid homomorphisms commute with `PaperLib.PresentedGroup.orderedTupleProd`. -/
@[simp, grind =] lemma map_orderedTupleProd {n : ℕ} (φ : M →* N) (σ : Fin n → M) :
    φ (orderedTupleProd σ) = orderedTupleProd (φ ∘ σ) := by
  rw [orderedTupleProd_def, orderedTupleProd_def, map_list_prod, List.map_ofFn]

end OrderedTupleProd

section SurfaceRelation

variable {G H : Type*} [Group G] [Group H]

/-- Ordered product of surface commutators $\prod_{i=1}^g a_i b_i a_i^{-1} b_i^{-1}$ in $G$. -/
@[expose]
def surfaceCommutatorProd {g : ℕ} (a b : Fin g → G) : G :=
  (List.ofFn fun i : Fin g ↦ a i * b i * (a i)⁻¹ * (b i)⁻¹).prod

/-- Definitional unfolding of `PaperLib.PresentedGroup.surfaceCommutatorProd`. -/
lemma surfaceCommutatorProd_def {g : ℕ} (a b : Fin g → G) :
    surfaceCommutatorProd a b =
      (List.ofFn fun i : Fin g ↦ a i * b i * (a i)⁻¹ * (b i)⁻¹).prod := rfl

/-- The surface commutator product of empty handle tuples equals $1$. -/
@[simp, grind =] lemma surfaceCommutatorProd_zero (a b : Fin 0 → G) :
    surfaceCommutatorProd a b = 1 := rfl

/-- The surface commutator product of length-1 handle tuples equals
$a_0 b_0 a_0^{-1} b_0^{-1}$. -/
@[simp, grind =] lemma surfaceCommutatorProd_finOne (a b : Fin 1 → G) :
    surfaceCommutatorProd a b = a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ := by
  rw [surfaceCommutatorProd_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one]

/-- Appending a pair $(x, y)$ to handle tuples $(a_0, b_0)$ multiplies `surfaceCommutatorProd` on
the right by $x y x^{-1} y^{-1}$. -/
@[simp, grind =] lemma surfaceCommutatorProd_snoc {g : ℕ} (a₀ b₀ : Fin g → G) (x y : G) :
    surfaceCommutatorProd (Fin.snoc a₀ x) (Fin.snoc b₀ y) =
      surfaceCommutatorProd a₀ b₀ * (x * y * x⁻¹ * y⁻¹) := by
  rw [surfaceCommutatorProd_def, surfaceCommutatorProd_def, List.ofFn_succ', List.prod_concat,
    Fin.snoc_last, Fin.snoc_last]
  congr 2; exact congrArg List.ofFn (funext fun i ↦ by simp only [Fin.snoc_castSucc])

/-- Group homomorphisms commute with `PaperLib.PresentedGroup.surfaceCommutatorProd`. -/
@[simp, grind =] lemma map_surfaceCommutatorProd {g : ℕ} (φ : G →* H) (a b : Fin g → G) :
    φ (surfaceCommutatorProd a b) = surfaceCommutatorProd (φ ∘ a) (φ ∘ b) := by
  rw [surfaceCommutatorProd_def, surfaceCommutatorProd_def, map_list_prod, List.map_ofFn]
  congr 2; funext i; simp only [Function.comp_apply, map_mul, map_inv]

/-- Left-hand side $\prod_{i=1}^g [a_i, b_i] \prod_{j=1}^n \sigma_j \prod_{t=1}^m \tau_t$ of the
punctured surface relation in a group $G$. -/
@[expose]
def surfaceRelationLHS {g n m : ℕ} (a b : Fin g → G) (σ : Fin n → G) (τ : Fin m → G) : G :=
  surfaceCommutatorProd a b * orderedTupleProd σ * orderedTupleProd τ

/-- Definitional unfolding of `PaperLib.PresentedGroup.surfaceRelationLHS`. -/
lemma surfaceRelationLHS_def {g n m : ℕ} (a b : Fin g → G) (σ : Fin n → G) (τ : Fin m → G) :
    surfaceRelationLHS a b σ τ =
      surfaceCommutatorProd a b * orderedTupleProd σ * orderedTupleProd τ := rfl

/-- Group homomorphisms commute with `PaperLib.PresentedGroup.surfaceRelationLHS`. -/
@[simp, grind =] lemma map_surfaceRelationLHS {g n m : ℕ} (φ : G →* H) (a b : Fin g → G)
    (σ : Fin n → G) (τ : Fin m → G) :
    φ (surfaceRelationLHS a b σ τ) = surfaceRelationLHS (φ ∘ a) (φ ∘ b) (φ ∘ σ) (φ ∘ τ) := by
  rw [surfaceRelationLHS_def, surfaceRelationLHS_def, map_mul, map_mul,
    map_surfaceCommutatorProd, map_orderedTupleProd, map_orderedTupleProd]

/-- Predicate stating that $(a, b, \sigma, \tau)$ satisfies the punctured surface relation
$\prod_{i=1}^g [a_i, b_i] \prod_{j=1}^n \sigma_j \prod_{t=1}^m \tau_t = 1$ in $G$. -/
@[expose]
def SatisfiesSurfaceRelation {g n m : ℕ} (a b : Fin g → G) (σ : Fin n → G) (τ : Fin m → G) :
    Prop := surfaceRelationLHS a b σ τ = 1

/-- Unfolding characterization of `PaperLib.PresentedGroup.SatisfiesSurfaceRelation`. -/
@[simp, grind =] lemma satisfiesSurfaceRelation_iff {g n m : ℕ} (a b : Fin g → G)
    (σ : Fin n → G) (τ : Fin m → G) :
    SatisfiesSurfaceRelation a b σ τ ↔ surfaceRelationLHS a b σ τ = 1 := Iff.rfl

/-- Group homomorphisms preserve solutions of `PaperLib.PresentedGroup.SatisfiesSurfaceRelation`. -/
theorem SatisfiesSurfaceRelation.map {g n m : ℕ} {a b : Fin g → G} {σ : Fin n → G}
    {τ : Fin m → G} (h : SatisfiesSurfaceRelation a b σ τ) (φ : G →* H) :
    SatisfiesSurfaceRelation (φ ∘ a) (φ ∘ b) (φ ∘ σ) (φ ∘ τ) := by
  rw [satisfiesSurfaceRelation_iff, ← map_surfaceRelationLHS, h, map_one]

/-- Group isomorphisms transport solutions of `PaperLib.PresentedGroup.SatisfiesSurfaceRelation`. -/
theorem SatisfiesSurfaceRelation.of_mulEquiv {g n m : ℕ} {a b : Fin g → G} {σ : Fin n → G}
    {τ : Fin m → G} (h : SatisfiesSurfaceRelation a b σ τ) (e : G ≃* H) :
    SatisfiesSurfaceRelation (e ∘ a) (e ∘ b) (e ∘ σ) (e ∘ τ) := h.map e.toMonoidHom

/-- Equivalence invariance of `PaperLib.PresentedGroup.SatisfiesSurfaceRelation` under group
isomorphisms. -/
theorem satisfiesSurfaceRelation_mulEquiv_iff {g n m : ℕ} (e : G ≃* H) (a b : Fin g → G)
    (σ : Fin n → G) (τ : Fin m → G) :
    SatisfiesSurfaceRelation (e ∘ a) (e ∘ b) (e ∘ σ) (e ∘ τ) ↔
      SatisfiesSurfaceRelation a b σ τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_mulEquiv e⟩
  have h' := h.of_mulEquiv e.symm
  have hcomp : ∀ {k : ℕ} (x : Fin k → G), e.symm ∘ (e ∘ x) = x := fun x ↦
    funext fun i ↦ e.symm_apply_apply (x i)
  rwa [hcomp, hcomp, hcomp, hcomp] at h'

end SurfaceRelation

section PresentationWords

variable (g n m : ℕ)

/-- Free-group word representing the $i$-th handle generator $a_i$. -/
@[expose]
def aWord (i : Fin g) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n ⊕ Fin m) := FreeGroup.of (Sum.inl i)

/-- Definitional unfolding of `PaperLib.PresentedGroup.aWord`. -/
lemma aWord_def (i : Fin g) : aWord g n m i = FreeGroup.of (Sum.inl i) := rfl

/-- Free-group word representing the $i$-th handle generator $b_i$. -/
@[expose]
def bWord (i : Fin g) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n ⊕ Fin m) :=
  FreeGroup.of (Sum.inr (Sum.inl i))

/-- Definitional unfolding of `PaperLib.PresentedGroup.bWord`. -/
lemma bWord_def (i : Fin g) : bWord g n m i = FreeGroup.of (Sum.inr (Sum.inl i)) := rfl

/-- Free-group word representing the $j$-th boundary generator $\sigma_j$. -/
@[expose]
def sigmaWord (j : Fin n) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n ⊕ Fin m) :=
  FreeGroup.of (Sum.inr (Sum.inr (Sum.inl j)))

/-- Definitional unfolding of `PaperLib.PresentedGroup.sigmaWord`. -/
lemma sigmaWord_def (j : Fin n) :
    sigmaWord g n m j = FreeGroup.of (Sum.inr (Sum.inr (Sum.inl j))) := rfl

/-- Free-group word representing the $t$-th interior generator $\tau_t$. -/
@[expose]
def tauWord (t : Fin m) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n ⊕ Fin m) :=
  FreeGroup.of (Sum.inr (Sum.inr (Sum.inr t)))

/-- Definitional unfolding of `PaperLib.PresentedGroup.tauWord`. -/
lemma tauWord_def (t : Fin m) :
    tauWord g n m t = FreeGroup.of (Sum.inr (Sum.inr (Sum.inr t))) := rfl

/-- The commutator-times-punctures surface relation word in the free group on $2g + n + m$
surface generators. -/
@[expose]
def surfaceRelationWord : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n ⊕ Fin m) :=
  surfaceRelationLHS (aWord g n m) (bWord g n m) (sigmaWord g n m) (tauWord g n m)

/-- Definitional unfolding of `PaperLib.PresentedGroup.surfaceRelationWord`. -/
lemma surfaceRelationWord_def :
    surfaceRelationWord g n m =
      surfaceRelationLHS (aWord g n m) (bWord g n m) (sigmaWord g n m) (tauWord g n m) := rfl

/-- Singleton relation set consisting of `PaperLib.PresentedGroup.surfaceRelationWord`. -/
@[expose]
def surfaceRelationSet : Set (FreeGroup (Fin g ⊕ Fin g ⊕ Fin n ⊕ Fin m)) :=
  {surfaceRelationWord g n m}

/-- Definitional unfolding of `PaperLib.PresentedGroup.surfaceRelationSet`. -/
lemma surfaceRelationSet_def : surfaceRelationSet g n m = {surfaceRelationWord g n m} := rfl

/-- The singleton surface relation set `PaperLib.PresentedGroup.surfaceRelationSet` is finite. -/
theorem finite_surfaceRelationSet : (surfaceRelationSet g n m).Finite := by
  rw [surfaceRelationSet_def]; exact Set.finite_singleton _

/-- Discrete presented surface group $\Pi_{g, n, m}$ of an orientable genus-$g$ surface with $n$
boundary punctures and $m$ interior punctures modulo
`PaperLib.PresentedGroup.surfaceRelationSet`. -/
abbrev PuncturedSurfaceGroup : Type := _root_.PresentedGroup (surfaceRelationSet g n m)

end PresentationWords

/-- Membership characterization for the singleton relator set
`PaperLib.PresentedGroup.surfaceRelationSet`. -/
@[simp, grind =] lemma mem_surfaceRelationSet_iff {g n m : ℕ}
    {w : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n ⊕ Fin m)} :
    w ∈ surfaceRelationSet g n m ↔ w = surfaceRelationWord g n m := Set.mem_singleton_iff

section LiftWord

variable {G : Type*} [Group G] {g n m : ℕ}

/-- Evaluating `FreeGroup.lift` on a tuple $(a, b, \sigma, \tau)$ satisfying
`PaperLib.PresentedGroup.SatisfiesSurfaceRelation` annihilates every word in
`PaperLib.PresentedGroup.surfaceRelationSet`. -/
theorem lift_surfaceRelationWord_eq_one {a b : Fin g → G} {σ : Fin n → G} {τ : Fin m → G}
    (h : SatisfiesSurfaceRelation a b σ τ) :
    ∀ r ∈ surfaceRelationSet g n m,
      FreeGroup.lift (Sum.elim a (Sum.elim b (Sum.elim σ τ))) r = 1 := by
  intro r hr
  rw [mem_surfaceRelationSet_iff.mp hr, surfaceRelationWord_def, map_surfaceRelationLHS]
  simp only [Function.comp_def, aWord_def, bWord_def, sigmaWord_def, tauWord_def,
    FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
  exact h

/-- For any tuple $(a, b, \sigma, \tau)$ in $G$ satisfying the surface relation, the normal closure
of `PaperLib.PresentedGroup.surfaceRelationSet` lies in the kernel of the induced free-group
lift. -/
theorem surfaceRelationNormalClosure_le_ker {a b : Fin g → G} {σ : Fin n → G} {τ : Fin m → G}
    (h : SatisfiesSurfaceRelation a b σ τ) :
    Subgroup.normalClosure (surfaceRelationSet g n m) ≤
      (FreeGroup.lift (Sum.elim a (Sum.elim b (Sum.elim σ τ)))).ker :=
  _root_.PresentedGroup.closure_rels_subset_ker (lift_surfaceRelationWord_eq_one h)

end LiftWord

namespace PuncturedSurfaceGroup

section Generators

variable (g n m : ℕ)

/-- Canonical $i$-th handle generator $a_i$ in `PaperLib.PresentedGroup.PuncturedSurfaceGroup`. -/
@[expose]
def aGen (i : Fin g) : PuncturedSurfaceGroup g n m := _root_.PresentedGroup.of (Sum.inl i)

/-- Definitional unfolding of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.aGen`. -/
lemma aGen_def (i : Fin g) : aGen g n m i = _root_.PresentedGroup.of (Sum.inl i) := rfl

/-- Canonical $i$-th handle generator $b_i$ in `PaperLib.PresentedGroup.PuncturedSurfaceGroup`. -/
@[expose]
def bGen (i : Fin g) : PuncturedSurfaceGroup g n m := _root_.PresentedGroup.of (Sum.inr (Sum.inl i))

/-- Definitional unfolding of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.bGen`. -/
lemma bGen_def (i : Fin g) : bGen g n m i = _root_.PresentedGroup.of (Sum.inr (Sum.inl i)) := rfl

/-- Canonical $j$-th boundary generator $\sigma_j$ in
`PaperLib.PresentedGroup.PuncturedSurfaceGroup`. -/
@[expose]
def sigmaGen (j : Fin n) : PuncturedSurfaceGroup g n m :=
  _root_.PresentedGroup.of (Sum.inr (Sum.inr (Sum.inl j)))

/-- Definitional unfolding of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.sigmaGen`. -/
lemma sigmaGen_def (j : Fin n) :
    sigmaGen g n m j = _root_.PresentedGroup.of (Sum.inr (Sum.inr (Sum.inl j))) := rfl

/-- Canonical $t$-th interior generator $\tau_t$ in
`PaperLib.PresentedGroup.PuncturedSurfaceGroup`. -/
@[expose]
def tauGen (t : Fin m) : PuncturedSurfaceGroup g n m :=
  _root_.PresentedGroup.of (Sum.inr (Sum.inr (Sum.inr t)))

/-- Definitional unfolding of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.tauGen`. -/
lemma tauGen_def (t : Fin m) :
    tauGen g n m t = _root_.PresentedGroup.of (Sum.inr (Sum.inr (Sum.inr t))) := rfl

/-- The surface relation left-hand side evaluated on the canonical generators of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup` equals $1$. -/
@[simp, grind =] lemma surfaceRelationLHS_generators :
    surfaceRelationLHS (aGen g n m) (bGen g n m) (sigmaGen g n m) (tauGen g n m) = 1 := by
  have hmk : surfaceRelationLHS (aGen g n m) (bGen g n m) (sigmaGen g n m) (tauGen g n m) =
      _root_.PresentedGroup.mk (surfaceRelationSet g n m) (surfaceRelationWord g n m) :=
    (map_surfaceRelationLHS (_root_.PresentedGroup.mk (surfaceRelationSet g n m))
      (aWord g n m) (bWord g n m) (sigmaWord g n m) (tauWord g n m)).symm
  rw [hmk]; exact _root_.PresentedGroup.one_of_mem (mem_surfaceRelationSet_iff.mpr rfl)

/-- The canonical generators of `PaperLib.PresentedGroup.PuncturedSurfaceGroup` satisfy the surface
relation. -/
theorem satisfiesSurfaceRelation_generators :
    SatisfiesSurfaceRelation (aGen g n m) (bGen g n m) (sigmaGen g n m) (tauGen g n m) :=
  surfaceRelationLHS_generators g n m

/-- The canonical handle and puncture generators generate
`PaperLib.PresentedGroup.PuncturedSurfaceGroup`. -/
theorem closure_generators_eq_top :
    Subgroup.closure (Set.range (aGen g n m) ∪ Set.range (bGen g n m) ∪
      Set.range (sigmaGen g n m) ∪ Set.range (tauGen g n m)) = ⊤ := by
  rw [eq_top_iff, ← _root_.PresentedGroup.closure_range_of (surfaceRelationSet g n m)]
  refine Subgroup.closure_mono ?_; rintro _ ⟨i | i | j | t, rfl⟩
  exacts [.inl (.inl (.inl ⟨i, rfl⟩)), .inl (.inl (.inr ⟨i, rfl⟩)),
    .inl (.inr ⟨j, rfl⟩), .inr ⟨t, rfl⟩]

/-- Every punctured surface group `PaperLib.PresentedGroup.PuncturedSurfaceGroup` is finitely
presented. -/
instance instIsFinitelyPresented : Group.IsFinitelyPresented (PuncturedSurfaceGroup g n m) := by
  have : Finite (surfaceRelationSet g n m) := (finite_surfaceRelationSet g n m).to_subtype
  infer_instance

end Generators

section UniversalProperty

variable {G : Type*} [Group G]

section LiftEval

variable {g n m : ℕ} (a b : Fin g → G) (σ : Fin n → G) (τ : Fin m → G)
  (h : SatisfiesSurfaceRelation a b σ τ)

/-- Universal homomorphism out of `PaperLib.PresentedGroup.PuncturedSurfaceGroup` determined by a
tuple $(a, b, \sigma, \tau)$ in $G$ satisfying the surface relation. -/
@[expose]
def lift : PuncturedSurfaceGroup g n m →* G :=
  _root_.PresentedGroup.toGroup (lift_surfaceRelationWord_eq_one h)

/-- Definitional unfolding of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.lift`. -/
lemma lift_def :
    lift a b σ τ h = _root_.PresentedGroup.toGroup (lift_surfaceRelationWord_eq_one h) := rfl

/-- Evaluating `PaperLib.PresentedGroup.PuncturedSurfaceGroup.lift` on `aGen` recovers `a i`. -/
@[simp, grind =] lemma lift_aGen (i : Fin g) : lift a b σ τ h (aGen g n m i) = a i :=
  _root_.PresentedGroup.toGroup.of _

/-- Evaluating `PaperLib.PresentedGroup.PuncturedSurfaceGroup.lift` on `bGen` recovers `b i`. -/
@[simp, grind =] lemma lift_bGen (i : Fin g) : lift a b σ τ h (bGen g n m i) = b i :=
  _root_.PresentedGroup.toGroup.of _

/-- Evaluating `PaperLib.PresentedGroup.PuncturedSurfaceGroup.lift` on `sigmaGen` recovers `σ j`. -/
@[simp, grind =] lemma lift_sigmaGen (j : Fin n) : lift a b σ τ h (sigmaGen g n m j) = σ j :=
  _root_.PresentedGroup.toGroup.of _

/-- Evaluating `PaperLib.PresentedGroup.PuncturedSurfaceGroup.lift` on `tauGen` recovers `τ t`. -/
@[simp, grind =] lemma lift_tauGen (t : Fin m) : lift a b σ τ h (tauGen g n m t) = τ t :=
  _root_.PresentedGroup.toGroup.of _

end LiftEval

/-- Two group homomorphisms out of `PaperLib.PresentedGroup.PuncturedSurfaceGroup` are equal if they
agree on all handle and puncture generators. -/
@[ext]
theorem hom_ext {g n m : ℕ} {φ ψ : PuncturedSurfaceGroup g n m →* G}
    (ha : ∀ i, φ (aGen g n m i) = ψ (aGen g n m i))
    (hb : ∀ i, φ (bGen g n m i) = ψ (bGen g n m i))
    (hσ : ∀ j, φ (sigmaGen g n m j) = ψ (sigmaGen g n m j))
    (hτ : ∀ t, φ (tauGen g n m t) = ψ (tauGen g n m t)) : φ = ψ :=
  _root_.PresentedGroup.ext fun
    | .inl i => ha i | .inr (.inl i) => hb i
    | .inr (.inr (.inl j)) => hσ j | .inr (.inr (.inr t)) => hτ t

/-- Lifting the canonical generators of `PaperLib.PresentedGroup.PuncturedSurfaceGroup` yields the
identity homomorphism. -/
@[simp, grind =] lemma lift_generators (g n m : ℕ) :
    lift (aGen g n m) (bGen g n m) (sigmaGen g n m) (tauGen g n m)
      (satisfiesSurfaceRelation_generators g n m) = MonoidHom.id _ := by ext <;> simp

/-- Postcomposing `PaperLib.PresentedGroup.PuncturedSurfaceGroup.lift` with `ψ : G →* H` equals
lifting the postcomposed generator tuples. -/
theorem comp_lift {H : Type*} [Group H] {g n m : ℕ} (ψ : G →* H) (a b : Fin g → G)
    (σ : Fin n → G) (τ : Fin m → G) (h : SatisfiesSurfaceRelation a b σ τ) :
    ψ.comp (lift a b σ τ h) = lift (ψ ∘ a) (ψ ∘ b) (ψ ∘ σ) (ψ ∘ τ) (h.map ψ) := by ext <;> simp

variable (G) in
/-- Universal bijection identifying group homomorphisms from
`PaperLib.PresentedGroup.PuncturedSurfaceGroup` into $G$ with tuples $(a, b, \sigma, \tau)$ in $G$
satisfying `PaperLib.PresentedGroup.SatisfiesSurfaceRelation`. -/
@[expose]
def homEquiv (g n m : ℕ) :
    (PuncturedSurfaceGroup g n m →* G) ≃
      {t : (Fin g → G) × (Fin g → G) × (Fin n → G) × (Fin m → G) //
        SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2} where
  toFun φ := ⟨(φ ∘ aGen g n m, φ ∘ bGen g n m, φ ∘ sigmaGen g n m, φ ∘ tauGen g n m),
    (satisfiesSurfaceRelation_generators g n m).map φ⟩
  invFun t := lift t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2 t.property
  left_inv φ := by ext <;> simp
  right_inv := by
    rintro ⟨⟨a, b, σ, τ⟩, h⟩; ext : 1
    refine Prod.ext (funext fun _ ↦ by simp) (Prod.ext (funext fun _ ↦ by simp)
      (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)))

section HomEquivApply

variable {g n m : ℕ} (φ : PuncturedSurfaceGroup g n m →* G)

/-- Underlying generator tuple of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv`. -/
lemma homEquiv_coe : (homEquiv G g n m φ).val =
    (φ ∘ aGen g n m, φ ∘ bGen g n m, φ ∘ sigmaGen g n m, φ ∘ tauGen g n m) := rfl

/-- First handle tuple coordinate of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv`. -/
@[simp, grind =] lemma homEquiv_apply_fst (i : Fin g) :
    (homEquiv G g n m φ).val.1 i = φ (aGen g n m i) := rfl

/-- Second handle tuple coordinate of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv`. -/
@[simp, grind =] lemma homEquiv_apply_snd_fst (i : Fin g) :
    (homEquiv G g n m φ).val.2.1 i = φ (bGen g n m i) := rfl

/-- Boundary tuple coordinate of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv`. -/
@[simp, grind =] lemma homEquiv_apply_sigma (j : Fin n) :
    (homEquiv G g n m φ).val.2.2.1 j = φ (sigmaGen g n m j) := rfl

/-- Interior tuple coordinate of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv`. -/
@[simp, grind =] lemma homEquiv_apply_tau (t : Fin m) :
    (homEquiv G g n m φ).val.2.2.2 t = φ (tauGen g n m t) := rfl

end HomEquivApply

section HomEquivSymm

variable {g n m : ℕ} (t : {t : (Fin g → G) × (Fin g → G) × (Fin n → G) × (Fin m → G) //
  SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2})

/-- The inverse of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv` agrees with `lift`. -/
lemma homEquiv_symm_eq_lift :
    (homEquiv G g n m).symm t = lift t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2 t.property := rfl

/-- Evaluating `(homEquiv G g n m).symm t` on `aGen` recovers the first handle coordinate. -/
@[simp, grind =] lemma homEquiv_symm_apply_aGen (i : Fin g) :
    (homEquiv G g n m).symm t (aGen g n m i) = t.val.1 i :=
  lift_aGen t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2 t.property i

/-- Evaluating `(homEquiv G g n m).symm t` on `bGen` recovers the second handle coordinate. -/
@[simp, grind =] lemma homEquiv_symm_apply_bGen (i : Fin g) :
    (homEquiv G g n m).symm t (bGen g n m i) = t.val.2.1 i :=
  lift_bGen t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2 t.property i

/-- Evaluating `(homEquiv G g n m).symm t` on `sigmaGen` recovers the boundary coordinate. -/
@[simp, grind =] lemma homEquiv_symm_apply_sigmaGen (j : Fin n) :
    (homEquiv G g n m).symm t (sigmaGen g n m j) = t.val.2.2.1 j :=
  lift_sigmaGen t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2 t.property j

/-- Evaluating `(homEquiv G g n m).symm t` on `tauGen` recovers the interior coordinate. -/
@[simp, grind =] lemma homEquiv_symm_apply_tauGen (s : Fin m) :
    (homEquiv G g n m).symm t (tauGen g n m s) = t.val.2.2.2 s :=
  lift_tauGen t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2 t.property s

end HomEquivSymm

/-- `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv` sends the trivial homomorphism to
`(1, 1, 1, 1)`. -/
@[simp, grind =] lemma homEquiv_one (g n m : ℕ) : (homEquiv G g n m 1).val = (1, 1, 1, 1) := rfl

end UniversalProperty

end PuncturedSurfaceGroup

section NonAbelianWitnesses

private def permHandleA : Fin 1 → Equiv.Perm (Fin 3) := fun _ ↦ Equiv.swap 0 1

private def permHandleB : Fin 1 → Equiv.Perm (Fin 3) := fun _ ↦ Equiv.swap 1 2

private def permBoundarySigma : Fin 1 → Equiv.Perm (Fin 3) :=
  fun _ ↦ Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹

private def permInteriorTau : Fin 1 → Equiv.Perm (Fin 3) :=
  fun _ ↦ Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹

private lemma surfaceCommutatorProd_permHandle_ne_one :
    surfaceCommutatorProd permHandleA permHandleB ≠ 1 := by
  rw [surfaceCommutatorProd_def]; decide

private lemma satisfiesSurfaceRelation_permHandle :
    SatisfiesSurfaceRelation permHandleA permHandleB permBoundarySigma permInteriorTau := by
  rw [satisfiesSurfaceRelation_iff, surfaceRelationLHS_def, surfaceCommutatorProd_def,
    orderedTupleProd_def, orderedTupleProd_def]; decide

/-- Positive witness for `PaperLib.PresentedGroup.SatisfiesSurfaceRelation` on the symmetric group
$S_3$. -/
theorem exists_satisfiesSurfaceRelation :
    ∃ (a b σ τ : Fin 1 → Equiv.Perm (Fin 3)), SatisfiesSurfaceRelation a b σ τ :=
  ⟨permHandleA, permHandleB, permBoundarySigma, permInteriorTau,
    satisfiesSurfaceRelation_permHandle⟩

/-- Negative witness showing `PaperLib.PresentedGroup.SatisfiesSurfaceRelation` is not tautological
on $S_3$. -/
theorem exists_not_satisfiesSurfaceRelation :
    ∃ (a b σ τ : Fin 1 → Equiv.Perm (Fin 3)), ¬ SatisfiesSurfaceRelation a b σ τ := by
  refine ⟨permHandleA, permHandleB, 1, 1, ?_⟩
  rw [satisfiesSurfaceRelation_iff, surfaceRelationLHS_def, orderedTupleProd_one, mul_one, mul_one]
  exact surfaceCommutatorProd_permHandle_ne_one

namespace PuncturedSurfaceGroup

/-- For $(g, n, m) = (1, 1, 1)$ in `PaperLib.PresentedGroup.PuncturedSurfaceGroup`, the handle
commutator $[a_1, b_1]$ is nontrivial. -/
theorem surfaceCommutatorProd_aGen_bGen_ne_one :
    surfaceCommutatorProd (aGen 1 1 1) (bGen 1 1 1) ≠ 1 := by
  intro h
  let φ := lift permHandleA permHandleB permBoundarySigma permInteriorTau
    satisfiesSurfaceRelation_permHandle
  have hφ : φ (surfaceCommutatorProd (aGen 1 1 1) (bGen 1 1 1)) = 1 := by rw [h, map_one]
  rw [map_surfaceCommutatorProd] at hφ
  have ha : φ ∘ aGen 1 1 1 = permHandleA := funext fun i ↦ _root_.PresentedGroup.toGroup.of _
  have hb : φ ∘ bGen 1 1 1 = permHandleB := funext fun i ↦ _root_.PresentedGroup.toGroup.of _
  rw [ha, hb] at hφ
  exact surfaceCommutatorProd_permHandle_ne_one hφ

/-- For $(g, n, m) = (1, 1, 1)$, the handle generators $a_1$ and $b_1$ in
`PaperLib.PresentedGroup.PuncturedSurfaceGroup` do not commute. -/
theorem aGen_mul_bGen_ne_comm :
    aGen 1 1 1 0 * bGen 1 1 1 0 ≠ bGen 1 1 1 0 * aGen 1 1 1 0 := by
  intro h
  apply surfaceCommutatorProd_aGen_bGen_ne_one
  rw [surfaceCommutatorProd_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, h, mul_inv_cancel_right, mul_inv_cancel]

/-- For $(g, n, m) = (1, 1, 1)$, `PaperLib.PresentedGroup.PuncturedSurfaceGroup` is nontrivial. -/
instance instNontrivialOne : Nontrivial (PuncturedSurfaceGroup 1 1 1) :=
  ⟨⟨surfaceCommutatorProd (aGen 1 1 1) (bGen 1 1 1), 1, surfaceCommutatorProd_aGen_bGen_ne_one⟩⟩

end PuncturedSurfaceGroup

end NonAbelianWitnesses

section BoundaryElimination

variable {G H : Type*} [Group G] [Group H]

/-- Expression $(C(a, b) P(\sigma_0))^{-1} P(\tau)^{-1}$ for the last boundary generator
determined by the preceding $2g + n_0 + m$ generators under the surface relation. -/
@[expose]
def lastBoundaryGenerator {g n₀ m : ℕ} (a b : Fin g → G) (σ₀ : Fin n₀ → G) (τ : Fin m → G) : G :=
  (surfaceCommutatorProd a b * orderedTupleProd σ₀)⁻¹ * (orderedTupleProd τ)⁻¹

/-- Definitional unfolding of `PaperLib.PresentedGroup.lastBoundaryGenerator`. -/
lemma lastBoundaryGenerator_def {g n₀ m : ℕ} (a b : Fin g → G) (σ₀ : Fin n₀ → G)
    (τ : Fin m → G) : lastBoundaryGenerator a b σ₀ τ =
      (surfaceCommutatorProd a b * orderedTupleProd σ₀)⁻¹ * (orderedTupleProd τ)⁻¹ := rfl

/-- Group homomorphisms commute with `PaperLib.PresentedGroup.lastBoundaryGenerator`. -/
@[simp, grind =] lemma map_lastBoundaryGenerator {g n₀ m : ℕ} (φ : G →* H) (a b : Fin g → G)
    (σ₀ : Fin n₀ → G) (τ : Fin m → G) :
    φ (lastBoundaryGenerator a b σ₀ τ) =
      lastBoundaryGenerator (φ ∘ a) (φ ∘ b) (φ ∘ σ₀) (φ ∘ τ) := by
  rw [lastBoundaryGenerator_def, lastBoundaryGenerator_def, map_mul, map_inv, map_inv, map_mul,
    map_surfaceCommutatorProd, map_orderedTupleProd, map_orderedTupleProd]

/-- For $n = n_0 + 1$ boundary punctures, $(a, b, \sigma, \tau)$ satisfies the surface relation if
and only if its last boundary coordinate equals `PaperLib.PresentedGroup.lastBoundaryGenerator`
on the first $n_0$ boundary coordinates. -/
theorem satisfiesSurfaceRelation_iff_last_eq {g n₀ m : ℕ}
    (a b : Fin g → G) (σ : Fin (n₀ + 1) → G) (τ : Fin m → G) :
    SatisfiesSurfaceRelation a b σ τ ↔
      σ (Fin.last n₀) = lastBoundaryGenerator a b (Fin.init σ) τ := by
  rw [satisfiesSurfaceRelation_iff, surfaceRelationLHS_def, lastBoundaryGenerator_def,
    orderedTupleProd_succ_eq_init_mul_last, ← mul_assoc, mul_eq_one_iff_eq_inv,
    ← eq_inv_mul_iff_mul_eq]

/-- Appending `PaperLib.PresentedGroup.lastBoundaryGenerator` to any initial $n_0$-tuple of boundary
generators produces a solution of `PaperLib.PresentedGroup.SatisfiesSurfaceRelation`. -/
theorem satisfiesSurfaceRelation_snoc_lastBoundaryGenerator {g n₀ m : ℕ}
    (a b : Fin g → G) (σ₀ : Fin n₀ → G) (τ : Fin m → G) :
    SatisfiesSurfaceRelation a b (Fin.snoc σ₀ (lastBoundaryGenerator a b σ₀ τ)) τ := by
  rw [satisfiesSurfaceRelation_iff_last_eq, Fin.snoc_last, Fin.init_snoc]

variable (G) in
/-- Canonical bijection between solutions of `PaperLib.PresentedGroup.SatisfiesSurfaceRelation` in
$G$ for $n = n_0 + 1$ and unconstrained tuples in $G^g \times G^g \times G^{n_0} \times G^m$. -/
@[expose]
def surfaceRelationSolutionsEquiv (g n₀ m : ℕ) :
    {t : (Fin g → G) × (Fin g → G) × (Fin (n₀ + 1) → G) × (Fin m → G) //
      SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2} ≃
      (Fin g → G) × (Fin g → G) × (Fin n₀ → G) × (Fin m → G) where
  toFun t := (t.val.1, t.val.2.1, Fin.init t.val.2.2.1, t.val.2.2.2)
  invFun u :=
    ⟨(u.1, u.2.1, Fin.snoc u.2.2.1 (lastBoundaryGenerator u.1 u.2.1 u.2.2.1 u.2.2.2), u.2.2.2),
      satisfiesSurfaceRelation_snoc_lastBoundaryGenerator u.1 u.2.1 u.2.2.1 u.2.2.2⟩
  left_inv := by
    rintro ⟨⟨a, b, σ, τ⟩, h⟩; ext : 1
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)); dsimp only
    rw [← (satisfiesSurfaceRelation_iff_last_eq a b σ τ).mp h, Fin.snoc_init_self]
  right_inv := by
    rintro ⟨a, b, σ₀, τ⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)); simp only [Fin.init_snoc]

/-- Forward application of `PaperLib.PresentedGroup.surfaceRelationSolutionsEquiv` drops the final
boundary coordinate. -/
@[simp, grind =] lemma surfaceRelationSolutionsEquiv_apply {g n₀ m : ℕ}
    (t : {t : (Fin g → G) × (Fin g → G) × (Fin (n₀ + 1) → G) × (Fin m → G) //
      SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2}) :
    surfaceRelationSolutionsEquiv G g n₀ m t =
      (t.val.1, t.val.2.1, Fin.init t.val.2.2.1, t.val.2.2.2) :=
  rfl

/-- Underlying tuple of the inverse of `PaperLib.PresentedGroup.surfaceRelationSolutionsEquiv`,
appending `PaperLib.PresentedGroup.lastBoundaryGenerator`. -/
@[simp, grind =] lemma surfaceRelationSolutionsEquiv_symm_apply_coe {g n₀ m : ℕ}
    (u : (Fin g → G) × (Fin g → G) × (Fin n₀ → G) × (Fin m → G)) :
    ((surfaceRelationSolutionsEquiv G g n₀ m).symm u).val =
      (u.1, u.2.1, Fin.snoc u.2.2.1 (lastBoundaryGenerator u.1 u.2.1 u.2.2.1 u.2.2.2), u.2.2.2) :=
  rfl

/-- For the $m$-punctured disc ($g = 0$, $n = 1$), $(a, b, \sigma, \tau)$ satisfies the surface
relation if and only if $\sigma_0 = P(\tau)^{-1}$. -/
theorem satisfiesSurfaceRelation_disc_iff {m : ℕ} (a b : Fin 0 → G) (σ : Fin 1 → G)
    (τ : Fin m → G) :
    SatisfiesSurfaceRelation a b σ τ ↔ σ 0 = (orderedTupleProd τ)⁻¹ := by
  rw [satisfiesSurfaceRelation_iff, surfaceRelationLHS_def, surfaceCommutatorProd_zero,
    orderedTupleProd_finOne, one_mul, mul_eq_one_iff_eq_inv]

variable (G) in
/-- Canonical bijection identifying solutions of `PaperLib.PresentedGroup.SatisfiesSurfaceRelation`
for the $m$-punctured disc ($g = 0$, $n = 1$) with unconstrained interior tuples `Fin m → G`. -/
@[expose]
def surfaceRelationDiscEquiv (m : ℕ) :
    {t : (Fin 0 → G) × (Fin 0 → G) × (Fin 1 → G) × (Fin m → G) //
      SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2} ≃ (Fin m → G) where
  toFun t := t.val.2.2.2
  invFun τ :=
    ⟨(Fin.elim0, Fin.elim0, fun _ ↦ (orderedTupleProd τ)⁻¹, τ),
      (satisfiesSurfaceRelation_disc_iff Fin.elim0 Fin.elim0 _ τ).mpr rfl⟩
  left_inv := by
    rintro ⟨⟨a, b, σ, τ⟩, h⟩
    ext : 1
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ rfl))
    funext j
    fin_cases j
    exact ((satisfiesSurfaceRelation_disc_iff a b σ τ).mp h).symm
  right_inv _ := rfl

/-- Forward application of `PaperLib.PresentedGroup.surfaceRelationDiscEquiv` projects onto the
interior tuple $\tau$. -/
@[simp, grind =] lemma surfaceRelationDiscEquiv_apply {m : ℕ}
    (t : {t : (Fin 0 → G) × (Fin 0 → G) × (Fin 1 → G) × (Fin m → G) //
      SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2}) :
    surfaceRelationDiscEquiv G m t = t.val.2.2.2 := rfl

/-- The interior coordinate of `(surfaceRelationDiscEquiv G m).symm τ` equals `τ`. -/
@[simp, grind =] lemma surfaceRelationDiscEquiv_symm_tau {m : ℕ} (τ : Fin m → G) :
    ((surfaceRelationDiscEquiv G m).symm τ).val.2.2.2 = τ := rfl

/-- The unique boundary coordinate of `(surfaceRelationDiscEquiv G m).symm τ` equals
`(orderedTupleProd τ)⁻¹`. -/
@[simp, grind =] lemma surfaceRelationDiscEquiv_symm_sigma_zero {m : ℕ} (τ : Fin m → G) :
    ((surfaceRelationDiscEquiv G m).symm τ).val.2.2.1 0 = (orderedTupleProd τ)⁻¹ := rfl

/-- For the $m$-punctured annulus ($g = 0$, $n = 2$), $(a, b, \sigma, \tau)$ satisfies the surface
relation if and only if $\sigma_1 = \sigma_0^{-1} P(\tau)^{-1}$. -/
theorem satisfiesSurfaceRelation_annulus_iff {m : ℕ} (a b : Fin 0 → G) (σ : Fin 2 → G)
    (τ : Fin m → G) :
    SatisfiesSurfaceRelation a b σ τ ↔ σ 1 = (σ 0)⁻¹ * (orderedTupleProd τ)⁻¹ := by
  rw [satisfiesSurfaceRelation_iff, surfaceRelationLHS_def, surfaceCommutatorProd_zero,
    orderedTupleProd_finTwo, one_mul, mul_eq_one_iff_eq_inv, ← eq_inv_mul_iff_mul_eq]

variable (G) in
/-- Canonical bijection identifying solutions of `PaperLib.PresentedGroup.SatisfiesSurfaceRelation`
for the $m$-punctured annulus ($g = 0$, $n = 2$) with unconstrained tuples `Fin (m + 1) → G`
recording $(\sigma_0, \tau_0, \dots, \tau_{m - 1})$. -/
@[expose]
def surfaceRelationAnnulusEquiv (m : ℕ) :
    {t : (Fin 0 → G) × (Fin 0 → G) × (Fin 2 → G) × (Fin m → G) //
      SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2} ≃ (Fin (m + 1) → G) where
  toFun t := Fin.cons (t.val.2.2.1 0) t.val.2.2.2
  invFun u :=
    ⟨(Fin.elim0, Fin.elim0,
        ![u 0, (u 0)⁻¹ * (orderedTupleProd (Fin.tail u))⁻¹], Fin.tail u),
      (satisfiesSurfaceRelation_annulus_iff Fin.elim0 Fin.elim0 _ (Fin.tail u)).mpr rfl⟩
  left_inv := by
    rintro ⟨⟨a, b, σ, τ⟩, h⟩
    ext : 1
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_))
    · funext j
      fin_cases j
      · rfl
      · change (σ 0)⁻¹ * (orderedTupleProd (Fin.tail (Fin.cons (α := fun _ ↦ G) (σ 0) τ)))⁻¹ = σ 1
        rw [Fin.tail_cons (α := fun _ ↦ G)]
        exact ((satisfiesSurfaceRelation_annulus_iff a b σ τ).mp h).symm
    · exact Fin.tail_cons (α := fun _ ↦ G) (σ 0) τ
  right_inv u := Fin.cons_self_tail u

/-- Zero-th coordinate of `PaperLib.PresentedGroup.surfaceRelationAnnulusEquiv` equals $\sigma_0$.
-/
@[simp, grind =] lemma surfaceRelationAnnulusEquiv_apply_zero {m : ℕ}
    (t : {t : (Fin 0 → G) × (Fin 0 → G) × (Fin 2 → G) × (Fin m → G) //
      SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2}) :
    surfaceRelationAnnulusEquiv G m t 0 = t.val.2.2.1 0 := rfl

/-- Successor coordinates of `PaperLib.PresentedGroup.surfaceRelationAnnulusEquiv` recover `τ i`.
-/
@[simp, grind =] lemma surfaceRelationAnnulusEquiv_apply_succ {m : ℕ}
    (t : {t : (Fin 0 → G) × (Fin 0 → G) × (Fin 2 → G) × (Fin m → G) //
      SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2}) (i : Fin m) :
    surfaceRelationAnnulusEquiv G m t i.succ = t.val.2.2.2 i := rfl

/-- First boundary coordinate of `(surfaceRelationAnnulusEquiv G m).symm u` equals `u 0`. -/
@[simp, grind =] lemma surfaceRelationAnnulusEquiv_symm_sigma_zero {m : ℕ} (u : Fin (m + 1) → G) :
    ((surfaceRelationAnnulusEquiv G m).symm u).val.2.2.1 0 = u 0 := rfl

/-- Interior tuple of `(surfaceRelationAnnulusEquiv G m).symm u` equals `Fin.tail u`. -/
@[simp, grind =] lemma surfaceRelationAnnulusEquiv_symm_tau {m : ℕ} (u : Fin (m + 1) → G) :
    ((surfaceRelationAnnulusEquiv G m).symm u).val.2.2.2 = Fin.tail u := rfl

/-- Second boundary coordinate of `(surfaceRelationAnnulusEquiv G m).symm u` equals
`(u 0)⁻¹ * (orderedTupleProd (Fin.tail u))⁻¹`. -/
@[simp, grind =] lemma surfaceRelationAnnulusEquiv_symm_sigma_one {m : ℕ} (u : Fin (m + 1) → G) :
    ((surfaceRelationAnnulusEquiv G m).symm u).val.2.2.1 1 =
      (u 0)⁻¹ * (orderedTupleProd (Fin.tail u))⁻¹ := rfl

private example :
    SatisfiesSurfaceRelation (G := Multiplicative (ZMod 2)) (n := 1) (m := 1)
      Fin.elim0 Fin.elim0
      (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2))
      (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)) := by
  rw [satisfiesSurfaceRelation_disc_iff, orderedTupleProd_finOne]
  decide

private example :
    SatisfiesSurfaceRelation (G := Multiplicative (ZMod 2)) (n := 2) (m := 1)
      Fin.elim0 Fin.elim0
      ![Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)]
      (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)) := by
  rw [satisfiesSurfaceRelation_annulus_iff, orderedTupleProd_finOne]
  decide

end BoundaryElimination

section FreeBasis

variable (g n₀ m : ℕ)

/-- Canonical index bijection between the disjoint union of $g + g + n_0 + m$ free generator
indices and $\{0, \dots, 2g + n_0 + m - 1\}$. -/
@[expose]
def freeBasisIndexEquiv :
    (Fin g ⊕ Fin g ⊕ Fin n₀ ⊕ Fin m) ≃ Fin (puncturedSurfaceFreeRank g n₀ m) :=
  (Equiv.sumCongr (Equiv.refl (Fin g))
    (Equiv.sumCongr (Equiv.refl (Fin g)) finSumFinEquiv)).trans <|
  (Equiv.sumCongr (Equiv.refl (Fin g)) finSumFinEquiv).trans <|
  finSumFinEquiv.trans <| finCongr (by rw [puncturedSurfaceFreeRank_def]; omega)

/-- Definitional unfolding of `PaperLib.PresentedGroup.freeBasisIndexEquiv`. -/
lemma freeBasisIndexEquiv_def : freeBasisIndexEquiv g n₀ m =
    ((Equiv.sumCongr (Equiv.refl (Fin g))
      (Equiv.sumCongr (Equiv.refl (Fin g)) finSumFinEquiv)).trans <|
    (Equiv.sumCongr (Equiv.refl (Fin g)) finSumFinEquiv).trans <|
    finSumFinEquiv.trans <| finCongr (by rw [puncturedSurfaceFreeRank_def]; omega)) := rfl

/-- Underlying natural-number index of a first handle generator under
`PaperLib.PresentedGroup.freeBasisIndexEquiv`. -/
@[simp, grind =] lemma val_freeBasisIndexEquiv_inl (i : Fin g) :
    (freeBasisIndexEquiv g n₀ m (Sum.inl i) : ℕ) = i := by rw [freeBasisIndexEquiv_def]; simp

/-- Underlying natural-number index of a second handle generator under
`PaperLib.PresentedGroup.freeBasisIndexEquiv`. -/
@[simp, grind =] lemma val_freeBasisIndexEquiv_inr_inl (i : Fin g) :
    (freeBasisIndexEquiv g n₀ m (Sum.inr (Sum.inl i)) : ℕ) = g + i := by
  rw [freeBasisIndexEquiv_def]; simp

/-- Underlying natural-number index of an initial boundary generator under
`PaperLib.PresentedGroup.freeBasisIndexEquiv`. -/
@[simp, grind =] lemma val_freeBasisIndexEquiv_sigma (j : Fin n₀) :
    (freeBasisIndexEquiv g n₀ m (Sum.inr (Sum.inr (Sum.inl j))) : ℕ) = 2 * g + j := by
  have h : (freeBasisIndexEquiv g n₀ m (Sum.inr (Sum.inr (Sum.inl j))) : ℕ) = g + (g + j) := by
    rw [freeBasisIndexEquiv_def]; simp
  omega

/-- Underlying natural-number index of an interior puncture generator under
`PaperLib.PresentedGroup.freeBasisIndexEquiv`. -/
@[simp, grind =] lemma val_freeBasisIndexEquiv_tau (t : Fin m) :
    (freeBasisIndexEquiv g n₀ m (Sum.inr (Sum.inr (Sum.inr t))) : ℕ) = 2 * g + n₀ + t := by
  have h : (freeBasisIndexEquiv g n₀ m (Sum.inr (Sum.inr (Sum.inr t))) : ℕ) =
      g + (g + (n₀ + t)) := by rw [freeBasisIndexEquiv_def]; simp
  omega

/-- Canonical group isomorphism between the free group on the disjoint union of $g + g + n_0 + m$
generator indices and the free group of rank $2g + n_0 + m$. -/
@[expose]
def freeGroupBasisIndexEquiv :
    FreeGroup (Fin g ⊕ Fin g ⊕ Fin n₀ ⊕ Fin m) ≃*
      FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) :=
  FreeGroup.freeGroupCongr (freeBasisIndexEquiv g n₀ m)

/-- Definitional unfolding of `PaperLib.PresentedGroup.freeGroupBasisIndexEquiv`. -/
lemma freeGroupBasisIndexEquiv_def :
    freeGroupBasisIndexEquiv g n₀ m = FreeGroup.freeGroupCongr (freeBasisIndexEquiv g n₀ m) := rfl

/-- Action of `PaperLib.PresentedGroup.freeGroupBasisIndexEquiv` on a free generator `FreeGroup.of
s`. -/
@[simp, grind =] lemma freeGroupBasisIndexEquiv_of (s : Fin g ⊕ Fin g ⊕ Fin n₀ ⊕ Fin m) :
    freeGroupBasisIndexEquiv g n₀ m (FreeGroup.of s) =
      FreeGroup.of (freeBasisIndexEquiv g n₀ m s) := rfl

/-- Action of the inverse of `PaperLib.PresentedGroup.freeGroupBasisIndexEquiv` on a free generator
`FreeGroup.of k`. -/
@[simp, grind =] lemma freeGroupBasisIndexEquiv_symm_of
    (k : Fin (puncturedSurfaceFreeRank g n₀ m)) :
    (freeGroupBasisIndexEquiv g n₀ m).symm (FreeGroup.of k) =
      FreeGroup.of ((freeBasisIndexEquiv g n₀ m).symm k) := rfl

/-- The canonical $a_i$ handle generators in the free group of rank $2g + n_0 + m$. -/
@[expose]
def aFree (i : Fin g) : FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) :=
  freeGroupBasisIndexEquiv g n₀ m (FreeGroup.of (Sum.inl i))

/-- Definitional unfolding of `PaperLib.PresentedGroup.aFree`. -/
lemma aFree_def (i : Fin g) :
    aFree g n₀ m i = freeGroupBasisIndexEquiv g n₀ m (FreeGroup.of (Sum.inl i)) := rfl

/-- The canonical $b_i$ handle generators in the free group of rank $2g + n_0 + m$. -/
@[expose]
def bFree (i : Fin g) : FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) :=
  freeGroupBasisIndexEquiv g n₀ m (FreeGroup.of (Sum.inr (Sum.inl i)))

/-- Definitional unfolding of `PaperLib.PresentedGroup.bFree`. -/
lemma bFree_def (i : Fin g) :
    bFree g n₀ m i = freeGroupBasisIndexEquiv g n₀ m (FreeGroup.of (Sum.inr (Sum.inl i))) := rfl

/-- The first $n_0$ boundary generators in the free group of rank $2g + n_0 + m$. -/
@[expose]
def sigmaFreeInit (j : Fin n₀) : FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) :=
  freeGroupBasisIndexEquiv g n₀ m (FreeGroup.of (Sum.inr (Sum.inr (Sum.inl j))))

/-- Definitional unfolding of `PaperLib.PresentedGroup.sigmaFreeInit`. -/
lemma sigmaFreeInit_def (j : Fin n₀) : sigmaFreeInit g n₀ m j =
    freeGroupBasisIndexEquiv g n₀ m (FreeGroup.of (Sum.inr (Sum.inr (Sum.inl j)))) := rfl

/-- The canonical interior generators in the free group of rank $2g + n_0 + m$. -/
@[expose]
def tauFree (t : Fin m) : FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) :=
  freeGroupBasisIndexEquiv g n₀ m (FreeGroup.of (Sum.inr (Sum.inr (Sum.inr t))))

/-- Definitional unfolding of `PaperLib.PresentedGroup.tauFree`. -/
lemma tauFree_def (t : Fin m) : tauFree g n₀ m t =
    freeGroupBasisIndexEquiv g n₀ m (FreeGroup.of (Sum.inr (Sum.inr (Sum.inr t)))) := rfl

/-- Action of `(freeGroupBasisIndexEquiv g n₀ m).symm` on `PaperLib.PresentedGroup.aFree`. -/
@[simp, grind =] lemma freeGroupBasisIndexEquiv_symm_aFree (i : Fin g) :
    (freeGroupBasisIndexEquiv g n₀ m).symm (aFree g n₀ m i) = FreeGroup.of (Sum.inl i) := by
  rw [aFree_def, MulEquiv.symm_apply_apply]

/-- Action of `(freeGroupBasisIndexEquiv g n₀ m).symm` on `PaperLib.PresentedGroup.bFree`. -/
@[simp, grind =] lemma freeGroupBasisIndexEquiv_symm_bFree (i : Fin g) :
    (freeGroupBasisIndexEquiv g n₀ m).symm (bFree g n₀ m i) =
      FreeGroup.of (Sum.inr (Sum.inl i)) := by rw [bFree_def, MulEquiv.symm_apply_apply]

/-- Action of `(freeGroupBasisIndexEquiv g n₀ m).symm` on
`PaperLib.PresentedGroup.sigmaFreeInit`. -/
@[simp, grind =] lemma freeGroupBasisIndexEquiv_symm_sigmaFreeInit (j : Fin n₀) :
    (freeGroupBasisIndexEquiv g n₀ m).symm (sigmaFreeInit g n₀ m j) =
      FreeGroup.of (Sum.inr (Sum.inr (Sum.inl j))) := by
  rw [sigmaFreeInit_def, MulEquiv.symm_apply_apply]

/-- Action of `(freeGroupBasisIndexEquiv g n₀ m).symm` on `PaperLib.PresentedGroup.tauFree`. -/
@[simp, grind =] lemma freeGroupBasisIndexEquiv_symm_tauFree (t : Fin m) :
    (freeGroupBasisIndexEquiv g n₀ m).symm (tauFree g n₀ m t) =
      FreeGroup.of (Sum.inr (Sum.inr (Sum.inr t))) := by rw [tauFree_def, MulEquiv.symm_apply_apply]

/-- Full $(n_0 + 1)$-tuple of boundary generators in the free group of rank $2g + n_0 + m$, obtained
by appending `PaperLib.PresentedGroup.lastBoundaryGenerator` to
`PaperLib.PresentedGroup.sigmaFreeInit`. -/
@[expose]
def sigmaFree : Fin (n₀ + 1) → FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) :=
  Fin.snoc (sigmaFreeInit g n₀ m)
    (lastBoundaryGenerator (aFree g n₀ m) (bFree g n₀ m) (sigmaFreeInit g n₀ m) (tauFree g n₀ m))

/-- Definitional unfolding of `PaperLib.PresentedGroup.sigmaFree`. -/
lemma sigmaFree_def : sigmaFree g n₀ m = Fin.snoc (sigmaFreeInit g n₀ m)
    (lastBoundaryGenerator (aFree g n₀ m) (bFree g n₀ m)
      (sigmaFreeInit g n₀ m) (tauFree g n₀ m)) := rfl

/-- Evaluating `PaperLib.PresentedGroup.sigmaFree` at an initial index `j.castSucc` recovers
`PaperLib.PresentedGroup.sigmaFreeInit`. -/
@[simp, grind =] lemma sigmaFree_castSucc (j : Fin n₀) :
    sigmaFree g n₀ m j.castSucc = sigmaFreeInit g n₀ m j := by rw [sigmaFree_def, Fin.snoc_castSucc]

/-- Evaluating `PaperLib.PresentedGroup.sigmaFree` at `Fin.last n₀` yields
`PaperLib.PresentedGroup.lastBoundaryGenerator` on the free basis. -/
@[simp, grind =] lemma sigmaFree_last : sigmaFree g n₀ m (Fin.last n₀) =
    lastBoundaryGenerator (aFree g n₀ m) (bFree g n₀ m)
      (sigmaFreeInit g n₀ m) (tauFree g n₀ m) := by rw [sigmaFree_def, Fin.snoc_last]

/-- The initial prefix `Fin.init` of `PaperLib.PresentedGroup.sigmaFree` equals
`PaperLib.PresentedGroup.sigmaFreeInit`. -/
@[simp, grind =] lemma init_sigmaFree : Fin.init (sigmaFree g n₀ m) = sigmaFreeInit g n₀ m := by
  rw [sigmaFree_def, Fin.init_snoc]

/-- The canonical generators in the free group of rank $2g + n_0 + m$ satisfy the surface
relation. -/
theorem satisfiesSurfaceRelation_freeBasis :
    SatisfiesSurfaceRelation (aFree g n₀ m) (bFree g n₀ m) (sigmaFree g n₀ m) (tauFree g n₀ m) :=
  satisfiesSurfaceRelation_snoc_lastBoundaryGenerator
    (aFree g n₀ m) (bFree g n₀ m) (sigmaFreeInit g n₀ m) (tauFree g n₀ m)

/-- The canonical surface generators generate the entire free group of rank $2g + n_0 + m$. -/
theorem closure_freeBasis_eq_top :
    Subgroup.closure (Set.range (aFree g n₀ m) ∪ Set.range (bFree g n₀ m) ∪
      Set.range (sigmaFree g n₀ m) ∪ Set.range (tauFree g n₀ m)) = ⊤ := by
  rw [eq_top_iff, ← FreeGroup.closure_range_of]; refine Subgroup.closure_mono ?_
  rintro _ ⟨k, rfl⟩; obtain ⟨i | i | j | t, rfl⟩ := (freeBasisIndexEquiv g n₀ m).surjective k
  exacts [.inl (.inl (.inl ⟨i, rfl⟩)), .inl (.inl (.inr ⟨i, rfl⟩)),
    .inl (.inr ⟨j.castSucc, sigmaFree_castSucc g n₀ m j⟩), .inr ⟨t, rfl⟩]

end FreeBasis

section FreePresentationHom

variable {G : Type*} [Group G]

/-- Two group homomorphisms out of the free group of rank $2g + n_0 + m$ are equal if they agree on
`PaperLib.PresentedGroup.aFree`, `PaperLib.PresentedGroup.bFree`,
`PaperLib.PresentedGroup.sigmaFreeInit`, and `PaperLib.PresentedGroup.tauFree`. -/
theorem freeGroup_hom_ext_freeBasis {g n₀ m : ℕ}
    {φ ψ : FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) →* G}
    (ha : ∀ i, φ (aFree g n₀ m i) = ψ (aFree g n₀ m i))
    (hb : ∀ i, φ (bFree g n₀ m i) = ψ (bFree g n₀ m i))
    (hσ : ∀ j, φ (sigmaFreeInit g n₀ m j) = ψ (sigmaFreeInit g n₀ m j))
    (hτ : ∀ t, φ (tauFree g n₀ m t) = ψ (tauFree g n₀ m t)) : φ = ψ := by
  refine FreeGroup.ext_hom φ ψ fun k ↦ ?_
  obtain ⟨i | i | j | t, rfl⟩ := (freeBasisIndexEquiv g n₀ m).surjective k
  exacts [ha i, hb i, hσ j, hτ t]

variable (G) in
/-- Universal bijection identifying homomorphisms from the free group of rank $2g + n_0 + m$ into
$G$ with solutions of the surface relation in $G$. -/
@[expose]
def surfacePresentationHomEquiv (g n₀ m : ℕ) :
    (FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) →* G) ≃
      {t : (Fin g → G) × (Fin g → G) × (Fin (n₀ + 1) → G) × (Fin m → G) //
        SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2} :=
  FreeGroup.lift.symm.trans <|
  (Equiv.arrowCongr (freeBasisIndexEquiv g n₀ m).symm (Equiv.refl G)).trans <|
  (Equiv.sumArrowEquivProdArrow (Fin g) (Fin g ⊕ Fin n₀ ⊕ Fin m) G).trans <|
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow (Fin g) (Fin n₀ ⊕ Fin m) G).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow (Fin n₀) (Fin m) G)))).trans <|
  (surfaceRelationSolutionsEquiv G g n₀ m).symm

/-- Definitional unfolding of `PaperLib.PresentedGroup.surfacePresentationHomEquiv`. -/
lemma surfacePresentationHomEquiv_def (g n₀ m : ℕ) : surfacePresentationHomEquiv G g n₀ m =
    (FreeGroup.lift.symm.trans <|
    (Equiv.arrowCongr (freeBasisIndexEquiv g n₀ m).symm (Equiv.refl G)).trans <|
    (Equiv.sumArrowEquivProdArrow (Fin g) (Fin g ⊕ Fin n₀ ⊕ Fin m) G).trans <|
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow (Fin g) (Fin n₀ ⊕ Fin m) G).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow (Fin n₀) (Fin m) G)))).trans <|
    (surfaceRelationSolutionsEquiv G g n₀ m).symm) := rfl

section SurfacePresentationApply

variable {g n₀ m : ℕ} (φ : FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) →* G)

/-- First handle tuple coordinate of `PaperLib.PresentedGroup.surfacePresentationHomEquiv`. -/
@[simp, grind =] lemma surfacePresentationHomEquiv_apply_fst (i : Fin g) :
    (surfacePresentationHomEquiv G g n₀ m φ).val.1 i = φ (aFree g n₀ m i) := rfl

/-- Second handle tuple coordinate of `PaperLib.PresentedGroup.surfacePresentationHomEquiv`. -/
@[simp, grind =] lemma surfacePresentationHomEquiv_apply_snd_fst (i : Fin g) :
    (surfacePresentationHomEquiv G g n₀ m φ).val.2.1 i = φ (bFree g n₀ m i) := rfl

/-- Boundary tuple coordinate of `PaperLib.PresentedGroup.surfacePresentationHomEquiv`. -/
@[simp, grind =] lemma surfacePresentationHomEquiv_apply_sigma (j : Fin (n₀ + 1)) :
    (surfacePresentationHomEquiv G g n₀ m φ).val.2.2.1 j = φ (sigmaFree g n₀ m j) := by
  have hσ : (surfacePresentationHomEquiv G g n₀ m φ).val.2.2.1 =
      Fin.snoc (φ ∘ sigmaFreeInit g n₀ m)
        (lastBoundaryGenerator (φ ∘ aFree g n₀ m) (φ ∘ bFree g n₀ m)
          (φ ∘ sigmaFreeInit g n₀ m) (φ ∘ tauFree g n₀ m)) := rfl
  rw [hσ]; refine Fin.lastCases ?_ ?_ j
  · rw [Fin.snoc_last, sigmaFree_last, map_lastBoundaryGenerator]
  · intro i; rw [Fin.snoc_castSucc, sigmaFree_castSucc]; rfl

/-- Interior tuple coordinate of `PaperLib.PresentedGroup.surfacePresentationHomEquiv`. -/
@[simp, grind =] lemma surfacePresentationHomEquiv_apply_tau (t : Fin m) :
    (surfacePresentationHomEquiv G g n₀ m φ).val.2.2.2 t = φ (tauFree g n₀ m t) := rfl

end SurfacePresentationApply

section SurfacePresentationSymm

variable {g n₀ m : ℕ} (t : {t : (Fin g → G) × (Fin g → G) × (Fin (n₀ + 1) → G) × (Fin m → G) //
  SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2})

/-- Evaluating `(surfacePresentationHomEquiv G g n₀ m).symm t` on `aFree` recovers the first handle
coordinate. -/
@[simp, grind =] lemma surfacePresentationHomEquiv_symm_apply_aFree (i : Fin g) :
    (surfacePresentationHomEquiv G g n₀ m).symm t (aFree g n₀ m i) = t.val.1 i := by
  symm; simpa only [Equiv.apply_symm_apply] using
    surfacePresentationHomEquiv_apply_fst ((surfacePresentationHomEquiv G g n₀ m).symm t) i

/-- Evaluating `(surfacePresentationHomEquiv G g n₀ m).symm t` on `bFree` recovers the second handle
coordinate. -/
@[simp, grind =] lemma surfacePresentationHomEquiv_symm_apply_bFree (i : Fin g) :
    (surfacePresentationHomEquiv G g n₀ m).symm t (bFree g n₀ m i) = t.val.2.1 i := by
  symm; simpa only [Equiv.apply_symm_apply] using
    surfacePresentationHomEquiv_apply_snd_fst ((surfacePresentationHomEquiv G g n₀ m).symm t) i

/-- Evaluating `(surfacePresentationHomEquiv G g n₀ m).symm t` on `sigmaFreeInit` recovers the
corresponding initial boundary coordinate. -/
@[simp, grind =] lemma surfacePresentationHomEquiv_symm_apply_sigmaFreeInit (j : Fin n₀) :
    (surfacePresentationHomEquiv G g n₀ m).symm t (sigmaFreeInit g n₀ m j) =
      t.val.2.2.1 j.castSucc := by
  symm; simpa only [Equiv.apply_symm_apply, sigmaFree_castSucc] using
    surfacePresentationHomEquiv_apply_sigma ((surfacePresentationHomEquiv G g n₀ m).symm t)
      j.castSucc

/-- Evaluating `(surfacePresentationHomEquiv G g n₀ m).symm t` on `sigmaFree` recovers the boundary
coordinate. -/
@[simp, grind =] lemma surfacePresentationHomEquiv_symm_apply_sigmaFree (j : Fin (n₀ + 1)) :
    (surfacePresentationHomEquiv G g n₀ m).symm t (sigmaFree g n₀ m j) = t.val.2.2.1 j := by
  symm; simpa only [Equiv.apply_symm_apply] using
    surfacePresentationHomEquiv_apply_sigma ((surfacePresentationHomEquiv G g n₀ m).symm t) j

/-- Evaluating `(surfacePresentationHomEquiv G g n₀ m).symm t` on `tauFree` recovers the interior
coordinate. -/
@[simp, grind =] lemma surfacePresentationHomEquiv_symm_apply_tauFree (s : Fin m) :
    (surfacePresentationHomEquiv G g n₀ m).symm t (tauFree g n₀ m s) = t.val.2.2.2 s := by
  symm; simpa only [Equiv.apply_symm_apply] using
    surfacePresentationHomEquiv_apply_tau ((surfacePresentationHomEquiv G g n₀ m).symm t) s

end SurfacePresentationSymm

end FreePresentationHom

namespace PuncturedSurfaceGroup

section FreeGroupEquiv

variable (g n₀ m : ℕ)

/-- Canonical group isomorphism identifying `PaperLib.PresentedGroup.PuncturedSurfaceGroup` for
$n = n_0 + 1$ with the free group of rank $2g + n_0 + m$ by eliminating the last boundary
generator. -/
@[expose]
def freeGroupEquiv :
    PuncturedSurfaceGroup g (n₀ + 1) m ≃*
      FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) :=
  MonoidHom.toMulEquiv
    (lift (aFree g n₀ m) (bFree g n₀ m) (sigmaFree g n₀ m) (tauFree g n₀ m)
      (satisfiesSurfaceRelation_freeBasis g n₀ m))
    ((surfacePresentationHomEquiv (PuncturedSurfaceGroup g (n₀ + 1) m) g n₀ m).symm
      ⟨(aGen g (n₀ + 1) m, bGen g (n₀ + 1) m, sigmaGen g (n₀ + 1) m, tauGen g (n₀ + 1) m),
       satisfiesSurfaceRelation_generators g (n₀ + 1) m⟩)
    (by ext <;> simp)
    (freeGroup_hom_ext_freeBasis
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Definitional unfolding of the forward homomorphism of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
lemma freeGroupEquiv_def : (freeGroupEquiv g n₀ m).toMonoidHom =
    lift (aFree g n₀ m) (bFree g n₀ m) (sigmaFree g n₀ m) (tauFree g n₀ m)
      (satisfiesSurfaceRelation_freeBasis g n₀ m) := rfl

/-- Definitional unfolding of the inverse homomorphism of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
lemma freeGroupEquiv_symm_def : (freeGroupEquiv g n₀ m).symm.toMonoidHom =
    (surfacePresentationHomEquiv (PuncturedSurfaceGroup g (n₀ + 1) m) g n₀ m).symm
      ⟨(aGen g (n₀ + 1) m, bGen g (n₀ + 1) m, sigmaGen g (n₀ + 1) m, tauGen g (n₀ + 1) m),
        satisfiesSurfaceRelation_generators g (n₀ + 1) m⟩ := rfl

/-- Image of `aGen` under `PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
@[simp, grind =] lemma freeGroupEquiv_apply_aGen (i : Fin g) :
    freeGroupEquiv g n₀ m (aGen g (n₀ + 1) m i) = aFree g n₀ m i :=
  lift_aGen _ _ (sigmaFree g n₀ m) (tauFree g n₀ m) (satisfiesSurfaceRelation_freeBasis g n₀ m) i

/-- Image of `bGen` under `PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
@[simp, grind =] lemma freeGroupEquiv_apply_bGen (i : Fin g) :
    freeGroupEquiv g n₀ m (bGen g (n₀ + 1) m i) = bFree g n₀ m i :=
  lift_bGen _ _ (sigmaFree g n₀ m) (tauFree g n₀ m) (satisfiesSurfaceRelation_freeBasis g n₀ m) i

/-- Image of `sigmaGen` under `PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
@[simp, grind =] lemma freeGroupEquiv_apply_sigmaGen (j : Fin (n₀ + 1)) :
    freeGroupEquiv g n₀ m (sigmaGen g (n₀ + 1) m j) = sigmaFree g n₀ m j :=
  lift_sigmaGen (aFree g n₀ m) _ _ (tauFree g n₀ m) (satisfiesSurfaceRelation_freeBasis g n₀ m) j

/-- Image of `tauGen` under `PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
@[simp, grind =] lemma freeGroupEquiv_apply_tauGen (t : Fin m) :
    freeGroupEquiv g n₀ m (tauGen g (n₀ + 1) m t) = tauFree g n₀ m t :=
  lift_tauGen (aFree g n₀ m) _ (sigmaFree g n₀ m) _ (satisfiesSurfaceRelation_freeBasis g n₀ m) t

/-- Image of `aFree` under the inverse of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
@[simp, grind =] lemma freeGroupEquiv_symm_apply_aFree (i : Fin g) :
    (freeGroupEquiv g n₀ m).symm (aFree g n₀ m i) = aGen g (n₀ + 1) m i :=
  surfacePresentationHomEquiv_symm_apply_aFree _ i

/-- Image of `bFree` under the inverse of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
@[simp, grind =] lemma freeGroupEquiv_symm_apply_bFree (i : Fin g) :
    (freeGroupEquiv g n₀ m).symm (bFree g n₀ m i) = bGen g (n₀ + 1) m i :=
  surfacePresentationHomEquiv_symm_apply_bFree _ i

/-- Image of `sigmaFreeInit` under the inverse of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
@[simp, grind =] lemma freeGroupEquiv_symm_apply_sigmaFreeInit (j : Fin n₀) :
    (freeGroupEquiv g n₀ m).symm (sigmaFreeInit g n₀ m j) = sigmaGen g (n₀ + 1) m j.castSucc :=
  surfacePresentationHomEquiv_symm_apply_sigmaFreeInit _ j

/-- Image of `sigmaFree` under the inverse of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
@[simp, grind =] lemma freeGroupEquiv_symm_apply_sigmaFree (j : Fin (n₀ + 1)) :
    (freeGroupEquiv g n₀ m).symm (sigmaFree g n₀ m j) = sigmaGen g (n₀ + 1) m j :=
  surfacePresentationHomEquiv_symm_apply_sigmaFree _ j

/-- Image of `tauFree` under the inverse of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv`. -/
@[simp, grind =] lemma freeGroupEquiv_symm_apply_tauFree (t : Fin m) :
    (freeGroupEquiv g n₀ m).symm (tauFree g n₀ m t) = tauGen g (n₀ + 1) m t :=
  surfacePresentationHomEquiv_symm_apply_tauFree _ t

end FreeGroupEquiv

section Compatibility

variable {G : Type*} [Group G] {g n₀ m : ℕ}

/-- Precomposing the inverse of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv` at $t$ with
the inverse of `PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv` agrees with the
inverse of `PaperLib.PresentedGroup.surfacePresentationHomEquiv` at $t$. -/
theorem homEquiv_symm_comp_freeGroupEquiv_symm
    (t : {t : (Fin g → G) × (Fin g → G) × (Fin (n₀ + 1) → G) × (Fin m → G) //
      SatisfiesSurfaceRelation t.1 t.2.1 t.2.2.1 t.2.2.2}) :
    ((homEquiv G g (n₀ + 1) m).symm t).comp (freeGroupEquiv g n₀ m).symm.toMonoidHom =
      (surfacePresentationHomEquiv G g n₀ m).symm t :=
  freeGroup_hom_ext_freeBasis (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Precomposing a free-group homomorphism $\psi$ with
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.freeGroupEquiv` commutes with the universal solution
bijections `PaperLib.PresentedGroup.PuncturedSurfaceGroup.homEquiv` and
`PaperLib.PresentedGroup.surfacePresentationHomEquiv`. -/
theorem homEquiv_comp_freeGroupEquiv
    (ψ : FreeGroup (Fin (puncturedSurfaceFreeRank g n₀ m)) →* G) :
    homEquiv G g (n₀ + 1) m (ψ.comp (freeGroupEquiv g n₀ m).toMonoidHom) =
      surfacePresentationHomEquiv G g n₀ m ψ := by
  ext : 1
  refine Prod.ext (funext fun _ ↦ by simp) (Prod.ext (funext fun _ ↦ by simp)
    (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)))

end Compatibility

/-- Whenever the free rank $2g + n_0 + m$ is positive,
`PaperLib.PresentedGroup.PuncturedSurfaceGroup` at $n = n_0 + 1$ is nontrivial. -/
theorem nontrivial_of_freeRank_pos {g n₀ m : ℕ} (h : 0 < puncturedSurfaceFreeRank g n₀ m) :
    Nontrivial (PuncturedSurfaceGroup g (n₀ + 1) m) := by
  refine ⟨⟨(freeGroupEquiv g n₀ m).symm (FreeGroup.of ⟨0, h⟩), 1, fun heq ↦ ?_⟩⟩
  have h1 : FreeGroup.of (⟨0, h⟩ : Fin (puncturedSurfaceFreeRank g n₀ m)) = 1 :=
    (freeGroupEquiv g n₀ m).symm.injective (heq.trans (map_one _).symm)
  have hswap : Equiv.swap (0 : Fin 2) 1 = 1 := by
    simpa using congrArg (FreeGroup.lift fun _ ↦ Equiv.swap (0 : Fin 2) 1) h1
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) hswap) (by decide)

/-- Whenever the free rank $2g + n_0 + m$ vanishes, `PaperLib.PresentedGroup.PuncturedSurfaceGroup`
at $n = n_0 + 1$ is trivial (`Subsingleton`). -/
theorem subsingleton_of_freeRank_eq_zero {g n₀ m : ℕ}
    (h : puncturedSurfaceFreeRank g n₀ m = 0) :
    Subsingleton (PuncturedSurfaceGroup g (n₀ + 1) m) := by
  refine (freeGroupEquiv g n₀ m).toEquiv.subsingleton_congr.mpr
    (subsingleton_of_forall_eq 1 fun w ↦ ?_)
  exact DFunLike.congr_fun
    (FreeGroup.ext_hom (MonoidHom.id _) 1 fun k ↦ (h ▸ k).elim0) w

/-- For $n = n_0 + 1$ boundary punctures, `PaperLib.PresentedGroup.PuncturedSurfaceGroup` is
nontrivial if and only if its free rank $2g + n_0 + m$ is positive. -/
@[grind =] theorem nontrivial_iff_freeRank_pos (g n₀ m : ℕ) :
    Nontrivial (PuncturedSurfaceGroup g (n₀ + 1) m) ↔ 0 < puncturedSurfaceFreeRank g n₀ m := by
  refine ⟨fun hnt ↦ Nat.pos_of_ne_zero fun h0 ↦ ?_, nontrivial_of_freeRank_pos⟩
  have : Subsingleton (PuncturedSurfaceGroup g (n₀ + 1) m) := subsingleton_of_freeRank_eq_zero h0
  exact false_of_nontrivial_of_subsingleton (PuncturedSurfaceGroup g (n₀ + 1) m)

/-- The unpunctured disc presentation $(g, n, m) = (0, 1, 0)$ defines a trivial group. -/
instance instSubsingletonDiscZero : Subsingleton (PuncturedSurfaceGroup 0 1 0) :=
  subsingleton_of_freeRank_eq_zero (puncturedSurfaceFreeRank_disc 0)

section EquivOrientable
open TauCeti.SurfaceGroup (Orientable orientableWord_def)
open TauCeti.SurfaceGroup.Orientable (a b peripheral)
variable (g n m : ℕ)

/-- Canonical isomorphism `PuncturedSurfaceGroup g n m ≃* TauCeti.SurfaceGroup.Orientable g (n + m)`
inverting handle generators and concatenating boundary and interior punctures. -/
def equivOrientable : PuncturedSurfaceGroup g n m ≃* Orientable g (n + m) :=
  MonoidHom.toMulEquiv
  (lift (fun i ↦ (a g (n + m) i)⁻¹) (fun i ↦ (b g (n + m) i)⁻¹)
    (peripheral g (n + m) ∘ Fin.castAdd m) (peripheral g (n + m) ∘ Fin.natAdd n) (by
      simpa only [satisfiesSurfaceRelation_iff, surfaceRelationLHS_def, surfaceCommutatorProd_def,
        orderedTupleProd_def, orientableWord_def, List.ofFn_add, List.prod_append, mul_assoc,
        inv_inv, Function.comp_def, Fin.castAdd] using
        Orientable.orientableWord_a_b_peripheral g (n + m)))
  (Orientable.lift (fun i ↦ (aGen g n m i)⁻¹) (fun i ↦ (bGen g n m i)⁻¹)
    (Fin.addCases (sigmaGen g n m) (tauGen g n m)) (by
      have hL : ∀ j : Fin n, Fin.castLE (Nat.le_add_right n m) j = Fin.castAdd m j := fun _ ↦ rfl
      simpa only [orientableWord_def, List.ofFn_add, List.prod_append, mul_assoc, hL,
        surfaceRelationLHS_def, surfaceCommutatorProd_def, orderedTupleProd_def, inv_inv,
        Fin.addCases_left, Fin.addCases_right] using surfaceRelationLHS_generators g n m))
  (by ext <;> simp)
  (Orientable.hom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
    (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)))

/-- Image of `aGen` under `PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable`. -/
@[simp, grind =] lemma equivOrientable_aGen (i : Fin g) :
    equivOrientable g n m (aGen g n m i) = (a g (n + m) i)⁻¹ := by simp [equivOrientable]

/-- Image of `bGen` under `PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable`. -/
@[simp, grind =] lemma equivOrientable_bGen (i : Fin g) :
    equivOrientable g n m (bGen g n m i) = (b g (n + m) i)⁻¹ := by simp [equivOrientable]

/-- Image of `sigmaGen` under `PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable`. -/
@[simp, grind =] lemma equivOrientable_sigmaGen (j : Fin n) :
    equivOrientable g n m (sigmaGen g n m j) = peripheral g (n + m) (Fin.castAdd m j) := by
  simp [equivOrientable]

/-- Image of `tauGen` under `PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable`. -/
@[simp, grind =] lemma equivOrientable_tauGen (t : Fin m) :
    equivOrientable g n m (tauGen g n m t) = peripheral g (n + m) (Fin.natAdd n t) := by
  simp [equivOrientable]

/-- Image of `TauCeti.SurfaceGroup.Orientable.a` under the inverse of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable`. -/
@[simp, grind =] lemma equivOrientable_symm_a (i : Fin g) :
    (equivOrientable g n m).symm (a g (n + m) i) = (aGen g n m i)⁻¹ := Orientable.lift_a ..

/-- Image of `TauCeti.SurfaceGroup.Orientable.b` under the inverse of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable`. -/
@[simp, grind =] lemma equivOrientable_symm_b (i : Fin g) :
    (equivOrientable g n m).symm (b g (n + m) i) = (bGen g n m i)⁻¹ := Orientable.lift_b ..

/-- Image of an initial peripheral generator under the inverse of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable`. -/
@[simp, grind =] lemma equivOrientable_symm_peripheral_castAdd (j : Fin n) :
    (equivOrientable g n m).symm (peripheral g (n + m) (Fin.castAdd m j)) = sigmaGen g n m j :=
  (Orientable.lift_peripheral ..).trans (Fin.addCases_left ..)

/-- Image of a shifted interior peripheral generator under the inverse of
`PaperLib.PresentedGroup.PuncturedSurfaceGroup.equivOrientable`. -/
@[simp, grind =] lemma equivOrientable_symm_peripheral_natAdd (t : Fin m) :
    (equivOrientable g n m).symm (peripheral g (n + m) (Fin.natAdd n t)) = tauGen g n m t :=
  (Orientable.lift_peripheral ..).trans (Fin.addCases_right ..)

end EquivOrientable
end PuncturedSurfaceGroup

end PresentedGroup

end PaperLib
