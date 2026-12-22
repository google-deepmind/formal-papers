module

public import PaperLib.Combinatorics.Digraph.PathComplex.PathAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# Regular Paths, Orthogonal Decomposition, and Regular Quotient Spaces

Regular path subspaces, orthogonal decomposition, quotient spaces, canonical orthogonal sections,
and finite-set dimension formulas of Grigor'yan--Lin--Muranov--Yau path complexes over an
arbitrary vertex type `V`:

1. **Regular paths and subspaces**: `IsRegularPath`, `Complex.regular` (via `Complex.ofDigraph`
   on `{ Adj := (· ≠ ·) }`), `RegularElementaryPath`, `irregularSubmodule`, and
   `regularSubmodule`.
2. **Orthogonal decomposition and two-sided ideal structure**: complementary direct-sum identities
   `irregularSubmodule V n ⊓ regularSubmodule V n = ⊥` and
   `irregularSubmodule V n ⊔ regularSubmodule V n = ⊤`, exact orthogonal-complement
   characterizations under `pathInner`, and two-sided ideal invariance under `pathJoin`.
3. **Regular quotient spaces and canonical lifts**: `RegularPathSpace`, `regElemPath`,
   `regularProj`, `regularPathSpaceEquiv`, `regularLift`, `regularPathInner`, `regPathJoin`,
   $\mathbb{Z}$-graded `RegularPathSpaceAt` projections/lifts, and `finrank_regularPathSpace`.

## Main declarations

- `PathComplex.IsRegularPath`, `PathComplex.Complex.regular`, `PathComplex.RegularElementaryPath`,
  `PathComplex.irregularSubmodule`, `PathComplex.regularSubmodule`
- `PathComplex.irregularSubmodule_inf_regularSubmodule`,
  `PathComplex.irregularSubmodule_sup_regularSubmodule`,
  `PathComplex.pathInner_eq_zero_of_mem_irregular_of_mem_regular`,
  `PathComplex.mem_regularSubmodule_iff_forall_pathInner_irregular`,
  `PathComplex.mem_irregularSubmodule_iff_forall_pathInner_regular`
- `PathComplex.pathJoin_mem_irregularSubmodule_left`,
  `PathComplex.pathJoin_mem_irregularSubmodule_right`
- `PathComplex.RegularPathSpace`, `PathComplex.regElemPath`, `PathComplex.GradedRegularPathSpace`,
  `PathComplex.RegularPathSpaceAt`, `PathComplex.regularProj`, `PathComplex.regPathJoin`,
  `PathComplex.regularPathSpaceEquiv`, `PathComplex.regularPathSpace_linearMap_ext`,
  `PathComplex.regularLift`, `PathComplex.regularLift_regularProj_of_mem_regularSubmodule`,
  `PathComplex.sub_regularLift_regularProj_mem_irregularSubmodule`,
  `PathComplex.regularPathInner`, `PathComplex.regularPathInner_self_nonneg`,
  `PathComplex.finrank_regularPathSpace`
- `PathComplex.regularPathSpaceAtCast`, `PathComplex.regularPathSpaceAtOfNat`,
  `PathComplex.regularPathSpaceAtNegOne`, `PathComplex.regularPathSpaceAtSuccSubOne`,
  `PathComplex.regularProjAt`, `PathComplex.regularLiftAt`

## References

* Shiquan Ren, *Simplicial-like Identities for The Paths and The Regular Paths on Discrete
  Sets*, arXiv:2107.09868 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PathComplex

/-! ### Regular paths, irregular/regular subspaces, and orthogonal decomposition -/

/-- An elementary $n$-path $p : \mathrm{Fin}(n + 1) \to V$ is *regular* if consecutive vertices
are distinct: $p_i \neq p_{i + 1}$ for all $i \in \mathrm{Fin}\, n$. -/
@[expose] def IsRegularPath {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) : Prop :=
  PathHomology.ElementaryPath.IsRegular p

@[simp, grind =]
theorem isRegularPath_iff {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    IsRegularPath p ↔ ∀ i : Fin n, p i.castSucc ≠ p i.succ :=
  PathHomology.ElementaryPath.isRegular_iff

/-- Every elementary $0$-path is vacuously regular. -/
theorem isRegularPath_zero {V : Type*} (p : Fin 1 → V) : IsRegularPath p :=
  PathHomology.ElementaryPath.isRegular_zero p

/-- Decidability of `PathComplex.IsRegularPath` when $V$ has decidable equality. -/
instance instDecidablePredIsRegularPath {V : Type*} [DecidableEq V] {n : ℕ} :
    DecidablePred (IsRegularPath (V := V) (n := n)) :=
  fun p ↦ decidable_of_iff (∀ i : Fin n, p i.castSucc ≠ p i.succ) (isRegularPath_iff p).symm

/-- The regular path complex on $V$ consisting of all regular elementary $n$-paths, realized as
`Complex.ofDigraph` on the loopless complete digraph `{ Adj := fun u v ↦ u ≠ v }`. -/
@[expose] def Complex.regular (V : Type*) : Complex V :=
  Complex.ofDigraph { Adj := fun u v ↦ u ≠ v }

@[simp, grind =]
theorem Complex.mem_regular {V : Type*} {n : ℕ} (p : ElementaryPath V n) :
    p ∈ (Complex.regular V).carrier n ↔ IsRegularPath p := (isRegularPath_iff p).symm

/-- Subtype of regular elementary $n$-paths on $V$. -/
abbrev RegularElementaryPath (V : Type*) (n : ℕ) := PathHomology.RegularPath V n

/-- The irregular subspace $I_n(V) \subseteq \Lambda_n(V)$ supported on irregular $n$-paths. -/
@[expose] def irregularSubmodule (V : Type*) (n : ℕ) : Submodule ℝ (PathSpace V n) :=
  PathHomology.irregularSubmodule ℝ V n

@[simp, grind =]
theorem mem_irregularSubmodule_iff {V : Type*} {n : ℕ} (ξ : PathSpace V n) :
    ξ ∈ irregularSubmodule V n ↔ ∀ p, IsRegularPath p → ξ p = 0 :=
  PathHomology.mem_irregularSubmodule_iff

/-- In degree $0$, every elementary path is regular, so `irregularSubmodule V 0 = ⊥`. -/
@[simp, grind =]
theorem irregularSubmodule_zero_eq_bot (V : Type*) : irregularSubmodule V 0 = ⊥ :=
  PathHomology.irregularSubmodule_zero ℝ V

/-- The regular subspace $R_n(V) \subseteq \Lambda_n(V)$ supported on regular $n$-paths. -/
@[expose] def regularSubmodule (V : Type*) (n : ℕ) : Submodule ℝ (PathSpace V n) :=
  PathHomology.regularSubmodule ℝ V n

@[simp, grind =]
theorem mem_regularSubmodule_iff {V : Type*} {n : ℕ} (ξ : PathSpace V n) :
    ξ ∈ regularSubmodule V n ↔ ∀ p, ¬ IsRegularPath p → ξ p = 0 :=
  PathHomology.mem_regularSubmodule_iff

/-- An irregular elementary $n$-path spans an element of `irregularSubmodule V n`. -/
theorem elemPath_mem_irregularSubmodule_of_not {V : Type*} {n : ℕ}
    {p : Fin (n + 1) → V} (hp : ¬ IsRegularPath p) : elemPath p ∈ irregularSubmodule V n :=
  PathHomology.pathBasisElem_mem_irregularSubmodule_of_not_isRegular hp

/-- A regular elementary $n$-path spans an element of `regularSubmodule V n`. -/
theorem elemPath_mem_regularSubmodule_of {V : Type*} {n : ℕ}
    {p : Fin (n + 1) → V} (hp : IsRegularPath p) : elemPath p ∈ regularSubmodule V n :=
  PathHomology.pathBasisElem_mem_regularSubmodule_of hp

/-- Direct-sum disjointness $I_n(V) \cap R_n(V) = \{0\}$. -/
theorem irregularSubmodule_inf_regularSubmodule (V : Type*) (n : ℕ) :
    irregularSubmodule V n ⊓ regularSubmodule V n = ⊥ :=
  PathHomology.irregularSubmodule_inf_regularSubmodule ℝ V n

/-- Direct-sum spanning $I_n(V) + R_n(V) = \Lambda_n(V)$. -/
theorem irregularSubmodule_sup_regularSubmodule (V : Type*) (n : ℕ) :
    irregularSubmodule V n ⊔ regularSubmodule V n = ⊤ :=
  PathHomology.irregularSubmodule_sup_regularSubmodule ℝ V n

/-- Orthogonality $I_n(V) \perp R_n(V)$ with respect to `pathInner`. -/
theorem pathInner_eq_zero_of_mem_irregular_of_mem_regular {V : Type*} {n : ℕ}
    {ξ η : PathSpace V n}
    (hξ : ξ ∈ irregularSubmodule V n) (hη : η ∈ regularSubmodule V n) :
    pathInner V n ξ η = 0 :=
  PathHomology.pathStdPairing_eq_zero_of_mem_irregular_of_mem_regular hξ hη

/-- Exact orthogonal-complement characterization $R_n(V) = I_n(V)^\perp$. -/
theorem mem_regularSubmodule_iff_forall_pathInner_irregular {V : Type*} {n : ℕ}
    (η : PathSpace V n) :
    η ∈ regularSubmodule V n ↔ ∀ ξ ∈ irregularSubmodule V n, pathInner V n ξ η = 0 :=
  PathHomology.mem_regularSubmodule_iff_forall_pathStdPairing_irregular η

/-- Exact orthogonal-complement characterization $I_n(V) = R_n(V)^\perp$. -/
theorem mem_irregularSubmodule_iff_forall_pathInner_regular {V : Type*} {n : ℕ}
    (ξ : PathSpace V n) :
    ξ ∈ irregularSubmodule V n ↔ ∀ η ∈ regularSubmodule V n, pathInner V n ξ η = 0 :=
  PathHomology.mem_irregularSubmodule_iff_forall_pathStdPairing_regular ξ

/-- Left two-sided ideal property of $I_*(V)$ under `pathJoin`. -/
theorem pathJoin_mem_irregularSubmodule_left {V : Type*} {n m : ℕ}
    {ξ : PathSpace V n} (hξ : ξ ∈ irregularSubmodule V n) (η : PathSpace V m) :
    pathJoin ξ η ∈ irregularSubmodule V (n + m + 1) :=
  PathHomology.pathJoin_mem_irregularSubmodule_left hξ η

/-- Right two-sided ideal property of $I_*(V)$ under `pathJoin`. -/
theorem pathJoin_mem_irregularSubmodule_right {V : Type*} {n m : ℕ}
    (ξ : PathSpace V n) {η : PathSpace V m} (hη : η ∈ irregularSubmodule V m) :
    pathJoin ξ η ∈ irregularSubmodule V (n + m + 1) :=
  PathHomology.pathJoin_mem_irregularSubmodule_right ξ hη

/-! ### Regular quotient spaces, canonical lifts, and dimension formula -/

/-- The regular $n$-path quotient space $\mathcal{R}_n(V) = \Lambda_n(V) / I_n(V)$. -/
abbrev RegularPathSpace (V : Type*) (n : ℕ) := PathSpace V n ⧸ irregularSubmodule V n

/-- The canonical image $[e_p] \in \mathcal{R}_n(V)$ of a regular elementary $n$-path $p$. -/
@[expose] noncomputable def regElemPath {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    RegularPathSpace V n := Submodule.Quotient.mk (elemPath p.val)

theorem regElemPath_def {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    regElemPath p = Submodule.Quotient.mk (elemPath p.val) := rfl

/-- The direct-sum graded regular path space $\mathcal{R}_*(V) = \bigoplus_{n \in \mathbb{N}}
\mathcal{R}_n(V)$. -/
abbrev GradedRegularPathSpace (V : Type*) := DirectSum ℕ (fun n ↦ RegularPathSpace V n)

/-- The $\mathbb{Z}$-indexed family of augmented regular path spaces $\mathcal{R}_k(V)$, equal to
$\mathcal{R}_n(V)$ for $k = n \ge 0$, $\Lambda_{-1}(V)$ for $k = -1$, and $\{0\}$ for $k \le -2$. -/
@[expose] def RegularPathSpaceAt (V : Type*) : ℤ → Type _
  | Int.ofNat n => RegularPathSpace V n
  | Int.negSucc 0 => EmptyPathSpace V
  | Int.negSucc (_ + 1) => PUnit

/-- Additive commutative group structure on `RegularPathSpaceAt V k` for $k \in \mathbb{Z}$. -/
noncomputable instance instAddCommGroupRegularPathSpaceAt (V : Type*) (k : ℤ) :
    AddCommGroup (RegularPathSpaceAt V k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (AddCommGroup (RegularPathSpace V _))
  | Int.negSucc 0 => inferInstanceAs (AddCommGroup (EmptyPathSpace V))
  | Int.negSucc (_ + 1) => inferInstanceAs (AddCommGroup PUnit)

/-- Real vector space structure on `RegularPathSpaceAt V k` for every $k \in \mathbb{Z}$. -/
noncomputable instance instModuleRegularPathSpaceAt (V : Type*) (k : ℤ) :
    Module ℝ (RegularPathSpaceAt V k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (Module ℝ (RegularPathSpace V _))
  | Int.negSucc 0 => inferInstanceAs (Module ℝ (EmptyPathSpace V))
  | Int.negSucc (_ + 1) => inferInstanceAs (Module ℝ PUnit)

/-- Canonical quotient projection $\Lambda_n(V) \twoheadrightarrow \mathcal{R}_n(V)$. -/
@[expose] noncomputable def regularProj (V : Type*) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] RegularPathSpace V n :=
  Submodule.mkQ (irregularSubmodule V n)

theorem regularProj_def (V : Type*) (n : ℕ) :
    regularProj V n = Submodule.mkQ (irregularSubmodule V n) := rfl

@[grind =]
theorem regularProj_elemPath_of_isRegularPath {V : Type*} {n : ℕ}
    {p : Fin (n + 1) → V} (hp : IsRegularPath p) :
    regularProj V n (elemPath p) = regElemPath ⟨p, hp⟩ := rfl

@[grind =]
theorem regularProj_elemPath_of_not_isRegularPath {V : Type*} {n : ℕ}
    {p : Fin (n + 1) → V} (hp : ¬ IsRegularPath p) : regularProj V n (elemPath p) = 0 :=
  (Submodule.Quotient.mk_eq_zero (irregularSubmodule V n)).mpr
    (elemPath_mem_irregularSubmodule_of_not hp)

theorem regularProj_eq_zero_iff {V : Type*} {n : ℕ} (ξ : PathSpace V n) :
    regularProj V n ξ = 0 ↔ ξ ∈ irregularSubmodule V n :=
  Submodule.Quotient.mk_eq_zero (irregularSubmodule V n)

/-- Linear restriction map from $\Lambda_n(V)$ to finitely supported functions on regular
elementary $n$-paths. -/
@[expose] protected noncomputable def restrictToRegularLinear (V : Type*) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] (RegularElementaryPath V n →₀ ℝ) :=
  PathHomology.toRegularPathSpace ℝ V n

/-- Canonical subtype embedding of regular elementary $n$-paths into all elementary $n$-paths. -/
@[expose] protected def regularSubtypeEmb (V : Type*) (n : ℕ) :
    RegularElementaryPath V n ↪ (Fin (n + 1) → V) := ⟨Subtype.val, Subtype.val_injective⟩

/-- Linear extension map embedding finitely supported functions on regular elementary $n$-paths
into $\Lambda_n(V)$. -/
@[expose] protected noncomputable def extendFromRegularLinear (V : Type*) (n : ℕ) :
    (RegularElementaryPath V n →₀ ℝ) →ₗ[ℝ] PathSpace V n :=
  PathHomology.ofRegularPathSpace ℝ V n

/-- Canonical $\mathbb{R}$-linear isomorphism between $\mathcal{R}_n(V)$ and the free
$\mathbb{R}$-vector space on `RegularElementaryPath V n`. -/
@[expose] noncomputable def regularPathSpaceEquiv (V : Type*) (n : ℕ) :
    RegularPathSpace V n ≃ₗ[ℝ] (RegularElementaryPath V n →₀ ℝ) :=
  PathHomology.quotientIrregularEquiv ℝ V n

@[simp, grind =]
theorem regularPathSpaceEquiv_regElemPath {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    regularPathSpaceEquiv V n (regElemPath p) = Finsupp.single p 1 := by
  change PathHomology.quotientIrregularEquiv ℝ V n
      (Submodule.Quotient.mk (PathHomology.pathBasisElem ℝ p.val)) = Finsupp.single p 1
  classical
  rw [PathHomology.quotientIrregularEquiv_mk, PathHomology.toRegularPathSpace_pathBasisElem]
  simp [p.property, PathHomology.regBasisElem_def]

@[simp, grind =]
theorem regularPathSpaceEquiv_symm_single {V : Type*} {n : ℕ}
    (p : RegularElementaryPath V n) (r : ℝ) :
    (regularPathSpaceEquiv V n).symm (Finsupp.single p r) = r • regElemPath p :=
  (regularPathSpaceEquiv V n).injective (by simp)

/-- Induced $\mathbb{R}$-bilinear join product on regular quotient spaces
$\mathcal{R}_n(V) \otimes_{\mathbb{R}} \mathcal{R}_m(V) \to \mathcal{R}_{n + m + 1}(V)$. -/
@[expose] noncomputable def regPathJoin (V : Type*) (n m : ℕ) :
    RegularPathSpace V n →ₗ[ℝ]
      RegularPathSpace V m →ₗ[ℝ] RegularPathSpace V (n + m + 1) where
  toFun x := (regularPathSpaceEquiv V (n + m + 1)).symm.toLinearMap.comp
    ((PathHomology.regPathJoin ℝ V n m (regularPathSpaceEquiv V n x)).comp
      (regularPathSpaceEquiv V m).toLinearMap)
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [map_add]
  map_smul' r x := LinearMap.ext fun y ↦ by simp [map_smul]

@[simp, grind =]
theorem regPathJoin_regularProj (V : Type*) (n m : ℕ) (ξ : PathSpace V n) (η : PathSpace V m) :
    regPathJoin V n m (regularProj V n ξ) (regularProj V m η) =
      regularProj V (n + m + 1) (pathJoin ξ η) := by
  change (PathHomology.quotientIrregularEquiv ℝ V (n + m + 1)).symm
      (PathHomology.regPathJoin ℝ V n m
        (PathHomology.quotientIrregularEquiv ℝ V n (Submodule.Quotient.mk ξ))
        (PathHomology.quotientIrregularEquiv ℝ V m (Submodule.Quotient.mk η))) =
    Submodule.Quotient.mk (pathJoin ξ η)
  rw [← (PathHomology.quotientIrregularEquiv ℝ V (n + m + 1)).symm_apply_apply
      (Submodule.Quotient.mk (pathJoin ξ η)),
    PathHomology.quotientIrregularEquiv_mk, PathHomology.quotientIrregularEquiv_mk,
    PathHomology.quotientIrregularEquiv_mk, PathHomology.regPathJoin_toRegularPathSpace]
  rfl

/-- Two $\mathbb{R}$-linear maps out of `RegularPathSpace V n` are equal if they agree on all
regular elementary basis paths `regElemPath p`. -/
theorem regularPathSpace_linearMap_ext {V : Type*} {n : ℕ} {M : Type*}
    [AddCommMonoid M] [Module ℝ M] {φ ψ : RegularPathSpace V n →ₗ[ℝ] M}
    (h : ∀ p : RegularElementaryPath V n, φ (regElemPath p) = ψ (regElemPath p)) : φ = ψ := by
  have hcomp : φ.comp (regularPathSpaceEquiv V n).symm.toLinearMap =
      ψ.comp (regularPathSpaceEquiv V n).symm.toLinearMap :=
    Finsupp.lhom_ext' fun p ↦ LinearMap.ext fun r ↦ by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        Finsupp.lsingle_apply, regularPathSpaceEquiv_symm_single, map_smul, h p]
  ext x; simpa using DFunLike.congr_fun hcomp (regularPathSpaceEquiv V n x)

/-- Canonical section $\mathcal{R}_n(V) \hookrightarrow \Lambda_n(V)$ sending $[e_p] \mapsto e_p$
and landing in `regularSubmodule V n`. -/
@[expose] noncomputable def regularLift (V : Type*) (n : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] PathSpace V n :=
  (PathHomology.ofRegularPathSpace ℝ V n).comp (regularPathSpaceEquiv V n).toLinearMap

@[simp, grind =]
theorem regularLift_regElemPath {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    regularLift V n (regElemPath p) = elemPath p.val := by
  rw [regularLift, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    regularPathSpaceEquiv_regElemPath, ← PathHomology.regBasisElem_def]
  exact PathHomology.ofRegularPathSpace_regBasisElem (R := ℝ) p

/-- Every element in the image of `regularLift V n` lies in `regularSubmodule V n`. -/
theorem regularLift_mem_regularSubmodule {V : Type*} {n : ℕ} (x : RegularPathSpace V n) :
    regularLift V n x ∈ regularSubmodule V n :=
  PathHomology.ofRegularPathSpace_mem_regularSubmodule (regularPathSpaceEquiv V n x)

/-- `regularLift V n` is a right inverse section to `regularProj V n`. -/
theorem regularProj_comp_regularLift (V : Type*) (n : ℕ) :
    regularProj V n ∘ₗ regularLift V n = LinearMap.id :=
  LinearMap.ext fun x ↦ by
    change Submodule.Quotient.mk (p := PathHomology.irregularSubmodule ℝ V n)
      (PathHomology.ofRegularPathSpace ℝ V n
        (PathHomology.quotientIrregularEquiv ℝ V n x)) = x
    rw [← PathHomology.quotientIrregularEquiv_symm_apply]
    exact (PathHomology.quotientIrregularEquiv ℝ V n).symm_apply_apply x

@[simp, grind =]
theorem regularProj_regularLift (V : Type*) (n : ℕ) (x : RegularPathSpace V n) :
    regularProj V n (regularLift V n x) = x :=
  DFunLike.congr_fun (regularProj_comp_regularLift V n) x

/-- The canonical lift `regularLift V n` is injective. -/
theorem regularLift_injective (V : Type*) (n : ℕ) : Function.Injective (regularLift V n) :=
  Function.LeftInverse.injective (regularProj_regularLift V n)

theorem regElemPath_ne_zero {V : Type*} {n : ℕ} (p : RegularElementaryPath V n) :
    regElemPath p ≠ 0 := fun h ↦ by
  have h1 := congrArg (regularLift V n) h
  rw [regularLift_regElemPath, map_zero] at h1
  exact elemPath_ne_zero p.val h1

@[simp]
theorem regElemPath_inj {V : Type*} {n : ℕ} {p q : RegularElementaryPath V n} :
    regElemPath p = regElemPath q ↔ p = q := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have h1 := congrArg (regularLift V n) h
  rw [regularLift_regElemPath, regularLift_regElemPath, elemPath_inj] at h1
  exact Subtype.ext h1

/-- For any $\xi \in \Lambda_n(V)$, $\xi - \sigma_n(\pi_n(\xi)) \in I_n(V)$. -/
theorem sub_regularLift_regularProj_mem_irregularSubmodule {V : Type*} {n : ℕ}
    (ξ : PathSpace V n) :
    ξ - regularLift V n (regularProj V n ξ) ∈ irregularSubmodule V n := by
  rw [← regularProj_eq_zero_iff, map_sub, regularProj_regularLift, sub_self]

/-- On `regularSubmodule V n`, `regularLift V n ∘ regularProj V n` is the identity. -/
theorem regularLift_regularProj_of_mem_regularSubmodule {V : Type*} {n : ℕ}
    {ξ : PathSpace V n} (hξ : ξ ∈ regularSubmodule V n) :
    regularLift V n (regularProj V n ξ) = ξ := by
  change PathHomology.ofRegularPathSpace ℝ V n
    (PathHomology.quotientIrregularEquiv ℝ V n
      (Submodule.Quotient.mk (p := PathHomology.irregularSubmodule ℝ V n) ξ)) = ξ
  rw [PathHomology.quotientIrregularEquiv_mk]
  exact PathHomology.ofRegularPathSpace_toRegularPathSpace_of_mem_regularSubmodule hξ

/-- Canonical inner product on $\mathcal{R}_n(V)$ transferred from $\Lambda_n(V)$ via
`regularLift V n`. -/
@[expose] noncomputable def regularPathInner (V : Type*) (n : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] RegularPathSpace V n →ₗ[ℝ] ℝ :=
  LinearMap.compl₁₂ (PathHomology.regPathInner V n)
    (regularPathSpaceEquiv V n).toLinearMap (regularPathSpaceEquiv V n).toLinearMap

theorem regularPathInner_def (V : Type*) (n : ℕ) (x y : RegularPathSpace V n) :
    regularPathInner V n x y = pathInner V n (regularLift V n x) (regularLift V n y) := rfl

@[simp, grind =]
theorem regularPathInner_regElemPath {V : Type*} {n : ℕ}
    (p q : RegularElementaryPath V n) [Decidable (p = q)] :
    regularPathInner V n (regElemPath p) (regElemPath q) = if p = q then 1 else 0 := by
  rw [regularPathInner_def, regularLift_regElemPath, regularLift_regElemPath]
  classical
  rw [pathInner_elemPath]; simp [Subtype.ext_iff]

/-- Symmetry of `regularPathInner` on $\mathcal{R}_n(V)$. -/
theorem regularPathInner_symm {V : Type*} {n : ℕ} (x y : RegularPathSpace V n) :
    regularPathInner V n x y = regularPathInner V n y x := pathInner_symm _ _

/-- Nonnegativity $\langle x, x \rangle_{\mathcal{R}_n(V)} \ge 0$ of `regularPathInner`. -/
theorem regularPathInner_self_nonneg {V : Type*} {n : ℕ} (x : RegularPathSpace V n) :
    0 ≤ regularPathInner V n x x :=
  pathInner_self_nonneg (regularLift V n x)

/-- Positive definiteness $\langle x, x \rangle_{\mathcal{R}_n(V)} = 0 \iff x = 0$ of
`regularPathInner`. -/
theorem regularPathInner_self_eq_zero_iff {V : Type*} {n : ℕ} (x : RegularPathSpace V n) :
    regularPathInner V n x x = 0 ↔ x = 0 := by
  rw [regularPathInner_def, pathInner_self_eq_zero_iff]
  exact ⟨fun h ↦ regularLift_injective V n (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

/-! ### $\mathbb{Z}$-graded casts, projections, lifts, and finite-set dimensions -/

/-- Canonical $\mathbb{R}$-linear equivalence
`RegularPathSpaceAt V i ≃ₗ[ℝ] RegularPathSpaceAt V j` for $i = j$. -/
@[expose] noncomputable def regularPathSpaceAtCast {V : Type*} {i j : ℤ} (h : i = j) :
    RegularPathSpaceAt V i ≃ₗ[ℝ] RegularPathSpaceAt V j where
  toFun x := h ▸ x
  invFun x := h.symm ▸ x
  left_inv x := by subst h; rfl
  right_inv x := by subst h; rfl
  map_add' x y := by subst h; rfl
  map_smul' r x := by subst h; rfl

theorem regularPathSpaceAtCast_def {V : Type*} {i j : ℤ} (h : i = j)
    (x : RegularPathSpaceAt V i) : regularPathSpaceAtCast h x = h ▸ x := rfl

@[simp, grind =]
theorem regularPathSpaceAtCast_rfl {V : Type*} {i : ℤ} (x : RegularPathSpaceAt V i) :
    regularPathSpaceAtCast (rfl : i = i) x = x := rfl

/-- Canonical $\mathbb{R}$-linear equivalence
`RegularPathSpace V m ≃ₗ[ℝ] RegularPathSpaceAt V (Int.ofNat m)`. -/
@[expose] noncomputable def regularPathSpaceAtOfNat (V : Type*) (m : ℕ) :
    RegularPathSpace V m ≃ₗ[ℝ] RegularPathSpaceAt V (Int.ofNat m) :=
  LinearEquiv.refl ℝ (RegularPathSpace V m)

theorem regularPathSpaceAtOfNat_def (V : Type*) (m : ℕ) (x : RegularPathSpace V m) :
    regularPathSpaceAtOfNat V m x = x := rfl

/-- Canonical $\mathbb{R}$-linear equivalence
`EmptyPathSpace V ≃ₗ[ℝ] RegularPathSpaceAt V (Int.negSucc 0)`. -/
@[expose] noncomputable def regularPathSpaceAtNegOne (V : Type*) :
    EmptyPathSpace V ≃ₗ[ℝ] RegularPathSpaceAt V (Int.negSucc 0) :=
  LinearEquiv.refl ℝ (EmptyPathSpace V)

theorem regularPathSpaceAtNegOne_def (V : Type*) (x : EmptyPathSpace V) :
    regularPathSpaceAtNegOne V x = x := rfl

/-- Canonical $\mathbb{R}$-linear equivalence
`RegularPathSpace V m ≃ₗ[ℝ] RegularPathSpaceAt V (((m + 1 : ℕ) : ℤ) - 1)`. -/
@[expose] noncomputable def regularPathSpaceAtSuccSubOne (V : Type*) (m : ℕ) :
    RegularPathSpace V m ≃ₗ[ℝ] RegularPathSpaceAt V (((m + 1 : ℕ) : ℤ) - 1) :=
  (regularPathSpaceAtOfNat V m).trans
    (regularPathSpaceAtCast (by rw [Int.ofNat_eq_natCast]; omega :
      Int.ofNat m = ((m + 1 : ℕ) : ℤ) - 1))

@[grind =]
theorem regularPathSpaceAtSuccSubOne_symm_self (V : Type*) (m : ℕ) (x : RegularPathSpace V m) :
    (regularPathSpaceAtSuccSubOne V m).symm (regularPathSpaceAtSuccSubOne V m x) = x :=
  (regularPathSpaceAtSuccSubOne V m).left_inv x

@[grind =]
theorem regularPathSpaceAtSuccSubOne_self_symm (V : Type*) (m : ℕ)
    (y : RegularPathSpaceAt V (((m + 1 : ℕ) : ℤ) - 1)) :
    regularPathSpaceAtSuccSubOne V m ((regularPathSpaceAtSuccSubOne V m).symm y) = y :=
  (regularPathSpaceAtSuccSubOne V m).right_inv y

/-- Graded quotient projection `PathSpaceAt V k →ₗ[ℝ] RegularPathSpaceAt V k`
for $k \in \mathbb{Z}$. -/
@[expose] noncomputable def regularProjAt (V : Type*) :
    ∀ k : ℤ, PathSpaceAt V k →ₗ[ℝ] RegularPathSpaceAt V k
  | Int.ofNat n => regularProj V n
  | Int.negSucc 0 => LinearMap.id
  | Int.negSucc (_ + 1) => LinearMap.id

@[simp, grind =]
theorem regularProjAt_ofNat (V : Type*) (n : ℕ) :
    regularProjAt V (n : ℤ) = regularProj V n := rfl

@[simp, grind =]
theorem regularProjAt_negOne (V : Type*) : regularProjAt V (Int.negSucc 0) = LinearMap.id := rfl

@[simp, grind =]
theorem regularProjAt_negSucc_succ (V : Type*) (k : ℕ) :
    regularProjAt V (Int.negSucc (k + 1)) = LinearMap.id := rfl

/-- Graded canonical lift `RegularPathSpaceAt V k →ₗ[ℝ] PathSpaceAt V k`
for $k \in \mathbb{Z}$. -/
@[expose] noncomputable def regularLiftAt (V : Type*) :
    ∀ k : ℤ, RegularPathSpaceAt V k →ₗ[ℝ] PathSpaceAt V k
  | Int.ofNat n => regularLift V n
  | Int.negSucc 0 => LinearMap.id
  | Int.negSucc (_ + 1) => LinearMap.id

@[simp, grind =]
theorem regularLiftAt_ofNat (V : Type*) (n : ℕ) :
    regularLiftAt V (n : ℤ) = regularLift V n := rfl

@[simp, grind =]
theorem regularLiftAt_negOne (V : Type*) : regularLiftAt V (Int.negSucc 0) = LinearMap.id := rfl

@[simp, grind =]
theorem regularLiftAt_negSucc_succ (V : Type*) (k : ℕ) :
    regularLiftAt V (Int.negSucc (k + 1)) = LinearMap.id := rfl

@[simp, grind =]
theorem regularProjAt_regularLiftAt (V : Type*) (k : ℤ) (x : RegularPathSpaceAt V k) :
    regularProjAt V k (regularLiftAt V k x) = x := by
  rcases k with n | (_ | k)
  · exact regularProj_regularLift V n x
  · rfl
  · rfl

@[simp, grind =]
theorem regularProjAt_pathSpaceAtCast {V : Type*} {i j : ℤ} (h : i = j) (x : PathSpaceAt V i) :
    regularProjAt V j (pathSpaceAtCast h x) = regularPathSpaceAtCast h (regularProjAt V i x) := by
  subst h; rfl

@[simp, grind =]
theorem regularLiftAt_regularPathSpaceAtCast {V : Type*} {i j : ℤ} (h : i = j)
    (x : RegularPathSpaceAt V i) :
    regularLiftAt V j (regularPathSpaceAtCast h x) = pathSpaceAtCast h (regularLiftAt V i x) := by
  subst h; rfl

@[grind =]
theorem regularProjAt_pathSpaceAtSuccSubOne (V : Type*) (m : ℕ) (ξ : PathSpace V m) :
    regularProjAt V (((m + 1 : ℕ) : ℤ) - 1) (pathSpaceAtSuccSubOne V m ξ) =
      regularPathSpaceAtSuccSubOne V m (regularProj V m ξ) := by
  simp only [pathSpaceAtSuccSubOne_def, regularPathSpaceAtSuccSubOne, LinearEquiv.trans_apply,
    regularProjAt_pathSpaceAtCast]
  rfl

@[grind =]
theorem regularLiftAt_regularPathSpaceAtSuccSubOne (V : Type*) (m : ℕ)
    (x : RegularPathSpace V m) :
    regularLiftAt V (((m + 1 : ℕ) : ℤ) - 1) (regularPathSpaceAtSuccSubOne V m x) =
      pathSpaceAtSuccSubOne V m (regularLift V m x) := by
  simp only [pathSpaceAtSuccSubOne_def, regularPathSpaceAtSuccSubOne, LinearEquiv.trans_apply,
    regularLiftAt_regularPathSpaceAtCast]
  rfl

/-- When $V$ is finite, the dimension of $\mathcal{R}_n(V)$ over $\mathbb{R}$ equals
$|V|(|V| - 1)^n$. -/
theorem finrank_regularPathSpace (V : Type*) [Fintype V] (n : ℕ) :
    Module.finrank ℝ (RegularPathSpace V n) = Fintype.card V * (Fintype.card V - 1) ^ n :=
  (regularPathSpaceEquiv V n).finrank_eq.trans (PathHomology.finrank_regularPathSpace ℝ V n)

/-! ### Separating and non-vacuity witnesses on `Fin 3` -/

/-- Separating witness: the irregular $1$-path subspace $I_1(\mathrm{Fin}\, 3)$ is nonzero. -/
theorem irregularSubmodule_fin_three_one_ne_bot : irregularSubmodule (Fin 3) 1 ≠ ⊥ := by
  intro hbot
  have hmem : elemPath (![0, 0] : ElementaryPath (Fin 3) 1) ∈ irregularSubmodule (Fin 3) 1 :=
    elemPath_mem_irregularSubmodule_of_not fun hreg ↦
      absurd ((isRegularPath_iff _).mp hreg 0) (by decide)
  rw [hbot, Submodule.mem_bot] at hmem; exact elemPath_ne_zero _ hmem

/-- Separating witness: the regular $1$-path subspace $R_1(\mathrm{Fin}\, 3)$ is nonzero. -/
theorem regularSubmodule_fin_three_one_ne_bot : regularSubmodule (Fin 3) 1 ≠ ⊥ := by
  intro hbot
  have hmem : elemPath (![0, 1] : ElementaryPath (Fin 3) 1) ∈ regularSubmodule (Fin 3) 1 :=
    elemPath_mem_regularSubmodule_of ((isRegularPath_iff _).mpr fun i ↦ by fin_cases i; decide)
  rw [hbot, Submodule.mem_bot] at hmem; exact elemPath_ne_zero _ hmem

/-- Separating witness: $R_1(\mathrm{Fin}\, 3)$ is a proper subspace of
$\Lambda_1(\mathrm{Fin}\, 3)$. -/
theorem regularSubmodule_fin_three_one_ne_top : regularSubmodule (Fin 3) 1 ≠ ⊤ := by
  intro htop
  have hmem : elemPath (![0, 0] : ElementaryPath (Fin 3) 1) ∈ regularSubmodule (Fin 3) 1 :=
    htop ▸ Submodule.mem_top
  have hirreg : ¬ IsRegularPath (![0, 0] : ElementaryPath (Fin 3) 1) :=
    fun hreg ↦ absurd ((isRegularPath_iff _).mp hreg 0) (by decide)
  have hzero := (mem_regularSubmodule_iff _).mp hmem _ hirreg
  rw [elemPath_apply_self] at hzero; exact one_ne_zero hzero

/-- Non-vacuity witness: the regular quotient space $\mathcal{R}_1(\mathrm{Fin}\, 3)$ is
nontrivial. -/
theorem nontrivial_regularPathSpace_fin_three_one : Nontrivial (RegularPathSpace (Fin 3) 1) :=
  ⟨⟨regElemPath ⟨![0, 1], PathHomology.ElementaryPath.isRegular_iff.mpr fun i ↦ by
    fin_cases i; decide⟩, 0, regElemPath_ne_zero _⟩⟩

/-- Dimension witness: $\dim_{\mathbb{R}} \mathcal{R}_1(\mathrm{Fin}\, 3) = 6$. -/
theorem finrank_regularPathSpace_fin_three_one :
    Module.finrank ℝ (RegularPathSpace (Fin 3) 1) = 6 := by
  rw [finrank_regularPathSpace, Fintype.card_fin]; norm_num

end PathComplex
