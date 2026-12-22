module

public import PaperLib.Combinatorics.Digraph.PathHomology
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Finsupp.LSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Elementary Paths, Digraph Path Complexes, and Graded Path Algebras

Algebraic and inner-product foundations of Grigor'yan--Lin--Muranov--Yau path complexes and
Dimakis--Müller-Hoissen discrete path algebras over an arbitrary vertex type `V`: digraph path
complexes over `Digraph V`, real $n$-path spaces and $\mathbb{Z}$-graded augmentation, the
associative graded path join algebra, and the canonical Euclidean path inner product.

## Main declarations

- `PathComplex.ElementaryPath`, `PathComplex.Complex`, `PathComplex.Complex.universal`,
  `PathComplex.Complex.ofDigraph`, `PathComplex.Complex.ofDigraph_mono`,
  `PathComplex.Complex.ofDigraph_top`
- `PathComplex.PathSpace`, `PathComplex.EmptyPathSpace`, `PathComplex.PathSpaceAt`,
  `PathComplex.pathSpaceAtCast`, `PathComplex.pathSpaceAtOfNat`, `PathComplex.pathSpaceAtNegOne`,
  `PathComplex.pathSpaceAtSuccSubOne`
- `PathComplex.emptyPath`, `PathComplex.emptyPathEquiv`, `PathComplex.finrank_emptyPathSpace`,
  `PathComplex.emptyPathSpace_linearMap_ext`, `PathComplex.elemPath`,
  `PathComplex.single_eq_smul_elemPath`, `PathComplex.llift_elemPath`,
  `PathComplex.pathSpace_linearMap_ext`, `PathComplex.finrank_pathSpace`
- `PathComplex.appendPath`, `PathComplex.appendPath_assoc`, `PathComplex.appendPath_injective`,
  `PathComplex.pathSpaceCast`, `PathComplex.pathJoin`, `PathComplex.pathJoin_assoc`,
  `PathComplex.pathJoinAt`, `PathComplex.pathJoinAt_emptyPath_left`,
  `PathComplex.pathJoinAt_emptyPath_right`, `PathComplex.GradedPathSpace`,
  `PathComplex.gradedPathOf`, `PathComplex.gradedPathToModule`,
  `PathComplex.gradedPathSpace_linearMap_ext`, `PathComplex.gradedPathJoin_of`,
  `PathComplex.gradedPathJoin_assoc`
- `PathComplex.pathInner`, `PathComplex.pathInner_elemPath`, `PathComplex.pathInner_symm`,
  `PathComplex.pathInner_self_nonneg`, `PathComplex.pathInner_self_eq_zero_iff`,
  `PathComplex.pathInner_elemPath_prod`, `PathComplex.pathInner_pathJoin`

## References

* Shiquan Ren, *Simplicial-like Identities for The Paths and The Regular Paths on Discrete
  Sets*, arXiv:2107.09868 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PathComplex

/-! ### Elementary paths, digraph path complexes, and $n$-path spaces -/

/-- An elementary $n$-path on $V$ is an $(n + 1)$-tuple $\mathrm{Fin}(n + 1) \to V$. -/
abbrev ElementaryPath (V : Type*) (n : ℕ) := PathHomology.ElementaryPath V n

/-- A path complex on $V$ is a graded collection of elementary $n$-paths closed under deleting
the first or last vertex. -/
@[ext]
structure Complex (V : Type*) where
  /-- The set of allowed elementary $n$-paths in each nonnegative degree $n \in \mathbb{N}$. -/
  carrier : ∀ n : ℕ, Set (ElementaryPath V n)
  /-- Closure under truncating the final vertex $v_0 \cdots v_{n+1} \mapsto v_0 \cdots v_n$. -/
  front_mem : ∀ {n : ℕ} {p : ElementaryPath V (n + 1)},
    p ∈ carrier (n + 1) → (fun i : Fin (n + 1) ↦ p i.castSucc) ∈ carrier n
  /-- Closure under truncating the initial vertex
  $v_0 \cdots v_{n+1} \mapsto v_1 \cdots v_{n+1}$. -/
  back_mem : ∀ {n : ℕ} {p : ElementaryPath V (n + 1)},
    p ∈ carrier (n + 1) → (fun i : Fin (n + 1) ↦ p i.succ) ∈ carrier n

/-- The universal path complex on $V$ containing all elementary $n$-paths in every degree. -/
@[expose] def Complex.universal (V : Type*) : Complex V where
  carrier _ := Set.univ
  front_mem _ := Set.mem_univ _
  back_mem _ := Set.mem_univ _

@[simp]
theorem Complex.mem_universal {V : Type*} {n : ℕ} (p : ElementaryPath V n) :
    p ∈ (Complex.universal V).carrier n := Set.mem_univ p

/-- The path complex of a directed graph `D : Digraph V`, whose allowed $n$-paths are all directed
walks of length $n$ in `D`. -/
@[expose] def Complex.ofDigraph {V : Type*} (D : Digraph V) : Complex V where
  carrier n := {p : ElementaryPath V n | ∀ i : Fin n, D.Adj (p i.castSucc) (p i.succ)}
  front_mem {_} {p} hp i := by
    dsimp only
    have hsucc : (i.castSucc).succ = (i.succ).castSucc := Fin.ext rfl
    rw [← hsucc]; exact hp i.castSucc
  back_mem {_} {p} hp i := by
    dsimp only
    have hcast : (i.castSucc).succ = (i.succ).castSucc := Fin.ext rfl
    rw [hcast]; exact hp i.succ

@[simp, grind =]
theorem Complex.mem_ofDigraph {V : Type*} (D : Digraph V) {n : ℕ} (p : ElementaryPath V n) :
    p ∈ (Complex.ofDigraph D).carrier n ↔
      ∀ i : Fin n, D.Adj (p i.castSucc) (p i.succ) := Iff.rfl

/-- Subgraph inclusion `D₁ ≤ D₂` induces degreewise inclusion of digraph path complexes. -/
theorem Complex.ofDigraph_mono {V : Type*} {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (n : ℕ) :
    (Complex.ofDigraph D₁).carrier n ⊆ (Complex.ofDigraph D₂).carrier n :=
  fun _ hp i ↦ h (hp i)

/-- The path complex of the complete digraph `⊤ : Digraph V` equals `Complex.universal V`. -/
@[simp, grind =]
theorem Complex.ofDigraph_top (V : Type*) :
    Complex.ofDigraph (⊤ : Digraph V) = Complex.universal V := by ext n p; simp [Digraph.top_adj]

/-- The space $\Lambda_n(V)$ of formal $\mathbb{R}$-linear combinations of elementary $n$-paths. -/
abbrev PathSpace (V : Type*) (n : ℕ) := PathHomology.PathSpace ℝ V n

/-- The space $\Lambda_{-1}(V)$ of formal $\mathbb{R}$-linear combinations of the empty path. -/
abbrev EmptyPathSpace (V : Type*) := (Fin 0 → V) →₀ ℝ

/-- The $\mathbb{Z}$-indexed family of augmented path spaces $\Lambda_k(V)$, equal to
$\Lambda_n(V)$ for $k = n \ge 0$, $\Lambda_{-1}(V)$ for $k = -1$, and $\{0\}$ for $k \le -2$. -/
@[expose] def PathSpaceAt (V : Type*) : ℤ → Type _
  | Int.ofNat n => PathSpace V n
  | Int.negSucc 0 => EmptyPathSpace V
  | Int.negSucc (_ + 1) => PUnit

/-- Additive commutative group structure on `PathSpaceAt V k` for every $k \in \mathbb{Z}$. -/
noncomputable instance instAddCommGroupPathSpaceAt (V : Type*) (k : ℤ) :
    AddCommGroup (PathSpaceAt V k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (AddCommGroup (PathSpace V _))
  | Int.negSucc 0 => inferInstanceAs (AddCommGroup (EmptyPathSpace V))
  | Int.negSucc (_ + 1) => inferInstanceAs (AddCommGroup PUnit)

/-- Real vector space structure on `PathSpaceAt V k` for every $k \in \mathbb{Z}$. -/
noncomputable instance instModulePathSpaceAt (V : Type*) (k : ℤ) : Module ℝ (PathSpaceAt V k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (Module ℝ (PathSpace V _))
  | Int.negSucc 0 => inferInstanceAs (Module ℝ (EmptyPathSpace V))
  | Int.negSucc (_ + 1) => inferInstanceAs (Module ℝ PUnit)

/-- Canonical $\mathbb{R}$-linear equivalence `PathSpaceAt V i ≃ₗ[ℝ] PathSpaceAt V j`
for $i = j$. -/
@[expose] noncomputable def pathSpaceAtCast {V : Type*} {i j : ℤ} (h : i = j) :
    PathSpaceAt V i ≃ₗ[ℝ] PathSpaceAt V j where
  toFun x := h ▸ x
  invFun x := h.symm ▸ x
  left_inv x := by subst h; rfl
  right_inv x := by subst h; rfl
  map_add' x y := by subst h; rfl
  map_smul' r x := by subst h; rfl

theorem pathSpaceAtCast_def {V : Type*} {i j : ℤ} (h : i = j) (x : PathSpaceAt V i) :
    pathSpaceAtCast h x = h ▸ x := rfl

@[simp, grind =] theorem pathSpaceAtCast_rfl {V : Type*} {i : ℤ} (x : PathSpaceAt V i) :
    pathSpaceAtCast (rfl : i = i) x = x := rfl

@[simp, grind =] theorem pathSpaceAtCast_trans {V : Type*} {i j k : ℤ}
    (h₁ : j = k) (h₂ : i = j)
    (x : PathSpaceAt V i) :
    pathSpaceAtCast h₁ (pathSpaceAtCast h₂ x) = pathSpaceAtCast (h₂.trans h₁) x := by
  subst h₁ h₂; rfl

@[simp, grind =] theorem pathSpaceAtCast_symm_apply {V : Type*} {i j : ℤ} (h : i = j)
    (y : PathSpaceAt V j) : (pathSpaceAtCast h).symm y = pathSpaceAtCast h.symm y := by subst h; rfl

/-- Canonical $\mathbb{R}$-linear equivalence
`PathSpace V m ≃ₗ[ℝ] PathSpaceAt V (Int.ofNat m)`. -/
@[expose] noncomputable def pathSpaceAtOfNat (V : Type*) (m : ℕ) :
    PathSpace V m ≃ₗ[ℝ] PathSpaceAt V (Int.ofNat m) := LinearEquiv.refl ℝ (PathSpace V m)

theorem pathSpaceAtOfNat_def (V : Type*) (m : ℕ) (x : PathSpace V m) :
    pathSpaceAtOfNat V m x = x := rfl

/-- Canonical $\mathbb{R}$-linear equivalence
`EmptyPathSpace V ≃ₗ[ℝ] PathSpaceAt V (Int.negSucc 0)`. -/
@[expose] noncomputable def pathSpaceAtNegOne (V : Type*) :
    EmptyPathSpace V ≃ₗ[ℝ] PathSpaceAt V (Int.negSucc 0) :=
  LinearEquiv.refl ℝ (EmptyPathSpace V)

theorem pathSpaceAtNegOne_def (V : Type*) (x : EmptyPathSpace V) : pathSpaceAtNegOne V x = x := rfl

/-- Canonical $\mathbb{R}$-linear equivalence
`PathSpace V m ≃ₗ[ℝ] PathSpaceAt V (((m + 1 : ℕ) : ℤ) - 1)`. -/
@[expose] noncomputable def pathSpaceAtSuccSubOne (V : Type*) (m : ℕ) :
    PathSpace V m ≃ₗ[ℝ] PathSpaceAt V (((m + 1 : ℕ) : ℤ) - 1) :=
  (pathSpaceAtOfNat V m).trans
    (pathSpaceAtCast
      (by rw [Int.ofNat_eq_natCast]; omega : Int.ofNat m = ((m + 1 : ℕ) : ℤ) - 1))

theorem pathSpaceAtSuccSubOne_def (V : Type*) (m : ℕ) (x : PathSpace V m) :
    pathSpaceAtSuccSubOne V m x =
      pathSpaceAtCast
        (by rw [Int.ofNat_eq_natCast]; omega : Int.ofNat m = ((m + 1 : ℕ) : ℤ) - 1)
        (pathSpaceAtOfNat V m x) := rfl

@[grind =] theorem pathSpaceAtSuccSubOne_symm_self (V : Type*) (m : ℕ) (x : PathSpace V m) :
    (pathSpaceAtSuccSubOne V m).symm (pathSpaceAtSuccSubOne V m x) = x :=
  (pathSpaceAtSuccSubOne V m).left_inv x

@[grind =] theorem pathSpaceAtSuccSubOne_self_symm (V : Type*) (m : ℕ)
    (y : PathSpaceAt V (((m + 1 : ℕ) : ℤ) - 1)) :
    pathSpaceAtSuccSubOne V m ((pathSpaceAtSuccSubOne V m).symm y) = y :=
  (pathSpaceAtSuccSubOne V m).right_inv y

/-- The canonical empty path $e_\emptyset \in \Lambda_{-1}(V)$ supported on `Fin.elim0`. -/
@[expose] noncomputable def emptyPath (V : Type*) : EmptyPathSpace V := Finsupp.single Fin.elim0 1

theorem emptyPath_def (V : Type*) : emptyPath V = Finsupp.single Fin.elim0 1 := rfl

@[simp, grind =] theorem emptyPath_apply (V : Type*) (p : Fin 0 → V) : emptyPath V p = 1 := by
  rw [Subsingleton.elim p Fin.elim0, emptyPath_def, Finsupp.single_eq_same]

theorem single_eq_smul_emptyPath (V : Type*) (p : Fin 0 → V) (r : ℝ) :
    Finsupp.single p r = r • emptyPath V := by
  rw [Subsingleton.elim p Fin.elim0, emptyPath_def, Finsupp.smul_single, smul_eq_mul, mul_one]

@[grind =] theorem llift_emptyPath {V : Type*} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : (Fin 0 → V) → M) :
    Finsupp.llift M ℝ ℝ (Fin 0 → V) f (emptyPath V) = f Fin.elim0 := by simp [emptyPath_def]

theorem emptyPath_ne_zero (V : Type*) : emptyPath V ≠ 0 := fun h ↦
  one_ne_zero ((emptyPath_apply V Fin.elim0).symm.trans (DFunLike.congr_fun h Fin.elim0))

/-- Two $\mathbb{R}$-linear maps out of `EmptyPathSpace V` are equal if they agree on
`emptyPath V`. -/
theorem emptyPathSpace_linearMap_ext {V : Type*} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {φ ψ : EmptyPathSpace V →ₗ[ℝ] M} (h : φ (emptyPath V) = ψ (emptyPath V)) : φ = ψ :=
  Finsupp.lhom_ext' fun p ↦ LinearMap.ext fun r ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      single_eq_smul_emptyPath V p r, map_smul, h]

/-- Canonical $\mathbb{R}$-linear isomorphism $\Lambda_{-1}(V) \simeq_{\mathbb{R}} \mathbb{R}$. -/
@[expose] noncomputable def emptyPathEquiv (V : Type*) : EmptyPathSpace V ≃ₗ[ℝ] ℝ where
  toFun ξ := ξ Fin.elim0
  invFun r := Finsupp.single Fin.elim0 r
  left_inv ξ := Finsupp.ext fun p ↦ by rw [Subsingleton.elim p Fin.elim0]; simp
  right_inv r := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =] theorem emptyPathEquiv_apply (V : Type*) (ξ : EmptyPathSpace V) :
    emptyPathEquiv V ξ = ξ Fin.elim0 := rfl

@[simp, grind =] theorem emptyPathEquiv_symm_apply (V : Type*) (r : ℝ) :
    (emptyPathEquiv V).symm r = r • emptyPath V := single_eq_smul_emptyPath V Fin.elim0 r

/-- The dimension of $\Lambda_{-1}(V)$ over $\mathbb{R}$ is $1$. -/
theorem finrank_emptyPathSpace (V : Type*) : Module.finrank ℝ (EmptyPathSpace V) = 1 :=
  (emptyPathEquiv V).finrank_eq.trans (Module.finrank_self ℝ)

/-- The basis element $e_p \in \Lambda_n(V)$ associated to an elementary $n$-path $p$. -/
@[expose] noncomputable def elemPath {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    PathSpace V n :=
  PathHomology.pathBasisElem ℝ p

theorem elemPath_def {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    elemPath p = Finsupp.single p 1 := PathHomology.pathBasisElem_def ℝ p

@[simp, grind =] theorem elemPath_apply {V : Type*} {n : ℕ} (p q : Fin (n + 1) → V)
    [Decidable (p = q)] : elemPath p q = if p = q then 1 else 0 := by
  split_ifs with h
  · exact h ▸ PathHomology.pathBasisElem_self p
  · exact PathHomology.pathBasisElem_of_ne h

theorem elemPath_apply_self {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) : elemPath p p = 1 :=
  PathHomology.pathBasisElem_self p

theorem elemPath_apply_of_ne {V : Type*} {n : ℕ} {p q : Fin (n + 1) → V} (h : q ≠ p) :
    elemPath p q = 0 := PathHomology.pathBasisElem_of_ne h.symm

theorem single_eq_smul_elemPath {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) (r : ℝ) :
    Finsupp.single p r = r • elemPath p := by
  rw [elemPath_def, Finsupp.smul_single, smul_eq_mul, mul_one]

@[grind =] theorem llift_elemPath {V : Type*} {n : ℕ} {M : Type*}
    [AddCommMonoid M] [Module ℝ M] (f : (Fin (n + 1) → V) → M) (p : Fin (n + 1) → V) :
    Finsupp.llift M ℝ ℝ (Fin (n + 1) → V) f (elemPath p) = f p := by simp [elemPath_def]

/-- Every elementary basis vector `elemPath p` is nonzero. -/
theorem elemPath_ne_zero {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    elemPath p ≠ 0 := fun h ↦
  one_ne_zero ((elemPath_apply_self p).symm.trans (DFunLike.congr_fun h p))

/-- The map $p \mapsto e_p$ from elementary $n$-paths into $\Lambda_n(V)$ is injective. -/
theorem elemPath_injective {V : Type*} {n : ℕ} :
    Function.Injective (elemPath (V := V) (n := n)) := fun p q h ↦ by
  by_contra hpq
  have h1 := DFunLike.congr_fun h p
  rw [elemPath_apply_self, elemPath_apply_of_ne hpq] at h1
  exact one_ne_zero h1

@[simp] theorem elemPath_inj {V : Type*} {n : ℕ} {p q : Fin (n + 1) → V} :
    elemPath p = elemPath q ↔ p = q := elemPath_injective.eq_iff

/-- Two $\mathbb{R}$-linear maps out of `PathSpace V n` are equal if they agree on all
elementary basis paths `elemPath p`. -/
theorem pathSpace_linearMap_ext {V : Type*} {n : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {φ ψ : PathSpace V n →ₗ[ℝ] M}
    (h : ∀ p : Fin (n + 1) → V, φ (elemPath p) = ψ (elemPath p)) : φ = ψ :=
  PathHomology.pathSpace_linearMap_ext h

/-- When $V$ is finite, the dimension of $\Lambda_n(V)$ over $\mathbb{R}$ equals $|V|^{n + 1}$. -/
theorem finrank_pathSpace (V : Type*) [Fintype V] (n : ℕ) :
    Module.finrank ℝ (PathSpace V n) = Fintype.card V ^ (n + 1) := by
  classical rw [Module.finrank_finsupp_self, Fintype.card_fun, Fintype.card_fin]

/-! ### Path concatenation, join product, and the graded path algebra $\Lambda_*(V)$ -/

/-- Concatenation of an elementary $n$-path $p$ and an elementary $m$-path $q$ into an
elementary $(n + m + 1)$-path. -/
@[expose] def appendPath {V : Type*} {n m : ℕ} (p : Fin (n + 1) → V) (q : Fin (m + 1) → V) :
    Fin (n + m + 1 + 1) → V := PathHomology.ElementaryPath.append p q

theorem appendPath_def {V : Type*} {n m : ℕ} (p : Fin (n + 1) → V) (q : Fin (m + 1) → V)
    (i : Fin (n + m + 1 + 1)) : appendPath p q i = Fin.append p q (i.cast (by omega)) :=
  PathHomology.ElementaryPath.append_def p q i

@[simp, grind =] theorem appendPath_castAdd {V : Type*} {n m : ℕ}
    (p : Fin (n + 1) → V) (q : Fin (m + 1) → V) (i : Fin (n + 1)) :
    appendPath p q ((i.castAdd (m + 1)).cast (by omega)) = p i :=
  PathHomology.ElementaryPath.append_castAdd p q i

@[simp, grind =] theorem appendPath_natAdd {V : Type*} {n m : ℕ}
    (p : Fin (n + 1) → V) (q : Fin (m + 1) → V) (j : Fin (m + 1)) :
    appendPath p q ((Fin.natAdd (n + 1) j).cast (by omega)) = q j :=
  PathHomology.ElementaryPath.append_natAdd p q j

theorem appendPath_apply_lt {V : Type*} {n m : ℕ}
    (p : Fin (n + 1) → V) (q : Fin (m + 1) → V) (i : Fin (n + m + 1 + 1)) (hi : i.val < n + 1) :
    appendPath p q i = p ⟨i.val, hi⟩ :=
  PathHomology.ElementaryPath.append_apply_lt p q i hi

theorem appendPath_apply_ge {V : Type*} {n m : ℕ}
    (p : Fin (n + 1) → V) (q : Fin (m + 1) → V) (i : Fin (n + m + 1 + 1))
    (hi : n + 1 ≤ i.val) :
    appendPath p q i = q ⟨i.val - (n + 1), by have := i.isLt; omega⟩ :=
  PathHomology.ElementaryPath.append_apply_ge p q i hi

/-- Associativity of elementary path concatenation up to index reassociation `Fin.cast`. -/
theorem appendPath_assoc {V : Type*} {n m k : ℕ}
    (p : Fin (n + 1) → V) (q : Fin (m + 1) → V) (r : Fin (k + 1) → V) :
    appendPath (appendPath p q) r = (appendPath p (appendPath q r)) ∘ Fin.cast (by omega) :=
  PathHomology.ElementaryPath.append_assoc p q r

/-- Concatenation of elementary paths is injective in both factors. -/
theorem appendPath_injective {V : Type*} {n m : ℕ} :
    Function.Injective (fun pq : ElementaryPath V n × ElementaryPath V m ↦
      appendPath pq.1 pq.2) :=
  PathHomology.ElementaryPath.append_injective

/-- Index-reassociation equivalence between elementary paths of equal degree. -/
@[expose] def elemPathCast {V : Type*} {n m : ℕ} (h : n = m) :
    ElementaryPath V n ≃ ElementaryPath V m :=
  PathHomology.ElementaryPath.castEquiv h

@[simp, grind =] theorem elemPathCast_apply {V : Type*} {n m : ℕ} (h : n = m)
    (p : ElementaryPath V n) (i : Fin (m + 1)) : elemPathCast h p i = p (i.cast (by omega)) := rfl

/-- Canonical $\mathbb{R}$-linear equivalence between `PathSpace V n` and `PathSpace V m`
induced by an equality of degrees $n = m$. -/
@[expose] noncomputable def pathSpaceCast {V : Type*} {n m : ℕ} (h : n = m) :
    PathSpace V n ≃ₗ[ℝ] PathSpace V m := PathHomology.pathSpaceCast ℝ h

@[simp, grind =] theorem pathSpaceCast_elemPath {V : Type*} {n m : ℕ} (h : n = m)
    (p : Fin (n + 1) → V) : pathSpaceCast h (elemPath p) = elemPath (elemPathCast h p) :=
  PathHomology.pathSpaceCast_pathBasisElem ℝ h p

@[simp, grind =] theorem pathSpaceCast_rfl {V : Type*} {n : ℕ} (ξ : PathSpace V n) :
    pathSpaceCast (rfl : n = n) ξ = ξ := PathHomology.pathSpaceCast_rfl ℝ ξ

private theorem pathSpaceCast_heq {V : Type*} {n m : ℕ} (h : n = m) (ξ : PathSpace V n) :
    HEq (pathSpaceCast h ξ) ξ := by subst h; rw [pathSpaceCast_rfl]

/-- The $\mathbb{R}$-bilinear path join product
$\Lambda_n(V) \otimes_{\mathbb{R}} \Lambda_m(V) \to \Lambda_{n + m + 1}(V)$ extending
$e_p \cdot e_q = e_{p \cdot q}$ on elementary paths. -/
@[expose] noncomputable def pathJoin {V : Type*} {n m : ℕ} :
    PathSpace V n →ₗ[ℝ] PathSpace V m →ₗ[ℝ] PathSpace V (n + m + 1) :=
  PathHomology.pathJoin ℝ

@[simp, grind =] theorem pathJoin_elemPath {V : Type*} {n m : ℕ}
    (p : Fin (n + 1) → V) (q : Fin (m + 1) → V) :
    pathJoin (elemPath p) (elemPath q) = elemPath (appendPath p q) :=
  PathHomology.pathJoin_pathBasisElem ℝ p q

/-- Associativity of `pathJoin` up to canonical degree reassociation `pathSpaceCast`. -/
theorem pathJoin_assoc {V : Type*} {n m k : ℕ}
    (ξ : PathSpace V n) (η : PathSpace V m) (ζ : PathSpace V k) :
    pathSpaceCast (by omega : (n + m + 1) + k + 1 = n + (m + k + 1) + 1)
      (pathJoin (pathJoin ξ η) ζ) = pathJoin ξ (pathJoin η ζ) :=
  PathHomology.pathJoin_assoc ℝ ξ η ζ

/-- Scalar action composed with `pathSpaceAtCast` on `PathSpaceAt`. -/
@[expose] protected noncomputable def scalePathSpaceAt {V : Type*} {i j : ℤ} (h : j = i) :
    ℝ →ₗ[ℝ] PathSpaceAt V j →ₗ[ℝ] PathSpaceAt V i :=
  LinearMap.mk₂ ℝ (fun r x ↦ pathSpaceAtCast h (r • x))
    (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [smul_smul])
    (fun _ _ _ ↦ by simp [smul_add]) (fun _ _ _ ↦ by rw [smul_comm]; simp)

/-- The $\mathbb{Z}$-graded path join pairing
$\Lambda_i(V) \otimes_{\mathbb{R}} \Lambda_j(V) \to \Lambda_{i + j + 1}(V)$ extending `pathJoin`
so that `emptyPath V` in degree $-1$ acts as both left and right identity. -/
@[expose] noncomputable def pathJoinAt (V : Type*) : (i j : ℤ) →
    PathSpaceAt V i →ₗ[ℝ] PathSpaceAt V j →ₗ[ℝ] PathSpaceAt V (i + j + 1)
  | Int.ofNat _, Int.ofNat _ => pathJoin
  | Int.negSucc 0, Int.ofNat m =>
      (PathComplex.scalePathSpaceAt
          (by omega : Int.ofNat m = Int.negSucc 0 + Int.ofNat m + 1)).comp
        ((emptyPathEquiv V).toLinearMap.comp (pathSpaceAtNegOne V).symm.toLinearMap)
  | Int.ofNat n, Int.negSucc 0 =>
      LinearMap.mk₂ ℝ
        (fun ξ η ↦ pathSpaceAtCast (by omega : Int.ofNat n = Int.ofNat n + Int.negSucc 0 + 1)
          (emptyPathEquiv V ((pathSpaceAtNegOne V).symm η) • ξ))
        (fun _ _ _ ↦ by simp only [smul_add, map_add])
        (fun _ _ _ ↦ by rw [smul_comm]; simp only [map_smul])
        (fun _ _ _ ↦ by simp only [map_add, add_smul])
        (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, smul_smul])
  | Int.negSucc 0, Int.negSucc 0 =>
      (PathComplex.scalePathSpaceAt
          (by omega : Int.negSucc 0 = Int.negSucc 0 + Int.negSucc 0 + 1)).comp
        ((emptyPathEquiv V).toLinearMap.comp (pathSpaceAtNegOne V).symm.toLinearMap)
  | Int.negSucc (_ + 1), _ => 0
  | Int.ofNat _, Int.negSucc (_ + 1) => 0
  | Int.negSucc 0, Int.negSucc (_ + 1) => 0

@[simp, grind =] theorem pathJoinAt_ofNat_ofNat (V : Type*) (n m : ℕ)
    (ξ : PathSpace V n) (η : PathSpace V m) :
    pathJoinAt V (n : ℤ) (m : ℤ) ξ η = pathJoin ξ η := rfl

theorem pathJoinAt_negOne_ofNat (V : Type*) (m : ℕ)
    (ξ : PathSpaceAt V (Int.negSucc 0)) (η : PathSpaceAt V (Int.ofNat m)) :
    pathJoinAt V (Int.negSucc 0) (Int.ofNat m) ξ η =
      pathSpaceAtCast (by omega : Int.ofNat m = Int.negSucc 0 + Int.ofNat m + 1)
        (emptyPathEquiv V ((pathSpaceAtNegOne V).symm ξ) • η) := rfl

theorem pathJoinAt_ofNat_negOne (V : Type*) (n : ℕ)
    (ξ : PathSpaceAt V (Int.ofNat n)) (η : PathSpaceAt V (Int.negSucc 0)) :
    pathJoinAt V (Int.ofNat n) (Int.negSucc 0) ξ η =
      pathSpaceAtCast (by omega : Int.ofNat n = Int.ofNat n + Int.negSucc 0 + 1)
        (emptyPathEquiv V ((pathSpaceAtNegOne V).symm η) • ξ) := rfl

theorem pathJoinAt_negOne_negOne (V : Type*) (ξ η : PathSpaceAt V (Int.negSucc 0)) :
    pathJoinAt V (Int.negSucc 0) (Int.negSucc 0) ξ η =
      pathSpaceAtCast (by omega : Int.negSucc 0 = Int.negSucc 0 + Int.negSucc 0 + 1)
        (emptyPathEquiv V ((pathSpaceAtNegOne V).symm ξ) • η) := rfl

/-- The empty path `emptyPath V` acts as a left unit for `pathJoinAt` in every integer degree. -/
theorem pathJoinAt_emptyPath_left (V : Type*) (j : ℤ) (η : PathSpaceAt V j) :
    pathSpaceAtCast (by omega : (-1 : ℤ) + j + 1 = j)
      (pathJoinAt V (-1) j (emptyPath V) η) = η := by
  rcases j with m | (_ | _)
  · let e : PathSpaceAt V (Int.negSucc 0) := emptyPath V
    change pathSpaceAtCast (by omega : Int.negSucc 0 + Int.ofNat m + 1 = Int.ofNat m)
      (pathJoinAt V (Int.negSucc 0) (Int.ofNat m) e η) = η
    rw [pathJoinAt_negOne_ofNat, pathSpaceAtCast_trans, pathSpaceAtCast_rfl]
    have h1 : emptyPathEquiv V ((pathSpaceAtNegOne V).symm e) = 1 := emptyPath_apply V Fin.elim0
    rw [h1, one_smul]
  · let e : PathSpaceAt V (Int.negSucc 0) := emptyPath V
    change pathSpaceAtCast (by omega : Int.negSucc 0 + Int.negSucc 0 + 1 = Int.negSucc 0)
      (pathJoinAt V (Int.negSucc 0) (Int.negSucc 0) e η) = η
    rw [pathJoinAt_negOne_negOne, pathSpaceAtCast_trans, pathSpaceAtCast_rfl]
    have h1 : emptyPathEquiv V ((pathSpaceAtNegOne V).symm e) = 1 := emptyPath_apply V Fin.elim0
    rw [h1, one_smul]
  · rfl

/-- The empty path `emptyPath V` acts as a right unit for `pathJoinAt` in every integer degree. -/
theorem pathJoinAt_emptyPath_right (V : Type*) (i : ℤ) (ξ : PathSpaceAt V i) :
    pathSpaceAtCast (by omega : i + (-1 : ℤ) + 1 = i)
      (pathJoinAt V i (-1) ξ (emptyPath V)) = ξ := by
  rcases i with n | (_ | _)
  · let e : PathSpaceAt V (Int.negSucc 0) := emptyPath V
    change pathSpaceAtCast (by omega : Int.ofNat n + Int.negSucc 0 + 1 = Int.ofNat n)
      (pathJoinAt V (Int.ofNat n) (Int.negSucc 0) ξ e) = ξ
    rw [pathJoinAt_ofNat_negOne, pathSpaceAtCast_trans, pathSpaceAtCast_rfl]
    have h1 : emptyPathEquiv V ((pathSpaceAtNegOne V).symm e) = 1 := emptyPath_apply V Fin.elim0
    rw [h1, one_smul]
  · let e : PathSpaceAt V (Int.negSucc 0) := emptyPath V
    let ξ' : EmptyPathSpace V := ξ
    change pathSpaceAtCast (by omega : Int.negSucc 0 + Int.negSucc 0 + 1 = Int.negSucc 0)
      (pathJoinAt V (Int.negSucc 0) (Int.negSucc 0) ξ e) = ξ'
    rw [pathJoinAt_negOne_negOne, pathSpaceAtCast_trans, pathSpaceAtCast_rfl]
    exact (emptyPathEquiv_symm_apply V (emptyPathEquiv V ξ')).symm.trans
      ((emptyPathEquiv V).symm_apply_apply ξ')
  · rfl

/-- The direct-sum graded path algebra $\Lambda_*(V) = \bigoplus_{n \in \mathbb{N}} \Lambda_n(V)$
equipped with the associative non-unital multiplication induced by `pathJoin`. -/
@[expose] def GradedPathSpace (V : Type*) := DirectSum ℕ (fun n ↦ PathSpace V n)

/-- Additive commutative group structure on `GradedPathSpace V`. -/
noncomputable instance instAddCommGroupGradedPathSpace (V : Type*) :
    AddCommGroup (GradedPathSpace V) :=
  inferInstanceAs (AddCommGroup (DirectSum ℕ (fun n ↦ PathSpace V n)))

/-- $\mathbb{R}$-module structure on `GradedPathSpace V`. -/
noncomputable instance instModuleGradedPathSpace (V : Type*) :
    Module ℝ (GradedPathSpace V) :=
  inferInstanceAs (Module ℝ (DirectSum ℕ (fun n ↦ PathSpace V n)))

/-- Canonical $\mathbb{R}$-linear inclusion $\Lambda_n(V) \to \Lambda_*(V)$ of degree $n$. -/
@[expose] noncomputable def gradedPathOf (V : Type*) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] GradedPathSpace V :=
  DirectSum.lof ℝ ℕ (fun k ↦ PathSpace V k) n

/-- Universal $\mathbb{R}$-linear map out of `GradedPathSpace V` induced by degreewise maps. -/
@[expose] noncomputable def gradedPathToModule {V : Type*} {M : Type*} [AddCommMonoid M]
    [Module ℝ M] (φ : ∀ n, PathSpace V n →ₗ[ℝ] M) : GradedPathSpace V →ₗ[ℝ] M :=
  DirectSum.toModule ℝ ℕ M φ

@[simp, grind =] theorem gradedPathToModule_of {V : Type*} {M : Type*} [AddCommMonoid M]
    [Module ℝ M] (φ : ∀ n, PathSpace V n →ₗ[ℝ] M) (n : ℕ) (ξ : PathSpace V n) :
    gradedPathToModule φ (gradedPathOf V n ξ) = φ n ξ :=
  DirectSum.toModule_lof ℝ n ξ

/-- Two $\mathbb{R}$-linear maps out of `GradedPathSpace V` agree when they agree on every
homogeneous summand `gradedPathOf V n`. -/
theorem gradedPathSpace_linearMap_ext {V : Type*} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {f g : GradedPathSpace V →ₗ[ℝ] M}
    (h : ∀ n, f.comp (gradedPathOf V n) = g.comp (gradedPathOf V n)) : f = g :=
  DirectSum.linearMap_ext ℝ h

/-- Bilinear multiplication map on `GradedPathSpace V` induced by `pathJoin`. -/
@[expose] protected noncomputable def gradedPathMul (V : Type*) :
    GradedPathSpace V →ₗ[ℝ] GradedPathSpace V →ₗ[ℝ] GradedPathSpace V :=
  gradedPathToModule fun n ↦
    { toFun := fun ξ ↦
        gradedPathToModule fun m ↦ (gradedPathOf V (n + m + 1)).comp (pathJoin ξ)
      map_add' := fun _ _ ↦ gradedPathSpace_linearMap_ext fun _ ↦
        LinearMap.ext fun _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ gradedPathSpace_linearMap_ext fun _ ↦
        LinearMap.ext fun _ ↦ by simp [map_smul] }

private theorem gradedPathMul_of (V : Type*) (n m : ℕ) (ξ : PathSpace V n) (η : PathSpace V m) :
    PathComplex.gradedPathMul V (gradedPathOf V n ξ) (gradedPathOf V m η) =
      gradedPathOf V (n + m + 1) (pathJoin ξ η) := by
  rw [PathComplex.gradedPathMul, gradedPathToModule_of]; simp

private theorem gradedPathMul_of_assoc (V : Type*) (n m k : ℕ)
    (ξ : PathSpace V n) (η : PathSpace V m) (ζ : PathSpace V k) :
    PathComplex.gradedPathMul V
        (PathComplex.gradedPathMul V (gradedPathOf V n ξ) (gradedPathOf V m η))
        (gradedPathOf V k ζ) =
      PathComplex.gradedPathMul V (gradedPathOf V n ξ)
        (PathComplex.gradedPathMul V (gradedPathOf V m η) (gradedPathOf V k ζ)) := by
  rw [gradedPathMul_of, gradedPathMul_of, gradedPathMul_of, gradedPathMul_of]
  have hdeg : (n + m + 1) + k + 1 = n + (m + k + 1) + 1 := by omega
  exact DirectSum.of_eq_of_gradedMonoid_eq
    (Sigma.ext hdeg ((pathSpaceCast_heq hdeg _).symm.trans (heq_of_eq (pathJoin_assoc ξ η ζ))))

/-- Associativity of `PathComplex.gradedPathMul`. -/
protected theorem gradedPathMul_assoc (V : Type*) (x y z : GradedPathSpace V) :
    PathComplex.gradedPathMul V (PathComplex.gradedPathMul V x y) z =
      PathComplex.gradedPathMul V x (PathComplex.gradedPathMul V y z) :=
  DFunLike.congr_fun (gradedPathSpace_linearMap_ext (f := ((PathComplex.gradedPathMul V).flip
      z).comp ((PathComplex.gradedPathMul V).flip y))
    (g := (PathComplex.gradedPathMul V).flip (PathComplex.gradedPathMul V y z)) fun n ↦
    LinearMap.ext fun ξ ↦ DFunLike.congr_fun (gradedPathSpace_linearMap_ext
      (f := ((PathComplex.gradedPathMul V).flip z).comp
        (PathComplex.gradedPathMul V (gradedPathOf V n ξ)))
      (g := (PathComplex.gradedPathMul V (gradedPathOf V n ξ)).comp
        ((PathComplex.gradedPathMul V).flip z)) fun m ↦
      LinearMap.ext fun η ↦ DFunLike.congr_fun (gradedPathSpace_linearMap_ext
        (f := PathComplex.gradedPathMul V
          (PathComplex.gradedPathMul V (gradedPathOf V n ξ) (gradedPathOf V m η)))
        (g := (PathComplex.gradedPathMul V (gradedPathOf V n ξ)).comp
          (PathComplex.gradedPathMul V (gradedPathOf V m η))) fun k ↦
        LinearMap.ext fun ζ ↦ gradedPathMul_of_assoc V n m k ξ η ζ) z) y) x

/-- Non-unital ring structure on `GradedPathSpace V` given by the graded path join product. -/
noncomputable instance instNonUnitalRingGradedPathSpace (V : Type*) :
    NonUnitalRing (GradedPathSpace V) :=
  { instAddCommGroupGradedPathSpace V with
    mul x y := PathComplex.gradedPathMul V x y
    left_distrib x y z := map_add (PathComplex.gradedPathMul V x) y z
    right_distrib x y z := by
      change PathComplex.gradedPathMul V (x + y) z =
        PathComplex.gradedPathMul V x z + PathComplex.gradedPathMul V y z
      rw [map_add, LinearMap.add_apply]
    zero_mul x := by change PathComplex.gradedPathMul V 0 x = 0; rw [map_zero, LinearMap.zero_apply]
    mul_zero x := map_zero (PathComplex.gradedPathMul V x)
    mul_assoc x y z := PathComplex.gradedPathMul_assoc V x y z }

/-- Scalar associativity for the $\mathbb{R}$-algebra multiplication on `GradedPathSpace V`. -/
instance instIsScalarTowerGradedPathSpace (V : Type*) :
    IsScalarTower ℝ (GradedPathSpace V) (GradedPathSpace V) where
  smul_assoc r x y := by
    change PathComplex.gradedPathMul V (r • x) y = r • PathComplex.gradedPathMul V x y
    rw [map_smul, LinearMap.smul_apply]

/-- Scalar commutativity for the $\mathbb{R}$-algebra multiplication on `GradedPathSpace V`. -/
instance instSMulCommClassGradedPathSpace (V : Type*) :
    SMulCommClass ℝ (GradedPathSpace V) (GradedPathSpace V) where
  smul_comm r x y := by
    change r • PathComplex.gradedPathMul V x y = PathComplex.gradedPathMul V x (r • y)
    rw [map_smul]

@[simp, grind =] theorem gradedPathJoin_of (V : Type*) (n m : ℕ)
    (ξ : PathSpace V n) (η : PathSpace V m) :
    gradedPathOf V n ξ * gradedPathOf V m η =
      gradedPathOf V (n + m + 1) (pathJoin ξ η) := gradedPathMul_of V n m ξ η

/-- Associativity of the graded path product on `GradedPathSpace V`. -/
theorem gradedPathJoin_assoc (V : Type*) (x y z : GradedPathSpace V) : (x * y) * z = x * (y * z) :=
  mul_assoc x y z

/-! ### Canonical Euclidean inner product on path spaces -/

/-- Canonical Euclidean inner product on $\Lambda_n(V)$ making elementary $n$-paths orthonormal. -/
@[expose] noncomputable def pathInner (V : Type*) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] PathSpace V n →ₗ[ℝ] ℝ :=
  PathHomology.pathInner V n

/-- Coordinate sum formula for `PathComplex.pathInner`. -/
theorem pathInner_apply (V : Type*) (n : ℕ) (ξ η : PathSpace V n) :
    pathInner V n ξ η = ξ.sum fun p a ↦ a * η p :=
  PathHomology.pathInner_apply V n ξ η

@[simp, grind =] theorem pathInner_elemPath {V : Type*} {n : ℕ} (p q : Fin (n + 1) → V)
    [Decidable (p = q)] : pathInner V n (elemPath p) (elemPath q) = if p = q then 1 else 0 :=
  PathHomology.pathInner_pathBasisElem p q

/-- Symmetry of `PathComplex.pathInner`. -/
theorem pathInner_symm {V : Type*} {n : ℕ} (ξ η : PathSpace V n) :
    pathInner V n ξ η = pathInner V n η ξ :=
  PathHomology.pathInner_symm ξ η

/-- Nonnegativity of `pathInner V n ξ ξ` for all $\xi \in \Lambda_n(V)$. -/
theorem pathInner_self_nonneg {V : Type*} {n : ℕ} (ξ : PathSpace V n) :
    0 ≤ pathInner V n ξ ξ :=
  PathHomology.pathInner_self_nonneg ξ

/-- Positive definiteness of `PathComplex.pathInner`. -/
theorem pathInner_self_eq_zero_iff {V : Type*} {n : ℕ} (ξ : PathSpace V n) :
    pathInner V n ξ ξ = 0 ↔ ξ = 0 :=
  PathHomology.pathInner_self_eq_zero_iff ξ

/-- Vertex-wise product formula for the inner product of two elementary $n$-paths. -/
theorem pathInner_elemPath_prod {V : Type*} {n : ℕ} (p q : Fin (n + 1) → V) [DecidableEq V] :
    pathInner V n (elemPath p) (elemPath q) =
      ∏ i : Fin (n + 1), if p i = q i then (1 : ℝ) else 0 :=
  PathHomology.pathInner_pathBasisElem_prod p q

/-- Multiplicativity of `pathInner` with respect to the path join product. -/
theorem pathInner_pathJoin {V : Type*} {n m : ℕ}
    (ξ₁ ξ₂ : PathSpace V n) (η₁ η₂ : PathSpace V m) :
    pathInner V (n + m + 1) (pathJoin ξ₁ η₁) (pathJoin ξ₂ η₂) =
      pathInner V n ξ₁ ξ₂ * pathInner V m η₁ η₂ :=
  PathHomology.pathInner_pathJoin ξ₁ ξ₂ η₁ η₂

/-! ### Non-vacuity and separating witnesses on `Fin 3` -/

/-- Non-vacuity witness: $\dim_{\mathbb{R}} \Lambda_2(\mathrm{Fin}\, 3) = 27$. -/
theorem finrank_pathSpace_fin_three_two : Module.finrank ℝ (PathSpace (Fin 3) 2) = 27 := by
  rw [finrank_pathSpace, Fintype.card_fin]; norm_num

/-- Separating witness: the path join product on `Fin 3` is non-commutative. -/
theorem pathJoin_fin_three_noncomm :
    pathJoin (elemPath (![0] : ElementaryPath (Fin 3) 0)) (elemPath ![1]) ≠
      pathJoin (elemPath ![1]) (elemPath ![0]) := by
  rw [pathJoin_elemPath, pathJoin_elemPath, ne_eq, elemPath_inj]
  intro h; have h0 := congr_fun h 0
  have ha := appendPath_castAdd (![0] : ElementaryPath (Fin 3) 0) (![1]) 0
  have hb := appendPath_castAdd (![1] : ElementaryPath (Fin 3) 0) (![0]) 0
  change appendPath ![0] ![1] 0 = 0 at ha; change appendPath ![1] ![0] 0 = 1 at hb
  rw [ha, hb] at h0; exact Fin.zero_ne_one h0

end PathComplex
