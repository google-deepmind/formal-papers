module

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Tropical Polynomials, Dot-Orthogonal Duality, and Polyhedral Cells

This module introduces coordinatewise integer-to-real vector embeddings, dot-product orthogonal
subspace duality over arbitrary fields, and support-indexed tropical polynomials with their Newton
polytopes, active monomial sets, tropical hypersurfaces, and polyhedral cells over $\mathbb{R}^n$:

1. **Integer-to-Real Vector Embedding**: `intVecToReal`, `intVecToRealAddHom`, and injectivity
   from $\mathbb{Z}^n$ into $\mathbb{R}^n$.
2. **Dot-Orthogonal Duality**: `Submodule.dotOrthogonal` over commutative semirings, indexed De
   Morgan laws, complementary dimension `Submodule.finrank_add_finrank_dotOrthogonal`, and
   double-orthogonal involutivity `Submodule.dotOrthogonal_dotOrthogonal` over arbitrary fields.
3. **Support-Indexed Tropical Polynomials and Polyhedral Cells**: `TropicalPolynomial`,
   `monomialEval`, `eval`, `dualLifting`, `newtonPolytope`, `activeMonomials`, `dualCellPolytope`,
   `IsHypersurfacePoint`, `hypersurface`, `closedCell`, `openStratum`, `intersectionCell`, cell
   convexity and closedness, and cell-difference orthogonality.

## Main declarations

- `intVecToReal`, `intVecToRealAddHom`, `intVecToReal_injective`
- `Submodule.dotOrthogonal`, `Submodule.dotOrthogonal_iSup`, `Submodule.dotOrthogonal_add`,
  `Submodule.finrank_add_finrank_dotOrthogonal`, `Submodule.dotOrthogonal_dotOrthogonal`,
  `Submodule.dotOrthogonal_inj`, `Submodule.dotOrthogonal_top`
- `TropicalPolynomial`, `TropicalPolynomial.monomialEval`, `TropicalPolynomial.eval`,
  `TropicalPolynomial.dualLifting`, `TropicalPolynomial.newtonPolytope`,
  `TropicalPolynomial.activeMonomials`, `TropicalPolynomial.dualCellPolytope`,
  `TropicalPolynomial.IsHypersurfacePoint`, `TropicalPolynomial.hypersurface`,
  `TropicalPolynomial.closedCell`, `TropicalPolynomial.openStratum`,
  `TropicalPolynomial.intersectionCell`

## References

* Shelby Cox, Mark Curiel, *The tropical polytope is the set of all weighted tropical
  Fermat-Weber points*, arXiv:2310.07732 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section IntVecEmbedding

/-- Coordinatewise cast of an integer vector $u \in \mathbb{Z}^n$ into $\mathbb{R}^n$. -/
def intVecToReal {n : ℕ} (u : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (u i : ℝ)

/-- Defining formula for `intVecToReal`. -/
lemma intVecToReal_def {n : ℕ} (u : Fin n → ℤ) : intVecToReal u = fun i ↦ (u i : ℝ) := rfl

/-- Coordinatewise evaluation formula for `intVecToReal`. -/
@[simp, grind =] lemma intVecToReal_apply {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    intVecToReal u i = (u i : ℝ) := rfl

/-- `intVecToReal` sends `0` to `0`. -/
@[simp] lemma intVecToReal_zero {n : ℕ} : intVecToReal (0 : Fin n → ℤ) = 0 := by ext i; simp

/-- `intVecToReal` preserves vector addition. -/
@[simp] lemma intVecToReal_add {n : ℕ} (u v : Fin n → ℤ) :
    intVecToReal (u + v) = intVecToReal u + intVecToReal v := by ext i; simp

/-- `intVecToReal` preserves negation. -/
@[simp] lemma intVecToReal_neg {n : ℕ} (u : Fin n → ℤ) :
    intVecToReal (-u) = -intVecToReal u := by ext i; simp

/-- `intVecToReal` preserves subtraction. -/
@[simp] lemma intVecToReal_sub {n : ℕ} (u v : Fin n → ℤ) :
    intVecToReal (u - v) = intVecToReal u - intVecToReal v := by ext i; simp

/-- `intVecToReal` preserves coordinatewise multiplication. -/
@[simp] lemma intVecToReal_mul {n : ℕ} (u v : Fin n → ℤ) :
    intVecToReal (u * v) = intVecToReal u * intVecToReal v := by ext i; simp

/-- `intVecToReal` converts integer scalar multiplication to real scalar multiplication. -/
lemma intVecToReal_zsmul {n : ℕ} (c : ℤ) (u : Fin n → ℤ) :
    intVecToReal (c • u) = (c : ℝ) • intVecToReal u := by ext i; simp [zsmul_eq_mul]

/-- Coordinatewise integer-to-real embedding $\mathbb{Z}^n \to+ \mathbb{R}^n$. -/
def intVecToRealAddHom {n : ℕ} : (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun := intVecToReal
  map_zero' := intVecToReal_zero
  map_add' := intVecToReal_add

/-- Defining formula for `intVecToRealAddHom`. -/
lemma intVecToRealAddHom_def {n : ℕ} (u : Fin n → ℤ) : intVecToRealAddHom u = intVecToReal u := rfl

/-- Coordinatewise evaluation formula for `intVecToRealAddHom`. -/
@[simp, grind =] lemma intVecToRealAddHom_apply {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    intVecToRealAddHom u i = (u i : ℝ) := rfl

/-- The underlying function of `intVecToRealAddHom` is `intVecToReal`. -/
@[simp] lemma coe_intVecToRealAddHom {n : ℕ} :
    (intVecToRealAddHom : (Fin n → ℤ) → (Fin n → ℝ)) = intVecToReal := rfl

/-- The coordinatewise embedding `intVecToReal` from $\mathbb{Z}^n$ into $\mathbb{R}^n$ is
injective. -/
theorem intVecToReal_injective {n : ℕ} : Function.Injective (intVecToReal (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

/-- Equivalence expressing injectivity of `intVecToReal`. -/
@[simp] lemma intVecToReal_inj {n : ℕ} {u v : Fin n → ℤ} :
    intVecToReal u = intVecToReal v ↔ u = v := intVecToReal_injective.eq_iff

/-- The additive homomorphism `intVecToRealAddHom` is injective. -/
theorem intVecToRealAddHom_injective {n : ℕ} : Function.Injective (intVecToRealAddHom (n := n)) :=
  intVecToReal_injective

end IntVecEmbedding

section DotOrthogonal

namespace Submodule

section GeneralCommSemiring

variable {R S : Type*} [CommSemiring R] [Fintype S]

/-- The dot-product orthogonal complement $U^\perp = \{x \in R^S \mid \forall u \in U,\,
u \cdot x = 0\}$ of an $R$-submodule $U \le R^S$. -/
def dotOrthogonal (U : Submodule R (S → R)) : Submodule R (S → R) where
  carrier := {x : S → R | ∀ u ∈ U, dotProduct u x = 0}
  add_mem' {_ _} hx hy u hu := by rw [dotProduct_add, hx u hu, hy u hu, add_zero]
  zero_mem' u _ := dotProduct_zero u
  smul_mem' c {_} hx u hu := by rw [dotProduct_smul, hx u hu, smul_zero]

/-- Defining set formula for `Submodule.dotOrthogonal`. -/
lemma dotOrthogonal_def (U : Submodule R (S → R)) :
    (U.dotOrthogonal : Set (S → R)) = {x : S → R | ∀ u ∈ U, dotProduct u x = 0} := rfl

/-- Membership in `U.dotOrthogonal` holds iff `dotProduct u x = 0` for all `u ∈ U`. -/
@[simp, grind =] lemma mem_dotOrthogonal_iff {U : Submodule R (S → R)} {x : S → R} :
    x ∈ U.dotOrthogonal ↔ ∀ u ∈ U, dotProduct u x = 0 := Iff.rfl

/-- The dot-product orthogonal complement of $\bot$ is $\top$. -/
@[simp, grind =] lemma dotOrthogonal_bot : (⊥ : Submodule R (S → R)).dotOrthogonal = ⊤ := by
  ext x; simp

/-- Antitonicity of `Submodule.dotOrthogonal` with respect to submodule inclusion. -/
lemma dotOrthogonal_anti {U V : Submodule R (S → R)} (h : U ≤ V) :
    V.dotOrthogonal ≤ U.dotOrthogonal := fun _ hx u hu ↦ hx u (h hu)

/-- Every submodule $U \le R^S$ is contained in its double dot-orthogonal complement
$(U^\perp)^\perp$. -/
lemma le_dotOrthogonal_dotOrthogonal (U : Submodule R (S → R)) :
    U ≤ U.dotOrthogonal.dotOrthogonal := fun u hu x hx ↦ (dotProduct_comm x u).trans (hx u hu)

/-- De Morgan law for `Submodule.dotOrthogonal`: the orthogonal complement of an indexed supremum
of submodules equals the indexed infimum of their orthogonal complements. -/
theorem dotOrthogonal_iSup {ι : Sort*} (U : ι → Submodule R (S → R)) :
    (⨆ i, U i).dotOrthogonal = ⨅ i, (U i).dotOrthogonal := by
  refine le_antisymm (le_iInf fun i _ hx u hu ↦ hx u (Submodule.mem_iSup_of_mem i hu))
    fun x hx v hv ↦ ?_
  rw [Submodule.mem_iInf] at hx
  exact Submodule.iSup_induction U (motive := fun v ↦ dotProduct v x = 0) hv
    (fun i u hu ↦ (mem_dotOrthogonal_iff.mp (hx i)) u hu) (zero_dotProduct x)
    (fun u w hu hw ↦ (add_dotProduct u w x).trans (by rw [hu, hw, add_zero]))

/-- Bounded indexed De Morgan law for `Submodule.dotOrthogonal`. -/
theorem dotOrthogonal_biSup {ι : Sort*} (p : ι → Prop) (U : ι → Submodule R (S → R)) :
    (⨆ (i) (_ : p i), U i).dotOrthogonal = ⨅ (i) (_ : p i), (U i).dotOrthogonal := by
  rw [dotOrthogonal_iSup]
  refine le_antisymm (le_iInf fun i ↦ le_iInf fun hi ↦
    iInf_le_of_le i (by rw [dotOrthogonal_iSup]; exact iInf_le _ hi))
    (le_iInf fun i ↦ by rw [dotOrthogonal_iSup]; exact le_iInf fun hi ↦ iInf₂_le i hi)

/-- Binary De Morgan law `(U ⊔ V).dotOrthogonal = U.dotOrthogonal ⊓ V.dotOrthogonal`. -/
theorem dotOrthogonal_sup (U V : Submodule R (S → R)) :
    (U ⊔ V).dotOrthogonal = U.dotOrthogonal ⊓ V.dotOrthogonal := by
  refine le_antisymm (le_inf (dotOrthogonal_anti le_sup_left) (dotOrthogonal_anti le_sup_right))
    fun x ⟨hxU, hxV⟩ v hv ↦ ?_
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
  rw [add_dotProduct, hxU u hu, hxV w hw, add_zero]

/-- Orthogonal complement of a sum of submodules:
`(U + V).dotOrthogonal = U.dotOrthogonal ⊓ V.dotOrthogonal`. -/
theorem dotOrthogonal_add (U V : Submodule R (S → R)) :
    (U + V).dotOrthogonal = U.dotOrthogonal ⊓ V.dotOrthogonal :=
  dotOrthogonal_sup U V

end GeneralCommSemiring

section FieldDuality

variable {K S : Type*} [Field K] [Fintype S]

private lemma map_dotOrthogonal_dotProductEquiv [DecidableEq S] (U : Submodule K (S → K)) :
    U.dotOrthogonal.map (dotProductEquiv K S).toLinearMap = U.dualAnnihilator := by
  ext φ
  simp only [Submodule.mem_map, Submodule.mem_dualAnnihilator, mem_dotOrthogonal_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ u hu
    change x ⬝ᵥ u = 0
    rw [dotProduct_comm]
    exact hx u hu
  · intro hφ
    refine ⟨(dotProductEquiv K S).symm φ, fun u hu ↦ ?_,
      (dotProductEquiv K S).apply_symm_apply φ⟩
    rw [dotProduct_comm]
    change (dotProductEquiv K S) ((dotProductEquiv K S).symm φ) u = 0
    rw [(dotProductEquiv K S).apply_symm_apply]
    exact hφ u hu

/-- Complementary dimension identity $\dim_K U + \dim_K U^\perp = |S|$ on $K^S$ over any field
$K$. -/
theorem finrank_add_finrank_dotOrthogonal (U : Submodule K (S → K)) :
    Module.finrank K U + Module.finrank K U.dotOrthogonal = Fintype.card S := by
  classical
  have heq : Module.finrank K U.dotOrthogonal = Module.finrank K U.dualAnnihilator := by
    rw [← map_dotOrthogonal_dotProductEquiv]
    exact (LinearEquiv.finrank_map_eq (dotProductEquiv K S) U.dotOrthogonal).symm
  rw [heq, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]

/-- The codimension $|S| - \dim_K(U^\perp)$ equals $\dim_K(U)$ on $K^S$. -/
theorem codim_dotOrthogonal (U : Submodule K (S → K)) :
    Fintype.card S - Module.finrank K U.dotOrthogonal = Module.finrank K U := by
  have h := finrank_add_finrank_dotOrthogonal U
  omega

/-- Double-orthogonal involutivity $(U^\perp)^\perp = U$ on a finite-dimensional coordinate space
$K^S$ over any field $K$. -/
@[simp, grind =]
theorem dotOrthogonal_dotOrthogonal (U : Submodule K (S → K)) :
    U.dotOrthogonal.dotOrthogonal = U := by
  classical
  ext x
  rw [mem_dotOrthogonal_iff, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x,
    ← map_dotOrthogonal_dotProductEquiv]
  simp only [Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

/-- Injectivity of `Submodule.dotOrthogonal` on $K^S$: $U^\perp = V^\perp \iff U = V$. -/
theorem dotOrthogonal_inj {U V : Submodule K (S → K)} :
    U.dotOrthogonal = V.dotOrthogonal ↔ U = V :=
  ⟨fun h ↦ by rw [← dotOrthogonal_dotOrthogonal U, h, dotOrthogonal_dotOrthogonal V],
    congr_arg _⟩

/-- The dot-product orthogonal complement of the full coordinate space $K^S$ over any field $K$ and
finite index type $S$ is trivial: $\top^\perp = \bot$. -/
@[simp, grind =]
lemma dotOrthogonal_top : (⊤ : Submodule K (S → K)).dotOrthogonal = ⊥ := by
  rw [← dotOrthogonal_inj, dotOrthogonal_dotOrthogonal, dotOrthogonal_bot]

end FieldDuality

section RealEuclidean

variable {n : ℕ}

/-- On $\mathbb{R}^n$, any subspace $U$ meets its dot-product orthogonal complement trivially:
$U \sqcap U^\perp = \bot$. -/
lemma inf_dotOrthogonal_eq_bot (U : Submodule ℝ (Fin n → ℝ)) : U ⊓ U.dotOrthogonal = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hxU, hxO⟩
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ mul_self_nonneg (x r))).mp (hxO x hxU)
  rw [Submodule.mem_bot]; ext r; exact mul_self_eq_zero.mp (hsq r (Finset.mem_univ r))

end RealEuclidean

end Submodule

end DotOrthogonal

section SupportIndexedTropicalPolynomial

/-- A support-indexed tropical polynomial on $\mathbb{R}^n$ in the max-plus convention, specified by
a finite exponent support $\mathcal{W} \subset \mathbb{R}^n$ and a real coefficient map
$w \mapsto a_w$ representing $f(x) = \max_{w \in \mathcal{W}} (a_w + x \cdot w)$. -/
@[ext]
structure TropicalPolynomial (n : ℕ) where
  /-- Finite set of exponent vectors $\mathcal{W} \subset \mathbb{R}^n$. -/
  support : Finset (Fin n → ℝ)
  /-- Real coefficient map $w \mapsto a_w$. -/
  coeff : (Fin n → ℝ) → ℝ

namespace TropicalPolynomial

variable {n : ℕ}

private lemma continuous_dotProduct_const (v : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ dotProduct v x) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

/-- Monomial evaluation $a_w + x \cdot w$ of $f$ at exponent $w$ and point $x \in \mathbb{R}^n$. -/
def monomialEval (f : TropicalPolynomial n) (w x : Fin n → ℝ) : ℝ := f.coeff w + dotProduct x w

/-- Pointwise evaluation formula for `TropicalPolynomial.monomialEval`. -/
@[simp, grind =] lemma monomialEval_apply (f : TropicalPolynomial n) (w x : Fin n → ℝ) :
    f.monomialEval w x = f.coeff w + dotProduct x w := rfl

/-- Tropical evaluation $f(x) = \max_{w \in \mathcal{W}} (a_w + x \cdot w)$ when
$\mathcal{W} \neq \emptyset$ (and $0$ when $\mathcal{W} = \emptyset$). -/
noncomputable def eval (f : TropicalPolynomial n) (x : Fin n → ℝ) : ℝ :=
  if h : f.support.Nonempty then f.support.sup' h (fun w ↦ f.coeff w + dotProduct x w) else 0

/-- Defining formula for `TropicalPolynomial.eval`. -/
lemma eval_def (f : TropicalPolynomial n) (x : Fin n → ℝ) :
    f.eval x =
      if h : f.support.Nonempty then f.support.sup' h (fun w ↦ f.coeff w + dotProduct x w) else 0 :=
  rfl

/-- When `f.support` is nonempty, `f.eval x` equals the finite supremum of `f.coeff w + x ⬝ᵥ w`. -/
lemma eval_eq_sup' {f : TropicalPolynomial n} (h : f.support.Nonempty) (x : Fin n → ℝ) :
    f.eval x = f.support.sup' h (fun w ↦ f.coeff w + dotProduct x w) := by simp [eval, h]

/-- When `f.support = ∅`, `f.eval x` defaults to `0`. -/
@[simp] lemma eval_of_support_eq_empty {f : TropicalPolynomial n} (hf : f.support = ∅)
    (x : Fin n → ℝ) : f.eval x = 0 := by simp [eval, hf]

/-- Dual lifting height $\mu(w) = -a_w$ associated to the coefficients of $f$. -/
def dualLifting (f : TropicalPolynomial n) (w : Fin n → ℝ) : ℝ := -f.coeff w

/-- Pointwise evaluation formula for `TropicalPolynomial.dualLifting`. -/
@[simp, grind =] lemma dualLifting_apply (f : TropicalPolynomial n) (w : Fin n → ℝ) :
    f.dualLifting w = -f.coeff w := rfl

/-- The Newton polytope $\Delta(f) = \mathrm{conv}_{\mathbb{R}}(\mathrm{supp}(f)) \subseteq
\mathbb{R}^n$. -/
def newtonPolytope (f : TropicalPolynomial n) : Set (Fin n → ℝ) :=
  convexHull ℝ (f.support : Set (Fin n → ℝ))

/-- Defining formula for `TropicalPolynomial.newtonPolytope`. -/
@[simp] lemma newtonPolytope_eq (f : TropicalPolynomial n) :
    f.newtonPolytope = convexHull ℝ (f.support : Set (Fin n → ℝ)) := rfl

/-- Finite set $\mathcal{A}(f, x) \subseteq \mathrm{supp}(f)$ of active monomials at $x$. -/
noncomputable def activeMonomials (f : TropicalPolynomial n) (x : Fin n → ℝ) :
    Finset (Fin n → ℝ) := by
  classical
  exact f.support.filter (fun w ↦ ∀ w' ∈ f.support,
    f.coeff w' + dotProduct x w' ≤ f.coeff w + dotProduct x w)

/-- Membership characterization for `TropicalPolynomial.activeMonomials`. -/
@[simp, grind =] lemma mem_activeMonomials {f : TropicalPolynomial n} {x w : Fin n → ℝ} :
    w ∈ f.activeMonomials x ↔ w ∈ f.support ∧
      ∀ w' ∈ f.support, f.coeff w' + dotProduct x w' ≤ f.coeff w + dotProduct x w := by
  classical simp [activeMonomials]

/-- Dual cell polytope $\Delta_x(f) = \mathrm{conv}_{\mathbb{R}}(\mathcal{A}(f, x)) \subseteq
\mathbb{R}^n$. -/
noncomputable def dualCellPolytope (f : TropicalPolynomial n) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  convexHull ℝ (f.activeMonomials x : Set (Fin n → ℝ))

/-- Defining formula for `TropicalPolynomial.dualCellPolytope`. -/
@[simp] lemma dualCellPolytope_eq (f : TropicalPolynomial n) (x : Fin n → ℝ) :
    f.dualCellPolytope x = convexHull ℝ (f.activeMonomials x : Set (Fin n → ℝ)) := rfl

/-- Point $x \in \mathbb{R}^n$ is a tropical hypersurface point if $2 \le |\mathcal{A}(f, x)|$. -/
def IsHypersurfacePoint (f : TropicalPolynomial n) (x : Fin n → ℝ) : Prop :=
  2 ≤ (f.activeMonomials x).card

/-- Equivalence unfolding `TropicalPolynomial.IsHypersurfacePoint`. -/
@[simp, grind =] lemma isHypersurfacePoint_iff {f : TropicalPolynomial n} {x : Fin n → ℝ} :
    f.IsHypersurfacePoint x ↔ 2 ≤ (f.activeMonomials x).card := Iff.rfl

/-- Corner-locus tropical hypersurface $\mathcal{H}(f) = \{x \in \mathbb{R}^n \mid
|\mathcal{A}(f, x)| \ge 2\}$. -/
def hypersurface (f : TropicalPolynomial n) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | 2 ≤ (f.activeMonomials x).card}

/-- Defining formula for `TropicalPolynomial.hypersurface`. -/
lemma hypersurface_def (f : TropicalPolynomial n) :
    f.hypersurface = {x : Fin n → ℝ | 2 ≤ (f.activeMonomials x).card} := rfl

/-- Membership characterization for `TropicalPolynomial.hypersurface`. -/
@[simp, grind =] lemma mem_hypersurface_iff {f : TropicalPolynomial n} {x : Fin n → ℝ} :
    x ∈ f.hypersurface ↔ 2 ≤ (f.activeMonomials x).card := Iff.rfl

/-- Membership in `f.hypersurface` coincides with `f.IsHypersurfacePoint x`. -/
lemma mem_hypersurface_iff_isHypersurfacePoint {f : TropicalPolynomial n} {x : Fin n → ℝ} :
    x ∈ f.hypersurface ↔ f.IsHypersurfacePoint x := Iff.rfl

/-- Closed polyhedral cell $\xi(f, B)$ where every $w \in B$ dominates `f.support`. -/
def closedCell (f : TropicalPolynomial n) (B : Finset (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ w ∈ B, ∀ w' ∈ f.support,
    f.coeff w' + dotProduct x w' ≤ f.coeff w + dotProduct x w}

/-- Defining formula for `TropicalPolynomial.closedCell`. -/
lemma closedCell_def (f : TropicalPolynomial n) (B : Finset (Fin n → ℝ)) :
    f.closedCell B = {x : Fin n → ℝ | ∀ w ∈ B, ∀ w' ∈ f.support,
      f.coeff w' + dotProduct x w' ≤ f.coeff w + dotProduct x w} := rfl

/-- Membership characterization for `TropicalPolynomial.closedCell`. -/
@[simp, grind =] lemma mem_closedCell {f : TropicalPolynomial n} {B : Finset (Fin n → ℝ)}
    {x : Fin n → ℝ} : x ∈ f.closedCell B ↔
      ∀ w ∈ B, ∀ w' ∈ f.support, f.coeff w' + dotProduct x w' ≤ f.coeff w + dotProduct x w :=
  Iff.rfl

/-- Open polyhedral stratum
$\xi^\circ(f, B) = \{x \in \mathbb{R}^n \mid \mathcal{A}(f, x) = B\}$. -/
def openStratum (f : TropicalPolynomial n) (B : Finset (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | f.activeMonomials x = B}

/-- Defining formula for `TropicalPolynomial.openStratum`. -/
lemma openStratum_def (f : TropicalPolynomial n) (B : Finset (Fin n → ℝ)) :
    f.openStratum B = {x : Fin n → ℝ | f.activeMonomials x = B} := rfl

/-- Membership characterization for `TropicalPolynomial.openStratum`. -/
@[simp, grind =] lemma mem_openStratum {f : TropicalPolynomial n} {B : Finset (Fin n → ℝ)}
    {x : Fin n → ℝ} : x ∈ f.openStratum B ↔ f.activeMonomials x = B := Iff.rfl

/-- Common polyhedral intersection cell $\bigcap_{i=1}^r \xi(f_i, B_i)$. -/
def intersectionCell {r : ℕ} (f : Fin r → TropicalPolynomial n)
    (B : Fin r → Finset (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i, x ∈ (f i).closedCell (B i)}

/-- Defining formula for `TropicalPolynomial.intersectionCell`. -/
lemma intersectionCell_def {r : ℕ} (f : Fin r → TropicalPolynomial n)
    (B : Fin r → Finset (Fin n → ℝ)) :
    intersectionCell f B = {x : Fin n → ℝ | ∀ i, x ∈ (f i).closedCell (B i)} := rfl

/-- Membership characterization for `TropicalPolynomial.intersectionCell`. -/
@[simp, grind =] lemma mem_intersectionCell {r : ℕ} {f : Fin r → TropicalPolynomial n}
    {B : Fin r → Finset (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ intersectionCell f B ↔ ∀ i, x ∈ (f i).closedCell (B i) := Iff.rfl

/-- `intersectionCell f B` is the indexed intersection of the closed cells
`(f i).closedCell (B i)`. -/
lemma intersectionCell_eq_iInter {r : ℕ} (f : Fin r → TropicalPolynomial n)
    (B : Fin r → Finset (Fin n → ℝ)) :
    intersectionCell f B = ⋂ i, (f i).closedCell (B i) := by ext x; simp

/-- Tropicalizing `f.monomialEval w x` yields `trop (f.coeff w) * trop (dotProduct x w)`. -/
@[simp] lemma trop_monomialEval (f : TropicalPolynomial n) (w x : Fin n → ℝ) :
    MaxTropical.trop (f.monomialEval w x) =
      MaxTropical.trop (f.coeff w) * MaxTropical.trop (dotProduct x w) :=
  MaxTropical.trop_add (f.coeff w) (dotProduct x w)

/-- In `MaxTropical ℝ`, evaluating a tropical polynomial with nonempty support equals the finite
supremum of the tropical monomial products $\mathrm{trop}(a_w) \cdot \mathrm{trop}(x \cdot w)$. -/
theorem trop_eval_eq_sup' {f : TropicalPolynomial n} (h : f.support.Nonempty) (x : Fin n → ℝ) :
    MaxTropical.trop (f.eval x) = f.support.sup' h
      (fun w ↦ MaxTropical.trop (f.coeff w) * MaxTropical.trop (dotProduct x w)) := by
  rw [eval_eq_sup' h]; exact Finset.apply_sup'_eq_sup'_comp h _ (fun _ _ ↦ rfl)

/-- Every active monomial at $x$ belongs to `f.support`. -/
lemma activeMonomials_subset_support (f : TropicalPolynomial n) (x : Fin n → ℝ) :
    f.activeMonomials x ⊆ f.support := fun _ hw ↦ (mem_activeMonomials.mp hw).1

/-- For every $w \in \mathrm{supp}(f)$, `f.coeff w + x ⬝ᵥ w ≤ f.eval x`. -/
lemma coeff_add_dotProduct_le_eval {f : TropicalPolynomial n} {w : Fin n → ℝ}
    (hw : w ∈ f.support) (x : Fin n → ℝ) : f.coeff w + dotProduct x w ≤ f.eval x := by
  rw [eval_eq_sup' ⟨w, hw⟩]; exact Finset.le_sup' (fun w' ↦ f.coeff w' + dotProduct x w') hw

/-- The Newton polytope `f.newtonPolytope` is convex. -/
lemma convex_newtonPolytope (f : TropicalPolynomial n) : Convex ℝ f.newtonPolytope :=
  convex_convexHull ℝ _

/-- Every dual cell polytope `f.dualCellPolytope x` is convex. -/
lemma convex_dualCellPolytope (f : TropicalPolynomial n) (x : Fin n → ℝ) :
    Convex ℝ (f.dualCellPolytope x) := convex_convexHull ℝ _

/-- Every dual cell polytope `f.dualCellPolytope x` is contained in `f.newtonPolytope`. -/
lemma dualCellPolytope_subset_newtonPolytope (f : TropicalPolynomial n) (x : Fin n → ℝ) :
    f.dualCellPolytope x ⊆ f.newtonPolytope :=
  convexHull_mono (f.activeMonomials_subset_support x)

/-- Whenever `f.support` is nonempty, `f.activeMonomials x` is nonempty at every $x$. -/
theorem activeMonomials_nonempty (f : TropicalPolynomial n) (hf : f.support.Nonempty)
    (x : Fin n → ℝ) : (f.activeMonomials x).Nonempty := by
  obtain ⟨w, hw, hmax⟩ := f.support.exists_max_image (fun w ↦ f.coeff w + dotProduct x w) hf
  exact ⟨w, mem_activeMonomials.mpr ⟨hw, hmax⟩⟩

/-- An exponent $w \in \mathrm{supp}(f)$ is active at $x$ iff its monomial evaluation equals
`f.eval x`. -/
theorem mem_activeMonomials_iff_eq_eval (f : TropicalPolynomial n) (x : Fin n → ℝ)
    {w : Fin n → ℝ} (hw : w ∈ f.support) :
    w ∈ f.activeMonomials x ↔ f.monomialEval w x = f.eval x := by
  have hne : f.support.Nonempty := ⟨w, hw⟩
  rw [mem_activeMonomials, monomialEval_apply]
  refine ⟨fun h ↦ le_antisymm (coeff_add_dotProduct_le_eval hw x) ?_,
    fun h ↦ ⟨hw, fun w' hw' ↦ by rw [h]; exact coeff_add_dotProduct_le_eval hw' x⟩⟩
  rw [eval_eq_sup' hne]; exact Finset.sup'_le hne _ h.2

/-- $x \in \mathcal{H}(f)$ iff two distinct exponents in `f.activeMonomials x` attain the max. -/
theorem mem_hypersurface_iff_exists_ne (f : TropicalPolynomial n) (x : Fin n → ℝ) :
    x ∈ f.hypersurface ↔ ∃ w₁ ∈ f.activeMonomials x, ∃ w₂ ∈ f.activeMonomials x, w₁ ≠ w₂ := by
  rw [mem_hypersurface_iff, Nat.succ_le_iff, Finset.one_lt_card_iff]
  exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ha, hb, h⟩⟩

/-- Every open stratum `f.openStratum B` is contained in the closed cell `f.closedCell B`. -/
lemma openStratum_subset_closedCell (f : TropicalPolynomial n) (B : Finset (Fin n → ℝ)) :
    f.openStratum B ⊆ f.closedCell B := by
  intro x hx w hw w' hw'; rw [mem_openStratum] at hx; rw [← hx, mem_activeMonomials] at hw
  exact hw.2 w' hw'

/-- For $B \subseteq \mathrm{supp}(f)$, $x \in \xi(f, B)$ iff $B \subseteq \mathcal{A}(f, x)$. -/
theorem mem_closedCell_iff_subset_activeMonomials {f : TropicalPolynomial n}
    {B : Finset (Fin n → ℝ)} (hB : B ⊆ f.support) {x : Fin n → ℝ} :
    x ∈ f.closedCell B ↔ B ⊆ f.activeMonomials x := by
  rw [mem_closedCell, Finset.subset_iff]
  exact ⟨fun h w hw ↦ mem_activeMonomials.mpr ⟨hB hw, h w hw⟩,
    fun h w hw w' hw' ↦ (mem_activeMonomials.mp (h hw)).2 w' hw'⟩

private lemma closedCell_eq_biInter_halfspaces (f : TropicalPolynomial n)
    (B : Finset (Fin n → ℝ)) :
    f.closedCell B = ⋂ w ∈ B, ⋂ u ∈ f.support,
      {x : Fin n → ℝ | dotProduct (u - w) x ≤ f.coeff w - f.coeff u} := by
  ext x; simp only [mem_closedCell, Set.mem_iInter, Set.mem_ofPred_eq, sub_dotProduct]
  refine forall₄_congr fun w _ u _ ↦ ?_
  rw [dotProduct_comm u x, dotProduct_comm w x]; constructor <;> intro h <;> linarith

/-- Every closed polyhedral cell $\xi(f, B) \subseteq \mathbb{R}^n$ is convex. -/
theorem convex_closedCell (f : TropicalPolynomial n) (B : Finset (Fin n → ℝ)) :
    Convex ℝ (f.closedCell B) := by
  rw [closedCell_eq_biInter_halfspaces]
  refine convex_iInter fun w ↦ convex_iInter fun _ ↦ convex_iInter fun u ↦ convex_iInter fun _ ↦ ?_
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := dotProduct (u - w), map_add' := dotProduct_add (u - w),
      map_smul' := fun c y ↦ dotProduct_smul c (u - w) y }
  exact convex_halfSpace_le L.isLinear (f.coeff w - f.coeff u)

/-- Every closed polyhedral cell $\xi(f, B) \subseteq \mathbb{R}^n$ is topologically closed. -/
theorem isClosed_closedCell (f : TropicalPolynomial n) (B : Finset (Fin n → ℝ)) :
    IsClosed (f.closedCell B) := by
  rw [closedCell_eq_biInter_halfspaces]
  exact isClosed_biInter fun w _ ↦ isClosed_biInter fun u _ ↦
    isClosed_le (continuous_dotProduct_const (u - w)) continuous_const

/-- Every polyhedral intersection cell $\bigcap_i \xi(f_i, B_i)$ is convex. -/
theorem convex_intersectionCell {r : ℕ} (f : Fin r → TropicalPolynomial n)
    (B : Fin r → Finset (Fin n → ℝ)) : Convex ℝ (intersectionCell f B) := by
  rw [intersectionCell_eq_iInter]; exact convex_iInter fun i ↦ (f i).convex_closedCell (B i)

/-- Every polyhedral intersection cell $\bigcap_i \xi(f_i, B_i)$ is topologically closed. -/
theorem isClosed_intersectionCell {r : ℕ} (f : Fin r → TropicalPolynomial n)
    (B : Fin r → Finset (Fin n → ℝ)) : IsClosed (intersectionCell f B) := by
  rw [intersectionCell_eq_iInter]; exact isClosed_iInter fun i ↦ (f i).isClosed_closedCell (B i)

/-- For $B \subseteq \mathrm{supp}(f)$, $x \in \xi(f, B)$, and $w \in B$, the monomial evaluation
at $w$ attains `f.eval x`. -/
lemma eq_monomialEval_of_mem_closedCell {f : TropicalPolynomial n} {B : Finset (Fin n → ℝ)}
    (hB : B ⊆ f.support) {x : Fin n → ℝ} (hx : x ∈ f.closedCell B) {w : Fin n → ℝ} (hw : w ∈ B) :
    f.monomialEval w x = f.eval x :=
  (f.mem_activeMonomials_iff_eq_eval x (hB hw)).mp (mem_activeMonomials.mpr ⟨hB hw, hx w hw⟩)

/-- For $B \subseteq \mathrm{supp}(f)$ and $x, y \in \xi(f, B)$, $x - y$ is dot-orthogonal to
$\mathrm{span}_{\mathbb{R}}\{w_2 - w_1 \mid w_1 \in B \land w_2 \in B\}$. -/
theorem sub_dotProduct_eq_zero_of_mem_span_sub {f : TropicalPolynomial n}
    {B : Finset (Fin n → ℝ)} (hB : B ⊆ f.support) {x y : Fin n → ℝ}
    (hx : x ∈ f.closedCell B) (hy : y ∈ f.closedCell B) {v : Fin n → ℝ}
    (hv : v ∈ Submodule.span ℝ {u : Fin n → ℝ | ∃ w₁ ∈ B, ∃ w₂ ∈ B, u = w₂ - w₁}) :
    dotProduct (x - y) v = 0 := by
  refine Submodule.span_induction ?_ (dotProduct_zero (x - y))
    (fun u w _ _ hu hw ↦ by rw [dotProduct_add, hu, hw, add_zero])
    (fun c u _ hu ↦ by rw [dotProduct_smul, hu, smul_zero]) hv
  rintro u ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  have hx12 : f.monomialEval w₁ x = f.monomialEval w₂ x := by
    rw [eq_monomialEval_of_mem_closedCell hB hx hw₁, eq_monomialEval_of_mem_closedCell hB hx hw₂]
  have hy12 : f.monomialEval w₁ y = f.monomialEval w₂ y := by
    rw [eq_monomialEval_of_mem_closedCell hB hy hw₁, eq_monomialEval_of_mem_closedCell hB hy hw₂]
  simp only [monomialEval_apply] at hx12 hy12
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]; linarith

/-- Equivalent `vectorSpan` form of cell-difference orthogonality: for
$B \subseteq \mathrm{supp}(f)$ and $x, y \in \xi(f, B)$, $x - y$ is orthogonal to
$\mathrm{vectorSpan}_{\mathbb{R}}(B)$. -/
theorem sub_dotProduct_eq_zero_of_mem_vectorSpan {f : TropicalPolynomial n}
    {B : Finset (Fin n → ℝ)} (hB : B ⊆ f.support) {x y : Fin n → ℝ}
    (hx : x ∈ f.closedCell B) (hy : y ∈ f.closedCell B)
    {v : Fin n → ℝ} (hv : v ∈ vectorSpan ℝ (B : Set (Fin n → ℝ))) :
    dotProduct (x - y) v = 0 := by
  apply sub_dotProduct_eq_zero_of_mem_span_sub hB hx hy
  rw [vectorSpan_def] at hv
  refine Submodule.span_mono (fun u hu ↦ ?_) hv
  rcases Set.mem_vsub.mp hu with ⟨w₂, hw₂, w₁, hw₁, rfl⟩; exact ⟨w₁, hw₁, w₂, hw₂, rfl⟩

/-- On an intersection cell $\bigcap_i \xi(f_i, B_i)$ with $B_i \subseteq \mathrm{supp}(f_i)$,
$x - y$ is orthogonal to $\mathrm{vectorSpan}_{\mathbb{R}}(B_j)$ for every $j$. -/
theorem sub_dotProduct_eq_zero_of_mem_intersectionCell {r : ℕ}
    {f : Fin r → TropicalPolynomial n} {B : Fin r → Finset (Fin n → ℝ)}
    (hB : ∀ i, B i ⊆ (f i).support) {x y : Fin n → ℝ}
    (hx : x ∈ intersectionCell f B) (hy : y ∈ intersectionCell f B) (j : Fin r)
    {v : Fin n → ℝ} (hv : v ∈ vectorSpan ℝ (B j : Set (Fin n → ℝ))) :
    dotProduct (x - y) v = 0 :=
  sub_dotProduct_eq_zero_of_mem_vectorSpan (hB j)
    (mem_intersectionCell.mp hx j) (mem_intersectionCell.mp hy j) hv

end TropicalPolynomial

end SupportIndexedTropicalPolynomial
