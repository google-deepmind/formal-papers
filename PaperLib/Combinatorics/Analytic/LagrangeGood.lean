module

public import PaperLib.Combinatorics.Analytic.MultivariateLagrangePicard
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import PaperLib.Combinatorics.Analytic.MultivariateLagrangeInversion
import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Good's Multivariate Lagrange Inversion and Arborescent Lagrange Inversion

This module specializes the multivariate implicit tree power series $T_i(X) = X_i \Phi_i(T(X))$
and Good's multivariate Lagrange inversion theorem from `MultivariateLagrangePicard` and
`MultivariateLagrangeInversion` to `Fin m`, and develops directed rooted arborescences on
$\{0, \dots, m\}$, the directed matrix-tree determinant formula, and the arborescent multivariate
Lagrange inversion formula.

## Main declarations

- `MvPowerSeries.implicitTreeSeries`, `MvPowerSeries.implicitTreeSeries_eq_multivariateLagrange`,
  `MvPowerSeries.constantCoeff_implicitTreeSeries`,
  `MvPowerSeries.hasSubst_implicitTreeSeries`, `MvPowerSeries.implicitTreeSeries_eq_X_mul_subst`,
  `MvPowerSeries.eq_implicitTreeSeries_iff`, `MvPowerSeries.existsUnique_implicitTreeSeries`,
  `MvPowerSeries.map_implicitTreeSeries`, `MvPowerSeries.map_implicitTreeSeries_apply`:
  `Fin m` specialization, existence, uniqueness, and functoriality for multivariate implicit tree
  power series.
- `MvPowerSeries.goodLagrangeJacobian`, `MvPowerSeries.goodLagrangeJacobian_eq_goodJacobian`,
  `MvPowerSeries.goodLagrangeJacobian_def`, `MvPowerSeries.goodLagrangeJacobian_apply`,
  `MvPowerSeries.coeff_subst_implicitTreeSeries`:
  Good's multivariate Lagrange inversion theorem on `Fin m`.
- `Combinatorics.DirectedArborescence`, `Combinatorics.DirectedArborescence.path`,
  `Combinatorics.DirectedArborescence.path_parent`, `Combinatorics.treeDerivative`,
  `Combinatorics.treeDerivative_def`, `Combinatorics.treeDerivative_path`,
  `Combinatorics.det_directedLaplacian_eq_sum_arborescence`:
  directed rooted arborescences, tree differential operators, and the directed matrix-tree theorem.
- `MvPowerSeries.mul_coeff_subst_implicitTreeSeries_eq_sum_arborescence`,
  `MvPowerSeries.coeff_subst_implicitTreeSeries_finOne`,
  `Combinatorics.card_directedArborescence_two`,
  `MvPowerSeries.mul_coeff_subst_implicitTreeSeries_finTwo`:
  arborescent multivariate Lagrange inversion and concrete low-dimensional witnesses.

## References

* Jochem Hoogendijk, Ivan Kryven, Rik Versendaal, *A limit theorem for the total progeny
  distribution of multi-type branching processes*, arXiv:2503.22518 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace MvPowerSeries

/-! ### Multivariate implicit tree power series -/

section ImplicitTree

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The multivariate implicit tree power series family $T_\Phi = (T_0, \dots, T_{m-1})$ attached
to $\Phi = (\Phi_0, \dots, \Phi_{m-1})$ over any commutative ring $R$, satisfying $T_i(0) = 0$
and $T_i(X) = X_i \cdot \Phi_i(T(X))$ for every $i \in \mathrm{Fin}\, m$. -/
@[expose] noncomputable def implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R) :
    Fin m → MvPowerSeries (Fin m) R :=
  multivariateLagrange Φ

/-- `MvPowerSeries.implicitTreeSeries` is the `Fin m` specialization of
`MvPowerSeries.multivariateLagrange`. -/
theorem implicitTreeSeries_eq_multivariateLagrange (Φ : Fin m → MvPowerSeries (Fin m) R) :
    implicitTreeSeries Φ = multivariateLagrange Φ := rfl

/-- The constant coefficient of each component `MvPowerSeries.implicitTreeSeries Φ i` is `0`. -/
@[simp, grind =]
theorem constantCoeff_implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R) (i : Fin m) :
    constantCoeff (implicitTreeSeries Φ i) = 0 :=
  constantCoeff_multivariateLagrange Φ i

/-- Because every component of `implicitTreeSeries Φ` has zero constant term, it may be
substituted into arbitrary multivariate formal power series over $R$. -/
theorem hasSubst_implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R) :
    HasSubst (implicitTreeSeries Φ) :=
  hasSubst_multivariateLagrange Φ

/-- Each component of `MvPowerSeries.implicitTreeSeries Φ` satisfies the multivariate implicit
functional equation $T_i(X) = X_i \cdot \Phi_i(T(X))$. -/
theorem implicitTreeSeries_eq_X_mul_subst (Φ : Fin m → MvPowerSeries (Fin m) R) (i : Fin m) :
    implicitTreeSeries Φ i = X i * (Φ i).subst (implicitTreeSeries Φ) :=
  multivariateLagrange_eq_X_mul_subst Φ i

/-- **Uniqueness characterization of multivariate implicit tree series.** Over any commutative
ring $R$, a family $T : \mathrm{Fin}\, m \to R\llbracket X_0, \dots, X_{m-1} \rrbracket$ equals
`implicitTreeSeries Φ` if and only if $T_i = X_i \cdot \Phi_i(T)$ for all $i \in \mathrm{Fin}\, m$.
-/
theorem eq_implicitTreeSeries_iff (Φ : Fin m → MvPowerSeries (Fin m) R)
    {T : Fin m → MvPowerSeries (Fin m) R} :
    T = implicitTreeSeries Φ ↔ ∀ i, T i = X i * (Φ i).subst T := by
  refine (eq_multivariateLagrange_iff Φ).trans ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  rw [h i, map_mul, constantCoeff_X, zero_mul]

/-- **Existence and uniqueness for multivariate implicit tree systems.** Over any commutative ring
$R$ and for any family $\Phi : \mathrm{Fin}\, m \to R\llbracket X_0, \dots, X_{m-1} \rrbracket$,
there exists a unique family $T$ satisfying $T_i = X_i \cdot \Phi_i(T)$ for all $i$. -/
theorem existsUnique_implicitTreeSeries (Φ : Fin m → MvPowerSeries (Fin m) R) :
    ∃! T : Fin m → MvPowerSeries (Fin m) R, ∀ i, T i = X i * (Φ i).subst T :=
  ⟨implicitTreeSeries Φ, (eq_implicitTreeSeries_iff Φ).mp rfl,
    fun _ h ↦ (eq_implicitTreeSeries_iff Φ).mpr h⟩

/-- Applying a ring homomorphism to coefficients commutes with `MvPowerSeries.implicitTreeSeries`.
-/
theorem map_implicitTreeSeries {S : Type*} [CommRing S] (f : R →+* S)
    (Φ : Fin m → MvPowerSeries (Fin m) R) :
    (fun i ↦ (implicitTreeSeries Φ i).map f) = implicitTreeSeries (fun i ↦ (Φ i).map f) :=
  map_multivariateLagrange f Φ

/-- Componentwise compatibility of `MvPowerSeries.implicitTreeSeries` with coefficient ring
homomorphisms. -/
@[simp]
theorem map_implicitTreeSeries_apply {S : Type*} [CommRing S] (f : R →+* S)
    (Φ : Fin m → MvPowerSeries (Fin m) R) (i : Fin m) :
    (implicitTreeSeries Φ i).map f = implicitTreeSeries (fun j ↦ (Φ j).map f) i :=
  congrFun (map_implicitTreeSeries f Φ) i

end ImplicitTree

/-! ### Good's Multivariate Lagrange Inversion Theorem -/

section GoodLagrange

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The Jacobian-type matrix $K(\Phi)_{i, j} := \delta_{i, j} - X_i \Phi_i(X)^{-1}
\frac{\partial \Phi_i}{\partial X_j}$ appearing in Good's multivariate Lagrange inversion
formula. -/
@[expose] noncomputable def goodLagrangeJacobian (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R) :=
  goodJacobian Φ hΦ

/-- `MvPowerSeries.goodLagrangeJacobian` is the `Fin m` specialization of
`MvPowerSeries.goodJacobian`. -/
theorem goodLagrangeJacobian_eq_goodJacobian (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    goodLagrangeJacobian Φ hΦ = goodJacobian Φ hΦ := rfl

/-- Definitional unfolding of `MvPowerSeries.goodLagrangeJacobian`. -/
theorem goodLagrangeJacobian_def (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    goodLagrangeJacobian Φ hΦ = Matrix.of fun i j ↦
      (if i = j then 1 else 0) -
        X i * ((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹).val * pderiv j (Φ i) := by
  ext i j; simp [goodLagrangeJacobian, goodJacobian_apply]

/-- Entrywise evaluation of `MvPowerSeries.goodLagrangeJacobian`. -/
@[simp, grind =]
theorem goodLagrangeJacobian_apply (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i j : Fin m) :
    goodLagrangeJacobian Φ hΦ i j =
      (if i = j then 1 else 0) -
        X i * ((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹).val * pderiv j (Φ i) :=
  goodJacobian_apply Φ hΦ i j

/-- **Good's Multivariate Lagrange Inversion Theorem (Good 1960).** Over any commutative
$\mathbb{Q}$-algebra $R$, if $\Phi = (\Phi_0, \dots, \Phi_{m-1})$ has unit constant terms and
$T_\Phi = \mathrm{implicitTreeSeries}\,\Phi$ solves $T_i(X) = X_i \Phi_i(T(X))$, then for
every $F \in R\llbracket X_0, \dots, X_{m-1} \rrbracket$ and every $n \in \mathbb{N}^m$,
$$[X^n] F(T_\Phi(X)) = [X^n]\Bigl(F(X) \det K(\Phi) \prod_{i=0}^{m-1} \Phi_i(X)^{n_i}\Bigr).$$ -/
theorem coeff_subst_implicitTreeSeries [Algebra ℚ R] (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (F : MvPowerSeries (Fin m) R) (n : Fin m →₀ ℕ) :
    coeff n (F.subst (implicitTreeSeries Φ)) =
      coeff n (F * (goodLagrangeJacobian Φ hΦ).det * ∏ i : Fin m, Φ i ^ (n i)) :=
  coeff_subst_multivariateLagrange Φ hΦ F n

end GoodLagrange

end MvPowerSeries

/-! ### Directed Arborescences, Tree Derivatives, and Arborescent Lagrange Inversion -/

namespace Combinatorics

/-- A directed rooted arborescence on vertex set $\{0, 1, \dots, m\}$ rooted at $0$, represented by
the parent function `parent : Fin m → Fin (m + 1)` assigning each non-root vertex `i.val + 1`
(`i : Fin m`) to its parent `parent i` such that iterating the parent map reaches `0` within `m`
steps. -/
@[ext]
structure DirectedArborescence (m : ℕ) where
  /-- Parent vertex in `{0, 1, ..., m}` of each non-root vertex `i.val + 1`. -/
  parent : Fin m → Fin (m + 1)
  /-- Acyclicity: repeated traversal of `parent` from `i.val + 1` reaches `0` in at most `m`
  steps. -/
  acyclic : ∀ i : Fin m, ∃ k ≤ m,
    (Nat.iterate (fun v : Fin (m + 1) ↦
      if hv : v.val = 0 then 0 else parent ⟨v.val - 1, by omega⟩) k ⟨i.val + 1, by omega⟩) = 0

/-- Decidable equality for `DirectedArborescence m`. -/
instance instDecidableEqDirectedArborescence (m : ℕ) : DecidableEq (DirectedArborescence m) :=
  fun T₁ T₂ ↦ if h : T₁.parent = T₂.parent then isTrue (DirectedArborescence.ext h)
    else isFalse fun h' ↦ h (congrArg DirectedArborescence.parent h')

/-- Fintype instance for `DirectedArborescence m`. -/
instance instFintypeDirectedArborescence (m : ℕ) : Fintype (DirectedArborescence m) :=
  Fintype.ofEquiv
    { p : Fin m → Fin (m + 1) // ∀ i : Fin m, ∃ k ≤ m,
      (Nat.iterate (fun v : Fin (m + 1) ↦
        if hv : v.val = 0 then 0 else p ⟨v.val - 1, by omega⟩) k ⟨i.val + 1, by omega⟩) = 0 }
    { toFun := fun p ↦ ⟨p.val, p.property⟩, invFun := fun T ↦ ⟨T.parent, T.acyclic⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- The canonical directed path arborescence $m \to m - 1 \to \dots \to 1 \to 0$ on
$\{0, 1, \dots, m\}$. -/
@[expose] def DirectedArborescence.path (m : ℕ) : DirectedArborescence m where
  parent i := ⟨i.val, by omega⟩
  acyclic i := by
    let step : Fin (m + 1) → Fin (m + 1) := fun v ↦
      if hv : v.val = 0 then 0 else ⟨v.val - 1, by omega⟩
    have hiter : ∀ (k : ℕ) (v : Fin (m + 1)), (Nat.iterate step k v).val = v.val - k := fun k ↦ by
      induction k with
      | zero => intro v; simp
      | succ k ih => intro v; rw [Function.iterate_succ_apply, ih]; dsimp only [step]
                     split_ifs with hv <;> simp <;> omega
    refine ⟨i.val + 1, by omega, Fin.ext ?_⟩; rw [hiter]; simp

/-- The parent map of `Combinatorics.DirectedArborescence.path m` sends `i` (`i.val + 1`) to
`⟨i.val, _⟩`. -/
@[simp, grind =]
theorem DirectedArborescence.path_parent (m : ℕ) (i : Fin m) :
    (DirectedArborescence.path m).parent i = ⟨i.val, by omega⟩ := by
  simp [DirectedArborescence.path]

/-- The tree differential operator $\mathcal{D}_T(f_0, f_1, \dots, f_m) :=
\prod_{j=0}^m \Bigl(\prod_{i : \mathrm{parent}(i) = j} \frac{\partial}{\partial X_i}\Bigr) f_j$
associated to a parent map `parent : Fin m → Fin (m + 1)`. -/
@[expose] noncomputable def treeDerivative {R : Type*} [CommRing R] (m : ℕ)
    (parent : Fin m → Fin (m + 1)) (f : Fin (m + 1) → MvPowerSeries (Fin m) R) :
    MvPowerSeries (Fin m) R :=
  ∏ j : Fin (m + 1),
    (Finset.univ.filter fun i : Fin m ↦ parent i = j).toList.foldr
      (fun i acc ↦ MvPowerSeries.pderiv i acc) (f j)

/-- Definitional unfolding of `Combinatorics.treeDerivative`. -/
theorem treeDerivative_def {R : Type*} [CommRing R] (m : ℕ)
    (parent : Fin m → Fin (m + 1)) (f : Fin (m + 1) → MvPowerSeries (Fin m) R) :
    treeDerivative m parent f =
      ∏ j : Fin (m + 1),
        (Finset.univ.filter fun i : Fin m ↦ parent i = j).toList.foldr
          (fun i acc ↦ MvPowerSeries.pderiv i acc) (f j) := rfl

private theorem foldr_pderiv_singleton {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m) (g : MvPowerSeries (Fin m) R) :
    ({x} : Finset (Fin m)).toList.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) g =
      MvPowerSeries.pderiv x g := by simp

private theorem foldr_pderiv_empty {R : Type*} [CommRing R] {m : ℕ}
    (g : MvPowerSeries (Fin m) R) :
    (∅ : Finset (Fin m)).toList.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) g = g := by simp

private theorem iterate_le_of_exists_eq_zero {α : Type*} [Fintype α] [Zero α]
    (step : α → α) (x : α) (hex : ∃ n, Nat.iterate step n x = 0) :
    ∃ k < Fintype.card α, Nat.iterate step k x = 0 := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩; by_contra hge
  have hnotinj : ¬ Set.InjOn (fun r : ℕ ↦ Nat.iterate step r x)
      (Finset.range (Fintype.card α + 1)) := fun hinj ↦ by
    have hcard := Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_univ
      ((Finset.range (Fintype.card α + 1)).image (fun r ↦ Nat.iterate step r x))
    rw [Finset.card_range] at hcard; omega
  simp only [Set.InjOn, Finset.coe_range, Set.mem_Iio, not_forall] at hnotinj
  obtain ⟨r₁, hr₁, r₂, hr₂, heq, hne⟩ := hnotinj
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ hr₂ r₁ hr₁ heq.symm (Ne.symm hne) (by omega)
  have hper : ∀ t : ℕ, Nat.iterate step (r₁ + t) x = Nat.iterate step (r₂ + t) x := fun t ↦ by
    rw [Nat.add_comm r₁ t, Function.iterate_add_apply, heq,
      ← Function.iterate_add_apply, Nat.add_comm t r₂]
  have hk_lt := hper (Nat.find hex - r₂)
  rw [Nat.add_sub_cancel' (by omega), Nat.find_spec hex] at hk_lt
  exact Nat.find_min hex (by omega) hk_lt

/-- Evaluation of `Combinatorics.treeDerivative` on the directed path arborescence
$m \to m - 1 \to \dots \to 1 \to 0$. -/
theorem treeDerivative_path {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (f : Fin (m + 1) → MvPowerSeries (Fin m) R) :
    treeDerivative m (DirectedArborescence.path m).parent f =
      MvPowerSeries.pderiv ⟨0, hm⟩ (f 0) *
        (∏ k : Fin (m - 1),
          MvPowerSeries.pderiv ⟨k.val + 1, by omega⟩ (f ⟨k.val + 1, by omega⟩)) *
        f ⟨m, Nat.lt_succ_self m⟩ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [treeDerivative_def, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have h0 : (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (DirectedArborescence.path (m' + 1)).parent i = Fin.castSucc 0) = {⟨0, hm⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DirectedArborescence.path_parent,
      Finset.mem_singleton, Fin.ext_iff]
    rfl
  have hlast : (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (DirectedArborescence.path (m' + 1)).parent i = Fin.last (m' + 1)) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      DirectedArborescence.path_parent, Fin.ext_iff, Fin.val_last]; omega
  rw [h0, foldr_pderiv_singleton, hlast, foldr_pderiv_empty]; congr 1; congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (DirectedArborescence.path (m' + 1)).parent i = (k.succ).castSucc) =
      {⟨k.val + 1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DirectedArborescence.path_parent,
      Finset.mem_singleton, Fin.ext_iff]
    rfl
  rw [hk, foldr_pderiv_singleton]; rfl

/-- **Directed Matrix-Tree Theorem (Bender–Richmond / Tutte).** Over any commutative ring $A$, the
determinant of the $m \times m$ grounded outgoing Laplacian $L_{i, j} = \delta_{i, j}
\sum_{k=0}^m w_{i, k} - w_{i, j + 1}$ equals the weight sum over all $0$-rooted directed
arborescences on $\{0, 1, \dots, m\}$. -/
theorem det_directedLaplacian_eq_sum_arborescence {A : Type*} [CommRing A] {m : ℕ}
    (w : Fin m → Fin (m + 1) → A) :
    (Matrix.of fun i j : Fin m ↦
      if i = j then (∑ k : Fin (m + 1), w i k) - w i ⟨i.val + 1, by omega⟩
      else -w i ⟨j.val + 1, by omega⟩).det =
      ∑ T : DirectedArborescence m, ∏ i : Fin m, w i (T.parent i) := by
  classical
  let V := Fin (m + 1); let E := Fin m × Fin (m + 1)
  let G : DirectedMultigraph V E := { src := fun e ↦ ⟨e.1.val + 1, by omega⟩, tgt := fun e ↦ e.2 }
  let wt : E → A := fun e ↦ w e.1 e.2
  let eV : Fin m ≃ {v : V // v ≠ 0} :=
    { toFun := fun i ↦ ⟨⟨i.val + 1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
      invFun := fun v ↦ ⟨v.val.val - 1, by have hv := Fin.val_ne_of_ne v.property; omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (Fin.ext (by
        have hv := Fin.val_ne_of_ne v.property
        simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hv)])) }
  have hmat :
      (Matrix.of fun i j : Fin m ↦
        if i = j then (∑ k : Fin (m + 1), w i k) - w i ⟨i.val + 1, by omega⟩
        else -w i ⟨j.val + 1, by omega⟩) =
      ((G.outLaplacianMatrix wt).submatrix (fun x : {v : V // v ≠ 0} ↦ x.val)
        (fun x : {v : V // v ≠ 0} ↦ x.val)).submatrix eV eV := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, DirectedMultigraph.outLaplacianMatrix_apply]
    have hout : G.outEdges (eV i).val = Finset.univ.image (fun k : Fin (m + 1) ↦ (i, k)) := by
      ext ⟨a, k⟩
      simp only [DirectedMultigraph.mem_outEdges, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ha ↦ ⟨k, Prod.ext (Fin.ext ?_) rfl⟩, ?_⟩
      · dsimp only [G, eV, Equiv.coe_fn_mk] at ha
        exact (Nat.add_right_cancel (n := a.val) (k := i.val) (m := 1) (congrArg Fin.val ha)).symm
      · rintro ⟨_, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    have hfilt : (G.outEdges (eV i).val).filter (fun e ↦ G.tgt e = (eV j).val) =
        {(i, ⟨j.val + 1, by omega⟩)} := by
      ext ⟨a, k⟩
      simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, Finset.mem_singleton]
      refine ⟨fun ⟨ha, hk⟩ ↦ ?_, fun h ↦ ?_⟩
      · dsimp only [G, eV, Equiv.coe_fn_mk] at ha hk
        exact Prod.ext
          (Fin.ext (Nat.add_right_cancel (n := a.val) (k := i.val) (m := 1) (congrArg Fin.val ha)))
          (Fin.ext (congrArg Fin.val hk))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, rfl⟩
    rw [hfilt, Finset.sum_singleton, hout, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    by_cases hij : i = j
    · subst hij; simp [eV, wt]
    · simp [hij, show (eV i).val ≠ (eV j).val from fun h ↦ hij (eV.injective (Subtype.ext h)), wt]
  rw [hmat, Matrix.det_submatrix_equiv_self eV,
    G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum wt 0,
    DirectedMultigraph.arborescenceWeightSum_def]
  have hsum_choice : (∑ T ∈ Finset.univ.filter (G.IsInArborescence 0), ∏ e ∈ T, wt e) =
      ∑ φ : { φ : {v : V // v ≠ 0} → E // G.IsAcyclicChoice 0 φ },
        ∏ v : {v : V // v ≠ 0}, wt (φ.val v) := by
    symm; refine Finset.sum_bij (fun φ _ ↦ ((G.inArborescenceEquivAcyclicChoice 0).symm φ).val)
      (fun φ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((G.inArborescenceEquivAcyclicChoice 0).symm φ).property⟩)
      (fun _ _ _ _ h ↦ (G.inArborescenceEquivAcyclicChoice 0).symm.injective (Subtype.ext h))
      (fun T hT ↦ ⟨(G.inArborescenceEquivAcyclicChoice 0) ⟨T, (Finset.mem_filter.mp hT).2⟩,
        Finset.mem_univ _,
        congrArg Subtype.val ((G.inArborescenceEquivAcyclicChoice 0).symm_apply_apply _)⟩)
      (fun φ _ ↦ ?_)
    rw [G.inArborescenceEquivAcyclicChoice_symm_coe]
    exact (Finset.prod_image fun v₁ _ v₂ _ h ↦
      Subtype.ext ((φ.property.1 v₁).symm.trans ((congrArg G.src h).trans (φ.property.1 v₂)))).symm
  rw [hsum_choice]
  let stepOf : (Fin m → Fin (m + 1)) → V → V := fun p u ↦
    if hv : u.val = 0 then 0 else p ⟨u.val - 1, by omega⟩
  let eChoice : DirectedArborescence m ≃
      { φ : {v : V // v ≠ 0} → E // G.IsAcyclicChoice 0 φ } :=
    { toFun := fun T ↦ ⟨fun v ↦ (eV.symm v, T.parent (eV.symm v)),
        ⟨fun v ↦ by
          have hv : v.val.val ≠ 0 := Fin.val_ne_of_ne v.property
          refine Fin.ext ?_; simp only [G, eV, Equiv.coe_fn_symm_mk]; omega, fun v ↦ by
          obtain ⟨k, _, hk⟩ := T.acyclic (eV.symm v)
          have hreach : ∀ (n : ℕ) (x : V), Relation.ReflTransGen
              (fun a b ↦ ∃ hv : a ≠ 0, G.tgt (eV.symm ⟨a, hv⟩, T.parent (eV.symm ⟨a, hv⟩)) = b)
              x (Nat.iterate (stepOf T.parent) n x) := fun n ↦ by
            induction n with
            | zero => intro x; exact Relation.ReflTransGen.refl
            | succ n ih =>
              intro x; rw [Function.iterate_succ_apply']
              rcases eq_or_ne (Nat.iterate (stepOf T.parent) n x) 0 with hxn | hxn
              · have h := ih x
                rw [hxn, show stepOf T.parent 0 = 0 by simp [stepOf]]; rwa [hxn] at h
              · refine (ih x).tail ⟨hxn, ?_⟩
                dsimp only [stepOf]; split_ifs with hv
                · exact absurd (Fin.ext hv) hxn
                · simp only [G, eV, Equiv.coe_fn_symm_mk]
          have hk' : Nat.iterate (stepOf T.parent) k v.val = 0 := by
            convert hk using 2; exact (congrArg Subtype.val (eV.apply_symm_apply v)).symm
          have hr := hreach k v.val; rw [hk'] at hr; exact hr⟩⟩
      invFun := fun φ ↦
        { parent := fun i ↦ (φ.val (eV i)).2
          acyclic := fun i ↦ by
            have hex : ∃ n : ℕ, Nat.iterate (stepOf fun j ↦ (φ.val (eV j)).2) n (eV i).val = 0 := by
              suffices ∀ y : V, Relation.ReflTransGen
                  (fun a b ↦ ∃ hv : a ≠ 0, G.tgt (φ.val ⟨a, hv⟩) = b) y 0 →
                  ∃ n : ℕ, Nat.iterate (stepOf fun j ↦ (φ.val (eV j)).2) n y = 0 from
                this (eV i).val (φ.property.2 (eV i))
              intro y hy; induction hy using Relation.ReflTransGen.head_induction_on with
              | refl => exact ⟨0, rfl⟩
              | @head a b hab _ ih =>
                obtain ⟨ha, hb⟩ := hab; obtain ⟨n, hn⟩ := ih
                have ha0 : a.val ≠ 0 := Fin.val_ne_of_ne ha
                have heq : eV ⟨a.val - 1, by omega⟩ = ⟨a, ha⟩ :=
                  Subtype.ext (Fin.ext (by simp [eV]; omega))
                refine ⟨n + 1, ?_⟩; rw [Function.iterate_succ_apply]
                have hstep : (stepOf fun j ↦ (φ.val (eV j)).2) a = G.tgt (φ.val ⟨a, ha⟩) := by
                  dsimp only [stepOf]; simp only [ha0, ↓reduceDIte, heq]; rfl
                rw [hstep, hb]; exact hn
            obtain ⟨k, hk_lt, hk0⟩ := iterate_le_of_exists_eq_zero _ (eV i).val hex
            simp only [Fintype.card_fin, V] at hk_lt; exact ⟨k, by omega, hk0⟩ }
      left_inv := fun _ ↦ DirectedArborescence.ext (funext fun _ ↦ by simp [eV])
      right_inv := fun φ ↦ Subtype.ext (funext fun v ↦ by
        have hsrc : (φ.val v).1 = eV.symm v := by
          have := congrArg Fin.val (φ.property.1 v); simp only [G, eV] at this ⊢; ext; simp; omega
        dsimp only; rw [eV.apply_symm_apply v, ← hsrc]) }
  symm; refine Fintype.sum_equiv eChoice _ _ fun T ↦ ?_
  refine Fintype.prod_equiv eV _ _ fun i ↦ ?_
  dsimp [eChoice, wt]; rw [eV.symm_apply_apply]

/-- The number of rooted directed arborescences on $\{0, 1, 2\}$ rooted at $0$ is $3$ (the star
with both children attached to $0$, and the two paths $2 \to 1 \to 0$ and $1 \to 2 \to 0$). -/
theorem card_directedArborescence_two : Fintype.card (DirectedArborescence 2) = 3 := by decide

end Combinatorics

/-! ### Arborescent Multivariate Lagrange Inversion and Concrete Witnesses -/

namespace MvPowerSeries

variable {R : Type*} [CommRing R] {m : ℕ}

section ArborescentLagrange

private theorem coeff_X_mul {σ : Type*} (i : σ) (f : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    coeff α (X i * f) = if α i = 0 then 0 else coeff (α - Finsupp.single i 1) f := by
  classical
  rw [X_def, coeff_monomial_mul]; by_cases hi : α i = 0
  · simp [hi, show ¬ Finsupp.single i 1 ≤ α from fun h ↦ by have := h i; simp [hi] at this]
  · simp [hi, Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)]

private theorem coeff_prod_X_mul {s : Finset (Fin m)} (f : MvPowerSeries (Fin m) R)
    (α : Fin m →₀ ℕ) :
    coeff (α + ∑ i ∈ s, Finsupp.single i 1) ((∏ i ∈ s, X i) * f) = coeff α f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, mul_assoc, ← add_assoc, coeff_X_mul,
      ite_eq_right_iff.mpr (by simp), add_right_comm, add_tsub_cancel_right, ih]

private noncomputable def phiUnitInv (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i : Fin m) : MvPowerSeries (Fin m) R :=
  ((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹).val

private theorem self_mul_phiUnitInv (Φ : Fin m → MvPowerSeries (Fin m) R)
    (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i : Fin m) :
    Φ i * phiUnitInv Φ hΦ i = 1 := by
  simp [phiUnitInv]

private noncomputable def xPderivFold (s : Finset (Fin m)) (g : MvPowerSeries (Fin m) R) :
    MvPowerSeries (Fin m) R :=
  s.toList.foldr (fun i acc ↦ X i * pderiv i acc) g

private theorem xPderiv_comm (i j : Fin m) (g : MvPowerSeries (Fin m) R) :
    X i * pderiv i (X j * pderiv j g) = X j * pderiv j (X i * pderiv i g) := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    pderiv_pderiv_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [pderiv_X_of_ne (Ne.symm hij), pderiv_X_of_ne hij]; ring

private theorem foldr_toList_insert {α : Type*} (f : Fin m → α → α)
    (hcomm : ∀ i j x, f i (f j x) = f j (f i x)) {x : Fin m} {s : Finset (Fin m)} (hx : x ∉ s)
    (g : α) : (insert x s).toList.foldr f g = f x (s.toList.foldr f g) := by
  have hfold : ∀ {l₁ l₂ : List (Fin m)}, l₁.Perm l₂ → l₁.foldr f g = l₂.foldr f g := fun hp ↦ by
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldr_cons, ih]
    | swap a b _ => simp only [List.foldr_cons]; exact hcomm b a _
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [hfold (Finset.toList_insert hx), List.foldr_cons]

private theorem xPderivFold_empty (g : MvPowerSeries (Fin m) R) :
    xPderivFold (∅ : Finset (Fin m)) g = g := by simp [xPderivFold]

private theorem xPderivFold_insert {x : Fin m} {s : Finset (Fin m)} (hx : x ∉ s)
    (g : MvPowerSeries (Fin m) R) :
    xPderivFold (insert x s) g = X x * pderiv x (xPderivFold s g) :=
  foldr_toList_insert _ xPderiv_comm hx g

private theorem xPderivFold_xPderiv_comm (s : Finset (Fin m)) (x : Fin m)
    (g : MvPowerSeries (Fin m) R) :
    xPderivFold s (X x * pderiv x g) = X x * pderiv x (xPderivFold s g) := by
  classical
  induction s using Finset.induction with
  | empty => simp [xPderivFold_empty]
  | @insert y s hy ih => rw [xPderivFold_insert hy, xPderivFold_insert hy, ih, xPderiv_comm]

private noncomputable def pderivFold (s : Finset (Fin m)) (g : MvPowerSeries (Fin m) R) :
    MvPowerSeries (Fin m) R :=
  s.toList.foldr (fun i acc ↦ pderiv i acc) g

private theorem pderivFold_empty (g : MvPowerSeries (Fin m) R) :
    pderivFold (∅ : Finset (Fin m)) g = g := by simp [pderivFold]

private theorem pderivFold_insert {x : Fin m} {s : Finset (Fin m)} (hx : x ∉ s)
    (g : MvPowerSeries (Fin m) R) :
    pderivFold (insert x s) g = pderiv x (pderivFold s g) :=
  foldr_toList_insert _ pderiv_pderiv_comm hx g

private theorem xPderivFold_eq_prod_X_mul_pderivFold (s : Finset (Fin m))
    (g : MvPowerSeries (Fin m) R) :
    xPderivFold s g = (∏ i ∈ s, X i) * pderivFold s g := by
  classical
  induction s using Finset.induction with
  | empty => simp [xPderivFold_empty, pderivFold_empty]
  | @insert x s hx ih =>
    rw [xPderivFold_insert hx, Finset.prod_insert hx, pderivFold_insert hx, ih,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hzero : pderiv x (∏ i ∈ s, X i) = (0 : MvPowerSeries (Fin m) R) := by
      clear ih
      induction s using Finset.induction with
      | empty => simp
      | @insert y s hy ihs =>
        rw [Finset.prod_insert hy, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          pderiv_X_of_ne (fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h.symm))),
          ihs (fun h ↦ hx (Finset.mem_insert_of_mem h))]; simp
    rw [hzero]; simp; ring

private theorem coeff_X_mul_pderiv_eq_mul_coeff (B : MvPowerSeries (Fin m) R)
    (n : Fin m →₀ ℕ) (i : Fin m) :
    coeff n (X i * pderiv i B) = (n i : R) * coeff n B := by
  rw [coeff_X_mul]; split_ifs with hi
  · simp [hi]
  · rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)),
      Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi), Nat.cast_one, sub_add_cancel, mul_comm]

private theorem coeff_xPderivFold (s : Finset (Fin m)) (g : MvPowerSeries (Fin m) R)
    (β : Fin m →₀ ℕ) :
    coeff β (xPderivFold s g) = (∏ i ∈ s, (β i : R)) * coeff β g := by
  classical
  induction s using Finset.induction with
  | empty => simp [xPderivFold_empty]
  | @insert x s hx ih =>
    rw [xPderivFold_insert hx, Finset.prod_insert hx, coeff_X_mul_pderiv_eq_mul_coeff, ih,
      mul_assoc]

private theorem coeff_finset_prod_fin (r : ℕ) (f : Fin r → MvPowerSeries (Fin m) R)
    (n : Fin m →₀ ℕ) :
    coeff n (∏ k : Fin r, f k) =
      ∑ α ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Iic n).filter
          (fun α : Fin r → (Fin m →₀ ℕ) ↦ ∑ k : Fin r, α k = n),
        ∏ k : Fin r, coeff (α k) (f k) := by
  classical
  induction r generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, coeff_one]
    by_cases hn : n = 0
    · subst hn; rw [Finset.sum_eq_single (fun i : Fin 0 ↦ i.elim0)]
      · simp
      · intro α _ hα; exact absurd (funext fun i ↦ i.elim0) hα
      · intro hm; exact absurd (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ i.elim0, by simp⟩) hm
    · simp only [hn, ↓reduceIte]; refine (Finset.sum_eq_zero fun α hα ↦ ?_).symm
      rw [Finset.mem_filter] at hα
      exact absurd (hα.2.symm.trans (Finset.sum_empty : (∑ k : Fin 0, α k) = 0)) hn
  | succ r ih =>
    rw [Fin.prod_univ_succ, coeff_mul]; simp_rw [ih, Finset.mul_sum]
    rw [(Finset.sum_sigma _ _ fun p : Σ _ : (Fin m →₀ ℕ) × (Fin m →₀ ℕ), Fin r → (Fin m →₀ ℕ) ↦
      coeff p.1.1 (f 0) * ∏ k : Fin r, coeff (p.2 k) (f k.succ)).symm]
    refine Finset.sum_bij (fun x _ ↦ Fin.cons x.1.1 x.2) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun α hα ↦ ?_) (fun x _ ↦ by rw [Fin.prod_univ_succ]; rfl)
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_Iic] at hx ⊢
      refine ⟨Fin.cases (fun i ↦ ?_) (fun j i ↦ ?_),
        by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp [hx.2.2, hx.1]⟩
      · simp only [Fin.cons_zero]
        have h := congrFun (congrArg DFunLike.coe hx.1) i; simp at h; omega
      · simp only [Fin.cons_succ]
        have h1 := hx.2.1 j i; have h2 := congrFun (congrArg DFunLike.coe hx.1) i
        simp at h1 h2; omega
    · have h0 : x₁.1.1 = x₂.1.1 := by simpa using congrFun heq 0
      have hs : x₁.2 = x₂.2 := funext fun j ↦ by simpa using congrFun heq j.succ
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at hx₁ hx₂
      exact Sigma.ext (Prod.ext h0 (by rw [← hx₁.2.2, ← hx₂.2.2, hs])) (heq_of_eq hs)
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hα
      refine ⟨⟨(α 0, ∑ k : Fin r, α k.succ), fun k ↦ α k.succ⟩, ?_,
        funext (Fin.cases rfl fun _ ↦ rfl)⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_Iic]
      exact ⟨by simpa [Fin.sum_univ_succ] using hα.2,
        ⟨fun k ↦ Finset.single_le_sum (f := fun k : Fin r ↦ α k.succ)
          (fun _ _ ↦ zero_le) (Finset.mem_univ k), trivial⟩⟩

private theorem coeff_arborescentDet_eq_sum_arborescence
    (n : Fin m →₀ ℕ) (g : Fin (m + 1) → MvPowerSeries (Fin m) R) :
    coeff n (g 0 * (Matrix.of fun i j : Fin m ↦
      (if i = j then C ((n i : ℕ) : R) * g i.succ else 0) - X i * pderiv j (g i.succ)).det) =
      coeff n ((∏ i : Fin m, X i) *
        ∑ T : Combinatorics.DirectedArborescence m, Combinatorics.treeDerivative m T.parent g) := by
  classical
  let S_n := (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Iic n).filter
    (fun α : Fin (m + 1) → (Fin m →₀ ℕ) ↦ ∑ k : Fin (m + 1), α k = n)
  let M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R) := Matrix.of fun i j : Fin m ↦
    (if i = j then C ((n i : ℕ) : R) * g i.succ else 0) - X i * pderiv j (g i.succ)
  have htree_prod : ∀ T : Combinatorics.DirectedArborescence m,
      (∏ i : Fin m, X i) * Combinatorics.treeDerivative m T.parent g =
        ∏ j : Fin (m + 1),
          xPderivFold (Finset.univ.filter fun i : Fin m ↦ T.parent i = j) (g j) := fun T ↦ by
    simp_rw [xPderivFold_eq_prod_X_mul_pderivFold, Finset.prod_mul_distrib]
    rw [Combinatorics.treeDerivative_def,
      Finset.prod_fiberwise_of_maps_to (g := T.parent) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]; rfl
  have hrhs : coeff n ((∏ i : Fin m, X i) *
      ∑ T : Combinatorics.DirectedArborescence m, Combinatorics.treeDerivative m T.parent g) =
      ∑ T : Combinatorics.DirectedArborescence m, ∑ α ∈ S_n,
        (∏ k : Fin (m + 1), coeff (α k) (g k)) * ∏ i : Fin m, (α (T.parent i) i : R) := by
    rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [htree_prod T, coeff_finset_prod_fin]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [coeff_xPderivFold, Finset.prod_mul_distrib]
    rw [mul_comm (∏ k : Fin (m + 1), coeff (α k) (g k))]; congr 1
    have hfib : (∏ j : Fin (m + 1),
        ∏ i ∈ Finset.univ.filter fun i : Fin m ↦ T.parent i = j, (α j i : R)) =
        ∏ j : Fin (m + 1),
          ∏ i ∈ Finset.univ.filter fun i : Fin m ↦ T.parent i = j, (α (T.parent i) i : R) :=
      Finset.prod_congr rfl fun j _ ↦
        Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hfib]
    exact Finset.prod_fiberwise_of_maps_to (g := T.parent) (t := Finset.univ)
      (f := fun i : Fin m ↦ (α (T.parent i) i : R)) (fun _ _ ↦ Finset.mem_univ _)
  have hlhs_perm : ∀ σ : Equiv.Perm (Fin m),
      coeff n (g 0 * ∏ i : Fin m, M i (σ i)) =
        ∑ α ∈ S_n, (∏ k : Fin (m + 1), coeff (α k) (g k)) *
          ∏ i : Fin m, ((if i = σ i then (n i : R) else 0) - (α i.succ (σ i) : R)) := fun σ ↦ by
    let Fσ : Fin (m + 1) → MvPowerSeries (Fin m) R := Fin.cons (g 0) (fun i ↦ M i (σ i))
    have hprodF : g 0 * ∏ i : Fin m, M i (σ i) = ∏ k : Fin (m + 1), Fσ k := by
      rw [Fin.prod_univ_succ]; rfl
    rw [hprodF, coeff_finset_prod_fin]
    let GoodB (β : Fin (m + 1) → (Fin m →₀ ℕ)) : Prop := ∀ i : Fin m, i ≠ σ i → β i.succ i ≠ 0
    let GoodA (α : Fin (m + 1) → (Fin m →₀ ℕ)) : Prop := ∀ i : Fin m, i ≠ σ i → α i.succ (σ i) ≠ 0
    rw [← Finset.sum_filter_add_sum_filter_not S_n GoodB,
      ← Finset.sum_filter_add_sum_filter_not S_n GoodA]
    have hB0 : ∑ β ∈ S_n.filter (fun β ↦ ¬ GoodB β), ∏ k : Fin (m + 1), coeff (β k) (Fσ k) = 0 := by
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      simp only [Finset.mem_filter, GoodB, not_forall] at hβ; obtain ⟨i, hi, hbi⟩ := hβ.2
      refine Finset.prod_eq_zero (Finset.mem_univ i.succ) ?_; simp [Fσ, M, hi, coeff_X_mul, hbi]
    have hA0 : ∑ α ∈ S_n.filter (fun α ↦ ¬ GoodA α),
        (∏ k : Fin (m + 1), coeff (α k) (g k)) *
          ∏ i : Fin m, ((if i = σ i then (n i : R) else 0) - (α i.succ (σ i) : R)) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      simp only [Finset.mem_filter, GoodA, not_forall] at hα; obtain ⟨i, hi, hai⟩ := hα.2
      push Not at hai; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hai]), mul_zero]
    rw [hB0, hA0, add_zero, add_zero]
    let shift (β : Fin (m + 1) → (Fin m →₀ ℕ)) : Fin (m + 1) → (Fin m →₀ ℕ) :=
      Fin.cons (β 0) (fun i ↦ if i = σ i then β i.succ
        else β i.succ - Finsupp.single i 1 + Finsupp.single (σ i) 1)
    let unshift (α : Fin (m + 1) → (Fin m →₀ ℕ)) : Fin (m + 1) → (Fin m →₀ ℕ) :=
      Fin.cons (α 0) (fun i ↦ if i = σ i then α i.succ
        else α i.succ + Finsupp.single i 1 - Finsupp.single (σ i) 1)
    have hrel : ∀ β : Fin (m + 1) → (Fin m →₀ ℕ), GoodB β → ∀ i : Fin m,
        shift β i.succ + Finsupp.single i 1 = β i.succ + Finsupp.single (σ i) 1 := fun β hB i ↦ by
      dsimp only [shift]; rw [Fin.cons_succ]; split_ifs with hi
      · rw [← hi]
      · rw [add_right_comm, tsub_add_cancel_of_le
          (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (hB i hi)))]
    refine Finset.sum_bij (fun β _ ↦ shift β) (fun β hβ ↦ ?_) (fun β₁ hβ₁ β₂ hβ₂ heq ↦ ?_)
      (fun α hα ↦ ?_) (fun β hβ ↦ ?_)
    · simp only [Finset.mem_filter, S_n, Fintype.mem_piFinset, Finset.mem_Iic] at hβ ⊢
      have hsum_eq : ∑ k : Fin (m + 1), shift β k = n := by
        have h1 : (∑ k : Fin (m + 1), shift β k) + ∑ i : Fin m, Finsupp.single i 1 =
            (∑ k : Fin (m + 1), β k) + ∑ i : Fin m, Finsupp.single (σ i) 1 := by
          simp only [Fin.sum_univ_succ, shift, Fin.cons_zero, add_assoc, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hrel β hβ.2 i
        rwa [Equiv.sum_comp σ (fun i : Fin m ↦ Finsupp.single i 1), add_left_inj, hβ.1.2] at h1
      refine ⟨⟨fun k ↦ hsum_eq ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k),
        hsum_eq⟩, fun i hi ↦ ?_⟩; simp [shift, hi]
    · simp only [Finset.mem_filter] at hβ₁ hβ₂
      refine funext (Fin.cases (congrFun heq 0) fun i ↦ ?_)
      have h1 := hrel β₁ hβ₁.2 i; have h2 := hrel β₂ hβ₂.2 i
      rw [congrFun heq i.succ, h2] at h1; exact (add_right_cancel h1).symm
    · simp only [Finset.mem_filter, S_n, Fintype.mem_piFinset, Finset.mem_Iic] at hα ⊢
      have hrelA : ∀ i : Fin m,
          unshift α i.succ + Finsupp.single (σ i) 1 = α i.succ + Finsupp.single i 1 := fun i ↦ by
        dsimp only [unshift]; rw [Fin.cons_succ]; split_ifs with hi
        · rw [← hi]
        · exact tsub_add_cancel_of_le (le_add_of_le_of_nonneg
            (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (hα.2 i hi))) zero_le)
      have hsum_eq : ∑ k : Fin (m + 1), unshift α k = n := by
        have h1 : (∑ k : Fin (m + 1), unshift α k) + ∑ i : Fin m, Finsupp.single (σ i) 1 =
            (∑ k : Fin (m + 1), α k) + ∑ i : Fin m, Finsupp.single i 1 := by
          simp only [Fin.sum_univ_succ, unshift, Fin.cons_zero, add_assoc, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hrelA i
        rwa [Equiv.sum_comp σ (fun i : Fin m ↦ Finsupp.single i 1), add_left_inj, hα.1.2] at h1
      have hgood : GoodB (unshift α) := fun i hi ↦ by
        simp only [unshift, Fin.cons_succ, hi, ↓reduceIte, Finsupp.coe_tsub, FunLike.coe_add,
          Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi]; omega
      exact ⟨unshift α, ⟨⟨fun k ↦ hsum_eq ▸ Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ k), hsum_eq⟩, hgood⟩, funext (Fin.cases rfl fun i ↦
          add_right_cancel ((hrel (unshift α) hgood i).trans (hrelA i)))⟩
    · simp only [Finset.mem_filter] at hβ
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (coeff (β 0) (g 0) * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
      simp only [Fσ, M, shift, Matrix.of_apply, Fin.cons_succ]
      by_cases hi : i = σ i
      · rw [← hi]; simp only [↓reduceIte, map_sub, coeff_C_mul, coeff_X_mul_pderiv_eq_mul_coeff]
        ring
      · simp only [hi, ↓reduceIte, zero_sub, map_neg, coeff_X_mul, hβ.2 i hi, coeff_pderiv,
          Finsupp.coe_tsub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm hi), tsub_zero, Nat.cast_add, Nat.cast_one]
        ring
  change coeff n (g 0 * M.det) = _
  rw [← Matrix.det_transpose M, Matrix.det_apply, Finset.mul_sum, map_sum]
  have hlhs_sum : (∑ σ : Equiv.Perm (Fin m),
      coeff n (g 0 * ((Equiv.Perm.sign σ) • ∏ i : Fin m, M.transpose (σ i) i))) =
      ∑ σ : Equiv.Perm (Fin m), ∑ α ∈ S_n,
        (Equiv.Perm.sign σ : R) * ((∏ k : Fin (m + 1), coeff (α k) (g k)) *
          ∏ i : Fin m, ((if i = σ i then (n i : R) else 0) - (α i.succ (σ i) : R))) :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [Units.smul_def, mul_smul_comm (Equiv.Perm.sign σ : ℤ) (g 0),
        ← Int.cast_smul_eq_zsmul R (Equiv.Perm.sign σ : ℤ), smul_eq_C_mul, coeff_C_mul,
        show (∏ i : Fin m, M.transpose (σ i) i) = ∏ i : Fin m, M i (σ i) from rfl,
        hlhs_perm, Finset.mul_sum]
  rw [hlhs_sum, Finset.sum_comm (s := Finset.univ) (t := S_n), hrhs,
    Finset.sum_comm (s := Finset.univ) (t := S_n)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  simp only [S_n, Finset.mem_filter] at hα
  have hlap := Combinatorics.det_directedLaplacian_eq_sum_arborescence
    (fun (i : Fin m) (k : Fin (m + 1)) ↦ (α k i : R))
  have hrow_sum : ∀ i : Fin m, (∑ k : Fin (m + 1), (α k i : R)) = (n i : R) := fun i ↦ by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (by simpa using congrFun (congrArg DFunLike.coe hα.2) i)
  have hN_eq : (Matrix.of fun i j : Fin m ↦
      (if i = j then (n i : R) else 0) - (α i.succ j : R)) =
      (Matrix.of fun i j : Fin m ↦
        if i = j then (∑ k : Fin (m + 1), (α k i : R)) - (α ⟨i.val + 1, by omega⟩ i : R)
        else -(α ⟨j.val + 1, by omega⟩ i : R)).transpose := by
    refine Matrix.ext fun i j ↦ ?_; simp only [Matrix.of_apply, Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hrow_sum i]; rfl
    · have hji : j ≠ i := Ne.symm hij; simp only [hij, hji, ↓reduceIte, zero_sub]; rfl
  rw [← Finset.mul_sum, ← hlap, ← Matrix.det_transpose, ← hN_eq,
    ← Matrix.det_transpose (Matrix.of _), Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]; exact mul_left_comm _ _ _

end ArborescentLagrange

/-- **Arborescent Multivariate Lagrange Inversion Theorem (Bender–Richmond 1998;
Bousquet–Chauve–Labelle–Leroux 2003).** Over any commutative $\mathbb{Q}$-algebra $R$, if
$\Phi = (\Phi_0, \dots, \Phi_{m-1})$ has unit constant terms and $n \in \mathbb{N}^m$ has
$n_i \ge 1$ for every $i$, then
$$\Bigl(\prod_{i=0}^{m-1} n_i\Bigr) [X^n] F(T_\Phi(X)) =
[X^{n - \mathbf{1}}] \sum_{T}
  \mathcal{D}_T\bigl(F, \Phi_0^{n_0}, \dots, \Phi_{m-1}^{n_{m-1}}\bigr),$$
where the sum ranges over all $0$-rooted directed arborescences $T$ on $\{0, 1, \dots, m\}$. -/
theorem mul_coeff_subst_implicitTreeSeries_eq_sum_arborescence
    [Algebra ℚ R] (Φ : Fin m → MvPowerSeries (Fin m) R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i)))
    (F : MvPowerSeries (Fin m) R) (n : Fin m →₀ ℕ) (hn : ∀ i : Fin m, 1 ≤ n i) :
    (∏ i : Fin m, (n i : R)) * coeff n (F.subst (implicitTreeSeries Φ)) =
      coeff (n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
        (∑ T : Combinatorics.DirectedArborescence m,
          Combinatorics.treeDerivative m T.parent (Fin.cons F (fun i ↦ Φ i ^ (n i)))) := by
  classical
  let g : Fin (m + 1) → MvPowerSeries (Fin m) R := Fin.cons F (fun i ↦ Φ i ^ (n i))
  let M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R) := Matrix.of fun i j : Fin m ↦
    (if i = j then C ((n i : ℕ) : R) * g i.succ else 0) - X i * pderiv j (g i.succ)
  have hmat_eq : (∏ i : Fin m, Φ i ^ (n i)) * (∏ i : Fin m, C ((n i : ℕ) : R)) *
      (goodLagrangeJacobian Φ hΦ).det = M.det := by
    rw [← Matrix.det_diagonal, ← Matrix.det_diagonal, ← Matrix.det_mul, ← Matrix.det_mul]
    congr 1; refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_assoc]
    change (((Matrix.diagonal (fun i ↦ Φ i ^ (n i)) *
      (Matrix.diagonal (fun i ↦ C ((n i : ℕ) : R)) * goodLagrangeJacobian Φ hΦ)) :
        Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) R)) i j) = _
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul]; dsimp only [M, Matrix.of_apply]
    rw [goodLagrangeJacobian_apply, show g i.succ = Φ i ^ (n i) from rfl, pderiv_pow, map_natCast]
    have hpow : ∀ l : Fin m, Φ i ^ (n i) * (phiUnitInv Φ hΦ i * pderiv l (Φ i)) =
        Φ i ^ (n i - 1) * pderiv l (Φ i) := fun l ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hn i))
      rw [hd, Nat.succ_sub_one, pow_succ', mul_comm (Φ i) (Φ i ^ d),
        mul_assoc (Φ i ^ d), ← mul_assoc (Φ i), self_mul_phiUnitInv, one_mul]
    have hoff : Φ i ^ (n i) * ((n i : MvPowerSeries (Fin m) R) *
        (X i * phiUnitInv Φ hΦ i * pderiv j (Φ i))) =
        X i * ((n i : MvPowerSeries (Fin m) R) * Φ i ^ (n i - 1) * pderiv j (Φ i)) := by
      calc _ = X i * ((n i : MvPowerSeries (Fin m) R) *
              (Φ i ^ (n i) * (phiUnitInv Φ hΦ i * pderiv j (Φ i)))) := by ring
        _ = _ := by rw [hpow]; ring
    change Φ i ^ (n i) * ((n i : MvPowerSeries (Fin m) R) *
      ((if i = j then 1 else 0) - X i * phiUnitInv Φ hΦ i * pderiv j (Φ i))) = _
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_sub, ← hoff]; ring
    · simp only [hij, ↓reduceIte, mul_sub, mul_zero, ← hoff]
  rw [coeff_subst_implicitTreeSeries Φ hΦ F n, ← coeff_C_mul,
    show C (∏ i : Fin m, (n i : R)) *
        (F * (goodLagrangeJacobian Φ hΦ).det * ∏ i : Fin m, Φ i ^ (n i)) = g 0 * M.det by
      rw [map_prod, ← hmat_eq]; change _ = F * _; ring,
    coeff_arborescentDet_eq_sum_arborescence n g]
  have hn_eq : n = (n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) +
      ∑ i ∈ Finset.univ, Finsupp.single i 1 := Finsupp.ext fun i ↦ by
    have hi := hn i; simp [Finsupp.single_apply]; omega
  rw [congrArg (fun α ↦ coeff α ((∏ i : Fin m, X i) *
      ∑ T : Combinatorics.DirectedArborescence m, Combinatorics.treeDerivative m T.parent g)) hn_eq,
    coeff_prod_X_mul (s := Finset.univ)]

/-- **One-variable specialization ($m = 1$) of multivariate Lagrange inversion.** Over any
commutative $\mathbb{Q}$-algebra $R$, for $\Phi_0 \in R\llbracket X_0 \rrbracket$ with unit
constant coefficient and $k \in \mathbb{N}$,
$$(k + 1) [X_0^{k+1}] F(T_{\Phi_0}(X_0)) = [X_0^k]\Bigl(\frac{\partial F}{\partial X_0}
\Phi_0(X_0)^{k+1}\Bigr).$$ -/
theorem coeff_subst_implicitTreeSeries_finOne
    [Algebra ℚ R] (Φ : Fin 1 → MvPowerSeries (Fin 1) R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i)))
    (F : MvPowerSeries (Fin 1) R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * coeff (Finsupp.single 0 (k + 1)) (F.subst (implicitTreeSeries Φ)) =
      coeff (Finsupp.single 0 k) (pderiv 0 F * Φ 0 ^ (k + 1)) := by
  let n : Fin 1 →₀ ℕ := Finsupp.single 0 (k + 1)
  have h := mul_coeff_subst_implicitTreeSeries_eq_sum_arborescence Φ hΦ F n
    (fun i ↦ by fin_cases i; simp [n])
  have hsub : n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) = Finsupp.single 0 k :=
    Finsupp.ext fun i ↦ by fin_cases i; simp [n]
  rw [show (∏ i : Fin 1, (n i : R)) = ((k + 1 : ℕ) : R) by simp [n], hsub,
    Finset.sum_eq_single (Combinatorics.DirectedArborescence.path 1)] at h
  · have hpath := Combinatorics.treeDerivative_path (m := 1) Nat.one_pos
      (Fin.cons F (fun i ↦ Φ i ^ (n i)))
    simp only [Fin.cons_zero, show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = Fin.succ 0 by rfl,
      Fin.cons_succ] at hpath
    rw [hpath] at h; simpa [n] using h
  · intro T _ hT; exfalso; apply hT
    refine Combinatorics.DirectedArborescence.ext (funext fun i ↦ ?_); fin_cases i
    obtain ⟨r, hr, h0⟩ := T.acyclic 0
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp at h0; simpa using h0
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- **Two-variable arborescent Lagrange inversion ($m = 2$).** Over any commutative
$\mathbb{Q}$-algebra $R$, for $\Phi_0, \Phi_1 \in R\llbracket X_0, X_1 \rrbracket$ with unit
constant terms and $n_0, n_1 \ge 1$,
$$n_0 n_1 [X_0^{n_0} X_1^{n_1}] F(T_\Phi) = [X_0^{n_0 - 1} X_1^{n_1 - 1}] \Bigl(
\frac{\partial^2 F}{\partial X_0 \partial X_1} \Phi_0^{n_0} \Phi_1^{n_1} +
\frac{\partial F}{\partial X_0} \frac{\partial(\Phi_0^{n_0})}{\partial X_1} \Phi_1^{n_1} +
\frac{\partial F}{\partial X_1} \Phi_0^{n_0} \frac{\partial(\Phi_1^{n_1})}{\partial X_0}\Bigr).$$
-/
theorem mul_coeff_subst_implicitTreeSeries_finTwo
    [Algebra ℚ R] (Φ : Fin 2 → MvPowerSeries (Fin 2) R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i)))
    (F : MvPowerSeries (Fin 2) R) (n : Fin 2 →₀ ℕ) (hn : ∀ i : Fin 2, 1 ≤ n i) :
    (n 0 : R) * (n 1 : R) * coeff n (F.subst (implicitTreeSeries Φ)) =
      coeff (n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
        (pderiv 0 (pderiv 1 F) * Φ 0 ^ (n 0) * Φ 1 ^ (n 1) +
          pderiv 0 F * pderiv 1 (Φ 0 ^ (n 0)) * Φ 1 ^ (n 1) +
          pderiv 1 F * Φ 0 ^ (n 0) * pderiv 0 (Φ 1 ^ (n 1))) := by
  have h := mul_coeff_subst_implicitTreeSeries_eq_sum_arborescence Φ hΦ F n hn
  rw [Fin.prod_univ_two] at h; rw [h]; congr 1
  let T_star : Combinatorics.DirectedArborescence 2 :=
    { parent := ![0, 0], acyclic := fun i ↦ ⟨1, by omega, by fin_cases i <;> decide⟩ }
  let T_path : Combinatorics.DirectedArborescence 2 := Combinatorics.DirectedArborescence.path 2
  let T_rev : Combinatorics.DirectedArborescence 2 :=
    { parent := ![2, 0], acyclic := fun i ↦ ⟨2, by omega, by fin_cases i <;> decide⟩ }
  have hall : (Finset.univ : Finset (Combinatorics.DirectedArborescence 2)) =
      {T_star, T_path, T_rev} := by decide
  rw [hall, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  let g : Fin 3 → MvPowerSeries (Fin 2) R := Fin.cons F (fun i ↦ Φ i ^ (n i))
  have hT_star : Combinatorics.treeDerivative 2 T_star.parent g =
      pderiv 0 (pderiv 1 F) * Φ 0 ^ (n 0) * Φ 1 ^ (n 1) := by
    rw [Combinatorics.treeDerivative_def, Fin.prod_univ_three,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_star.parent i = 0) = {0, 1} by decide,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_star.parent i = 1) = ∅ by decide,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_star.parent i = 2) = ∅ by decide]
    change pderivFold (insert (0 : Fin 2) (insert (1 : Fin 2) ∅)) (g 0) * pderivFold ∅ (g 1) *
      pderivFold ∅ (g 2) = _
    rw [pderivFold_insert (by decide), pderivFold_insert (by decide), pderivFold_empty,
      pderivFold_empty, pderivFold_empty]; rfl
  have hT_path : Combinatorics.treeDerivative 2 T_path.parent g =
      pderiv 0 F * pderiv 1 (Φ 0 ^ (n 0)) * Φ 1 ^ (n 1) := by
    rw [Combinatorics.treeDerivative_path (m := 2) (by omega) g, Fin.prod_univ_one]; rfl
  have hT_rev : Combinatorics.treeDerivative 2 T_rev.parent g = pderiv 1 F * Φ 0 ^ (n 0) *
      pderiv 0 (Φ 1 ^ (n 1)) := by
    rw [Combinatorics.treeDerivative_def, Fin.prod_univ_three,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_rev.parent i = 0) = {1} by decide,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_rev.parent i = 1) = ∅ by decide,
      show (Finset.univ.filter fun i : Fin 2 ↦ T_rev.parent i = 2) = {0} by decide,
      Combinatorics.foldr_pderiv_singleton, Combinatorics.foldr_pderiv_empty,
      Combinatorics.foldr_pderiv_singleton]; rfl
  rw [hT_star, hT_path, hT_rev]; ring
end MvPowerSeries
