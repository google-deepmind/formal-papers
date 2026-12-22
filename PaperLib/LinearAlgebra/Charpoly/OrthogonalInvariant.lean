module

public import PaperLib.LinearAlgebra.End.Cyclic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# Invariant-Subspace Minimal Polynomials and Bilinearly Orthogonal Factorizations

Over an arbitrary field $K$ and finite index type $n$, this module develops the minimal-polynomial
and characteristic-polynomial theory of $A$-invariant subspaces, single-, multi-generator, and
left-Krylov subspaces, and dot-product orthogonal left and right invariant subspaces. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Invariant-subspace minimal polynomials (`PaperLib.Matrix.invtMinpoly`)**:
   `invtMinpoly A U hU` is the unique minimal-degree monic annihilator of an $A$-invariant subspace
   $U \le K^n$, divides every annihilating polynomial $p \in K[X]$, divides $\chi_{A|_U}$, $\chi_A$,
   and $\mu_{K, A}$, has degree at most $\dim_K U$, and transfers every scalar root $\mu \in K$ to
   a nonzero eigenvector in $U$.
2. **Single-generator, multi-generator, and left-Krylov subspaces**: on $K_A(v)$, annihilation
   reduces to $(p(A)) v = 0$, Cayley--Hamilton truncates $K_A(v)$ to $|n|$ iterates, and
   $\deg(\mathrm{invtMinpoly}\, A\, K_A(v)) = \dim_K K_A(v)$ unconditionally (including $v = 0$);
   for $S \subseteq K^n$, `multiKrylovSubmodule A S` is $A$-invariant, truncated to $|n|$ iterates,
   and annihilated iff annihilated on $S$; applying this to $A^\top$ characterizes the unique
   minimal-degree monic $Q \in K[X]$ with $b^\top Q(A) = 0$.
3. **Dot-product orthogonal complements and characteristic-polynomial divisibility
   (`PaperLib.Matrix.dotOrthogonal`)**: coordinate pairing gives a canonical linear isomorphism
   `PaperLib.Matrix.dotOrthogonalEquivDualQuot U :`
   `dotOrthogonal U ≃ₗ[K] Module.Dual K ((n → K) ⧸ U)` over every field $K$, yielding
   $\dim_K U + \dim_K U^\perp = |n|$, $\dim_K U + \dim_K V \le |n|$
   for $V \perp U$, $\chi_{A|_U} \cdot \chi_{A^\top|_{U^\perp}} = \chi_A$, and divisibility of
   $\chi_A$ by both $\chi_{A|_U} \cdot \chi_{A^\top|_V}$ and
   $(\mathrm{invtMinpoly}\, A\, U) \cdot (\mathrm{invtMinpoly}\, A^\top\, V)$.
4. **Sharpness and non-vacuity witnesses**: a $2 \times 2$ witness proving the minimal-polynomial
   product need not divide $\mu_{K, A}$, together with a non-vacuity witness for
   `PaperLib.Matrix.AreDotOrthogonal`.

## Main declarations

- `PaperLib.Matrix.invtMinpoly`, `PaperLib.Matrix.invtMinpoly_monic`,
  `PaperLib.Matrix.aeval_invtMinpoly_mulVec`, `PaperLib.Matrix.invtMinpoly_dvd_iff`,
  `PaperLib.Matrix.existsUnique_invtMinpoly`, `PaperLib.Matrix.invtMinpoly_dvd_charpoly`,
  `PaperLib.Matrix.invtMinpoly_dvd_minpoly`,
  `PaperLib.Matrix.exists_eigenvector_mem_of_isRoot_invtMinpoly`,
  `PaperLib.Matrix.hasEigenvalue_of_isRoot_invtMinpoly`,
  `PaperLib.Matrix.natDegree_invtMinpoly_le_finrank`.
- `PaperLib.Matrix.invtMinpoly_krylovSubmodule_dvd_iff`,
  `PaperLib.Matrix.natDegree_invtMinpoly_krylovSubmodule`,
  `PaperLib.Matrix.krylovSubmodule_eq_span_fin_card`, `PaperLib.Matrix.multiKrylovSubmodule`,
  `PaperLib.Matrix.multiKrylovSubmodule_eq_span_fin_card`,
  `PaperLib.Matrix.invtMinpoly_multiKrylovSubmodule_dvd_iff`,
  `PaperLib.Matrix.invtMinpoly_transpose_krylovSubmodule_dvd_iff`,
  `PaperLib.Matrix.existsUnique_vecMul_aeval_eq_zero`.
- `PaperLib.Matrix.dotOrthogonal`, `PaperLib.Matrix.AreDotOrthogonal`,
  `PaperLib.Matrix.dotOrthogonalEquivDualQuot`, `PaperLib.Matrix.finrank_add_finrank_dotOrthogonal`,
  `PaperLib.Matrix.finrank_add_finrank_le_card_of_dotOrthogonal`,
  `PaperLib.Matrix.charpoly_restrict_mul_charpoly_restrict_dotOrthogonal`,
  `PaperLib.Matrix.charpoly_restrict_mul_charpoly_restrict_transpose_dvd_charpoly`,
  `PaperLib.Matrix.invtMinpoly_mul_invtMinpoly_transpose_dvd_charpoly`.
- `PaperLib.Matrix.exists_invtMinpoly_mul_not_dvd_minpoly`,
  `PaperLib.Matrix.exists_areDotOrthogonal_and_not_areDotOrthogonal`.

## References

* Abhijit Biswas, David Ketcheson, Benjamin Seibold, David Shirokoff, *Algebraic Structure of
  the Weak Stage Order Conditions for Runge-Kutta Methods*, arXiv:2204.03603 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Module Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Polynomial evaluation bridges on coordinate vectors and invariant subspaces -/

section EvalBridges

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Evaluating a polynomial $p \in R[X]$ at `(A.mulVecLin : Module.End R (n → R))` coincides with
`(aeval A p).mulVecLin`. -/
theorem aeval_mulVecLin_eq (A : Matrix n n R) (p : R[X]) :
    aeval (A.mulVecLin : Module.End R (n → R)) p = (aeval A p).mulVecLin := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mulVecLin_add, hp, hq]
  | monomial k a =>
    refine LinearMap.ext fun v ↦ ?_
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, mulVecLin_apply, ← mulVecLin_pow, mulVecLin_apply,
      smul_mulVec]

/-- Pointwise evaluation of `aeval A.mulVecLin p` on $v \in R^n$ equals `(aeval A p) *ᵥ v`. -/
@[simp, grind =]
theorem aeval_mulVecLin_apply (A : Matrix n n R) (p : R[X]) (v : n → R) :
    aeval (A.mulVecLin : Module.End R (n → R)) p v = (aeval A p) *ᵥ v := by
  rw [aeval_mulVecLin_eq, mulVecLin_apply]

/-- For an `A.mulVecLin`-invariant submodule $U \le R^n$, the ambient inclusion of
`aeval (A.mulVecLin.restrict hU) p ⟨u, hu⟩` equals `(aeval A p) *ᵥ u`. -/
@[simp, grind =]
theorem coe_aeval_restrict_mulVecLin (A : Matrix n n R) {U : Submodule R (n → R)}
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) (p : R[X]) {u : n → R} (hu : u ∈ U) :
    (aeval (A.mulVecLin.restrict hU) p ⟨u, hu⟩ : n → R) = (aeval A p) *ᵥ u := by
  have hcomm : (A.mulVecLin : Module.End R (n → R)) ∘ₗ U.subtype =
      U.subtype ∘ₗ A.mulVecLin.restrict hU := by ext; rfl
  have hev := LinearMap.congr_fun
    (Module.End.aeval_map_comp_of_comp_eq (σ := RingHom.id R) hcomm p) ⟨u, hu⟩
  simpa [aeval_mulVecLin_apply] using hev.symm

/-- A polynomial $p \in R[X]$ annihilates `A.mulVecLin.restrict hU` if and only if
`(aeval A p) *ᵥ u = 0` for every $u \in U$. -/
theorem aeval_restrict_mulVecLin_eq_zero_iff (A : Matrix n n R) {U : Submodule R (n → R)}
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) (p : R[X]) :
    aeval (A.mulVecLin.restrict hU) p = 0 ↔ ∀ u ∈ U, (aeval A p) *ᵥ u = 0 := by
  refine ⟨fun hp u hu ↦ ?_, fun hp ↦ LinearMap.ext fun ⟨u, hu⟩ ↦ Subtype.ext ?_⟩
  · have h0 := congr_arg Subtype.val (LinearMap.congr_fun hp ⟨u, hu⟩)
    rwa [coe_aeval_restrict_mulVecLin A hU p hu] at h0
  · rw [coe_aeval_restrict_mulVecLin A hU p hu, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    exact hp u hu

end EvalBridges

/-! ### Invariant-subspace minimal polynomial and Krylov specializations -/

section InvtMinpolyNoDec

variable {n K : Type*} [Fintype n] [Field K]

/-- The minimal polynomial of $A \in M_n(K)$ restricted to an `A.mulVecLin`-invariant subspace
$U \le K^n$, defined as `minpoly K (A.mulVecLin.restrict hU)`. -/
noncomputable def invtMinpoly (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) : K[X] :=
  minpoly K (A.mulVecLin.restrict hU)

/-- Definitional unfolding of `PaperLib.Matrix.invtMinpoly`. -/
theorem invtMinpoly_def (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    invtMinpoly A U hU = minpoly K (A.mulVecLin.restrict hU) := by rfl

@[simp, grind =]
theorem invtMinpoly_bot (A : Matrix n n K)
    (hbot : ∀ u ∈ (⊥ : Submodule K (n → K)), A *ᵥ u ∈ (⊥ : Submodule K (n → K)) := by simp) :
    invtMinpoly A ⊥ hbot = 1 :=
  minpoly.subsingleton K (A.mulVecLin.restrict hbot)

/-- For every $A$-invariant subspace $U \le K^n$, `invtMinpoly A U hU` is monic. -/
theorem invtMinpoly_monic (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    (invtMinpoly A U hU).Monic :=
  minpoly.monic (LinearMap.isIntegral (A.mulVecLin.restrict hU))

/-- `invtMinpoly A U hU` is nonzero in $K[X]$. -/
theorem invtMinpoly_ne_zero (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    invtMinpoly A U hU ≠ 0 :=
  (invtMinpoly_monic A U hU).ne_zero

/-- `invtMinpoly A U hU` divides the characteristic polynomial of the restricted endomorphism
`A.mulVecLin.restrict hU`. -/
theorem invtMinpoly_dvd_charpoly_restrict (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    invtMinpoly A U hU ∣ (A.mulVecLin.restrict hU).charpoly :=
  LinearMap.minpoly_dvd_charpoly (A.mulVecLin.restrict hU)

/-- The natural degree of `invtMinpoly A U hU` is at most $\dim_K U$. -/
theorem natDegree_invtMinpoly_le_finrank (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    (invtMinpoly A U hU).natDegree ≤ finrank K U := by
  have hdeg := Polynomial.natDegree_le_of_dvd (invtMinpoly_dvd_charpoly_restrict A U hU)
    (A.mulVecLin.restrict hU).charpoly_monic.ne_zero
  rwa [LinearMap.charpoly_natDegree] at hdeg

/-- Every scalar root $\mu \in K$ of `invtMinpoly A U hU` is realized by a nonzero eigenvector
$u \in U$ satisfying $A u = \mu u$. -/
theorem exists_eigenvector_mem_of_isRoot_invtMinpoly (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) {μ : K} (hμ : (invtMinpoly A U hU).IsRoot μ) :
    ∃ u ∈ U, u ≠ 0 ∧ A *ᵥ u = μ • u := by
  obtain ⟨⟨u, hu⟩, hvec⟩ := (Module.End.hasEigenvalue_of_isRoot hμ).exists_hasEigenvector
  exact ⟨u, hu, fun hu0 ↦ hvec.2 (Subtype.ext hu0), congr_arg Subtype.val hvec.apply_eq_smul⟩

/-- Every scalar root $\mu \in K$ of `invtMinpoly A U hU` is an eigenvalue of `A.mulVecLin`. -/
theorem hasEigenvalue_of_isRoot_invtMinpoly (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) {μ : K} (hμ : (invtMinpoly A U hU).IsRoot μ) :
    Module.End.HasEigenvalue (A.mulVecLin : Module.End K (n → K)) μ := by
  obtain ⟨u, _, hu_ne, hu_eq⟩ := exists_eigenvector_mem_of_isRoot_invtMinpoly A U hU hμ
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hu_eq, hu_ne⟩

end InvtMinpolyNoDec

section InvtMinpoly

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

@[simp, grind =]
theorem invtMinpoly_top (A : Matrix n n K)
    (htop : ∀ u ∈ (⊤ : Submodule K (n → K)), A *ᵥ u ∈ (⊤ : Submodule K (n → K)) :=
      fun _ _ ↦ Submodule.mem_top) :
    invtMinpoly A ⊤ htop = minpoly K A := by
  let e : (⊤ : Submodule K (n → K)) ≃ₗ[K] (n → K) := Submodule.topEquiv
  have hconj : e.conj (A.mulVecLin.restrict htop) = A.mulVecLin := by ext; rfl
  rw [invtMinpoly_def, ← minpoly_mulVecLin A, ← hconj]
  exact (minpoly.algEquiv_eq (e.conjAlgEquiv K) (A.mulVecLin.restrict htop)).symm

/-- `invtMinpoly A U hU` annihilates every vector $u \in U$ under $A$. -/
@[simp, grind =]
theorem aeval_invtMinpoly_mulVec (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) {u : n → K} (hu : u ∈ U) :
    (aeval A (invtMinpoly A U hU)) *ᵥ u = 0 :=
  (aeval_restrict_mulVecLin_eq_zero_iff A hU (invtMinpoly A U hU)).mp
    (minpoly.aeval K (A.mulVecLin.restrict hU)) u hu

/-- Universal divisibility property of `PaperLib.Matrix.invtMinpoly`: a polynomial $p \in K[X]$
annihilates every vector in $U$ under $A$ if and only if `invtMinpoly A U hU ∣ p`. -/
@[grind =]
theorem invtMinpoly_dvd_iff (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) {p : K[X]} :
    invtMinpoly A U hU ∣ p ↔ ∀ u ∈ U, (aeval A p) *ᵥ u = 0 := by
  rw [invtMinpoly_def, ← aeval_restrict_mulVecLin_eq_zero_iff A hU p]
  exact ⟨fun hdvd ↦ aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval K _),
    minpoly.dvd K _⟩

/-- Every monic polynomial $q \in K[X]$ annihilating $U$ under $A$ has degree at least
`(invtMinpoly A U hU).natDegree`. -/
theorem natDegree_invtMinpoly_le_of_monic (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) {q : K[X]} (hq : q.Monic)
    (hann : ∀ u ∈ U, (aeval A q) *ᵥ u = 0) :
    (invtMinpoly A U hU).natDegree ≤ q.natDegree :=
  Polynomial.natDegree_le_of_dvd ((invtMinpoly_dvd_iff A U hU).mpr hann) hq.ne_zero

/-- Uniqueness of the minimal-degree monic annihilator on $U$: if $q \in K[X]$ is monic,
annihilates $U$ under $A$, and has `q.natDegree ≤ (invtMinpoly A U hU).natDegree`, then
`q = invtMinpoly A U hU`. -/
theorem eq_invtMinpoly_of_monic_of_natDegree_le (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) {q : K[X]} (hq : q.Monic)
    (hann : ∀ u ∈ U, (aeval A q) *ᵥ u = 0)
    (hdeg : q.natDegree ≤ (invtMinpoly A U hU).natDegree) :
    q = invtMinpoly A U hU :=
  Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (invtMinpoly_monic A U hU) hq ((invtMinpoly_dvd_iff A U hU).mpr hann) hdeg

/-- Existence and uniqueness of `invtMinpoly A U hU` as the unique minimal-degree monic polynomial
annihilating $U$ under $A$. -/
theorem existsUnique_invtMinpoly (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    ∃! p : K[X], p.Monic ∧ (∀ u ∈ U, (aeval A p) *ᵥ u = 0) ∧
      ∀ q : K[X], q.Monic → (∀ u ∈ U, (aeval A q) *ᵥ u = 0) → p.natDegree ≤ q.natDegree := by
  refine ⟨invtMinpoly A U hU, ⟨invtMinpoly_monic A U hU,
    fun u hu ↦ aeval_invtMinpoly_mulVec A U hU hu,
    fun q hq hann ↦ natDegree_invtMinpoly_le_of_monic A U hU hq hann⟩, ?_⟩
  rintro q ⟨hq_mon, hq_ann, hq_min⟩
  exact eq_invtMinpoly_of_monic_of_natDegree_le A U hU hq_mon hq_ann
    (hq_min (invtMinpoly A U hU) (invtMinpoly_monic A U hU)
      fun u hu ↦ aeval_invtMinpoly_mulVec A U hU hu)

/-- For any `A.mulVecLin`-invariant subspace $U \le K^n$, the characteristic polynomial of
`A.mulVecLin.restrict hU` divides `A.charpoly`. -/
theorem charpoly_restrict_dvd_charpoly (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    (A.mulVecLin.restrict hU).charpoly ∣ A.charpoly := by
  refine ⟨(U.mapQ U A.mulVecLin hU).charpoly, ?_⟩
  rw [← A.charpoly_mulVecLin]
  exact LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U A.mulVecLin hU

/-- `invtMinpoly A U hU` divides the characteristic polynomial `A.charpoly`. -/
theorem invtMinpoly_dvd_charpoly (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    invtMinpoly A U hU ∣ A.charpoly :=
  (invtMinpoly_dvd_charpoly_restrict A U hU).trans (charpoly_restrict_dvd_charpoly A U hU)

/-- `invtMinpoly A U hU` divides the global minimal polynomial `minpoly K A`. -/
theorem invtMinpoly_dvd_minpoly (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    invtMinpoly A U hU ∣ minpoly K A := by
  rw [invtMinpoly_dvd_iff A U hU]
  intro u _
  rw [minpoly.aeval K A, zero_mulVec]

/-- Every scalar root $\mu \in K$ of `invtMinpoly A U hU` is a root of `A.charpoly`. -/
theorem isRoot_charpoly_of_isRoot_invtMinpoly (A : Matrix n n K) (U : Submodule K (n → K))
    (hU : ∀ u ∈ U, A *ᵥ u ∈ U) {μ : K} (hμ : (invtMinpoly A U hU).IsRoot μ) :
    A.charpoly.IsRoot μ := by
  rw [← A.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact hasEigenvalue_of_isRoot_invtMinpoly A U hU hμ

end InvtMinpoly

/-! ### Single-generator, multi-generator, and left-Krylov subspaces -/

section KrylovNoDec

variable {n K : Type*} [Fintype n] [Field K]

private lemma isCyclicVector_restrict_krylovSubmodule (A : Matrix n n K) (v : n → K) :
    Module.End.IsCyclicVector
      (A.mulVecLin.restrict (Module.End.krylovSubmodule_mem_invtSubmodule A.mulVecLin v))
      ⟨v, Module.End.mem_krylovSubmodule_self A.mulVecLin v⟩ := by
  let f : Module.End K (n → K) := A.mulVecLin
  let g := f.restrict (f.krylovSubmodule_mem_invtSubmodule v)
  let v₀ : f.krylovSubmodule v := ⟨v, f.mem_krylovSubmodule_self v⟩
  rw [Module.End.isCyclicVector_iff_span_eq_top, eq_top_iff]
  have hpow : ∀ k : ℕ, ((g ^ k) v₀ : n → K) = (f ^ k) v := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ']; exact congr_arg f ih
  have hmem_all : ∀ p : K[X],
      (⟨aeval f p v, Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p, rfl⟩⟩ :
        f.krylovSubmodule v) ∈
        Submodule.span K (Set.range fun k : ℕ ↦ (g ^ k) v₀) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hadd : (⟨aeval f (p + q) v,
          Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p + q, rfl⟩⟩ :
            f.krylovSubmodule v) =
          ⟨aeval f p v, Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨p, rfl⟩⟩ +
          ⟨aeval f q v, Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨q, rfl⟩⟩ := by
        ext; simp
      exact hadd ▸ add_mem hp hq
    | monomial k a =>
      have hmon : (⟨aeval f (monomial k a) v,
          Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr ⟨monomial k a, rfl⟩⟩ :
            f.krylovSubmodule v) = a • (g ^ k) v₀ := by
        ext; simp [Algebra.algebraMap_eq_smul_one, hpow]
      exact hmon ▸ Submodule.smul_mem _ a (Submodule.subset_span ⟨k, rfl⟩)
  rintro ⟨x, hx⟩ -
  obtain ⟨p, rfl⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp hx
  exact hmem_all p

/-- For every vector $v \in K^n$ (including $v = 0$), the minimal polynomial of $A$ restricted to
$K_A(v)$ equals the characteristic polynomial of $A|_{K_A(v)}$. -/
theorem invtMinpoly_krylovSubmodule_eq_charpoly_restrict (A : Matrix n n K) (v : n → K)
    (hK : ∀ u ∈ Module.End.krylovSubmodule A.mulVecLin v,
      A *ᵥ u ∈ Module.End.krylovSubmodule A.mulVecLin v :=
      Module.End.krylovSubmodule_mem_invtSubmodule A.mulVecLin v) :
    invtMinpoly A (Module.End.krylovSubmodule A.mulVecLin v) hK =
      (A.mulVecLin.restrict hK).charpoly :=
  (isCyclicVector_restrict_krylovSubmodule A v).minpoly_eq_charpoly

/-- Exact degree identity on single-generator Krylov subspaces: for every $v \in K^n$ (including
$v = 0$), `(invtMinpoly A (Module.End.krylovSubmodule A.mulVecLin v) hK).natDegree =
finrank K (Module.End.krylovSubmodule A.mulVecLin v)`. -/
@[simp]
theorem natDegree_invtMinpoly_krylovSubmodule (A : Matrix n n K) (v : n → K)
    (hK : ∀ u ∈ Module.End.krylovSubmodule A.mulVecLin v,
      A *ᵥ u ∈ Module.End.krylovSubmodule A.mulVecLin v :=
      Module.End.krylovSubmodule_mem_invtSubmodule A.mulVecLin v) :
    (invtMinpoly A (Module.End.krylovSubmodule A.mulVecLin v) hK).natDegree =
      finrank K (Module.End.krylovSubmodule A.mulVecLin v) :=
  (isCyclicVector_restrict_krylovSubmodule A v).natDegree_minpoly_eq_finrank

/-- The multi-generator Krylov subspace $\bigsqcup_{w \in S} K_A(w) \le K^n$ generated by a subset
$S \subseteq K^n$ under $A \in M_n(K)$. -/
def multiKrylovSubmodule (A : Matrix n n K) (S : Set (n → K)) : Submodule K (n → K) :=
  ⨆ w ∈ S, Module.End.krylovSubmodule A.mulVecLin w

/-- Definitional unfolding of `PaperLib.Matrix.multiKrylovSubmodule`. -/
theorem multiKrylovSubmodule_def (A : Matrix n n K) (S : Set (n → K)) :
    multiKrylovSubmodule A S = ⨆ w ∈ S, Module.End.krylovSubmodule A.mulVecLin w := by rfl

@[simp, grind =]
theorem multiKrylovSubmodule_empty (A : Matrix n n K) :
    multiKrylovSubmodule A ∅ = ⊥ := by simp [multiKrylovSubmodule_def]

@[simp, grind =]
theorem multiKrylovSubmodule_singleton (A : Matrix n n K) (v : n → K) :
    multiKrylovSubmodule A {v} = Module.End.krylovSubmodule A.mulVecLin v := by
  simp [multiKrylovSubmodule_def]

/-- Every generator $w \in S$ belongs to `multiKrylovSubmodule A S`. -/
theorem subset_multiKrylovSubmodule (A : Matrix n n K) (S : Set (n → K)) :
    S ⊆ (multiKrylovSubmodule A S : Set (n → K)) := fun w hw ↦
  SetLike.mem_coe.mpr <|
    le_biSup (fun z ↦ Module.End.krylovSubmodule A.mulVecLin z) hw
      (Module.End.mem_krylovSubmodule_self A.mulVecLin w)

/-- `multiKrylovSubmodule A S` is `A.mulVecLin`-invariant. -/
theorem multiKrylovSubmodule_mem_invtSubmodule (A : Matrix n n K) (S : Set (n → K)) :
    multiKrylovSubmodule A S ∈ Module.End.invtSubmodule A.mulVecLin := by
  rw [Module.End.mem_invtSubmodule, multiKrylovSubmodule_def]
  exact iSup₂_le fun w hw ↦
    (Module.End.krylovSubmodule_mem_invtSubmodule A.mulVecLin w).trans
      (Submodule.comap_mono (le_biSup (fun z ↦ Module.End.krylovSubmodule A.mulVecLin z) hw))

end KrylovNoDec

section Krylov

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

private lemma mulVecLin_pow_apply (A : Matrix n n K) (j : ℕ) (v : n → K) :
    ((A.mulVecLin : Module.End K (n → K)) ^ j) v = (A ^ j) *ᵥ v := by
  rw [← mulVecLin_pow, mulVecLin_apply]

/-- A polynomial $p \in K[X]$ annihilates the Krylov subspace $K_A(v)$ if and only if
`(aeval A p) *ᵥ v = 0`. -/
theorem forall_mem_krylovSubmodule_aeval_mulVec_eq_zero_iff (A : Matrix n n K) (v : n → K)
    (p : K[X]) :
    (∀ u ∈ Module.End.krylovSubmodule A.mulVecLin v, (aeval A p) *ᵥ u = 0) ↔
      (aeval A p) *ᵥ v = 0 := by
  refine ⟨fun h ↦ h v (Module.End.mem_krylovSubmodule_self A.mulVecLin v), fun hv u hu ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp hu
  rw [← aeval_mulVecLin_apply] at hv ⊢
  change (aeval (A.mulVecLin : Module.End K (n → K)) p *
    aeval (A.mulVecLin : Module.End K (n → K)) q) v = 0
  rw [← map_mul, mul_comm, map_mul]
  change aeval (A.mulVecLin : Module.End K (n → K)) q
    (aeval (A.mulVecLin : Module.End K (n → K)) p v) = 0
  rw [hv, map_zero]

/-- `invtMinpoly A` on $K_A(v)$ divides $p \in K[X]$ if and only if `(aeval A p) *ᵥ v = 0`. -/
theorem invtMinpoly_krylovSubmodule_dvd_iff (A : Matrix n n K) (v : n → K)
    (hK : ∀ u ∈ Module.End.krylovSubmodule A.mulVecLin v,
      A *ᵥ u ∈ Module.End.krylovSubmodule A.mulVecLin v :=
      Module.End.krylovSubmodule_mem_invtSubmodule A.mulVecLin v)
    {p : K[X]} :
    invtMinpoly A (Module.End.krylovSubmodule A.mulVecLin v) hK ∣ p ↔ (aeval A p) *ᵥ v = 0 := by
  rw [invtMinpoly_dvd_iff A _ hK, forall_mem_krylovSubmodule_aeval_mulVec_eq_zero_iff]

/-- Cayley--Hamilton finite-span identity for single-generator Krylov subspaces: $K_A(v)$ equals
$\mathrm{span}_K \{A^j v \mid 0 \le j < |n|\}$. -/
theorem krylovSubmodule_eq_span_fin_card (A : Matrix n n K) (v : n → K) :
    Module.End.krylovSubmodule A.mulVecLin v =
      Submodule.span K (Set.range fun j : Fin (Fintype.card n) ↦ (A ^ (j : ℕ)) *ᵥ v) := by
  have hCH : aeval (A.mulVecLin : Module.End K (n → K)) A.charpoly v = 0 := by
    rw [aeval_mulVecLin_apply, aeval_self_charpoly, zero_mulVec]
  rw [Module.End.krylovSubmodule_eq_span_fin_of_aeval_eq_zero A.charpoly_monic hCH]
  congr 1; ext x; simp only [Set.mem_range, mulVecLin_pow_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.cast A.charpoly_natDegree_eq_dim, hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨j.cast A.charpoly_natDegree_eq_dim.symm, hj⟩⟩

/-- `multiKrylovSubmodule A S` equals
$\mathrm{span}_K \{A^j w \mid j \in \mathbb{N},\, w \in S\}$. -/
theorem multiKrylovSubmodule_eq_span_nat (A : Matrix n n K) (S : Set (n → K)) :
    multiKrylovSubmodule A S =
      Submodule.span K {x : n → K | ∃ (j : ℕ) (w : n → K), w ∈ S ∧ (A ^ j) *ᵥ w = x} := by
  rw [multiKrylovSubmodule_def]
  refine le_antisymm (iSup₂_le fun w hw ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [Module.End.krylovSubmodule_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; dsimp only; rw [SetLike.mem_coe, mulVecLin_pow_apply]
    exact Submodule.subset_span ⟨j, w, hw, rfl⟩
  · rintro _ ⟨j, w, hw, rfl⟩; rw [SetLike.mem_coe, ← mulVecLin_pow_apply]
    exact le_biSup (fun z ↦ Module.End.krylovSubmodule A.mulVecLin z) hw
      (Module.End.pow_apply_mem_krylovSubmodule A.mulVecLin w j)

/-- Cayley--Hamilton finite-span identity for multi-generator Krylov subspaces:
`multiKrylovSubmodule A S` equals
$\mathrm{span}_K \{A^j w \mid j \in \mathrm{Fin}(|n|),\, w \in S\}$. -/
theorem multiKrylovSubmodule_eq_span_fin_card (A : Matrix n n K) (S : Set (n → K)) :
    multiKrylovSubmodule A S = Submodule.span K
      {x : n → K | ∃ (j : Fin (Fintype.card n)) (w : n → K), w ∈ S ∧ (A ^ (j : ℕ)) *ᵥ w = x} := by
  rw [multiKrylovSubmodule_def]
  refine le_antisymm (iSup₂_le fun w hw ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [krylovSubmodule_eq_span_fin_card A w, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, w, hw, rfl⟩
  · rintro _ ⟨j, w, hw, rfl⟩; rw [SetLike.mem_coe, ← mulVecLin_pow_apply]
    exact le_biSup (fun z ↦ Module.End.krylovSubmodule A.mulVecLin z) hw
      (Module.End.pow_apply_mem_krylovSubmodule A.mulVecLin w j)

/-- A polynomial $p \in K[X]$ annihilates `multiKrylovSubmodule A S` under $A$ if and only if it
annihilates every generator $w \in S$. -/
theorem forall_mem_multiKrylovSubmodule_aeval_mulVec_eq_zero_iff (A : Matrix n n K)
    (S : Set (n → K)) (p : K[X]) :
    (∀ u ∈ multiKrylovSubmodule A S, (aeval A p) *ᵥ u = 0) ↔
      ∀ w ∈ S, (aeval A p) *ᵥ w = 0 := by
  refine ⟨fun h w hw ↦ h w (subset_multiKrylovSubmodule A S hw), fun h ↦ ?_⟩
  have hle : multiKrylovSubmodule A S ≤ LinearMap.ker (aeval A p).mulVecLin :=
    iSup₂_le fun w hw u hu ↦
      (forall_mem_krylovSubmodule_aeval_mulVec_eq_zero_iff A w p).mpr (h w hw) u hu
  exact fun u hu ↦ hle hu

/-- `invtMinpoly A` on `multiKrylovSubmodule A S` divides $p \in K[X]$ if and only if
`(aeval A p) *ᵥ w = 0` for all $w \in S$. -/
@[grind =]
theorem invtMinpoly_multiKrylovSubmodule_dvd_iff (A : Matrix n n K) (S : Set (n → K))
    (hS : ∀ u ∈ multiKrylovSubmodule A S, A *ᵥ u ∈ multiKrylovSubmodule A S :=
      multiKrylovSubmodule_mem_invtSubmodule A S)
    {p : K[X]} :
    invtMinpoly A (multiKrylovSubmodule A S) hS ∣ p ↔ ∀ w ∈ S, (aeval A p) *ᵥ w = 0 := by
  rw [invtMinpoly_dvd_iff A _ hS, forall_mem_multiKrylovSubmodule_aeval_mulVec_eq_zero_iff]

/-- Left-Krylov divisibility: for $Y = K_{A^\top}(b)$, `invtMinpoly Aᵀ Y hY` divides $q \in K[X]$
if and only if `b ᵥ* aeval A q = 0`. -/
theorem invtMinpoly_transpose_krylovSubmodule_dvd_iff (A : Matrix n n K) (b : n → K)
    (hY : ∀ v ∈ Module.End.krylovSubmodule Aᵀ.mulVecLin b,
      Aᵀ *ᵥ v ∈ Module.End.krylovSubmodule Aᵀ.mulVecLin b :=
      Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin b)
    {q : K[X]} :
    invtMinpoly Aᵀ (Module.End.krylovSubmodule Aᵀ.mulVecLin b) hY ∣ q ↔
      b ᵥ* aeval A q = 0 := by
  rw [invtMinpoly_krylovSubmodule_dvd_iff Aᵀ b hY, aeval_transpose, mulVec_transpose]

/-- `invtMinpoly Aᵀ` on $Y = K_{A^\top}(b)$ divides `A.charpoly`. -/
theorem invtMinpoly_transpose_krylovSubmodule_dvd_charpoly (A : Matrix n n K) (b : n → K)
    (hY : ∀ v ∈ Module.End.krylovSubmodule Aᵀ.mulVecLin b,
      Aᵀ *ᵥ v ∈ Module.End.krylovSubmodule Aᵀ.mulVecLin b :=
      Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin b) :
    invtMinpoly Aᵀ (Module.End.krylovSubmodule Aᵀ.mulVecLin b) hY ∣ A.charpoly := by
  rw [← A.charpoly_transpose]
  exact invtMinpoly_dvd_charpoly Aᵀ (Module.End.krylovSubmodule Aᵀ.mulVecLin b) hY

/-- `invtMinpoly Aᵀ (Module.End.krylovSubmodule Aᵀ.mulVecLin b) _` is the unique minimal-degree
monic polynomial $Q \in K[X]$ satisfying `b ᵥ* aeval A Q = 0`. -/
theorem existsUnique_vecMul_aeval_eq_zero (A : Matrix n n K) (b : n → K) :
    ∃! Q : K[X], Q.Monic ∧ b ᵥ* aeval A Q = 0 ∧
      ∀ q : K[X], q.Monic → b ᵥ* aeval A q = 0 → Q.natDegree ≤ q.natDegree := by
  let Y := Module.End.krylovSubmodule Aᵀ.mulVecLin b
  have hY := Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin b
  let Q₀ := invtMinpoly Aᵀ Y hY
  have hQ₀_vec : b ᵥ* aeval A Q₀ = 0 :=
    (invtMinpoly_transpose_krylovSubmodule_dvd_iff A b hY).mp dvd_rfl
  refine ⟨Q₀, ⟨invtMinpoly_monic Aᵀ Y hY, hQ₀_vec, fun q hq hqb ↦
    Polynomial.natDegree_le_of_dvd
      ((invtMinpoly_transpose_krylovSubmodule_dvd_iff A b hY).mpr hqb) hq.ne_zero⟩, ?_⟩
  rintro q ⟨hq_mon, hq_vec, hq_min⟩
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (invtMinpoly_monic Aᵀ Y hY) hq_mon
    ((invtMinpoly_transpose_krylovSubmodule_dvd_iff A b hY).mpr hq_vec)
    (hq_min Q₀ (invtMinpoly_monic Aᵀ Y hY) hQ₀_vec)

end Krylov

/-! ### Dot-product orthogonal complements and orthogonal invariant factorizations -/

section DotOrthogonal

/-- The dot-product orthogonal complement $\{w \in R^n \mid \forall u \in U,\, w \cdot u = 0\}$ of
an $R$-submodule $U \le R^n$. -/
@[expose]
def dotOrthogonal {n R : Type*} [Fintype n] [CommSemiring R]
    (U : Submodule R (n → R)) : Submodule R (n → R) where
  carrier := {w : n → R | ∀ u ∈ U, w ⬝ᵥ u = 0}
  add_mem' {w₁ w₂} hw₁ hw₂ u hu := by rw [add_dotProduct, hw₁ u hu, hw₂ u hu, add_zero]
  zero_mem' u _ := zero_dotProduct u
  smul_mem' c {w} hw u hu := by rw [smul_dotProduct, hw u hu, smul_zero]

/-- Definitional carrier expansion of `PaperLib.Matrix.dotOrthogonal`. -/
theorem dotOrthogonal_def {n R : Type*} [Fintype n] [CommSemiring R]
    (U : Submodule R (n → R)) :
    (dotOrthogonal U : Set (n → R)) = {w : n → R | ∀ u ∈ U, w ⬝ᵥ u = 0} := rfl

/-- Membership in `PaperLib.Matrix.dotOrthogonal U` holds iff `w ⬝ᵥ u = 0` for all `u ∈ U`. -/
@[grind =]
theorem mem_dotOrthogonal_iff {n R : Type*} [Fintype n] [CommSemiring R]
    {U : Submodule R (n → R)} {w : n → R} :
    w ∈ dotOrthogonal U ↔ ∀ u ∈ U, w ⬝ᵥ u = 0 := Iff.rfl

@[simp, grind =]
theorem dotOrthogonal_bot {n R : Type*} [Fintype n] [CommSemiring R] :
    dotOrthogonal (⊥ : Submodule R (n → R)) = ⊤ := by ext w; simp [mem_dotOrthogonal_iff]

/-- Antitonicity of `PaperLib.Matrix.dotOrthogonal`:
`U ≤ V → dotOrthogonal V ≤ dotOrthogonal U`. -/
theorem dotOrthogonal_anti {n R : Type*} [Fintype n] [CommSemiring R]
    {U V : Submodule R (n → R)} (h : U ≤ V) :
    dotOrthogonal V ≤ dotOrthogonal U :=
  fun _ hw u hu ↦ hw u (h hu)

/-- Two submodules $U, V \le R^n$ are dot-product orthogonal if `v ⬝ᵥ u = 0` for all `u ∈ U` and
`v ∈ V`. -/
@[expose]
def AreDotOrthogonal {n R : Type*} [Fintype n] [CommSemiring R]
    (U V : Submodule R (n → R)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, v ⬝ᵥ u = 0

/-- Definitional unfolding of `PaperLib.Matrix.AreDotOrthogonal`. -/
theorem areDotOrthogonal_def {n R : Type*} [Fintype n] [CommSemiring R]
    (U V : Submodule R (n → R)) :
    AreDotOrthogonal U V ↔ ∀ u ∈ U, ∀ v ∈ V, v ⬝ᵥ u = 0 := Iff.rfl

@[grind =]
theorem areDotOrthogonal_iff {n R : Type*} [Fintype n] [CommSemiring R]
    {U V : Submodule R (n → R)} :
    AreDotOrthogonal U V ↔ ∀ u ∈ U, ∀ v ∈ V, v ⬝ᵥ u = 0 := Iff.rfl

/-- Symmetry of `PaperLib.Matrix.AreDotOrthogonal`. -/
theorem AreDotOrthogonal.symm {n R : Type*} [Fintype n] [CommSemiring R]
    {U V : Submodule R (n → R)} (h : AreDotOrthogonal U V) :
    AreDotOrthogonal V U :=
  fun v hv u hu ↦ (dotProduct_comm u v).trans (h u hu v hv)

/-- Inclusion in `dotOrthogonal U` is equivalent to `AreDotOrthogonal U V`. -/
theorem le_dotOrthogonal_iff_areDotOrthogonal {n R : Type*} [Fintype n] [CommSemiring R]
    {U V : Submodule R (n → R)} :
    V ≤ dotOrthogonal U ↔ AreDotOrthogonal U V :=
  ⟨fun h u hu _ hv ↦ h hv u hu, fun h _ hv u hu ↦ h u hu _ hv⟩

/-- If $U \le R^n$ is `A.mulVecLin`-invariant, then `dotOrthogonal U` is
`Aᵀ.mulVecLin`-invariant. -/
theorem dotOrthogonal_mem_invtSubmodule_transpose {n R : Type*} [Fintype n] [CommSemiring R]
    (A : Matrix n n R) {U : Submodule R (n → R)} (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    ∀ w ∈ dotOrthogonal U, Aᵀ *ᵥ w ∈ dotOrthogonal U := fun w hw u hu ↦ by
  rw [mulVec_transpose, ← dotProduct_mulVec]
  exact hw (A *ᵥ u) (hU u hu)

section EquivDualQuot

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Over any commutative ring $R$, coordinate dot-product pairing identifies `dotOrthogonal U`
linearly with `Module.Dual R ((n → R) ⧸ U)` via `w ↦ ([x] ↦ w ⬝ᵥ x)`. -/
def dotOrthogonalEquivDualQuot (U : Submodule R (n → R)) :
    dotOrthogonal U ≃ₗ[R] Module.Dual R ((n → R) ⧸ U) :=
  LinearEquiv.ofLinearMap
    { toFun := fun w ↦ U.liftQ (dotProductEquiv R n w.val) fun u hu ↦ w.property u hu
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U q
        exact add_dotProduct w₁.val w₂.val x
      map_smul' := fun c w ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U q
        exact smul_dotProduct c w.val x }
    { toFun := fun φ ↦ ⟨(dotProductEquiv R n).symm (φ ∘ₗ U.mkQ), fun u hu ↦ by
        have h := LinearMap.congr_fun
          ((dotProductEquiv R n).apply_symm_apply (φ ∘ₗ U.mkQ)) u
        rw [dotProductEquiv_apply_apply] at h
        rw [h, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero U).mpr hu, map_zero]⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext <| by
        change (dotProductEquiv R n).symm ((φ₁ + φ₂) ∘ₗ U.mkQ) =
          (dotProductEquiv R n).symm (φ₁ ∘ₗ U.mkQ) + (dotProductEquiv R n).symm (φ₂ ∘ₗ U.mkQ)
        rw [LinearMap.add_comp, map_add]
      map_smul' := fun c φ ↦ Subtype.ext <| by
        change (dotProductEquiv R n).symm ((c • φ) ∘ₗ U.mkQ) =
          c • (dotProductEquiv R n).symm (φ ∘ₗ U.mkQ)
        rw [LinearMap.smul_comp, map_smul] }
    (LinearMap.ext fun φ ↦ LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U q
      exact LinearMap.congr_fun ((dotProductEquiv R n).apply_symm_apply (φ ∘ₗ U.mkQ)) x)
    (LinearMap.ext fun w ↦ Subtype.ext <| funext fun i ↦ by
      have h : U.liftQ (dotProductEquiv R n w.val) (fun u hu ↦ w.property u hu) ∘ₗ U.mkQ =
          dotProductEquiv R n w.val := U.liftQ_mkQ _ _
      change ((dotProductEquiv R n).symm
        (U.liftQ (dotProductEquiv R n w.val) (fun u hu ↦ w.property u hu) ∘ₗ U.mkQ)) i = w.val i
      rw [h, LinearEquiv.symm_apply_apply])

/-- Definitional evaluation of `PaperLib.Matrix.dotOrthogonalEquivDualQuot` on `[x]`. -/
@[simp, grind =]
theorem dotOrthogonalEquivDualQuot_apply (U : Submodule R (n → R)) (w : dotOrthogonal U)
    (x : n → R) :
    dotOrthogonalEquivDualQuot U w (Submodule.Quotient.mk x) = w.val ⬝ᵥ x := by rfl

/-- Evaluating `(dotOrthogonalEquivDualQuot U).symm φ` at coordinate `i` equals
`φ (Submodule.Quotient.mk (Pi.single i 1))`. -/
@[simp, grind =]
theorem coe_dotOrthogonalEquivDualQuot_symm_apply (U : Submodule R (n → R))
    (φ : Module.Dual R ((n → R) ⧸ U)) (i : n) :
    ((dotOrthogonalEquivDualQuot U).symm φ : n → R) i =
      φ (Submodule.Quotient.mk (Pi.single i 1)) := by
  simp [dotOrthogonalEquivDualQuot]

/-- `dotOrthogonalEquivDualQuot U` intertwines `Aᵀ.mulVecLin.restrict` on `dotOrthogonal U` with
`(U.mapQ U A.mulVecLin hU).dualMap`. -/
theorem dotOrthogonalEquivDualQuot_comp_restrict_transpose (A : Matrix n n R)
    {U : Submodule R (n → R)} (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    (dotOrthogonalEquivDualQuot U).toLinearMap ∘ₗ
        Aᵀ.mulVecLin.restrict (dotOrthogonal_mem_invtSubmodule_transpose A hU) =
      (U.mapQ U A.mulVecLin hU).dualMap ∘ₗ (dotOrthogonalEquivDualQuot U).toLinearMap := by
  refine LinearMap.ext fun w ↦ LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U q
  change (Aᵀ *ᵥ w.val) ⬝ᵥ x = w.val ⬝ᵥ (A *ᵥ x)
  rw [mulVec_transpose, ← dotProduct_mulVec]

/-- Conjugating `Aᵀ.mulVecLin.restrict` along `dotOrthogonalEquivDualQuot U` recovers
`(U.mapQ U A.mulVecLin hU).dualMap`. -/
@[grind =]
theorem dotOrthogonalEquivDualQuot_conj_transpose (A : Matrix n n R)
    {U : Submodule R (n → R)} (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    (dotOrthogonalEquivDualQuot U).conj
        (Aᵀ.mulVecLin.restrict (dotOrthogonal_mem_invtSubmodule_transpose A hU)) =
      (U.mapQ U A.mulVecLin hU).dualMap := by
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨w, rfl⟩ := (dotOrthogonalEquivDualQuot U).surjective φ
  simpa [LinearEquiv.conj_apply] using
    LinearMap.congr_fun (dotOrthogonalEquivDualQuot_comp_restrict_transpose A hU) w

end EquivDualQuot

section FieldDim

variable {n K : Type*} [Fintype n] [Field K]

/-- Over **every** field $K$ (including positive characteristic where isotropic subspaces satisfy
$U \cap U^\perp \neq \{0\}$), $\dim_K U + \dim_K (U^\perp) = |n|$. -/
theorem finrank_add_finrank_dotOrthogonal (U : Submodule K (n → K)) :
    finrank K U + finrank K (dotOrthogonal U) = Fintype.card n := by
  classical
  rw [(dotOrthogonalEquivDualQuot U).finrank_eq, Subspace.dual_finrank_eq, add_comm,
    Submodule.finrank_quotient_add_finrank, Module.finrank_pi]

@[simp, grind =]
theorem dotOrthogonal_top : dotOrthogonal (⊤ : Submodule K (n → K)) = ⊥ := by
  refine Submodule.finrank_eq_zero.mp ?_
  have h := finrank_add_finrank_dotOrthogonal (⊤ : Submodule K (n → K))
  rw [finrank_top, Module.finrank_pi] at h; omega

/-- Double-orthogonal involutivity `dotOrthogonal (dotOrthogonal U) = U` over any field $K$. -/
@[simp, grind =]
theorem dotOrthogonal_dotOrthogonal (U : Submodule K (n → K)) :
    dotOrthogonal (dotOrthogonal U) = U := by
  refine (Submodule.eq_of_le_of_finrank_eq (fun u hu w hw ↦ ?_) ?_).symm
  · rw [dotProduct_comm]; exact hw u hu
  · have h₁ := finrank_add_finrank_dotOrthogonal U
    have h₂ := finrank_add_finrank_dotOrthogonal (dotOrthogonal U)
    omega

/-- Unconditional dimension bound for dot-product orthogonal subspaces over any field $K$: if
`∀ u ∈ U, ∀ v ∈ V, v ⬝ᵥ u = 0`, then `finrank K U + finrank K V ≤ Fintype.card n`. -/
theorem finrank_add_finrank_le_card_of_dotOrthogonal {U V : Submodule K (n → K)}
    (horth : ∀ u ∈ U, ∀ v ∈ V, v ⬝ᵥ u = 0) :
    finrank K U + finrank K V ≤ Fintype.card n := by
  have hdim := Submodule.finrank_mono (le_dotOrthogonal_iff_areDotOrthogonal.mpr horth)
  have hsum := finrank_add_finrank_dotOrthogonal U
  omega

/-- Over any field $K$, the characteristic polynomial of `Aᵀ` restricted to `dotOrthogonal U`
equals the characteristic polynomial of the quotient map `U.mapQ U A.mulVecLin hU`. -/
theorem charpoly_restrict_dotOrthogonal_eq_charpoly_mapQ (A : Matrix n n K)
    {U : Submodule K (n → K)} (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    (Aᵀ.mulVecLin.restrict (dotOrthogonal_mem_invtSubmodule_transpose A hU)).charpoly =
      (U.mapQ U A.mulVecLin hU).charpoly := by
  classical
  rw [← LinearEquiv.charpoly_conj (dotOrthogonalEquivDualQuot U),
    dotOrthogonalEquivDualQuot_conj_transpose A hU, LinearMap.charpoly_dualMap]

end FieldDim

section FieldCharpoly

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Exact complementary characteristic-polynomial factorization: if $U \le K^n$ is $A$-invariant,
then $\chi_{A|_U} \cdot \chi_{A^\top|_{U^\perp}} = \chi_A$. -/
theorem charpoly_restrict_mul_charpoly_restrict_dotOrthogonal (A : Matrix n n K)
    {U : Submodule K (n → K)} (hU : ∀ u ∈ U, A *ᵥ u ∈ U) :
    (A.mulVecLin.restrict hU).charpoly *
        (Aᵀ.mulVecLin.restrict (dotOrthogonal_mem_invtSubmodule_transpose A hU)).charpoly =
      A.charpoly := by
  rw [charpoly_restrict_dotOrthogonal_eq_charpoly_mapQ A hU, ← A.charpoly_mulVecLin,
    ← LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U A.mulVecLin hU]

/-- **Bilinearly Orthogonal Invariant Characteristic-Polynomial Divisibility**: over any field $K$,
if $U \le K^n$ is $A$-invariant, $V \le K^n$ is $A^\top$-invariant, and $v \cdot u = 0$ for all
$u \in U$ and $v \in V$, then $\chi_{A|_U} \cdot \chi_{A^\top|_V} \mid \chi_A$. -/
theorem charpoly_restrict_mul_charpoly_restrict_transpose_dvd_charpoly (A : Matrix n n K)
    {U V : Submodule K (n → K)} (hU : ∀ u ∈ U, A *ᵥ u ∈ U) (hV : ∀ v ∈ V, Aᵀ *ᵥ v ∈ V)
    (horth : ∀ u ∈ U, ∀ v ∈ V, v ⬝ᵥ u = 0) :
    (A.mulVecLin.restrict hU).charpoly * (Aᵀ.mulVecLin.restrict hV).charpoly ∣ A.charpoly := by
  have hUperp := dotOrthogonal_mem_invtSubmodule_transpose A hU
  have hVle : V ≤ dotOrthogonal U := le_dotOrthogonal_iff_areDotOrthogonal.mpr horth
  let V' : Submodule K (dotOrthogonal U) := V.comap (dotOrthogonal U).subtype
  have hV'_inv : V' ≤ V'.comap (Aᵀ.mulVecLin.restrict hUperp) := fun w hw ↦ hV w.val hw
  let eV : V ≃ₗ[K] V' :=
    { toFun := fun v ↦ ⟨⟨v.val, hVle v.property⟩, v.property⟩, invFun :=
        fun w ↦ ⟨w.val.val, w.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hconjV : eV.conj (Aᵀ.mulVecLin.restrict hV) =
      (Aᵀ.mulVecLin.restrict hUperp).restrict hV'_inv := by ext; rfl
  have hdvd_perp : (Aᵀ.mulVecLin.restrict hV).charpoly ∣
      (Aᵀ.mulVecLin.restrict hUperp).charpoly := by
    rw [← LinearEquiv.charpoly_conj eV, hconjV,
      LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ V'
        (Aᵀ.mulVecLin.restrict hUperp) hV'_inv]
    exact dvd_mul_right _ _
  rw [← charpoly_restrict_mul_charpoly_restrict_dotOrthogonal A hU]
  exact mul_dvd_mul_left (A.mulVecLin.restrict hU).charpoly hdvd_perp

/-- **Bilinearly Orthogonal Invariant Minimal-Polynomial Product Divisibility**: over any field
$K$, if $U \le K^n$ is $A$-invariant, $V \le K^n$ is $A^\top$-invariant, and $v \cdot u = 0$ for
all $u \in U$ and $v \in V$, then
`(invtMinpoly A U hU) * (invtMinpoly Aᵀ V hV) ∣ A.charpoly`. -/
theorem invtMinpoly_mul_invtMinpoly_transpose_dvd_charpoly (A : Matrix n n K)
    {U V : Submodule K (n → K)} (hU : ∀ u ∈ U, A *ᵥ u ∈ U) (hV : ∀ v ∈ V, Aᵀ *ᵥ v ∈ V)
    (horth : ∀ u ∈ U, ∀ v ∈ V, v ⬝ᵥ u = 0) :
    invtMinpoly A U hU * invtMinpoly Aᵀ V hV ∣ A.charpoly :=
  (mul_dvd_mul (invtMinpoly_dvd_charpoly_restrict A U hU)
    (invtMinpoly_dvd_charpoly_restrict Aᵀ V hV)).trans
    (charpoly_restrict_mul_charpoly_restrict_transpose_dvd_charpoly A hU hV horth)

end FieldCharpoly

end DotOrthogonal

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- **Sharpness witness (`charpoly` vs `minpoly`)**: on $\mathbb{Q}^2$, there exist a $2 \times 2$
matrix $A$ (namely $A = 0$) and dot-product orthogonal subspaces $U = \mathbb{Q} e_0$
($A$-invariant) and $V = \mathbb{Q} e_1$ ($A^\top$-invariant) such that
`(invtMinpoly A U hU) * (invtMinpoly Aᵀ V hV)` divides `A.charpoly` ($= X^2$) yet does **not**
divide `minpoly ℚ A` ($= X$). -/
theorem exists_invtMinpoly_mul_not_dvd_minpoly :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (U V : Submodule ℚ (Fin 2 → ℚ))
      (hU : ∀ u ∈ U, A *ᵥ u ∈ U) (hV : ∀ v ∈ V, Aᵀ *ᵥ v ∈ V),
      AreDotOrthogonal U V ∧
        invtMinpoly A U hU * invtMinpoly Aᵀ V hV ∣ A.charpoly ∧
        ¬ (invtMinpoly A U hU * invtMinpoly Aᵀ V hV ∣ minpoly ℚ A) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := 0
  let e₀ : Fin 2 → ℚ := ![1, 0]
  let e₁ : Fin 2 → ℚ := ![0, 1]
  let U : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e₀}
  let V : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e₁}
  have hU : ∀ u ∈ U, A *ᵥ u ∈ U := fun _ _ ↦ by simp [A]
  have hV : ∀ v ∈ V, Aᵀ *ᵥ v ∈ V := fun _ _ ↦ by simp [A]
  have horth : AreDotOrthogonal U V := by
    rw [← le_dotOrthogonal_iff_areDotOrthogonal, Submodule.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, mem_dotOrthogonal_iff]
    have hle : U ≤ LinearMap.ker (dotProductEquiv ℚ (Fin 2) e₁) := by
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
        dotProductEquiv_apply_apply]
      norm_num [e₀, e₁, dotProduct, Fin.sum_univ_two]
    exact fun u hu ↦ hle hu
  have hp_eq : ∀ (M : Matrix (Fin 2) (Fin 2) ℚ) (W : Submodule ℚ (Fin 2 → ℚ))
      (hW : ∀ w ∈ W, M *ᵥ w ∈ W) (w₀ : Fin 2 → ℚ) (i : Fin 2),
      M = 0 → w₀ ∈ W → w₀ i ≠ 0 → invtMinpoly M W hW = X := by
    intro M W hW w₀ i hM hw₀ hwi
    have hdvd : invtMinpoly M W hW ∣ X := (invtMinpoly_dvd_iff M W hW).mpr fun _ _ ↦ by simp [hM]
    have hne1 : invtMinpoly M W hW ≠ 1 := fun h1 ↦ by
      have h := aeval_invtMinpoly_mulVec M W hW hw₀
      rw [h1, map_one, one_mulVec] at h
      exact hwi (congr_fun h i)
    rcases Polynomial.irreducible_X.dvd_iff.mp hdvd with hunit | hassoc
    · exact absurd ((invtMinpoly_monic M W hW).eq_one_of_isUnit hunit) hne1
    · exact Polynomial.eq_of_monic_of_associated (invtMinpoly_monic M W hW) monic_X hassoc.symm
  have hpU := hp_eq A U hU e₀ 0 rfl (Submodule.subset_span rfl) (by norm_num [e₀])
  have hpV := hp_eq Aᵀ V hV e₁ 1 (by simp [A]) (Submodule.subset_span rfl) (by norm_num [e₁])
  refine ⟨A, U, V, hU, hV, horth,
    invtMinpoly_mul_invtMinpoly_transpose_dvd_charpoly A hU hV horth, ?_⟩
  rw [hpU, hpV]; intro hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd (hdvd.trans (minpoly.dvd ℚ A (by simp [A]))) X_ne_zero
  norm_num at hdeg

/-- Non-vacuity and non-tautology witness for `PaperLib.Matrix.AreDotOrthogonal` on
$\mathbb{Q}^2$: both orthogonal and non-orthogonal nonzero subspaces exist. -/
theorem exists_areDotOrthogonal_and_not_areDotOrthogonal :
    (∃ U V : Submodule ℚ (Fin 2 → ℚ), U ≠ ⊥ ∧ V ≠ ⊥ ∧ AreDotOrthogonal U V) ∧
      (∃ U V : Submodule ℚ (Fin 2 → ℚ), U ≠ ⊥ ∧ V ≠ ⊥ ∧ ¬ AreDotOrthogonal U V) := by
  let e₀ : Fin 2 → ℚ := ![1, 0]
  let e₁ : Fin 2 → ℚ := ![0, 1]
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congr_fun h 1
  have hU_ne : Submodule.span ℚ {e₀} ≠ ⊥ := by simp [he₀]
  have hV_ne : Submodule.span ℚ {e₁} ≠ ⊥ := by simp [he₁]
  refine ⟨⟨Submodule.span ℚ {e₀}, Submodule.span ℚ {e₁}, hU_ne, hV_ne, ?_⟩,
    ⟨Submodule.span ℚ {e₀}, Submodule.span ℚ {e₀}, hU_ne, hU_ne, ?_⟩⟩
  · rw [← le_dotOrthogonal_iff_areDotOrthogonal, Submodule.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, mem_dotOrthogonal_iff]
    have hle : Submodule.span ℚ {e₀} ≤ LinearMap.ker (dotProductEquiv ℚ (Fin 2) e₁) := by
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
        dotProductEquiv_apply_apply]
      norm_num [e₀, e₁, dotProduct, Fin.sum_univ_two]
    exact fun u hu ↦ hle hu
  · rw [areDotOrthogonal_iff]; intro h
    have h0 := h e₀ (Submodule.subset_span rfl) e₀ (Submodule.subset_span rfl)
    norm_num [e₀, dotProduct, Fin.sum_univ_two] at h0

end Witnesses

end PaperLib.Matrix
