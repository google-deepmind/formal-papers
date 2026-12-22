module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.End.Cyclic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Prescribed Minimal Polynomials, Companion Coordinates, and Cyclic Similarity

Building on the Krylov orbit and cyclic-vector theory in `PaperLib.LinearAlgebra.End.Cyclic` and
the Frobenius companion matrix API in
`PaperLib.LinearAlgebra.Matrix.CompanionMatrix`, this module develops the theory
of $\mathcal{C}(p)$-endomorphisms (`Module.End.IsCyclicWithPoly`) whose minimal polynomial equals a
prescribed polynomial $p$, connects canonical quotient presentations $F[X] / (p) \simeq_F V$ to
coordinate matrices in Krylov bases, classifies cyclic similarity over fields via characteristic
polynomials, and supplies concrete nilpotent shift and zero separation witnesses on $F \times F$:

- **`Module.AEval'` orbit evaluation and chosen cyclic vectors**: `Module.End.aevalOrbitMap`
  packages $q \mapsto q \cdot x$ as the unique $R[X]$-linear map $R[X] \to_{R[X]} V_u$ sending $1$
  to $x$ (`Module.End.aevalOrbitMap_unique`), bridged to `Module.End.krylovEval`, alongside the
  chosen cyclic vector API `Module.End.IsCyclicEnd.cyclicVector` and conjugation helpers
  `Module.End.conj_pow_apply`, `Module.End.aeval_conj_apply`, and `Module.End.minpoly_conj`.
- **$\mathcal{C}(p)$-endomorphisms and quotient presentations**: `Module.End.IsCyclicWithPoly u p`
  ($u$ is cyclic and $\mu_{R, u} = p$) forces $p$ to be monic (and nonzero when $R$ is nontrivial)
  on finite free modules (`Module.End.IsCyclicWithPoly.monic`,
  `Module.End.IsCyclicWithPoly.ne_zero`), induces canonical $F$-linear quotient isomorphisms
  `Module.End.IsCyclicVector.quotientSpanMinpolyEquiv`,
  `Module.End.IsCyclicEnd.quotientSpanMinpolyEquiv`, and
  `Module.End.IsCyclicWithPoly.quotientSpanEquiv` intertwining multiplication by $\overline{X}$
  with $u$, and in finite dimension characterizes $\mathcal{C}(p)$-endomorphisms by cyclicity plus
  $\chi_u = p$ (`Module.End.isCyclicWithPoly_iff_isCyclicEnd_and_charpoly_eq`) and characterizes
  their existence by monicity of degree $\dim_F V$ (`Module.End.exists_isCyclicWithPoly_iff`).
- **Krylov companion coordinates and cyclic similarity**: On any $(d + 1)$-element $R$-basis $b$
  where $u(b_j) = b_{j+1}$ for $j < d$ and $p(u)(b_0) = 0$ for monic $p$ of degree $d + 1$,
  $[u]_b = C_{d+1}(p)$, $b_0$ is cyclic for $u$, and $\chi_u = p$
  (`LinearMap.toMatrix_eq_companion_of_krylov`, `Module.End.isCyclicVector_of_krylov_basis`,
  `LinearMap.charpoly_eq_of_krylov_basis`); conversely $[u]_b = C_{d+1}(p)$ makes $b_0$ cyclic,
  recovers $\chi_u = p$, and over a field yields $u \in \mathcal{C}(p)$
  (`Module.End.isCyclicVector_of_toMatrix_eq_companion`,
  `LinearMap.charpoly_eq_of_toMatrix_eq_companion`,
  `Module.End.isCyclicWithPoly_of_toMatrix_eq_companion`). Over a field with $\dim_F V = d + 1$,
  every cyclic vector's Krylov basis represents $u$ by $C_{d+1}(\mu_{F, u}) = C_{d+1}(\chi_u)$
  (`Module.End.IsCyclicVector.toMatrix_krylovBasis_eq_companion_charpoly`), giving the companion
  basis characterization `Module.End.isCyclicWithPoly_iff_exists_toMatrix_eq_companion` and the
  cyclic similarity theorem `Module.End.exists_conj_eq_iff_charpoly_eq`.
- **Nilpotent shift and zero witnesses on $R \times R$ / $F \times F$**: `Module.End.prodShift`
  ($S(a, b) = (0, a)$) satisfies $S^2 = 0$, has cyclic vector $(1, 0)$ while $(0, 1)$ is non-cyclic,
  and over any field $F$ separates $\mu_{F, S} = \chi_S = X^2$ ($S \in \mathcal{C}(X^2)$,
  $S \notin \mathcal{C}(X)$) from the non-cyclic zero endomorphism on $F \times F$.

## Main declarations

- `Module.End.aevalOrbitMap`, `Module.End.aevalOrbitMap_unique`,
  `Module.End.IsCyclicEnd.cyclicVector`: $R[X]$-linear orbit evaluation into `Module.AEval' u`, its
  universal uniqueness property, and chosen cyclic vectors.
- `Module.End.conj_pow_apply`, `Module.End.aeval_conj_apply`, `Module.End.minpoly_conj`:
  conjugation formulas for powers, polynomial evaluation, and minimal polynomials.
- `Module.End.IsCyclicWithPoly`, `Module.End.IsCyclicVector.quotientSpanMinpolyEquiv`,
  `Module.End.IsCyclicEnd.quotientSpanMinpolyEquiv`,
  `Module.End.IsCyclicWithPoly.quotientSpanEquiv`,
  `Module.End.isCyclicWithPoly_iff_isCyclicEnd_and_charpoly_eq`,
  `Module.End.exists_isCyclicWithPoly_iff`: $\mathcal{C}(p)$-endomorphisms, $F[X]/(p) \simeq_F V$
  presentations, and finite-dimensional characteristic polynomial and existence criteria.
- `LinearMap.toMatrix_eq_companion_of_krylov`, `Module.End.isCyclicVector_of_krylov_basis`,
  `LinearMap.charpoly_eq_of_krylov_basis`, `Module.End.isCyclicVector_of_toMatrix_eq_companion`,
  `Module.End.IsCyclicVector.toMatrix_krylovBasis_eq_companion_charpoly`,
  `Module.End.isCyclicWithPoly_iff_exists_toMatrix_eq_companion`,
  `Module.End.exists_conj_eq_iff_charpoly_eq`: Krylov basis Frobenius companion matrices and cyclic
  conjugacy classification.
- `Module.End.prodShift`, `Module.End.not_isCyclicEnd_zero_prod`,
  `Module.End.not_isCyclicVector_prodShift_zero_one`, `Module.End.minpoly_prodShift`,
  `Module.End.charpoly_prodShift`, `Module.End.isCyclicWithPoly_prodShift`,
  `Module.End.not_isCyclicWithPoly_prodShift_X`: nilpotent shift and zero witnesses on $F \times F$.

## References

* Sergiy Koshkin, Daniel Rodriguez, *Linear recurrent cryptography: golden-like cryptography for
  higher order linear recurrences*, arXiv:2206.11411 (2022) (source licensed under CC BY 4.0).
-/

public section


open PaperLib
open Polynomial

namespace Module.End

/-! ### `Module.AEval'` orbit evaluation, chosen cyclic vectors, and conjugation -/

section Subsingleton

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- On a subsingleton module, every vector is cyclic for every endomorphism. -/
theorem isCyclicVector_of_subsingleton [Subsingleton V] (u : End R V) (x : V) :
    u.IsCyclicVector x :=
  (isCyclicVector_def u x).mpr (Subsingleton.elim _ _)

/-- On a subsingleton module, every endomorphism is cyclic. -/
theorem isCyclicEnd_of_subsingleton [Subsingleton V] (u : End R V) : u.IsCyclicEnd :=
  (isCyclicEnd_def u).mpr ⟨0, u.isCyclicVector_of_subsingleton 0⟩

/-- Chosen cyclic vector of a cyclic endomorphism $u \in \mathrm{End}_R(V)$. -/
noncomputable def IsCyclicEnd.cyclicVector {u : End R V} (hu : u.IsCyclicEnd) : V :=
  ((isCyclicEnd_def u).mp hu).choose

/-- The chosen vector `hu.cyclicVector` is a cyclic vector for $u$. -/
theorem IsCyclicEnd.isCyclicVector_cyclicVector {u : End R V} (hu : u.IsCyclicEnd) :
    u.IsCyclicVector hu.cyclicVector :=
  ((isCyclicEnd_def u).mp hu).choose_spec

/-- The Krylov submodule generated by `hu.cyclicVector` is $\top$. -/
@[simp]
theorem IsCyclicEnd.krylovSubmodule_cyclicVector {u : End R V} (hu : u.IsCyclicEnd) :
    u.krylovSubmodule hu.cyclicVector = ⊤ :=
  hu.isCyclicVector_cyclicVector.krylovSubmodule_eq_top

end Subsingleton

section CommSemiring

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- Viewing $V$ as the $R[X]$-module `Module.AEval' u`, `u.aevalOrbitMap x` is the canonical
$R[X]$-linear map $R[X] \to_{R[X]} V_u$ sending $1$ to $x$. -/
noncomputable def aevalOrbitMap (u : End R V) (x : V) : R[X] →ₗ[R[X]] Module.AEval' u :=
  LinearMap.toSpanSingleton R[X] (Module.AEval' u) (Module.AEval'.of u x)

/-- Definitional expansion of `Module.End.aevalOrbitMap`. -/
theorem aevalOrbitMap_def (u : End R V) (x : V) :
    u.aevalOrbitMap x =
      LinearMap.toSpanSingleton R[X] (Module.AEval' u) (Module.AEval'.of u x) := by rfl

/-- Evaluation of `u.aevalOrbitMap x` on `q : R[X]` equals `Module.AEval'.of u (aeval u q x)`. -/
@[simp, grind =]
theorem aevalOrbitMap_apply (u : End R V) (x : V) (q : R[X]) :
    u.aevalOrbitMap x q = Module.AEval'.of u (aeval u q x) := by
  apply (Module.AEval'.of u).symm.injective
  simp [aevalOrbitMap_def]

/-- Applying `(Module.AEval'.of u).symm` to `u.aevalOrbitMap x q` recovers `u.krylovEval x q`. -/
@[grind =]
theorem of_symm_aevalOrbitMap_apply (u : End R V) (x : V) (q : R[X]) :
    (Module.AEval'.of u).symm (u.aevalOrbitMap x q) = u.krylovEval x q := by
  simp

/-- Composing `(u.aevalOrbitMap x).restrictScalars R` with `(Module.AEval'.of u).symm` recovers
the $R$-linear orbit evaluation map `u.krylovEval x`. -/
@[simp, grind =]
theorem of_symm_comp_aevalOrbitMap (u : End R V) (x : V) :
    (Module.AEval'.of u).symm.toLinearMap ∘ₗ (u.aevalOrbitMap x).restrictScalars R =
      u.krylovEval x := by
  ext q
  simp

/-- Evaluating `u.aevalOrbitMap x` at $1 \in R[X]$ yields `Module.AEval'.of u x`. -/
@[grind =]
theorem aevalOrbitMap_one (u : End R V) (x : V) :
    u.aevalOrbitMap x 1 = Module.AEval'.of u x := by
  simp

/-- An $R[X]$-linear map $\Phi : R[X] \to_{R[X]} V_u$ equals `u.aevalOrbitMap x` if and only if
$\Phi(1) = x$ in `Module.AEval' u`. -/
theorem eq_aevalOrbitMap_iff (u : End R V) (x : V) (Φ : R[X] →ₗ[R[X]] Module.AEval' u) :
    Φ = u.aevalOrbitMap x ↔ Φ 1 = Module.AEval'.of u x := by
  rw [LinearMap.ext_ring_iff, aevalOrbitMap_one]

/-- Viewing $V$ as `Module.AEval' u`, `u.aevalOrbitMap x` is the unique $R[X]$-linear map sending
$1 \in R[X]$ to $x$. -/
theorem aevalOrbitMap_unique (u : End R V) (x : V) :
    ∃! Φ : R[X] →ₗ[R[X]] Module.AEval' u, Φ 1 = Module.AEval'.of u x :=
  ⟨u.aevalOrbitMap x, u.aevalOrbitMap_one x, fun _ h ↦ (u.eq_aevalOrbitMap_iff x _).mpr h⟩

/-- For a cyclic endomorphism $u$ over a commutative semiring $R$, `u.krylovEval hu.cyclicVector`
is surjective. -/
theorem IsCyclicEnd.surjective_krylovEval_cyclicVector {u : End R V} (hu : u.IsCyclicEnd) :
    Function.Surjective (u.krylovEval hu.cyclicVector) :=
  isCyclicVector_iff_surjective_krylovEval.mp hu.isCyclicVector_cyclicVector

/-- Iterating a conjugated endomorphism $e \circ u \circ e^{-1}$ on $e(x)$ gives $e(u^k(x))$. -/
@[simp, grind =]
theorem conj_pow_apply (e : V ≃ₗ[R] W) (u : End R V) (k : ℕ) (x : V) :
    (e.conj u ^ k) (e x) = e ((u ^ k) x) := by
  rw [← LinearEquiv.conj_pow, LinearEquiv.conj_apply_apply, e.symm_apply_apply]

/-- Polynomial evaluation commutes pointwise with conjugation by an $R$-linear equivalence
$e : V \simeq_R W$. -/
@[simp, grind =]
theorem aeval_conj_apply (e : V ≃ₗ[R] W) (u : End R V) (q : R[X]) (x : V) :
    aeval (e.conj u) q (e x) = e (aeval u q x) := by
  simpa only [krylovEval_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun (u.krylovEval_conj e x) q

end CommSemiring

/-! ### $\mathcal{C}(p)$-endomorphisms over commutative rings -/

section CommRing

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- An endomorphism $u \in \mathrm{End}_R(V)$ is a $\mathcal{C}(p)$-endomorphism if $u$ is cyclic
and its minimal polynomial over $R$ equals $p$. -/
def IsCyclicWithPoly (u : End R V) (p : R[X]) : Prop :=
  u.IsCyclicEnd ∧ minpoly R u = p

/-- Definitional unfolding of `Module.End.IsCyclicWithPoly`. -/
theorem isCyclicWithPoly_def (u : End R V) (p : R[X]) :
    u.IsCyclicWithPoly p ↔ u.IsCyclicEnd ∧ minpoly R u = p := by rfl

/-- Characterization of $\mathcal{C}(p)$-endomorphisms as cyclic endomorphisms with minimal
polynomial $p$. -/
@[grind =]
theorem isCyclicWithPoly_iff {u : End R V} {p : R[X]} :
    u.IsCyclicWithPoly p ↔ u.IsCyclicEnd ∧ minpoly R u = p := by rfl

/-- Every $\mathcal{C}(p)$-endomorphism is cyclic. -/
theorem IsCyclicWithPoly.isCyclicEnd {u : End R V} {p : R[X]} (h : u.IsCyclicWithPoly p) :
    u.IsCyclicEnd :=
  h.1

/-- For a $\mathcal{C}(p)$-endomorphism $u$, $\mu_{R, u} = p$. -/
theorem IsCyclicWithPoly.minpoly_eq {u : End R V} {p : R[X]} (h : u.IsCyclicWithPoly p) :
    minpoly R u = p :=
  h.2

/-- Every $\mathcal{C}(p)$-endomorphism $u$ is annihilated by $p$. -/
theorem IsCyclicWithPoly.aeval_eq_zero {u : End R V} {p : R[X]} (h : u.IsCyclicWithPoly p) :
    aeval u p = 0 :=
  h.2 ▸ minpoly.aeval R u

/-- Every cyclic endomorphism $u$ is a $\mathcal{C}(\mu_{R, u})$-endomorphism. -/
theorem IsCyclicEnd.isCyclicWithPoly_minpoly {u : End R V} (hu : u.IsCyclicEnd) :
    u.IsCyclicWithPoly (minpoly R u) :=
  ⟨hu, rfl⟩

/-- On a finitely generated free $R$-module $V$, the polynomial $p$ of any
$\mathcal{C}(p)$-endomorphism is monic. -/
theorem IsCyclicWithPoly.monic [Module.Free R V] [Module.Finite R V] {u : End R V} {p : R[X]}
    (h : u.IsCyclicWithPoly p) : p.Monic :=
  h.2 ▸ minpoly.monic (LinearMap.isIntegral u)

/-- Over a nontrivial commutative ring $R$, on a finitely generated free $R$-module $V$, the
polynomial $p$ of any $\mathcal{C}(p)$-endomorphism is nonzero. -/
theorem IsCyclicWithPoly.ne_zero [Nontrivial R] [Module.Free R V] [Module.Finite R V]
    {u : End R V} {p : R[X]} (h : u.IsCyclicWithPoly p) : p ≠ 0 :=
  h.monic.ne_zero

/-- Conjugating an endomorphism by an $R$-linear equivalence preserves its minimal polynomial. -/
@[simp, grind =]
theorem minpoly_conj (e : V ≃ₗ[R] W) (u : End R V) :
    minpoly R (e.conj u) = minpoly R u :=
  minpoly.algEquiv_eq (e.conjAlgEquiv R) u

/-- Conjugating a $\mathcal{C}(p)$-endomorphism by an $R$-linear equivalence yields a
$\mathcal{C}(p)$-endomorphism. -/
theorem IsCyclicWithPoly.conj {u : End R V} {p : R[X]} (h : u.IsCyclicWithPoly p)
    (e : V ≃ₗ[R] W) : (e.conj u).IsCyclicWithPoly p :=
  ⟨(LinearEquiv.isCyclicEnd_conj_iff e).mpr h.1, (minpoly_conj e u).trans h.2⟩

/-- Conjugation by an $R$-linear equivalence preserves the $\mathcal{C}(p)$-endomorphism
property in both directions. -/
@[grind =]
theorem isCyclicWithPoly_conj_iff (e : V ≃ₗ[R] W) {u : End R V} {p : R[X]} :
    (e.conj u).IsCyclicWithPoly p ↔ u.IsCyclicWithPoly p := by
  rw [isCyclicWithPoly_iff, isCyclicWithPoly_iff, LinearEquiv.isCyclicEnd_conj_iff, minpoly_conj]

end CommRing

/-! ### Canonical quotient presentations and finite-dimensional characterizations over fields -/

section Field

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Over a field $F$, for any cyclic vector $x$ of $u \in \mathrm{End}_F(V)$, the kernel of
`u.aevalOrbitMap x` equals the principal ideal $(\mu_{F, u})$. -/
theorem IsCyclicVector.ker_aevalOrbitMap {u : End F V} {x : V} (hx : u.IsCyclicVector x) :
    LinearMap.ker (u.aevalOrbitMap x) = Ideal.span {minpoly F u} := by
  rw [aevalOrbitMap_def, ker_toSpanSingleton_aeval_of, hx.krylovAnnihilator_eq_span_minpoly]

/-- Over a field $F$, for any cyclic vector $x$ of $u \in \mathrm{End}_F(V)$, the kernel of
`u.krylovEval x` equals $(\mu_{F, u})$ restricted to $F$-scalars. -/
theorem IsCyclicVector.ker_krylovEval {u : End F V} {x : V} (hx : u.IsCyclicVector x) :
    LinearMap.ker (u.krylovEval x) = (Ideal.span {minpoly F u}).restrictScalars F := by
  rw [← restrictScalars_krylovAnnihilator, hx.krylovAnnihilator_eq_span_minpoly]

/-- Canonical $F$-linear isomorphism $F[X] / (\mu_{F, u}) \simeq_F V$ induced by a cyclic vector
$x$ for $u \in \mathrm{End}_F(V)$, sending $\overline{q}$ to $q(u)(x)$. -/
noncomputable def IsCyclicVector.quotientSpanMinpolyEquiv {u : End F V} {x : V}
    (hx : u.IsCyclicVector x) : (F[X] ⧸ Ideal.span {minpoly F u}) ≃ₗ[F] V :=
  ((Submodule.quotEquivOfEq (Ideal.span {minpoly F u}) (u.krylovAnnihilator x)
      hx.krylovAnnihilator_eq_span_minpoly.symm).restrictScalars F).trans <|
    (u.krylovQuotientEquiv x).trans <|
      LinearEquiv.ofTop (u.krylovSubmodule x) hx.krylovSubmodule_eq_top

/-- Definitional expansion of `IsCyclicVector.quotientSpanMinpolyEquiv`. -/
theorem IsCyclicVector.quotientSpanMinpolyEquiv_def {u : End F V} {x : V}
    (hx : u.IsCyclicVector x) :
    hx.quotientSpanMinpolyEquiv =
      (((Submodule.quotEquivOfEq (Ideal.span {minpoly F u}) (u.krylovAnnihilator x)
          hx.krylovAnnihilator_eq_span_minpoly.symm).restrictScalars F).trans <|
        (u.krylovQuotientEquiv x).trans <|
          LinearEquiv.ofTop (u.krylovSubmodule x) hx.krylovSubmodule_eq_top) := by rfl

/-- Applying `hx.quotientSpanMinpolyEquiv` to the coset of `q : F[X]` yields `aeval u q x`. -/
@[simp, grind =]
theorem IsCyclicVector.quotientSpanMinpolyEquiv_mk {u : End F V} {x : V}
    (hx : u.IsCyclicVector x) (q : F[X]) :
    hx.quotientSpanMinpolyEquiv (Ideal.Quotient.mk (Ideal.span {minpoly F u}) q) = aeval u q x := by
  rw [quotientSpanMinpolyEquiv_def]
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, LinearEquiv.ofTop_apply]
  exact u.coe_krylovQuotientEquiv_mk x q

/-- Applying the inverse of `hx.quotientSpanMinpolyEquiv` to `aeval u q x` yields the coset of
`q` modulo `(minpoly F u)`. -/
@[simp, grind =]
theorem IsCyclicVector.quotientSpanMinpolyEquiv_symm_aeval {u : End F V} {x : V}
    (hx : u.IsCyclicVector x) (q : F[X]) :
    hx.quotientSpanMinpolyEquiv.symm (aeval u q x) =
      Ideal.Quotient.mk (Ideal.span {minpoly F u}) q := by
  apply hx.quotientSpanMinpolyEquiv.injective
  rw [LinearEquiv.apply_symm_apply, hx.quotientSpanMinpolyEquiv_mk]

/-- `hx.quotientSpanMinpolyEquiv` intertwines multiplication by $\overline{X}$ on
$F[X] / (\mu_{F, u})$ with $u$ on $V$. -/
@[simp, grind =]
theorem IsCyclicVector.quotientSpanMinpolyEquiv_X_mul {u : End F V} {x : V}
    (hx : u.IsCyclicVector x) (q : F[X] ⧸ Ideal.span {minpoly F u}) :
    hx.quotientSpanMinpolyEquiv (Ideal.Quotient.mk (Ideal.span {minpoly F u}) X * q) =
      u (hx.quotientSpanMinpolyEquiv q) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, hx.quotientSpanMinpolyEquiv_mk, map_mul, aeval_X, mul_apply_eq_comp,
    hx.quotientSpanMinpolyEquiv_mk]

/-- Conjugating left multiplication by $\overline{X}$ on $F[X] / (\mu_{F, u})$ along
`hx.quotientSpanMinpolyEquiv` recovers $u$. -/
@[simp, grind =]
theorem IsCyclicVector.conj_quotientSpanMinpolyEquiv_mul_X {u : End F V} {x : V}
    (hx : u.IsCyclicVector x) :
    hx.quotientSpanMinpolyEquiv.conj
        (LinearMap.mul F (F[X] ⧸ Ideal.span {minpoly F u})
          (Ideal.Quotient.mk (Ideal.span {minpoly F u}) X)) =
      u := by
  ext v
  obtain ⟨q, rfl⟩ := hx.quotientSpanMinpolyEquiv.surjective v
  simp [LinearEquiv.conj_apply]

/-- Conjugating `Algebra.lmul F _ (Ideal.Quotient.mk _ X)` along `hx.quotientSpanMinpolyEquiv`
recovers $u$. -/
@[grind =]
theorem IsCyclicVector.conj_quotientSpanMinpolyEquiv_lmul_X {u : End F V} {x : V}
    (hx : u.IsCyclicVector x) :
    hx.quotientSpanMinpolyEquiv.conj
        (Algebra.lmul F (F[X] ⧸ Ideal.span {minpoly F u})
          (Ideal.Quotient.mk (Ideal.span {minpoly F u}) X)) =
      u := by
  simp

/-- Canonical $F$-linear isomorphism $F[X] / (\mu_{F, u}) \simeq_F V$ attached to a cyclic
endomorphism $u \in \mathrm{End}_F(V)$ via `hu.cyclicVector`. -/
noncomputable def IsCyclicEnd.quotientSpanMinpolyEquiv {u : End F V} (hu : u.IsCyclicEnd) :
    (F[X] ⧸ Ideal.span {minpoly F u}) ≃ₗ[F] V :=
  hu.isCyclicVector_cyclicVector.quotientSpanMinpolyEquiv

/-- Definitional expansion of `IsCyclicEnd.quotientSpanMinpolyEquiv`. -/
theorem IsCyclicEnd.quotientSpanMinpolyEquiv_def {u : End F V} (hu : u.IsCyclicEnd) :
    hu.quotientSpanMinpolyEquiv = hu.isCyclicVector_cyclicVector.quotientSpanMinpolyEquiv := by rfl

/-- Applying `hu.quotientSpanMinpolyEquiv` to the coset of `q : F[X]` yields
`aeval u q hu.cyclicVector`. -/
@[simp, grind =]
theorem IsCyclicEnd.quotientSpanMinpolyEquiv_mk {u : End F V} (hu : u.IsCyclicEnd) (q : F[X]) :
    hu.quotientSpanMinpolyEquiv (Ideal.Quotient.mk (Ideal.span {minpoly F u}) q) =
      aeval u q hu.cyclicVector :=
  hu.isCyclicVector_cyclicVector.quotientSpanMinpolyEquiv_mk q

/-- Applying the inverse of `hu.quotientSpanMinpolyEquiv` to `aeval u q hu.cyclicVector` yields
the coset of `q` modulo `(minpoly F u)`. -/
@[simp, grind =]
theorem IsCyclicEnd.quotientSpanMinpolyEquiv_symm_aeval {u : End F V} (hu : u.IsCyclicEnd)
    (q : F[X]) :
    hu.quotientSpanMinpolyEquiv.symm (aeval u q hu.cyclicVector) =
      Ideal.Quotient.mk (Ideal.span {minpoly F u}) q :=
  hu.isCyclicVector_cyclicVector.quotientSpanMinpolyEquiv_symm_aeval q

/-- Conjugating left multiplication by $\overline{X}$ along `hu.quotientSpanMinpolyEquiv` recovers
$u$. -/
@[simp, grind =]
theorem IsCyclicEnd.conj_quotientSpanMinpolyEquiv_mul_X {u : End F V} (hu : u.IsCyclicEnd) :
    hu.quotientSpanMinpolyEquiv.conj
        (LinearMap.mul F (F[X] ⧸ Ideal.span {minpoly F u})
          (Ideal.Quotient.mk (Ideal.span {minpoly F u}) X)) =
      u :=
  hu.isCyclicVector_cyclicVector.conj_quotientSpanMinpolyEquiv_mul_X

/-- Conjugating `Algebra.lmul F _ (Ideal.Quotient.mk _ X)` along `hu.quotientSpanMinpolyEquiv`
recovers $u$. -/
@[grind =]
theorem IsCyclicEnd.conj_quotientSpanMinpolyEquiv_lmul_X {u : End F V} (hu : u.IsCyclicEnd) :
    hu.quotientSpanMinpolyEquiv.conj
        (Algebra.lmul F (F[X] ⧸ Ideal.span {minpoly F u})
          (Ideal.Quotient.mk (Ideal.span {minpoly F u}) X)) =
      u :=
  hu.isCyclicVector_cyclicVector.conj_quotientSpanMinpolyEquiv_lmul_X

/-- For a $\mathcal{C}(p)$-endomorphism $u \in \mathrm{End}_F(V)$, `h.quotientSpanEquiv` is the
$F$-linear isomorphism $F[X] / (p) \simeq_F V$ sending $\overline{q}$ to
$q(u)(\text{`h.isCyclicEnd.cyclicVector`})$. -/
noncomputable def IsCyclicWithPoly.quotientSpanEquiv {u : End F V} {p : F[X]}
    (h : u.IsCyclicWithPoly p) : (F[X] ⧸ Ideal.span {p}) ≃ₗ[F] V :=
  ((Submodule.quotEquivOfEq (Ideal.span {p}) (Ideal.span {minpoly F u})
      (by rw [h.minpoly_eq])).restrictScalars F).trans
    h.isCyclicEnd.quotientSpanMinpolyEquiv

/-- Definitional expansion of `IsCyclicWithPoly.quotientSpanEquiv`. -/
theorem IsCyclicWithPoly.quotientSpanEquiv_def {u : End F V} {p : F[X]}
    (h : u.IsCyclicWithPoly p) :
    h.quotientSpanEquiv =
      (((Submodule.quotEquivOfEq (Ideal.span {p}) (Ideal.span {minpoly F u})
          (by rw [h.minpoly_eq])).restrictScalars F).trans
        h.isCyclicEnd.quotientSpanMinpolyEquiv) := by rfl

/-- Applying `h.quotientSpanEquiv` to the coset of `q : F[X]` yields
`aeval u q h.isCyclicEnd.cyclicVector`. -/
@[simp, grind =]
theorem IsCyclicWithPoly.quotientSpanEquiv_mk {u : End F V} {p : F[X]}
    (h : u.IsCyclicWithPoly p) (q : F[X]) :
    h.quotientSpanEquiv (Ideal.Quotient.mk (Ideal.span {p}) q) =
      aeval u q h.isCyclicEnd.cyclicVector := by
  rw [quotientSpanEquiv_def]
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  exact h.isCyclicEnd.quotientSpanMinpolyEquiv_mk q

/-- Applying the inverse of `h.quotientSpanEquiv` to `aeval u q h.isCyclicEnd.cyclicVector` yields
the coset of `q` modulo `(p)`. -/
@[simp, grind =]
theorem IsCyclicWithPoly.quotientSpanEquiv_symm_aeval {u : End F V} {p : F[X]}
    (h : u.IsCyclicWithPoly p) (q : F[X]) :
    h.quotientSpanEquiv.symm (aeval u q h.isCyclicEnd.cyclicVector) =
      Ideal.Quotient.mk (Ideal.span {p}) q := by
  apply h.quotientSpanEquiv.injective
  rw [LinearEquiv.apply_symm_apply, h.quotientSpanEquiv_mk]

/-- `h.quotientSpanEquiv` intertwines multiplication by $\overline{X}$ on $F[X] / (p)$ with $u$ on
$V$. -/
@[simp, grind =]
theorem IsCyclicWithPoly.quotientSpanEquiv_X_mul {u : End F V} {p : F[X]}
    (h : u.IsCyclicWithPoly p) (q : F[X] ⧸ Ideal.span {p}) :
    h.quotientSpanEquiv (Ideal.Quotient.mk (Ideal.span {p}) X * q) =
      u (h.quotientSpanEquiv q) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, h.quotientSpanEquiv_mk, map_mul, aeval_X, mul_apply_eq_comp,
    h.quotientSpanEquiv_mk]

/-- Conjugating left multiplication by $\overline{X}$ on $F[X] / (p)$ along `h.quotientSpanEquiv`
recovers $u$. -/
@[simp, grind =]
theorem IsCyclicWithPoly.conj_quotientSpanEquiv_mul_X {u : End F V} {p : F[X]}
    (h : u.IsCyclicWithPoly p) :
    h.quotientSpanEquiv.conj
        (LinearMap.mul F (F[X] ⧸ Ideal.span {p}) (Ideal.Quotient.mk (Ideal.span {p}) X)) =
      u := by
  ext v
  obtain ⟨q, rfl⟩ := h.quotientSpanEquiv.surjective v
  simp [LinearEquiv.conj_apply]

/-- Conjugating `Algebra.lmul F _ (Ideal.Quotient.mk _ X)` along `h.quotientSpanEquiv` recovers
$u$. -/
@[grind =]
theorem IsCyclicWithPoly.conj_quotientSpanEquiv_lmul_X {u : End F V} {p : F[X]}
    (h : u.IsCyclicWithPoly p) :
    h.quotientSpanEquiv.conj
        (Algebra.lmul F (F[X] ⧸ Ideal.span {p}) (Ideal.Quotient.mk (Ideal.span {p}) X)) =
      u := by
  simp

section FiniteDimensional

variable [FiniteDimensional F V]

/-- On a finite-dimensional $F$-vector space $V$, any $\mathcal{C}(p)$-endomorphism satisfies
$\dim_F V = \deg(p)$. -/
theorem IsCyclicWithPoly.finrank_eq_natDegree {u : End F V} {p : F[X]}
    (h : u.IsCyclicWithPoly p) : Module.finrank F V = p.natDegree := by
  rw [← isCyclicEnd_iff_natDegree_minpoly_eq_finrank.mp h.isCyclicEnd, h.minpoly_eq]

/-- On a finite-dimensional $F$-vector space $V$, any $\mathcal{C}(p)$-endomorphism has
characteristic polynomial $p$. -/
theorem IsCyclicWithPoly.charpoly_eq {u : End F V} {p : F[X]} (h : u.IsCyclicWithPoly p) :
    u.charpoly = p := by
  rw [← isCyclicEnd_iff_minpoly_eq_charpoly.mp h.isCyclicEnd, h.minpoly_eq]

/-- On a finite-dimensional $F$-vector space $V$, an endomorphism $u$ is a
$\mathcal{C}(p)$-endomorphism if and only if $u$ is cyclic and $\chi_u = p$. -/
theorem isCyclicWithPoly_iff_isCyclicEnd_and_charpoly_eq {u : End F V} {p : F[X]} :
    u.IsCyclicWithPoly p ↔ u.IsCyclicEnd ∧ u.charpoly = p :=
  ⟨fun h ↦ ⟨h.isCyclicEnd, h.charpoly_eq⟩,
    fun ⟨hu, hchar⟩ ↦ ⟨hu, (isCyclicEnd_iff_minpoly_eq_charpoly.mp hu).trans hchar⟩⟩

end FiniteDimensional

end Field

end Module.End

/-! ### Krylov basis Frobenius companion matrices and cyclic conjugacy classification -/

section KrylovCompanion

open Polynomial

private lemma pow_basis_zero_of_shift {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {d : ℕ} {b : Module.Basis (Fin (d + 1)) R M} {u : Module.End R M}
    (hshift : ∀ j : Fin d, u (b j.castSucc) = b j.succ) (k : ℕ) (hk : k < d + 1) :
    (u ^ k) (b 0) = b ⟨k, hk⟩ := by
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    rfl
  | succ k ih =>
    have hk' : k < d := Nat.lt_of_succ_lt_succ hk
    have hcast : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (d + 1)) = (⟨k, hk'⟩ : Fin d).castSucc := rfl
    rw [pow_succ', mul_apply_eq_comp, ih (Nat.lt_of_succ_lt hk), hcast, hshift]
    rfl

private lemma aeval_toLin'_mulVec {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (q : R[X]) (v : n → R) :
    aeval (Matrix.toLin' A) q v = (aeval A q).mulVec v := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, LinearMap.add_apply, hf, hg, Matrix.add_mulVec]
  | monomial k a =>
    rw [Matrix.toLin'_apply', aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, ← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply, Matrix.smul_mulVec]

private lemma conj_equivFun_eq_toLin' {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n R M) (u : Module.End R M) :
    b.equivFun.conj u = Matrix.toLin' (LinearMap.toMatrix b b u) := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearEquiv.conj_apply_apply, b.equivFun_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    ← LinearMap.toMatrix_mulVec_repr b b u]
  congr 1
  ext j
  exact congr_fun (b.equivFun.apply_symm_apply v) j

namespace Module.End

/-- If an $R$-basis $b = (b_0, \dots, b_d)$ satisfies $u(b_j) = b_{j+1}$ for all $0 \le j < d$,
then $b_0$ is a cyclic vector for $u$. -/
theorem isCyclicVector_of_krylov_basis {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {d : ℕ} (b : Module.Basis (Fin (d + 1)) R M) (u : End R M)
    (hshift : ∀ j : Fin d, u (b j.castSucc) = b j.succ) :
    u.IsCyclicVector (b 0) := by
  rw [isCyclicVector_iff_span_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨i.val, pow_basis_zero_of_shift hshift i.val i.isLt⟩

/-- Over any commutative ring $R$, the initial standard basis vector `Pi.single 0 1` is cyclic for
`Matrix.toLin' (Matrix.companion (d + 1) p)`. -/
theorem isCyclicVector_toLin'_companion {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) :
    IsCyclicVector (Matrix.toLin' (Matrix.companion (d + 1) p)) (Pi.single 0 1) := by
  rw [isCyclicVector_iff_surjective_krylovEval]
  intro v
  obtain ⟨q, hq⟩ := Matrix.surjective_aeval_companion_mulVec_single_zero d p v
  refine ⟨q, ?_⟩
  rw [krylovEval_apply, aeval_toLin'_mulVec]
  exact hq

/-- Over any commutative ring $R$, if the matrix of $u \in \mathrm{End}_R(M)$ in a basis
$b = (b_0, \dots, b_d)$ equals `Matrix.companion (d + 1) p`, then $b_0$ is a cyclic vector for
$u$. -/
theorem isCyclicVector_of_toMatrix_eq_companion {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {d : ℕ} {b : Module.Basis (Fin (d + 1)) R M} {u : End R M} {p : R[X]}
    (hb : LinearMap.toMatrix b b u = Matrix.companion (d + 1) p) :
    u.IsCyclicVector (b 0) := by
  have hb0 : b.equivFun (b 0) = Pi.single 0 1 := by
    ext i
    rw [b.equivFun_apply, b.repr_self, Finsupp.single_apply, Pi.single_apply]
  rw [← LinearEquiv.isCyclicVector_conj_iff b.equivFun, conj_equivFun_eq_toLin', hb, hb0]
  exact isCyclicVector_toLin'_companion d p

end Module.End

namespace LinearMap

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over any commutative ring $R$ (including the zero ring), if $b = (b_0, \dots, b_d)$ is an
$R$-basis of $M$, $p \in R[X]$ satisfies `p.coeff (d + 1) = 1` and `p.degree ≤ d + 1`,
$u(b_j) = b_{j+1}$ for $0 \le j < d$, and $p(u)(b_0) = 0$, then the coordinate matrix of $u$ in
$b$ equals `Matrix.companion (d + 1) p`. -/
theorem toMatrix_eq_companion_of_krylov_coeff {d : ℕ} (b : Module.Basis (Fin (d + 1)) R M)
    (u : Module.End R M) {p : R[X]} (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ))
    (hshift : ∀ j : Fin d, u (b j.castSucc) = b j.succ) (hp0 : aeval u p (b 0) = 0) :
    toMatrix b b u = Matrix.companion (d + 1) p := by
  have hp_sum : p = X ^ (d + 1) + ∑ k : Fin (d + 1), C (p.coeff k.val) * X ^ k.val :=
    (Matrix.charpoly_companion_of_coeff hc hdeg).symm.trans
      (Matrix.charpoly_companion_eq (d + 1) p)
  have hub_last : u (b (Fin.last d)) = ∑ k : Fin (d + 1), (-p.coeff k.val) • b k := by
    have heval := hp0
    conv_lhs at heval => rw [hp_sum]
    rw [map_add, map_pow, aeval_X, map_sum, LinearMap.add_apply, LinearMap.sum_apply] at heval
    have hpow_d1 : (u ^ (d + 1)) (b 0) = u (b (Fin.last d)) := by
      rw [pow_succ', mul_apply_eq_comp, pow_basis_zero_of_shift hshift d (Nat.lt_succ_self d)]
      rfl
    have hsum_eq : (∑ x : Fin (d + 1), (aeval u (C (p.coeff x.val) * X ^ x.val)) (b 0)) =
        ∑ k : Fin (d + 1), p.coeff k.val • b k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, LinearMap.smul_apply, pow_basis_zero_of_shift hshift k.val k.isLt]
    rw [hpow_d1, hsum_eq] at heval
    rw [eq_neg_of_add_eq_zero_left heval, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_smul]
  ext i j
  rw [toMatrix_apply, ← b.equivFun_apply]
  refine Fin.lastCases ?_ (fun m ↦ ?_) j
  · rw [Matrix.companion_last_apply, hub_last, ← b.equivFun_symm_apply,
      LinearEquiv.apply_symm_apply]
  · rw [Matrix.companion_castSucc_apply, hshift m, b.equivFun_apply, b.repr_self,
      Finsupp.single_apply]

/-- Over any commutative ring $R$, if $b = (b_0, \dots, b_d)$ is an $R$-basis of $M$, $p \in R[X]$
is monic of `natDegree` $d + 1$, $u(b_j) = b_{j+1}$ for $0 \le j < d$, and $p(u)(b_0) = 0$, then
the coordinate matrix of $u$ in $b$ equals `Matrix.companion (d + 1) p`. -/
theorem toMatrix_eq_companion_of_krylov {d : ℕ} (b : Module.Basis (Fin (d + 1)) R M)
    (u : Module.End R M) {p : R[X]} (hp : p.Monic) (hdeg : p.natDegree = d + 1)
    (hshift : ∀ j : Fin d, u (b j.castSucc) = b j.succ) (hp0 : aeval u p (b 0) = 0) :
    toMatrix b b u = Matrix.companion (d + 1) p :=
  toMatrix_eq_companion_of_krylov_coeff b u (by rw [← hdeg, coeff_natDegree, hp.leadingCoeff])
    (degree_le_of_natDegree_le hdeg.le) hshift hp0

/-- Over a commutative ring $R$, on a finite free $R$-module $M$, if the matrix of
$u \in \mathrm{End}_R(M)$ in a basis $b$ indexed by `Fin (d + 1)` equals
`Matrix.companion (d + 1) p` for a monic polynomial $p$ of `natDegree` $d + 1$, then $\chi_u = p$.
-/
theorem charpoly_eq_of_toMatrix_eq_companion [Module.Free R M] [Module.Finite R M] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) R M) (u : Module.End R M) {p : R[X]} (hp : p.Monic)
    (hdeg : p.natDegree = d + 1) (hb : toMatrix b b u = Matrix.companion (d + 1) p) :
    u.charpoly = p := by
  rw [← charpoly_toMatrix u b, hb,
    Matrix.charpoly_companion_of_coeff (by rw [← hdeg, coeff_natDegree, hp.leadingCoeff])
      (degree_le_of_natDegree_le hdeg.le)]

/-- Over any commutative ring $R$, on a finite free $R$-module $M$, if $b = (b_0, \dots, b_d)$ is an
$R$-basis of $M$, $p \in R[X]$ is monic of `natDegree` $d + 1$, $u(b_j) = b_{j+1}$ for
$0 \le j < d$, and $p(u)(b_0) = 0$, then $\chi_u = p$. -/
theorem charpoly_eq_of_krylov_basis [Module.Free R M] [Module.Finite R M] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) R M) (u : Module.End R M) {p : R[X]} (hp : p.Monic)
    (hdeg : p.natDegree = d + 1) (hshift : ∀ j : Fin d, u (b j.castSucc) = b j.succ)
    (hp0 : aeval u p (b 0) = 0) :
    u.charpoly = p :=
  charpoly_eq_of_toMatrix_eq_companion b u hp hdeg
    (toMatrix_eq_companion_of_krylov b u hp hdeg hshift hp0)

end CommRing

end LinearMap

namespace Module.End

section FieldCompanion

variable {F V V₁ V₂ : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

/-- Over a field $F$, if $[u]_b = C_{d+1}(p)$ for a basis $b$ of $V$ and a monic polynomial
$p \in F[X]$ of `natDegree` $d + 1$, then $u$ is a $\mathcal{C}(p)$-endomorphism. -/
theorem isCyclicWithPoly_of_toMatrix_eq_companion {d : ℕ} (b : Module.Basis (Fin (d + 1)) F V)
    {u : End F V} {p : F[X]} (hp : p.Monic) (hdeg : p.natDegree = d + 1)
    (hb : LinearMap.toMatrix b b u = Matrix.companion (d + 1) p) :
    u.IsCyclicWithPoly p := by
  have : FiniteDimensional F V := Module.Finite.of_basis b
  exact isCyclicWithPoly_iff_isCyclicEnd_and_charpoly_eq.mpr
    ⟨(isCyclicVector_of_toMatrix_eq_companion hb).isCyclicEnd,
      LinearMap.charpoly_eq_of_toMatrix_eq_companion b u hp hdeg hb⟩

/-- Over a field $F$, a finite-dimensional vector space $V$ admits a
$\mathcal{C}(p)$-endomorphism if and only if $p$ is monic of degree $\dim_F V$. -/
theorem exists_isCyclicWithPoly_iff [FiniteDimensional F V] {p : F[X]} :
    (∃ u : End F V, u.IsCyclicWithPoly p) ↔ p.Monic ∧ p.natDegree = Module.finrank F V := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨hu.monic, hu.finrank_eq_natDegree.symm⟩, fun ⟨hmon, hdeg⟩ ↦ ?_⟩
  cases hdim : Module.finrank F V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hdim
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (hdeg.trans hdim)
    subst hp1
    have : Subsingleton (End F V) := inferInstance
    exact ⟨0, isCyclicEnd_of_subsingleton 0, minpoly.subsingleton F (0 : End F V)⟩
  | succ d =>
    have hfin : Module.finrank F (Fin (d + 1) → F) = Module.finrank F V := by
      rw [Module.finrank_fin_fun, hdim]
    let e : (Fin (d + 1) → F) ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ V hfin
    let L : End F (Fin (d + 1) → F) := Matrix.toLin' (Matrix.companion (d + 1) p)
    have hp_deg : p.degree = (d + 1 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg, hdim]
    have hL : L.IsCyclicWithPoly p :=
      ⟨(isCyclicVector_toLin'_companion d p).isCyclicEnd,
        (Matrix.minpoly_mulVecLin _).trans (Matrix.minpoly_companion hmon hp_deg)⟩
    exact ⟨e.conj L, hL.conj e⟩

/-- Over a field $F$ with $\dim_F V = d + 1$, the coordinate matrix of $u \in \mathrm{End}_F(V)$ in
the reindexed Krylov basis of any cyclic vector $x$ equals `Matrix.companion (d + 1) (minpoly F u)`.
-/
theorem IsCyclicVector.toMatrix_krylovBasis_eq_companion_minpoly [FiniteDimensional F V] {d : ℕ}
    (hd : Module.finrank F V = d + 1) {u : End F V} {x : V} (hx : u.IsCyclicVector x) :
    LinearMap.toMatrix (hx.krylovBasis.reindex (finCongr hd))
        (hx.krylovBasis.reindex (finCongr hd)) u =
      Matrix.companion (d + 1) (minpoly F u) := by
  refine LinearMap.toMatrix_eq_companion_of_krylov _ u
    (minpoly.monic (LinearMap.isIntegral u)) (hx.natDegree_minpoly_eq_finrank.trans hd)
    (fun j ↦ ?_) ?_
  · simp [Module.Basis.reindex_apply, pow_succ', mul_apply_eq_comp]
  · simp [Module.Basis.reindex_apply, minpoly.aeval]

/-- Over a field $F$ with $\dim_F V = d + 1$, the coordinate matrix of $u \in \mathrm{End}_F(V)$ in
the reindexed Krylov basis of any cyclic vector $x$ equals `Matrix.companion (d + 1) u.charpoly`. -/
theorem IsCyclicVector.toMatrix_krylovBasis_eq_companion_charpoly [FiniteDimensional F V] {d : ℕ}
    (hd : Module.finrank F V = d + 1) {u : End F V} {x : V} (hx : u.IsCyclicVector x) :
    LinearMap.toMatrix (hx.krylovBasis.reindex (finCongr hd))
        (hx.krylovBasis.reindex (finCongr hd)) u =
      Matrix.companion (d + 1) u.charpoly := by
  rw [← hx.minpoly_eq_charpoly, hx.toMatrix_krylovBasis_eq_companion_minpoly hd]

/-- Over a field $F$ on a finite-dimensional space $V$ of positive dimension $\dim_F V = d + 1$,
$u \in \mathrm{End}_F(V)$ is a $\mathcal{C}(p)$-endomorphism if and only if $p$ is monic of
`natDegree` $d + 1$ and $V$ admits an $F$-basis $b$ in which $[u]_b = C_{d+1}(p)$. -/
theorem isCyclicWithPoly_iff_exists_toMatrix_eq_companion [FiniteDimensional F V] {d : ℕ}
    (hd : Module.finrank F V = d + 1) {u : End F V} {p : F[X]} :
    u.IsCyclicWithPoly p ↔
      p.Monic ∧ p.natDegree = d + 1 ∧
        ∃ b : Module.Basis (Fin (d + 1)) F V,
          LinearMap.toMatrix b b u = Matrix.companion (d + 1) p := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hdeg, b, hb⟩ ↦
    isCyclicWithPoly_of_toMatrix_eq_companion b hp hdeg hb⟩
  obtain ⟨x, hx⟩ := isCyclicEnd_iff.mp h.isCyclicEnd
  refine ⟨h.monic, h.finrank_eq_natDegree.symm.trans hd,
    hx.krylovBasis.reindex (finCongr hd), ?_⟩
  rw [hx.toMatrix_krylovBasis_eq_companion_minpoly hd, h.minpoly_eq]

/-- Cyclic similarity theorem over a field $F$: two cyclic endomorphisms $u_1 \in
\mathrm{End}_F(V_1)$ and $u_2 \in \mathrm{End}_F(V_2)$ of finite-dimensional $F$-vector spaces are
conjugate by an $F$-linear equivalence if and only if their characteristic polynomials coincide. -/
theorem exists_conj_eq_iff_charpoly_eq [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    {u₁ : End F V₁} {u₂ : End F V₂} (hu₁ : u₁.IsCyclicEnd) (hu₂ : u₂.IsCyclicEnd) :
    (∃ e : V₁ ≃ₗ[F] V₂, e.conj u₁ = u₂) ↔ u₁.charpoly = u₂.charpoly := by
  refine ⟨fun ⟨e, he⟩ ↦ by rw [← he, LinearEquiv.charpoly_conj], fun hchar ↦ ?_⟩
  have hmin : minpoly F u₁ = minpoly F u₂ := by
    rw [isCyclicEnd_iff_minpoly_eq_charpoly.mp hu₁, hchar,
      (isCyclicEnd_iff_minpoly_eq_charpoly.mp hu₂).symm]
  have hu₁_poly : u₁.IsCyclicWithPoly (minpoly F u₂) := ⟨hu₁, hmin⟩
  let e : V₁ ≃ₗ[F] V₂ :=
    hu₁_poly.quotientSpanEquiv.symm.trans hu₂.quotientSpanMinpolyEquiv
  refine ⟨e, ?_⟩
  ext w
  obtain ⟨q, rfl⟩ := hu₂.quotientSpanMinpolyEquiv.surjective w
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  change hu₂.quotientSpanMinpolyEquiv
      (hu₁_poly.quotientSpanEquiv.symm
        (u₁ (hu₁_poly.quotientSpanEquiv
          (hu₂.quotientSpanMinpolyEquiv.symm
            (hu₂.quotientSpanMinpolyEquiv (Ideal.Quotient.mk _ f)))))) =
    u₂ (hu₂.quotientSpanMinpolyEquiv (Ideal.Quotient.mk _ f))
  rw [LinearEquiv.symm_apply_apply, ← hu₁_poly.quotientSpanEquiv_X_mul,
    LinearEquiv.symm_apply_apply, hu₂.quotientSpanMinpolyEquiv_def,
    hu₂.isCyclicVector_cyclicVector.quotientSpanMinpolyEquiv_X_mul]

end FieldCompanion

/-! ### Concrete nilpotent shift and zero separation witnesses on $R \times R$ and $F \times F$ -/

section ProdShift

/-- The nilpotent shift endomorphism $S(a, b) = (0, a)$ on $R \times R$ over any semiring $R$. -/
def prodShift {R : Type*} [Semiring R] : End R (R × R) :=
  LinearMap.prod 0 (LinearMap.fst R R R)

/-- Definitional expansion of `Module.End.prodShift`. -/
theorem prodShift_def {R : Type*} [Semiring R] :
    (prodShift : End R (R × R)) = LinearMap.prod 0 (LinearMap.fst R R R) := by rfl

/-- Evaluation formula for `Module.End.prodShift` on `R × R`. -/
@[simp, grind =]
theorem prodShift_apply {R : Type*} [Semiring R] (p : R × R) :
    prodShift p = (0, p.1) := by rfl

/-- The square of `Module.End.prodShift` on $R \times R$ vanishes. -/
@[simp]
theorem prodShift_sq {R : Type*} [Semiring R] : (prodShift : End R (R × R)) ^ 2 = 0 := by
  ext <;> simp [sq]

/-- Over any semiring $R$, $(1, 0)$ is a cyclic vector for `Module.End.prodShift` on
$R \times R$. -/
theorem isCyclicVector_prodShift {R : Type*} [Semiring R] :
    (prodShift : End R (R × R)).IsCyclicVector (1, 0) := by
  rw [isCyclicVector_iff_span_eq_top, eq_top_iff]
  rintro ⟨a, b⟩ -
  have heq : (a, b) =
      a • ((prodShift : End R (R × R)) ^ 0) (1, 0) +
        b • ((prodShift : End R (R × R)) ^ 1) (1, 0) := by
    ext <;> simp
  rw [heq]
  exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))

/-- Over any semiring $R$, `Module.End.prodShift` is a cyclic endomorphism of $R \times R$. -/
theorem isCyclicEnd_prodShift {R : Type*} [Semiring R] :
    (prodShift : End R (R × R)).IsCyclicEnd :=
  isCyclicVector_prodShift.isCyclicEnd

section FieldWitnesses

variable {F : Type*} [Field F]

/-- Over any field $F$, the minimal polynomial of the zero endomorphism on $F \times F$ is $X$. -/
theorem minpoly_zero_prod : minpoly F (0 : End F (F × F)) = X := by
  have : Nontrivial (End F (F × F)) := by
    refine ⟨prodShift, 0, fun h ↦ ?_⟩
    have h1 := LinearMap.congr_fun h (1, 0)
    simp at h1
  exact minpoly.zero F (End F (F × F))

/-- Over any field $F$, the characteristic polynomial of the zero endomorphism on $F \times F$ is
$X^2$. -/
theorem charpoly_zero_prod : (0 : End F (F × F)).charpoly = X ^ 2 := by
  rw [LinearMap.charpoly_zero, Module.finrank_prod, Module.finrank_self]

/-- Over any field $F$, the zero endomorphism on $F \times F$ is not cyclic. -/
theorem not_isCyclicEnd_zero_prod : ¬ (0 : End F (F × F)).IsCyclicEnd := by
  rw [isCyclicEnd_iff_natDegree_minpoly_eq_finrank, minpoly_zero_prod, natDegree_X,
    Module.finrank_prod, Module.finrank_self]
  omega

/-- Over any field $F$, $(0, 1)$ is not a cyclic vector for `Module.End.prodShift` on
$F \times F$. -/
theorem not_isCyclicVector_prodShift_zero_one :
    ¬ (prodShift : End F (F × F)).IsCyclicVector (0, 1) := by
  intro hx
  have haeval : aeval (prodShift : End F (F × F)) (X : F[X]) = 0 :=
    hx.aeval_eq_zero_iff_krylovEval_eq_zero.mpr (by simp)
  have h10 := LinearMap.congr_fun haeval (1, 0)
  simp at h10

/-- Over any field $F$, the minimal polynomial of `Module.End.prodShift` on $F \times F$ is
$X^2$. -/
theorem minpoly_prodShift : minpoly F (prodShift : End F (F × F)) = X ^ 2 := by
  have hann : aeval (prodShift : End F (F × F)) (X ^ 2 : F[X]) = 0 := by
    rw [map_pow, aeval_X, prodShift_sq]
  have hdvd : minpoly F (prodShift : End F (F × F)) ∣ X ^ 2 := minpoly.dvd F _ hann
  have hdeg : (minpoly F (prodShift : End F (F × F))).natDegree = 2 := by
    rw [isCyclicVector_prodShift.natDegree_minpoly_eq_finrank,
      Module.finrank_prod, Module.finrank_self]
  exact (eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (LinearMap.isIntegral _)) (monic_X_pow 2) hdvd
    (by rw [hdeg, natDegree_X_pow])).symm

/-- Over any field $F$, the characteristic polynomial of `Module.End.prodShift` on $F \times F$ is
$X^2$. -/
theorem charpoly_prodShift : (prodShift : End F (F × F)).charpoly = X ^ 2 := by
  rw [← isCyclicVector_prodShift.minpoly_eq_charpoly, minpoly_prodShift]

/-- Over any field $F$, `Module.End.prodShift` on $F \times F$ is a
$\mathcal{C}(X^2)$-endomorphism. -/
theorem isCyclicWithPoly_prodShift :
    (prodShift : End F (F × F)).IsCyclicWithPoly (X ^ 2) :=
  ⟨isCyclicEnd_prodShift, minpoly_prodShift⟩

/-- Over any field $F$, `Module.End.prodShift` on $F \times F$ is not a
$\mathcal{C}(X)$-endomorphism. -/
theorem not_isCyclicWithPoly_prodShift_X :
    ¬ (prodShift : End F (F × F)).IsCyclicWithPoly X := by
  intro h
  have h10 := LinearMap.congr_fun h.aeval_eq_zero (1, 0)
  simp at h10

end FieldWitnesses

end ProdShift

end Module.End
