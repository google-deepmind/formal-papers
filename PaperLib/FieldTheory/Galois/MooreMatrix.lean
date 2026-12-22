module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.RingTheory.Norm.Transitivity

/-!
# Skew Monoid Algebra Evaluation, Group Trace Forms, and $G$-Moore Matrices

Given a monoid $G$ acting on a commutative ring $S$ by ring endomorphisms via a monoid homomorphism
$\varphi : G \to (S \to+* S)$, this module develops pointwise evaluation on the skew monoid algebra
`SkewMonoidAlgebra S G`, the $\varphi$-group trace, norm, and symmetric bi-additive trace pairing,
the $G$-Moore matrix $\mathrm{M}_{G,\varphi}(v) = (\varphi(g)(v_i))_{g \in G, i \in I}$, trace-dual
basis pairs and two-sided square Moore matrix inversion, skew-combination coefficient recovery,
Dedekind's linear independence of endomorphisms on integral domains, compatibility with
`Algebra.trace`, `Algebra.norm`, `Algebra.traceMatrix`, and `Module.Basis.traceDual` over finite
Galois extensions $L / K$, and the Galois Moore matrix rank identity
$\mathrm{rank}_L(\mathrm{M}_{\mathrm{Gal}(L/K)}(\alpha)) = \dim_K(\mathrm{span}_K(\alpha))$.

## Main declarations

* `MulSemiringAction.toRingEndHom`, `SkewMonoidAlgebra.evalRingEnd`,
  `SkewMonoidAlgebra.evalRingEndAddMonoidHom`, `SkewMonoidAlgebra.evalRingEnd_eq_sum`: pointwise
  evaluation on `SkewMonoidAlgebra S G` along $\varphi : G \to* (S \to+* S)$, $S$-linearity,
  compatibility with `MulSemiringAction`, and the finite-$G$ sum formula.
* `MonoidHom.groupTrace`, `MonoidHom.groupNorm`, `MonoidHom.groupTraceForm`,
  `MonoidHom.map_groupTrace`, `MonoidHom.map_groupNorm`: $\varphi$-group trace, norm, symmetric
  bi-additive trace pairing, and $\varphi(G)$-invariance for finite groups $G$.
* `Matrix.mooreMatrix`, `Matrix.IsTraceDualPair`, `Matrix.prodSwapAction`,
  `Matrix.prodSwapStdBasis`, `Matrix.isTraceDualPair_prodSwapStdBasis`,
  `Matrix.not_isTraceDualPair_prodSwapAction_zero`: the $G$-Moore matrix, trace-dual basis pairs,
  and coordinate-swap witnesses on $R \times R$.
* `Matrix.mooreMatrix_transpose_mul_mooreMatrix`, `Matrix.isTraceDualPair_iff_transpose_mul_eq_one`,
  `Matrix.mooreMatrix_mul_transpose_eq_one_of_isTraceDualPair`,
  `Matrix.mooreMatrix_inv_eq_transpose_of_isTraceDualPair`,
  `Matrix.isUnit_det_mooreMatrix_of_isTraceDualPair`,
  `SkewMonoidAlgebra.coeff_eq_sum_evalRingEnd_mul_of_isTraceDualPair`: Moore Gram factorization,
  two-sided inversion, determinant invertibility, and skew-combination coefficient recovery.
* `MonoidHom.linearIndependent_ringHom_of_injective`, `AlgEquiv.galRingEndHom`,
  `Algebra.galTraceBilinForm`, `Matrix.isTraceDualPair_galRingEndHom_iff_eq_traceDual`,
  `Matrix.rank_mooreMatrix_galRingEndHom_eq_finrank_span`: Dedekind independence, Galois trace/norm
  compatibility, and the Galois Moore matrix rank identity.
-/

@[expose] public section

section SkewMonoidAlgebraEval

universe u v

namespace MulSemiringAction

/-- Canonical monoid homomorphism $G \to* (R \to+* R)$ associated to a multiplicative semiring
action of $G$ on $R$. -/
def toRingEndHom (G R : Type*) [Monoid G] [Semiring R] [MulSemiringAction G R] :
    G →* (R →+* R) where
  toFun := MulSemiringAction.toRingHom G R
  map_one' := RingHom.ext <| one_smul G
  map_mul' g h := RingHom.ext <| mul_smul g h

/-- Applying `MulSemiringAction.toRingEndHom` at $g \in G$ to $r \in R$ evaluates $g \cdot r$. -/
@[simp, grind =]
theorem toRingEndHom_apply {G R : Type*} [Monoid G] [Semiring R] [MulSemiringAction G R]
    (g : G) (r : R) : toRingEndHom G R g r = g • r :=
  rfl

end MulSemiringAction

namespace SkewMonoidAlgebra

section BasisAndEval

variable {S : Type u} {G : Type v} [Semiring S]

/-- Evaluating `SkewMonoidAlgebra.basisSingleOne` at $g \in G$ yields the monomial
`SkewMonoidAlgebra.single g 1`. -/
@[simp, grind =]
theorem basisSingleOne_apply (g : G) :
    (basisSingleOne : Module.Basis G S (SkewMonoidAlgebra S G)) g = single g 1 := by
  apply coeff_injective
  change (coeffLinearEquiv.symm (Finsupp.single g 1)).coeff = _
  simp [coeffLinearEquiv, coeff_single]

/-- Left $S$-scalar multiplication on `SkewMonoidAlgebra.basisSingleOne` at $g \in G$ yields
`SkewMonoidAlgebra.single g a`. -/
@[grind =]
theorem smul_basisSingleOne (a : S) (g : G) :
    a • (basisSingleOne g : SkewMonoidAlgebra S G) = single g a := by
  rw [basisSingleOne_apply, smul_single, smul_eq_mul, mul_one]

variable [Monoid G] (φ : G →* (S →+* S))

/-- Pointwise evaluation of $f = \sum_{g \in G} f_g e_g \in S * G$ (`SkewMonoidAlgebra S G`) on
$s \in S$ along a monoid homomorphism $\varphi : G \to* (S \to+* S)$, sending $f$ and $s$ to
$\sum_{g \in \mathrm{supp}(f)} f_g \, \varphi(g)(s)$. -/
def evalRingEnd (f : SkewMonoidAlgebra S G) (s : S) : S :=
  f.coeff.sum fun g a ↦ a * φ g s

/-- Definitional unfolding of `SkewMonoidAlgebra.evalRingEnd` as a `Finsupp.sum`. -/
theorem evalRingEnd_def (f : SkewMonoidAlgebra S G) (s : S) :
    evalRingEnd φ f s = f.coeff.sum fun g a ↦ a * φ g s :=
  rfl

/-- Evaluating $0 \in S * G$ at any $s \in S$ yields $0$. -/
@[simp, grind =]
theorem evalRingEnd_zero (s : S) : evalRingEnd φ (0 : SkewMonoidAlgebra S G) s = 0 := by
  simp [evalRingEnd_def]

/-- Pointwise evaluation `SkewMonoidAlgebra.evalRingEnd` is additive in $f \in S * G$. -/
@[simp, grind =]
theorem evalRingEnd_add (f₁ f₂ : SkewMonoidAlgebra S G) (s : S) :
    evalRingEnd φ (f₁ + f₂) s = evalRingEnd φ f₁ s + evalRingEnd φ f₂ s := by
  classical
  simp [evalRingEnd_def, coeff_add, Finsupp.sum_add_index', add_mul]

/-- Evaluating a monomial `SkewMonoidAlgebra.single g a` at $s \in S$ yields
$a \, \varphi(g)(s)$. -/
@[simp, grind =]
theorem evalRingEnd_single (g : G) (a s : S) :
    evalRingEnd φ (single g a) s = a * φ g s := by
  simp [evalRingEnd_def, coeff_single]

/-- Evaluating a group basis vector `SkewMonoidAlgebra.basisSingleOne g` at $s \in S$ yields
$\varphi(g)(s)$. -/
@[grind =]
theorem evalRingEnd_basisSingleOne (g : G) (s : S) :
    evalRingEnd φ (basisSingleOne g) s = φ g s := by
  rw [basisSingleOne_apply, evalRingEnd_single, one_mul]

/-- Pointwise evaluation `SkewMonoidAlgebra.evalRingEnd` is left $S$-linear in $f \in S * G$. -/
@[simp, grind =]
theorem evalRingEnd_smul (a : S) (f : SkewMonoidAlgebra S G) (s : S) :
    evalRingEnd φ (a • f) s = a * evalRingEnd φ f s := by
  induction f using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g b => simp [smul_single, mul_assoc]
  | add f₁ f₂ hf₁ hf₂ => simp [smul_add, mul_add, hf₁, hf₂]

/-- Evaluating any $f \in S * G$ at $0 \in S$ yields $0$. -/
@[simp, grind =]
theorem evalRingEnd_map_zero (f : SkewMonoidAlgebra S G) : evalRingEnd φ f 0 = 0 := by
  simp [evalRingEnd_def]

/-- Pointwise evaluation `SkewMonoidAlgebra.evalRingEnd` is additive in $s \in S$. -/
theorem evalRingEnd_map_add (f : SkewMonoidAlgebra S G) (s₁ s₂ : S) :
    evalRingEnd φ f (s₁ + s₂) = evalRingEnd φ f s₁ + evalRingEnd φ f s₂ := by
  induction f using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g a =>
    rw [evalRingEnd_single, evalRingEnd_single, evalRingEnd_single, map_add, mul_add]
  | add f₁ f₂ hf₁ hf₂ =>
    rw [evalRingEnd_add, evalRingEnd_add, evalRingEnd_add, hf₁, hf₂, add_add_add_comm]

/-- Bundled additive homomorphism `SkewMonoidAlgebra S G →+ (S →+ S)` induced by
`SkewMonoidAlgebra.evalRingEnd`. -/
def evalRingEndAddMonoidHom : SkewMonoidAlgebra S G →+ (S →+ S) where
  toFun f :=
    { toFun := evalRingEnd φ f
      map_zero' := evalRingEnd_map_zero φ f
      map_add' := evalRingEnd_map_add φ f }
  map_zero' := AddMonoidHom.ext <| evalRingEnd_zero φ
  map_add' f₁ f₂ := AddMonoidHom.ext <| evalRingEnd_add φ f₁ f₂

/-- Evaluation formula for `SkewMonoidAlgebra.evalRingEndAddMonoidHom`. -/
@[simp, grind =]
theorem evalRingEndAddMonoidHom_apply (f : SkewMonoidAlgebra S G) (s : S) :
    evalRingEndAddMonoidHom φ f s = evalRingEnd φ f s :=
  rfl

/-- Compatibility with `MulSemiringAction`: evaluating $f \in S * G$ along
`MulSemiringAction.toRingEndHom G S` computes $\sum_{g \in \mathrm{supp}(f)} f_g \, (g \cdot s)$. -/
theorem evalRingEnd_toRingEndHom [MulSemiringAction G S] (f : SkewMonoidAlgebra S G) (s : S) :
    evalRingEnd (MulSemiringAction.toRingEndHom G S) f s = f.coeff.sum fun g a ↦ a * (g • s) :=
  rfl

/-- Compatibility of `SkewMonoidAlgebra.evalRingEnd` with the skew convolution product in
`SkewMonoidAlgebra S G` when $S$ carries a `MulSemiringAction` of $G$. -/
@[simp, grind =]
theorem evalRingEnd_toRingEndHom_mul [MulSemiringAction G S] (f₁ f₂ : SkewMonoidAlgebra S G)
    (s : S) :
    evalRingEnd (MulSemiringAction.toRingEndHom G S) (f₁ * f₂) s =
      evalRingEnd (MulSemiringAction.toRingEndHom G S) f₁
        (evalRingEnd (MulSemiringAction.toRingEndHom G S) f₂ s) := by
  induction f₁ using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g₁ a₁ =>
    induction f₂ using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | single g₂ a₂ => simp [single_mul_single, mul_assoc]
    | add h₁ h₂ hh₁ hh₂ => simp [mul_add, evalRingEnd_map_add, hh₁, hh₂]
  | add h₁ h₂ hh₁ hh₂ => simp [add_mul, hh₁, hh₂]

/-- When $G$ is finite, `SkewMonoidAlgebra.evalRingEnd` equals the finite sum
$\sum_{g \in G} f_g \, \varphi(g)(s)$. -/
theorem evalRingEnd_eq_sum [Fintype G] (f : SkewMonoidAlgebra S G) (s : S) :
    evalRingEnd φ f s = ∑ g : G, f.coeff g * φ g s := by
  induction f using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g a =>
    classical
    simp [coeff_single, Finsupp.single_apply]
  | add f₁ f₂ hf₁ hf₂ => simp [hf₁, hf₂, add_mul, Finset.sum_add_distrib]

end BasisAndEval

section RingEval

variable {S : Type u} {G : Type v} [Ring S] [Monoid G] (φ : G →* (S →+* S))

/-- Pointwise evaluation `SkewMonoidAlgebra.evalRingEnd` preserves negation in $f \in S * G$. -/
@[simp, grind =]
theorem evalRingEnd_neg (f : SkewMonoidAlgebra S G) (s : S) :
    evalRingEnd φ (-f) s = -evalRingEnd φ f s :=
  map_neg ((AddMonoidHom.eval s).comp (evalRingEndAddMonoidHom φ)) f

/-- Pointwise evaluation `SkewMonoidAlgebra.evalRingEnd` preserves subtraction in $f \in S * G$. -/
@[simp, grind =]
theorem evalRingEnd_sub (f₁ f₂ : SkewMonoidAlgebra S G) (s : S) :
    evalRingEnd φ (f₁ - f₂) s = evalRingEnd φ f₁ s - evalRingEnd φ f₂ s :=
  map_sub ((AddMonoidHom.eval s).comp (evalRingEndAddMonoidHom φ)) f₁ f₂

end RingEval

end SkewMonoidAlgebra

end SkewMonoidAlgebraEval

section GroupTraceAndNorm

universe u v

namespace MonoidHom

section Monoid

variable {S : Type u} {G : Type v} [CommRing S] [Monoid G] [Fintype G] (φ : G →* (S →+* S))

/-- The bundled $\varphi$-group trace additive homomorphism $\mathrm{Tr}_{G,\varphi} : S \to+ S$
sending $x \mapsto \sum_{g \in G} \varphi(g)(x)$ for a finite monoid $G$. -/
def groupTrace : S →+ S where
  toFun x := ∑ g : G, φ g x
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- Evaluation formula for `MonoidHom.groupTrace`. -/
@[simp, grind =]
theorem groupTrace_apply (x : S) : φ.groupTrace x = ∑ g : G, φ g x :=
  rfl

/-- The bundled $\varphi$-group norm multiplicative homomorphism $\mathrm{N}_{G,\varphi} : S \to* S$
sending $x \mapsto \prod_{g \in G} \varphi(g)(x)$ for a finite monoid $G$. -/
def groupNorm : S →* S where
  toFun x := ∏ g : G, φ g x
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

/-- Evaluation formula for `MonoidHom.groupNorm`. -/
@[simp, grind =]
theorem groupNorm_apply (x : S) : φ.groupNorm x = ∏ g : G, φ g x :=
  rfl

/-- The bundled symmetric bi-additive $\varphi$-group trace pairing
$S \to+ (S \to+ S)$ sending $(x, y) \mapsto \mathrm{Tr}_{G,\varphi}(x y)$. -/
def groupTraceForm : S →+ S →+ S where
  toFun x := φ.groupTrace.comp (AddMonoidHom.mulLeft x)
  map_zero' := by ext y; simp
  map_add' x₁ x₂ := by ext y; simp [add_mul, Finset.sum_add_distrib]

/-- Evaluation formula for `MonoidHom.groupTraceForm`. -/
@[simp, grind =]
theorem groupTraceForm_apply (x y : S) : φ.groupTraceForm x y = φ.groupTrace (x * y) :=
  rfl

/-- Symmetry of the $\varphi$-group trace pairing over a commutative ring $S$:
$B_{G,\varphi}(x, y) = B_{G,\varphi}(y, x)$. -/
theorem groupTraceForm_comm (x y : S) : φ.groupTraceForm x y = φ.groupTraceForm y x := by
  simp [mul_comm]

end Monoid

section Group

variable {S : Type u} {G : Type v} [CommRing S] [Group G] [Fintype G] (φ : G →* (S →+* S))

/-- When $G$ is a finite group, $\mathrm{Tr}_{G,\varphi}(x)$ is $\varphi(G)$-invariant. -/
@[grind =]
theorem map_groupTrace (h : G) (x : S) : φ h (φ.groupTrace x) = φ.groupTrace x := by
  calc φ h (φ.groupTrace x)
    _ = ∑ g : G, φ (h * g) x := by simp [groupTrace_apply, map_sum, map_mul]
    _ = φ.groupTrace x := Equiv.sum_comp (Equiv.mulLeft h) fun g ↦ φ g x

/-- When $G$ is a finite group, $\mathrm{N}_{G,\varphi}(x)$ is $\varphi(G)$-invariant. -/
@[grind =]
theorem map_groupNorm (h : G) (x : S) : φ h (φ.groupNorm x) = φ.groupNorm x := by
  calc φ h (φ.groupNorm x)
    _ = ∏ g : G, φ (h * g) x := by simp [groupNorm_apply, map_prod, map_mul]
    _ = φ.groupNorm x := Equiv.prod_comp (Equiv.mulLeft h) fun g ↦ φ g x

end Group

end MonoidHom

end GroupTraceAndNorm

section MooreMatrixAndInversion

universe u v w

namespace Matrix

section DefinitionsAndWitnesses

variable {S : Type u} {G : Type v} {I : Type w} {J : Type*} [CommRing S] [Monoid G]
variable (φ : G →* (S →+* S))

/-- The $G$-Moore matrix $\mathrm{M}_{G,\varphi}(v) = (\varphi(g)(v_i))_{g \in G, i \in I}$
associated to a monoid homomorphism $\varphi : G \to* (S \to+* S)$ and an indexed family
$v : I \to S$. -/
def mooreMatrix (v : I → S) : Matrix G I S :=
  Matrix.of fun g i ↦ φ g (v i)

/-- Entrywise evaluation formula for `Matrix.mooreMatrix`. -/
@[simp, grind =]
theorem mooreMatrix_apply (v : I → S) (g : G) (i : I) : mooreMatrix φ v g i = φ g (v i) :=
  rfl

/-- Two families $v, w : I \to S$ form a $\varphi$-trace-dual pair if
$\mathrm{Tr}_{G,\varphi}(v_i w_j) = \delta_{i, j}$ for all $i, j \in I$. -/
def IsTraceDualPair [Fintype G] [DecidableEq I] (v w : I → S) : Prop :=
  ∀ i j : I, φ.groupTrace (v i * w j) = if i = j then 1 else 0

/-- Characterization of `Matrix.IsTraceDualPair` via the Kronecker delta condition on
$\varphi$-group traces. -/
@[simp, grind =]
theorem isTraceDualPair_iff [Fintype G] [DecidableEq I] (v w : I → S) :
    IsTraceDualPair φ v w ↔ ∀ i j : I, φ.groupTrace (v i * w j) = if i = j then 1 else 0 :=
  Iff.rfl

/-- Symmetry of the `Matrix.IsTraceDualPair` relation over a commutative ring $S$. -/
theorem IsTraceDualPair.symm [Fintype G] [DecidableEq I] {v w : I → S}
    (h : IsTraceDualPair φ v w) : IsTraceDualPair φ w v := fun i j ↦ by
  simpa [mul_comm, eq_comm] using h j i

/-- Coordinate-swap action of $\mathrm{Multiplicative}(\mathrm{ZMod}\ 2)$ on the product ring
$R \times R$: the identity element $1 = \mathrm{ofAdd}\ 0$ acts trivially, and
$\mathrm{ofAdd}\ 1$ swaps $(x, y) \mapsto (y, x)$. -/
def prodSwapAction (R : Type*) [CommRing R] :
    Multiplicative (ZMod 2) →* ((R × R) →+* (R × R)) where
  toFun g :=
    if Multiplicative.toAdd g = 0 then RingHom.id (R × R)
    else (RingEquiv.prodComm : (R × R) ≃+* (R × R)).toRingHom
  map_one' := rfl
  map_mul' g h := by
    have hgh : Multiplicative.toAdd (g * h) =
        Multiplicative.toAdd g + Multiplicative.toAdd h := rfl
    rw [hgh]
    generalize Multiplicative.toAdd g = a
    generalize Multiplicative.toAdd h = b
    fin_cases a <;> fin_cases b <;> rfl

/-- Applying `Matrix.prodSwapAction R` at `Multiplicative.ofAdd 1` swaps the coordinates of
$p \in R \times R$. -/
@[simp, grind =]
theorem prodSwapAction_ofAdd_one (R : Type*) [CommRing R] (p : R × R) :
    prodSwapAction R (Multiplicative.ofAdd 1) p = (p.2, p.1) :=
  rfl

/-- Under `Matrix.prodSwapAction`, the group trace of $p = (p_1, p_2) \in R \times R$ is
$(p_1 + p_2, p_2 + p_1)$. -/
@[grind =]
theorem groupTrace_prodSwapAction (R : Type*) [CommRing R] (p : R × R) :
    (prodSwapAction R).groupTrace p = (p.1 + p.2, p.2 + p.1) := by
  have hsum : (∑ g : Multiplicative (ZMod 2), prodSwapAction R g p) =
      prodSwapAction R (Multiplicative.ofAdd 0) p +
        prodSwapAction R (Multiplicative.ofAdd 1) p :=
    Fin.sum_univ_two fun a ↦ prodSwapAction R (Multiplicative.ofAdd a) p
  exact hsum

/-- Standard orthogonal idempotent basis $e_0 = (1, 0)$, $e_1 = (0, 1)$ of $R \times R$ indexed by
`Fin 2`. -/
def prodSwapStdBasis (R : Type*) [CommRing R] (i : Fin 2) : R × R :=
  if i = 0 then (1, 0) else (0, 1)

/-- The `0`-th vector of `Matrix.prodSwapStdBasis R` is `(1, 0)`. -/
@[simp, grind =]
theorem prodSwapStdBasis_zero (R : Type*) [CommRing R] : prodSwapStdBasis R 0 = (1, 0) :=
  rfl

/-- The `1`-st vector of `Matrix.prodSwapStdBasis R` is `(0, 1)`. -/
@[simp, grind =]
theorem prodSwapStdBasis_one (R : Type*) [CommRing R] : prodSwapStdBasis R 1 = (0, 1) :=
  rfl

/-- Under `Matrix.prodSwapAction` on $R \times R$, the standard idempotent basis
`Matrix.prodSwapStdBasis` is trace self-dual. -/
theorem isTraceDualPair_prodSwapStdBasis (R : Type*) [CommRing R] :
    IsTraceDualPair (prodSwapAction R) (prodSwapStdBasis R) (prodSwapStdBasis R) := by
  intro i j
  rw [groupTrace_prodSwapAction]
  fin_cases i <;> fin_cases j <;> ext <;> simp [prodSwapStdBasis]

/-- Over $\mathbb{Z} \times \mathbb{Z}$, the constant zero family on `Fin 2` does not form a
trace-dual pair under `Matrix.prodSwapAction`. -/
theorem not_isTraceDualPair_prodSwapAction_zero :
    ¬ IsTraceDualPair (prodSwapAction ℤ) (0 : Fin 2 → ℤ × ℤ) (0 : Fin 2 → ℤ × ℤ) := by
  intro h
  have h0 := congrArg Prod.fst (h 0 0)
  simp at h0

/-- Non-vacuity witness: there exist a nontrivial finite group $G$, a nontrivial index type $I$, a
nontrivial commutative ring $S$, an action $\varphi : G \to* (S \to+* S)$, and a
$\varphi$-trace-dual pair $(v, w)$. -/
theorem exists_nontrivial_isTraceDualPair :
    ∃ (G I S : Type) (_ : Group G) (_ : Fintype G) (_ : Nontrivial G) (_ : Fintype I)
      (_ : DecidableEq I) (_ : Nontrivial I) (_ : CommRing S) (_ : Nontrivial S)
      (φ : G →* (S →+* S)) (v w : I → S), IsTraceDualPair φ v w := by
  refine ⟨Multiplicative (ZMod 2), Fin 2, ℤ × ℤ, inferInstance, inferInstance, ?_, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, prodSwapAction ℤ,
    prodSwapStdBasis ℤ, prodSwapStdBasis ℤ, isTraceDualPair_prodSwapStdBasis ℤ⟩
  exact ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩

/-- Non-tautology witness: there exist a nontrivial finite group $G$, a nontrivial index type $I$,
a nontrivial commutative ring $S$, an action $\varphi : G \to* (S \to+* S)$, and families
$v, w : I \to S$ that do not form a $\varphi$-trace-dual pair. -/
theorem exists_nontrivial_not_isTraceDualPair :
    ∃ (G I S : Type) (_ : Group G) (_ : Fintype G) (_ : Nontrivial G) (_ : Fintype I)
      (_ : DecidableEq I) (_ : Nontrivial I) (_ : CommRing S) (_ : Nontrivial S)
      (φ : G →* (S →+* S)) (v w : I → S), ¬ IsTraceDualPair φ v w := by
  refine ⟨Multiplicative (ZMod 2), Fin 2, ℤ × ℤ, inferInstance, inferInstance, ?_, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, prodSwapAction ℤ, 0, 0,
    not_isTraceDualPair_prodSwapAction_zero⟩
  exact ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩

end DefinitionsAndWitnesses

section GramAndInversion

variable {S : Type u} {G : Type v} {I : Type w} {J : Type*} [CommRing S] [Monoid G] [Fintype G]
variable (φ : G →* (S →+* S))

/-- **Moore Gram matrix factorization**: for any families $v : I \to S$ and $w : J \to S$,
$\mathrm{M}_{G,\varphi}(v)^T \mathrm{M}_{G,\varphi}(w) =
(\mathrm{Tr}_{G,\varphi}(v_i w_j))_{i \in I, j \in J}$. -/
theorem mooreMatrix_transpose_mul_mooreMatrix (v : I → S) (w : J → S) :
    (mooreMatrix φ v).transpose * mooreMatrix φ w =
      Matrix.of fun i j ↦ φ.groupTrace (v i * w j) := by
  ext i j
  simp [Matrix.mul_apply, mooreMatrix, MonoidHom.groupTrace_apply]

/-- Two families $v, w : I \to S$ form a $\varphi$-trace-dual pair if and only if
$\mathrm{M}_{G,\varphi}(v)^T \mathrm{M}_{G,\varphi}(w) = 1$. -/
theorem isTraceDualPair_iff_transpose_mul_eq_one [DecidableEq I] (v w : I → S) :
    IsTraceDualPair φ v w ↔ (mooreMatrix φ v).transpose * mooreMatrix φ w = 1 := by
  rw [isTraceDualPair_iff, mooreMatrix_transpose_mul_mooreMatrix, ← Matrix.ext_iff]
  simp [Matrix.one_apply]

/-- **Two-sided square Moore matrix inversion**: given $e : G \simeq I$ and a $\varphi$-trace-dual
pair $(v, w)$, $\mathrm{M}_{G,\varphi}(v) \, \mathrm{M}_{G,\varphi}(w)^T = 1$. -/
theorem mooreMatrix_mul_transpose_eq_one_of_isTraceDualPair [Fintype I] [DecidableEq G]
    [DecidableEq I] (e : G ≃ I) {v w : I → S} (hvw : IsTraceDualPair φ v w) :
    mooreMatrix φ v * (mooreMatrix φ w).transpose = 1 := by
  have h1 : (mooreMatrix φ v).transpose * mooreMatrix φ w = 1 :=
    (isTraceDualPair_iff_transpose_mul_eq_one φ v w).mp hvw
  have h2 : (mooreMatrix φ w).transpose * mooreMatrix φ v = 1 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, h1]
  let A : Matrix G G S := (mooreMatrix φ v).submatrix id e
  let B : Matrix G G S := (mooreMatrix φ w).transpose.submatrix e id
  have hBA : B * A = 1 := by
    ext g₁ g₂
    have hentry := congrFun (congrFun h2 (e g₁)) (e g₂)
    simpa [B, A, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hentry
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  ext g₁ g₂
  have hentry := congrFun (congrFun hAB g₁) g₂
  have hsum : ∑ k : G, A g₁ k * B k g₂ =
      ∑ i : I, mooreMatrix φ v g₁ i * (mooreMatrix φ w).transpose i g₂ :=
    Equiv.sum_comp e fun i ↦ mooreMatrix φ v g₁ i * (mooreMatrix φ w).transpose i g₂
  simpa [Matrix.mul_apply, hsum] using hentry

/-- When $I = G$ and $(v, w)$ is a $\varphi$-trace-dual pair, the nonsingular inverse of
$\mathrm{M}_{G,\varphi}(v)$ equals $\mathrm{M}_{G,\varphi}(w)^T$. -/
theorem mooreMatrix_inv_eq_transpose_of_isTraceDualPair [DecidableEq G] {v w : G → S}
    (hvw : IsTraceDualPair φ v w) :
    (mooreMatrix φ v)⁻¹ = (mooreMatrix φ w).transpose :=
  Matrix.inv_eq_right_inv
    (mooreMatrix_mul_transpose_eq_one_of_isTraceDualPair φ (Equiv.refl G) hvw)

/-- When $I = G$ and $(v, w)$ is a $\varphi$-trace-dual pair, $\det(\mathrm{M}_{G,\varphi}(v))$ is
a unit in $S$. -/
theorem isUnit_det_mooreMatrix_of_isTraceDualPair [DecidableEq G] {v w : G → S}
    (hvw : IsTraceDualPair φ v w) : IsUnit (mooreMatrix φ v).det := by
  have hmul := congrArg Matrix.det
    (mooreMatrix_mul_transpose_eq_one_of_isTraceDualPair φ (Equiv.refl G) hvw)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  exact IsUnit.of_mul_eq_one (mooreMatrix φ w).transpose.det hmul

end GramAndInversion

end Matrix

namespace SkewMonoidAlgebra

variable {S : Type u} {G : Type v} {I : Type w} [CommRing S] [Monoid G]
variable (φ : G →* (S →+* S))

/-- Vector-matrix product of the coefficient tuple of $f \in S * G$ with the $G$-Moore matrix
equals the evaluation tuple $(\mathrm{evalRingEnd}\,\varphi\,f\,v_i)_{i \in I}$. -/
theorem vecMul_coeff_mooreMatrix [Fintype G] (v : I → S) (f : SkewMonoidAlgebra S G) :
    Matrix.vecMul f.coeff (Matrix.mooreMatrix φ v) = fun i ↦ evalRingEnd φ f (v i) := by
  ext i
  simp [Matrix.vecMul, dotProduct, Matrix.mooreMatrix, evalRingEnd_eq_sum]

/-- Vector-matrix recovery of coefficients in $S * G$ from a right inverse Moore matrix
$\mathrm{M}_{G,\varphi}(v) \, \mathrm{M}_{G,\varphi}(w)^T = 1$. -/
theorem vecMul_evalRingEnd_mooreMatrix_transpose [Finite G] [Fintype I] [DecidableEq G]
    {v w : I → S} (hvw : Matrix.mooreMatrix φ v * (Matrix.mooreMatrix φ w).transpose = 1)
    (f : SkewMonoidAlgebra S G) :
    Matrix.vecMul (fun i ↦ evalRingEnd φ f (v i)) (Matrix.mooreMatrix φ w).transpose = f.coeff := by
  cases nonempty_fintype G
  rw [← vecMul_coeff_mooreMatrix, Matrix.vecMul_vecMul, hvw, Matrix.vecMul_one]

/-- Entrywise skew-combination coefficient recovery from
$\mathrm{M}_{G,\varphi}(v) \, \mathrm{M}_{G,\varphi}(w)^T = 1$:
$f_g = \sum_{i \in I} (\mathrm{evalRingEnd}\,\varphi\,f\,v_i) \, \varphi(g)(w_i)$. -/
theorem coeff_eq_sum_evalRingEnd_mul_of_mul_transpose_eq_one [Finite G] [Fintype I]
    [DecidableEq G] {v w : I → S}
    (hvw : Matrix.mooreMatrix φ v * (Matrix.mooreMatrix φ w).transpose = 1)
    (f : SkewMonoidAlgebra S G) (g : G) :
    f.coeff g = ∑ i : I, evalRingEnd φ f (v i) * φ g (w i) := by
  have hg := congrFun (vecMul_evalRingEnd_mooreMatrix_transpose φ hvw f).symm g
  simpa [Matrix.vecMul, dotProduct, Matrix.mooreMatrix] using hg

/-- Entrywise skew-combination coefficient recovery from a $\varphi$-trace-dual pair $(v, w)$ of
size $e : G \simeq I$: for every $f \in S * G$ and $g \in G$,
$f_g = \sum_{i \in I} (\mathrm{evalRingEnd}\,\varphi\,f\,v_i) \, \varphi(g)(w_i)$. -/
theorem coeff_eq_sum_evalRingEnd_mul_of_isTraceDualPair [Fintype G] [Fintype I] [DecidableEq I]
    (e : G ≃ I) {v w : I → S} (hvw : Matrix.IsTraceDualPair φ v w)
    (f : SkewMonoidAlgebra S G) (g : G) :
    f.coeff g = ∑ i : I, evalRingEnd φ f (v i) * φ g (w i) := by
  classical
  exact coeff_eq_sum_evalRingEnd_mul_of_mul_transpose_eq_one φ
    (Matrix.mooreMatrix_mul_transpose_eq_one_of_isTraceDualPair φ e hvw) f g

end SkewMonoidAlgebra

end MooreMatrixAndInversion

section DedekindAndGaloisRank

universe u v

/-- **Dedekind's linear independence of endomorphisms**: for any integral domain $D$, monoid $M$,
and injective monoid homomorphism $\varphi : M \to* (D \to+* D)$, the family
$(\varphi(m))_{m \in M}$ is $D$-linearly independent in $D \to D$. -/
theorem MonoidHom.linearIndependent_ringHom_of_injective {D : Type u} {M : Type v}
    [CommRing D] [IsDomain D] [Monoid M] {φ : M →* (D →+* D)} (hφ : Function.Injective φ) :
    LinearIndependent D (fun m : M ↦ (φ m : D → D)) := by
  have hinj : Function.Injective (fun m : M ↦ (φ m : D →* D)) := fun m₁ m₂ h ↦
    hφ (RingHom.ext fun x ↦ DFunLike.congr_fun h x)
  exact (linearIndependent_monoidHom D D).comp (fun m : M ↦ (φ m : D →* D)) hinj

namespace AlgEquiv

/-- Canonical monoid homomorphism $\mathrm{Gal}(L / K) = (L \simeq_K L) \to* (L \to+* L)$ sending
each $K$-algebra automorphism to its underlying ring endomorphism of $L$. -/
def galRingEndHom (K L : Type*) [CommSemiring K] [Semiring L] [Algebra K L] :
    (L ≃ₐ[K] L) →* (L →+* L) where
  toFun σ := σ.toRingHom
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Applying `AlgEquiv.galRingEndHom K L` at $\sigma$ to $x \in L$ evaluates $\sigma(x)$. -/
@[simp, grind =]
theorem galRingEndHom_apply {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : L) : galRingEndHom K L σ x = σ x :=
  rfl

end AlgEquiv

namespace Algebra

/-- Bundled $K$-bilinear Galois trace form $L \to_K (L \to_K L)$ sending
$(x, y) \mapsto \sum_{\sigma \in \mathrm{Gal}(L/K)} \sigma(x y)$. -/
def galTraceBilinForm (K L : Type*) [CommRing K] [CommRing L] [Algebra K L]
    [Fintype (L ≃ₐ[K] L)] : L →ₗ[K] L →ₗ[K] L where
  toFun x :=
    { toFun := fun y ↦ (AlgEquiv.galRingEndHom K L).groupTrace (x * y)
      map_add' := fun y₁ y₂ ↦ by
        simp [mul_add, MonoidHom.groupTrace_apply, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp [Algebra.smul_def, mul_left_comm, MonoidHom.groupTrace_apply, Finset.mul_sum] }
  map_add' x₁ x₂ := by
    ext y; simp [add_mul, MonoidHom.groupTrace_apply, Finset.sum_add_distrib]
  map_smul' c x := by
    ext y; simp [Algebra.smul_def, mul_assoc, MonoidHom.groupTrace_apply]

/-- Evaluation formula for `Algebra.galTraceBilinForm`. -/
@[simp, grind =]
theorem galTraceBilinForm_apply {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    [Fintype (L ≃ₐ[K] L)] (x y : L) :
    galTraceBilinForm K L x y = (AlgEquiv.galRingEndHom K L).groupTraceForm x y :=
  rfl

/-- For a finite Galois field extension $L / K$, `MonoidHom.groupTrace` along
`AlgEquiv.galRingEndHom K L` agrees with `algebraMap K L` applied to `Algebra.trace K L`. -/
theorem groupTrace_galRingEndHom_eq_trace (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (x : L) :
    (AlgEquiv.galRingEndHom K L).groupTrace x = algebraMap K L (Algebra.trace K L x) :=
  (trace_eq_sum_automorphisms x).symm

/-- For a finite Galois field extension $L / K$, `MonoidHom.groupNorm` along
`AlgEquiv.galRingEndHom K L` agrees with `algebraMap K L` applied to `Algebra.norm K`. -/
theorem groupNorm_galRingEndHom_eq_norm (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (x : L) :
    (AlgEquiv.galRingEndHom K L).groupNorm x = algebraMap K L (Algebra.norm K x) :=
  (Algebra.norm_eq_prod_automorphisms K x).symm

end Algebra

namespace Matrix

section LinearCombinations

/-- If every entry of $\alpha : I \to L$ is a $K$-linear combination
$\alpha_i = \sum_{j \in J} C_{j, i} \cdot \beta_j$, then the Galois Moore matrix factors as
$\mathrm{M}_{\mathrm{Gal}(L/K)}(\alpha) = \mathrm{M}_{\mathrm{Gal}(L/K)}(\beta) \cdot C_L$. -/
theorem mooreMatrix_galRingEndHom_eq_mul_of_sum_smul (K L : Type*) [CommSemiring K] [CommRing L]
    [Algebra K L] {I J : Type*} [Fintype J] (α : I → L) (β : J → L) (C : Matrix J I K)
    (hC : ∀ i : I, α i = ∑ j : J, C j i • β j) :
    mooreMatrix (AlgEquiv.galRingEndHom K L) α =
      mooreMatrix (AlgEquiv.galRingEndHom K L) β * C.map (algebraMap K L) := by
  ext σ i
  rw [mooreMatrix_apply, AlgEquiv.galRingEndHom_apply, hC i, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mooreMatrix, AlgEquiv.galRingEndHom, Matrix.map_apply, Algebra.smul_def, mul_comm]

/-- If every $\alpha_i$ lies in the $K$-span of $\beta$, then the $L$-rank of
$\mathrm{M}_{\mathrm{Gal}(L/K)}(\alpha)$ is at most the $L$-rank of
$\mathrm{M}_{\mathrm{Gal}(L/K)}(\beta)$. -/
theorem rank_mooreMatrix_galRingEndHom_le_of_forall_mem_span {K L : Type*} [Field K] [Field L]
    [Algebra K L] {I J : Type*} [Finite I] [Finite J] (α : I → L) (β : J → L)
    (h : ∀ i : I, α i ∈ Submodule.span K (Set.range β)) :
    (mooreMatrix (AlgEquiv.galRingEndHom K L) α).rank ≤
      (mooreMatrix (AlgEquiv.galRingEndHom K L) β).rank := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  have hex : ∀ i : I, ∃ c : J → K, α i = ∑ j : J, c j • β j := fun i ↦ by
    rcases (Fintype.range_linearCombination K β).symm ▸ h i with ⟨c, hc⟩
    exact ⟨c, by simpa [Fintype.linearCombination_apply] using hc.symm⟩
  choose c hc using hex
  rw [mooreMatrix_galRingEndHom_eq_mul_of_sum_smul K L α β (Matrix.of fun j i ↦ c i j) hc]
  exact Matrix.rank_mul_le_left _ _

end LinearCombinations

section FiniteGalois

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- For a finite Galois extension $L / K$ and any family $v : \iota \to L$, the Gram product
$\mathrm{M}_{\mathrm{Gal}(L/K)}(v)^T \mathrm{M}_{\mathrm{Gal}(L/K)}(v)$ equals the image of
`Algebra.traceMatrix K v` under `algebraMap K L`. -/
theorem mooreMatrix_galRingEndHom_transpose_mul_self {ι : Type*} (v : ι → L) :
    (mooreMatrix (AlgEquiv.galRingEndHom K L) v).transpose *
        mooreMatrix (AlgEquiv.galRingEndHom K L) v =
      (Algebra.traceMatrix K v).map (algebraMap K L) := by
  ext i j
  rw [mooreMatrix_transpose_mul_mooreMatrix, Matrix.of_apply,
    Algebra.groupTrace_galRingEndHom_eq_trace, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]

/-- For a finite Galois extension $L / K$ and any $K$-basis $b$ of $L$, $(b, b^\vee)$
(`Module.Basis.traceDual`) is a trace-dual pair under `AlgEquiv.galRingEndHom K L`. -/
theorem isTraceDualPair_galRingEndHom_traceDual {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι K L) :
    IsTraceDualPair (AlgEquiv.galRingEndHom K L) b b.traceDual := by
  intro i j
  rw [Algebra.groupTrace_galRingEndHom_eq_trace, b.trace_mul_traceDual]
  split_ifs <;> simp

/-- For a finite Galois extension $L / K$ and any $K$-basis $b : \iota \to L$, a family
$w : \iota \to L$ forms a trace-dual pair with $b$ under `AlgEquiv.galRingEndHom K L` if and only
if $w = b^\vee$. -/
theorem isTraceDualPair_galRingEndHom_iff_eq_traceDual {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (w : ι → L) :
    IsTraceDualPair (AlgEquiv.galRingEndHom K L) b w ↔ w = b.traceDual := by
  refine ⟨fun hbw ↦ ?_, fun h ↦ h ▸ isTraceDualPair_galRingEndHom_traceDual K L b⟩
  ext j
  apply b.traceDual.repr.injective
  ext i
  apply (algebraMap K L).injective
  have h1 := hbw i j
  have h2 := isTraceDualPair_galRingEndHom_traceDual K L b i j
  rw [Algebra.groupTrace_galRingEndHom_eq_trace] at h1 h2
  rw [b.traceDual_repr_apply, b.traceDual_repr_apply, Algebra.traceForm_apply,
    Algebra.traceForm_apply, mul_comm (w j) (b i), mul_comm (b.traceDual j) (b i), h1, h2]

/-- For a finite Galois extension $L / K$ and a $K$-basis $b$ of $L$ indexed by
$\mathrm{Gal}(L / K)$, the inverse of $\mathrm{M}_{\mathrm{Gal}(L/K)}(b)$ is
$\mathrm{M}_{\mathrm{Gal}(L/K)}(b^\vee)^T$. -/
theorem mooreMatrix_galRingEndHom_inv_eq_transpose_traceDual [DecidableEq (L ≃ₐ[K] L)]
    (b : Module.Basis (L ≃ₐ[K] L) K L) :
    (mooreMatrix (AlgEquiv.galRingEndHom K L) b)⁻¹ =
      (mooreMatrix (AlgEquiv.galRingEndHom K L) b.traceDual).transpose :=
  mooreMatrix_inv_eq_transpose_of_isTraceDualPair (AlgEquiv.galRingEndHom K L)
    (isTraceDualPair_galRingEndHom_traceDual K L b)

/-- **Galois Moore matrix rank identity**: for any finite Galois extension $L / K$, finite index
type $I$, and tuple $\alpha : I \to L$, the $L$-rank of the Galois Moore matrix
$\mathrm{M}_{\mathrm{Gal}(L/K)}(\alpha)$ equals the $K$-dimension of $\mathrm{span}_K(\alpha(I))$:
$\mathrm{rank}_L(\mathrm{M}_{\mathrm{Gal}(L/K)}(\alpha)) =
\dim_K(\mathrm{span}_K(\mathrm{range}(\alpha)))$. -/
theorem rank_mooreMatrix_galRingEndHom_eq_finrank_span {I : Type*} [Finite I] (α : I → L) :
    (mooreMatrix (AlgEquiv.galRingEndHom K L) α).rank =
      Module.finrank K (Submodule.span K (Set.range α)) := by
  classical
  let W : Submodule K L := Submodule.span K (Set.range α)
  let r : ℕ := Module.finrank K W
  let bW : Module.Basis (Fin r) K W := Module.finBasis K W
  let β : Fin r → L := fun j ↦ (bW j : L)
  have hαβ : (mooreMatrix (AlgEquiv.galRingEndHom K L) α).rank ≤
      (mooreMatrix (AlgEquiv.galRingEndHom K L) β).rank := by
    refine rank_mooreMatrix_galRingEndHom_le_of_forall_mem_span α β fun i ↦ ?_
    let w : W := ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hw : α i = ∑ j : Fin r, bW.repr w j • β j := by
      have h1 := congrArg (W.subtype : W →ₗ[K] L) (bW.sum_repr w).symm
      rwa [map_sum] at h1
    rw [hw]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hβα : (mooreMatrix (AlgEquiv.galRingEndHom K L) β).rank ≤
      (mooreMatrix (AlgEquiv.galRingEndHom K L) α).rank :=
    rank_mooreMatrix_galRingEndHom_le_of_forall_mem_span β α fun j ↦ (bW j).property
  rw [le_antisymm hαβ hβα]
  have h_le : (mooreMatrix (AlgEquiv.galRingEndHom K L) β).rank ≤ r := by
    simpa [r] using Matrix.rank_le_card_width (mooreMatrix (AlgEquiv.galRingEndHom K L) β)
  rcases LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype with ⟨p, hp⟩
  let bL : Module.Basis (Fin (Module.finrank K L)) K L := Module.finBasis K L
  let P : Matrix (Fin (Module.finrank K L)) (Fin r) K := Matrix.of fun m j ↦ bL.repr (β j) m
  let Q : Matrix (Fin r) (Fin (Module.finrank K L)) K := Matrix.of fun j m ↦ bW.repr (p (bL m)) j
  have hQP : Q * P = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Q, P, Matrix.of_apply]
    let f : L →ₗ[K] K := (bW.coord j₁).comp p
    have hsum : ∑ m : Fin (Module.finrank K L), bW.repr (p (bL m)) j₁ * bL.repr (β j₂) m =
        f (∑ m : Fin (Module.finrank K L), bL.repr (β j₂) m • bL m) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [f, mul_comm]
    rw [hsum, bL.sum_repr]
    have hpβ : p (β j₂) = bW j₂ := by simpa [β] using LinearMap.congr_fun hp (bW j₂)
    change bW.repr (p (β j₂)) j₁ = _
    rw [hpβ, bW.repr_self, Finsupp.single_apply, Matrix.one_apply]
  have hMβ : mooreMatrix (AlgEquiv.galRingEndHom K L) β =
      mooreMatrix (AlgEquiv.galRingEndHom K L) bL * P.map (algebraMap K L) :=
    mooreMatrix_galRingEndHom_eq_mul_of_sum_smul K L β bL P fun j ↦ (bL.sum_repr (β j)).symm
  have hdual : (mooreMatrix (AlgEquiv.galRingEndHom K L) bL.traceDual).transpose *
      mooreMatrix (AlgEquiv.galRingEndHom K L) bL = 1 :=
    (isTraceDualPair_iff_transpose_mul_eq_one (AlgEquiv.galRingEndHom K L) bL.traceDual bL).mp
      (isTraceDualPair_galRingEndHom_traceDual K L bL).symm
  have hleft_inv :
      (Q.map (algebraMap K L) *
          (mooreMatrix (AlgEquiv.galRingEndHom K L) bL.traceDual).transpose) *
        mooreMatrix (AlgEquiv.galRingEndHom K L) β = 1 := by
    rw [hMβ, Matrix.mul_assoc, ← Matrix.mul_assoc (mooreMatrix _ _).transpose, hdual,
      Matrix.one_mul, ← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  have h_ge : r ≤ (mooreMatrix (AlgEquiv.galRingEndHom K L) β).rank := by
    have h1 := Matrix.rank_mul_le_right
      (Q.map (algebraMap K L) * (mooreMatrix (AlgEquiv.galRingEndHom K L) bL.traceDual).transpose)
      (mooreMatrix (AlgEquiv.galRingEndHom K L) β)
    rwa [hleft_inv, Matrix.rank_one, Fintype.card_fin] at h1
  exact le_antisymm h_le h_ge

end FiniteGalois

end Matrix

end DedekindAndGaloisRank
