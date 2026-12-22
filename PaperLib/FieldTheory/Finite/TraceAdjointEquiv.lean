/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.LinearSet.Basic

import PaperLib.LinearAlgebra.LinearSet.MinimumSize
import PaperLib.LinearAlgebra.LinearSet.TraceDuality
import Mathlib.FieldTheory.Finite.Trace

/-!
# Trace Adjoints, $\mathrm{\Gamma L}_2$-Equivalence, and Graph Stabilizers Over Finite Fields

For a field extension $E / F$ with $E$ finite, `Algebra.trace F E` identifies $E$ with
`Module.Dual F E` and defines the trace adjoint `f.traceAdjoint : E →ₗ[F] E` of every
$F$-linear endomorphism $f : E \to_F E$. All results in this module are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Trace self-duality and trace adjoints**: nondegeneracy and bijectivity of
   `Algebra.traceForm F E`, the canonical `F`-linear equivalence `FiniteField.traceDualEquiv`,
   the trace adjoint `LinearMap.traceAdjoint`, involutive anti-automorphism laws on
   `E →ₗ[F] E`, and the explicit Frobenius-monomial adjoint formula.
2. **Projective linear-set invariance**: equality of point weights
   $w_{G_{f^\top}}(P) = w_{G_f}(P)$ and projective $F$-linear sets $L_{G_{f^\top}} = L_{G_f}$
   in $\mathbb{P}_E(E \times E)$ via trace-symplectic orthogonality.
3. **Planar $\mathrm{\Gamma L}_2(E)$-equivalence and adjoint invariance**: the semilinear action
   `LinearMap.semilinearVecMap` of $\mathrm{GL}_2(E) \rtimes \mathrm{Aut}(E)$ on $E \times E$,
   `LinearMap.GammaLEquiv`, its pointwise functional-equation and prime-subfield Frobenius
   characterizations, and preservation of $\mathrm{\Gamma L}_2(E)$-equivalence under trace
   adjoints.
4. **Graph stabilizers, $\mathrm{\Gamma L}$-classes, and separations**: the $2 \times 2$ matrix
   graph stabilizer subring `LinearMap.graphStabilizer`, ring-isomorphism and cardinality
   invariance under `LinearMap.GammaLEquiv`, the $\mathrm{\Gamma L}$-class count
   `Projectivization.gammaLClass`, and explicit separations over `GaloisField 3 2` / `ZMod 3`.

## Main definitions

* `FiniteField.traceDualEquiv`: canonical $F$-linear isomorphism `E ≃ₗ[F] Module.Dual F E`
  induced by `Algebra.traceForm F E`.
* `LinearMap.traceAdjoint`: the trace adjoint $f^\top : E \to_F E$ of $f : E \to_F E$.
* `LinearMap.semilinearVecMap`: natural planar semilinear map $\Psi_{M, \tau} : E \times E \to
  E \times E$.
* `LinearMap.GammaLEquiv`: $\mathrm{\Gamma L}_2(E)$-equivalence of $F$-linear endomorphisms
  via $\Psi_{M, \tau}(G_f) = G_g$.
* `LinearMap.graphStabilizer`: the $2 \times 2$ matrix graph stabilizer subring of `f`.
* `LinearMap.GammaLEquiv.graphStabilizerRingEquiv`: induced ring isomorphism between graph
  stabilizers of $\mathrm{\Gamma L}_2(E)$-equivalent endomorphisms.
* `Projectivization.gammaLClass`: the $\mathrm{\Gamma L}$-class count of a subset
  $L \subseteq \mathbb{P}_E(E \times E)$.

## Main results

* `FiniteField.bijective_traceForm`, `LinearMap.trace_mul_traceAdjoint`,
  `LinearMap.eq_traceAdjoint_iff`: bijectivity of the trace pairing and uniqueness of
  `LinearMap.traceAdjoint`.
* `LinearMap.traceAdjoint_id`, `LinearMap.traceAdjoint_zero`, `LinearMap.traceAdjoint_add`,
  `LinearMap.traceAdjoint_neg`, `LinearMap.traceAdjoint_sub`, `LinearMap.traceAdjoint_smul`,
  `LinearMap.traceAdjoint_comp`, `LinearMap.traceAdjoint_traceAdjoint`: involutive $F$-linear
  anti-automorphism laws for `LinearMap.traceAdjoint`.
* `LinearMap.traceAdjoint_apply_of_forall_pow`, `LinearMap.traceAdjoint_monomial_pow`,
  `LinearMap.traceAdjoint_monomial_pow_of_le`: Frobenius-monomial adjoint formulas.
* `LinearMap.linearSetWeight_graph_traceAdjoint`, `LinearMap.linearSet_graph_traceAdjoint`:
  projective weight and linear-set invariance $L_{G_{f^\top}} = L_{G_f}$.
* `LinearMap.semilinearVecMap_comp`, `LinearMap.bijective_semilinearVecMap`,
  `LinearMap.equivalence_gammaLEquiv`, `LinearMap.gammaLEquiv_iff_forall`,
  `LinearMap.gammaLEquiv_iff_exists_pow_ringChar`, `LinearMap.GammaLEquiv.traceAdjoint`:
  composition/bijectivity of $\Psi_{M, \tau}$, equivalence laws, finite-field functional
  characterizations, and adjoint invariance under $\mathrm{\Gamma L}_2(E)$-equivalence.
* `LinearMap.GammaLEquiv.natCard_graphStabilizer_eq`,
  `Projectivization.two_le_gammaLClass_of_not_gammaLEquiv`,
  `Projectivization.two_le_gammaLClass_of_not_gammaLEquiv_traceAdjoint`: stabilizer cardinality
  invariance and lower bounds on $\mathrm{\Gamma L}$-class counts.
* `LinearMap.traceAdjoint_frobenius_galoisField_three_two`,
  `LinearMap.zero_gammaLEquiv_id_galoisField_three_two`,
  `LinearMap.not_frobenius_gammaLEquiv_id_galoisField_three_two`: separations over
  `GaloisField 3 2` / `ZMod 3`.

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer New York, NY, 2002,
  Ch. V–VI, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Ch. 2.
* O. Polverino, *Linear sets in finite projective spaces*, Discrete Math. **310** (2010),
  3096–3107.
* J. Sheekey, *A new family of linear maximum rank distance codes*, Adv. Math. Commun. **10**
  (2016), 475–488.
* Valentino Smaldore, Corrado Zanella, Ferdinando Zullo, *New scattered linearized
  quadrinomials*, arXiv:2402.14742 (2026) (source licensed under CC BY 4.0).

## Tags

finite field, field trace, trace adjoint, linear set, semilinear equivalence, graph stabilizer
-/

public section

open scoped LinearAlgebra.Projectivization

namespace LinearMap

section SeparableTraceAdjoint

variable (F E : Type*) [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- In any finite separable extension of fields `E / F`, `Algebra.traceForm F E` is
bijective. -/
theorem bijective_traceForm_of_isSeparable : Function.Bijective (Algebra.traceForm F E) := by
  have hinj : Function.Injective (Algebra.traceForm F E) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact (traceForm_nondegenerate F E).1 x fun y ↦ by rw [hx, LinearMap.zero_apply]
  have hdim : Module.finrank F E = Module.finrank F (Module.Dual F E) :=
    (Module.finrank_linearMap_self F F E).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Canonical $F$-linear isomorphism `E ≃ₗ[F] Module.Dual F E` induced by the trace pairing
over any finite separable field extension `E / F`. -/
@[expose] noncomputable def traceDualEquivOfSeparable : E ≃ₗ[F] Module.Dual F E :=
  LinearEquiv.ofBijective (Algebra.traceForm F E) (bijective_traceForm_of_isSeparable F E)

/-- Definitional characterization of `LinearMap.traceDualEquivOfSeparable`. -/
theorem traceDualEquivOfSeparable_def : traceDualEquivOfSeparable F E =
    LinearEquiv.ofBijective (Algebra.traceForm F E)
      (bijective_traceForm_of_isSeparable F E) := by rfl

/-- Pointwise evaluation of `LinearMap.traceDualEquivOfSeparable F E`. -/
@[simp, grind =] theorem traceDualEquivOfSeparable_apply (x y : E) :
    traceDualEquivOfSeparable F E x y = Algebra.trace F E (x * y) := by rfl

variable {F E}

/-- The **trace adjoint** $f^\top : E \to_F E$ of an $F$-linear endomorphism $f : E \to_F E$
over any finite separable field extension `E / F`. -/
@[expose] noncomputable def traceAdjointOfSeparable (f : E →ₗ[F] E) : E →ₗ[F] E :=
  (traceDualEquivOfSeparable F E).symm.toLinearMap.comp
    (f.dualMap.comp (traceDualEquivOfSeparable F E).toLinearMap)

/-- Definitional unfolding of `LinearMap.traceAdjointOfSeparable`. -/
theorem traceAdjointOfSeparable_def (f : E →ₗ[F] E) : traceAdjointOfSeparable f =
    (traceDualEquivOfSeparable F E).symm.toLinearMap.comp
      (f.dualMap.comp (traceDualEquivOfSeparable F E).toLinearMap) := by rfl

/-- Defining trace-adjunction identity
`Algebra.trace F E (x * traceAdjointOfSeparable f y) = Algebra.trace F E (f x * y)`. -/
@[simp, grind =] theorem trace_mul_traceAdjointOfSeparable (f : E →ₗ[F] E) (x y : E) :
    Algebra.trace F E (x * traceAdjointOfSeparable f y) = Algebra.trace F E (f x * y) := by
  have h : traceDualEquivOfSeparable F E (traceAdjointOfSeparable f y) x =
      (f.dualMap (traceDualEquivOfSeparable F E y)) x := by
    rw [traceAdjointOfSeparable_def, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rwa [traceDualEquivOfSeparable_apply, mul_comm, LinearMap.dualMap_apply,
    traceDualEquivOfSeparable_apply, mul_comm y] at h

/-- Uniqueness characterization of `LinearMap.traceAdjointOfSeparable`. -/
theorem eq_traceAdjointOfSeparable_iff {f g : E →ₗ[F] E} :
    g = traceAdjointOfSeparable f ↔
      ∀ x y : E, Algebra.trace F E (x * g y) = Algebra.trace F E (f x * y) := by
  refine ⟨fun h x y ↦ h ▸ trace_mul_traceAdjointOfSeparable f x y, fun h ↦ ext fun y ↦ ?_⟩
  apply (traceDualEquivOfSeparable F E).injective
  ext x
  rw [traceDualEquivOfSeparable_apply, traceDualEquivOfSeparable_apply, mul_comm (g y), h x y,
    ← trace_mul_traceAdjointOfSeparable, mul_comm]

/-- The trace adjoint of the identity endomorphism is the identity. -/
@[simp] theorem traceAdjointOfSeparable_id :
    traceAdjointOfSeparable (LinearMap.id : E →ₗ[F] E) = LinearMap.id :=
  (eq_traceAdjointOfSeparable_iff.mpr fun _ _ ↦ rfl).symm

/-- The trace adjoint of the zero endomorphism is zero. -/
@[simp] theorem traceAdjointOfSeparable_zero :
    traceAdjointOfSeparable (0 : E →ₗ[F] E) = 0 :=
  (eq_traceAdjointOfSeparable_iff.mpr fun _ _ ↦ by simp).symm

/-- The trace adjoint is additive. -/
@[simp] theorem traceAdjointOfSeparable_add (f g : E →ₗ[F] E) :
    traceAdjointOfSeparable (f + g) =
      traceAdjointOfSeparable f + traceAdjointOfSeparable g :=
  (eq_traceAdjointOfSeparable_iff.mpr fun x y ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, mul_add, add_mul, map_add, map_add,
      trace_mul_traceAdjointOfSeparable, trace_mul_traceAdjointOfSeparable]).symm

/-- The trace adjoint commutes with negation. -/
@[simp] theorem traceAdjointOfSeparable_neg (f : E →ₗ[F] E) :
    traceAdjointOfSeparable (-f) = -traceAdjointOfSeparable f :=
  (eq_traceAdjointOfSeparable_iff.mpr fun x y ↦ by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, mul_neg, neg_mul, map_neg, map_neg,
      trace_mul_traceAdjointOfSeparable]).symm

/-- The trace adjoint commutes with subtraction. -/
@[simp] theorem traceAdjointOfSeparable_sub (f g : E →ₗ[F] E) :
    traceAdjointOfSeparable (f - g) =
      traceAdjointOfSeparable f - traceAdjointOfSeparable g := by
  rw [sub_eq_add_neg, traceAdjointOfSeparable_add, traceAdjointOfSeparable_neg,
    ← sub_eq_add_neg]

/-- The trace adjoint commutes with $F$-scalar multiplication. -/
@[simp] theorem traceAdjointOfSeparable_smul (c : F) (f : E →ₗ[F] E) :
    traceAdjointOfSeparable (c • f) = c • traceAdjointOfSeparable f :=
  (eq_traceAdjointOfSeparable_iff.mpr fun x y ↦ by
    rw [LinearMap.smul_apply, mul_smul_comm, map_smul, trace_mul_traceAdjointOfSeparable,
      ← map_smul, LinearMap.smul_apply, smul_mul_assoc]).symm

/-- The trace adjoint reverses composition. -/
@[simp] theorem traceAdjointOfSeparable_comp (f g : E →ₗ[F] E) :
    traceAdjointOfSeparable (f.comp g) =
      (traceAdjointOfSeparable g).comp (traceAdjointOfSeparable f) :=
  (eq_traceAdjointOfSeparable_iff.mpr fun x y ↦ by
    rw [comp_apply, comp_apply, trace_mul_traceAdjointOfSeparable,
      trace_mul_traceAdjointOfSeparable]).symm

/-- The trace adjoint is an involution. -/
@[simp] theorem traceAdjointOfSeparable_traceAdjointOfSeparable (f : E →ₗ[F] E) :
    traceAdjointOfSeparable (traceAdjointOfSeparable f) = f :=
  (eq_traceAdjointOfSeparable_iff.mpr fun x y ↦ by
    rw [mul_comm (traceAdjointOfSeparable f x), trace_mul_traceAdjointOfSeparable,
      mul_comm]).symm

end SeparableTraceAdjoint

end LinearMap

namespace FiniteField

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]

/-- In any extension of fields `E / F` with `E` finite, `Algebra.traceForm F E` is bijective. -/
theorem bijective_traceForm : Function.Bijective (Algebra.traceForm F E) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  exact LinearMap.bijective_traceForm_of_isSeparable F E

/-- Canonical $F$-linear isomorphism `E ≃ₗ[F] Module.Dual F E` induced by the trace pairing. -/
@[expose] noncomputable def traceDualEquiv : E ≃ₗ[F] Module.Dual F E :=
  LinearEquiv.ofBijective (Algebra.traceForm F E) (bijective_traceForm F E)

/-- Definitional characterization of `FiniteField.traceDualEquiv`. -/
theorem traceDualEquiv_def : traceDualEquiv F E =
    LinearEquiv.ofBijective (Algebra.traceForm F E) (bijective_traceForm F E) := by rfl

/-- Pointwise evaluation of `FiniteField.traceDualEquiv F E`. -/
@[simp, grind =] theorem traceDualEquiv_apply (x y : E) :
    traceDualEquiv F E x y = Algebra.trace F E (x * y) := by rfl

end FiniteField

namespace LinearMap

section TraceAdjoint

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- The **trace adjoint** $f^\top : E \to_F E$ of an $F$-linear endomorphism $f : E \to_F E$. -/
@[expose] noncomputable def traceAdjoint (f : E →ₗ[F] E) : E →ₗ[F] E :=
  (FiniteField.traceDualEquiv F E).symm.toLinearMap.comp
    (f.dualMap.comp (FiniteField.traceDualEquiv F E).toLinearMap)

/-- Definitional unfolding of `LinearMap.traceAdjoint`. -/
theorem traceAdjoint_def (f : E →ₗ[F] E) : f.traceAdjoint =
    (FiniteField.traceDualEquiv F E).symm.toLinearMap.comp
      (f.dualMap.comp (FiniteField.traceDualEquiv F E).toLinearMap) := by rfl

/-- Defining trace-adjunction identity `Algebra.trace F E (x * f.traceAdjoint y) =
Algebra.trace F E (f x * y)`. -/
@[simp, grind =] theorem trace_mul_traceAdjoint (f : E →ₗ[F] E) (x y : E) :
    Algebra.trace F E (x * f.traceAdjoint y) = Algebra.trace F E (f x * y) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  exact trace_mul_traceAdjointOfSeparable f x y

/-- Uniqueness characterization of `LinearMap.traceAdjoint`. -/
theorem eq_traceAdjoint_iff {f g : E →ₗ[F] E} :
    g = f.traceAdjoint ↔
      ∀ x y : E, Algebra.trace F E (x * g y) = Algebra.trace F E (f x * y) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  exact eq_traceAdjointOfSeparable_iff

/-- The trace adjoint of the identity endomorphism is the identity. -/
@[simp] theorem traceAdjoint_id : (LinearMap.id : E →ₗ[F] E).traceAdjoint = LinearMap.id :=
  (eq_traceAdjoint_iff.mpr fun _ _ ↦ rfl).symm

/-- The trace adjoint of the zero endomorphism is zero. -/
@[simp] theorem traceAdjoint_zero : (0 : E →ₗ[F] E).traceAdjoint = 0 :=
  (eq_traceAdjoint_iff.mpr fun _ _ ↦ by simp).symm

/-- The trace adjoint is additive: `(f + g).traceAdjoint = f.traceAdjoint + g.traceAdjoint`. -/
@[simp] theorem traceAdjoint_add (f g : E →ₗ[F] E) :
    (f + g).traceAdjoint = f.traceAdjoint + g.traceAdjoint := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  exact traceAdjointOfSeparable_add f g

/-- The trace adjoint commutes with negation: `(-f).traceAdjoint = -f.traceAdjoint`. -/
@[simp] theorem traceAdjoint_neg (f : E →ₗ[F] E) : (-f).traceAdjoint = -f.traceAdjoint := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  exact traceAdjointOfSeparable_neg f

/-- The trace adjoint commutes with subtraction:
`(f - g).traceAdjoint = f.traceAdjoint - g.traceAdjoint`. -/
@[simp] theorem traceAdjoint_sub (f g : E →ₗ[F] E) :
    (f - g).traceAdjoint = f.traceAdjoint - g.traceAdjoint := by
  rw [sub_eq_add_neg, traceAdjoint_add, traceAdjoint_neg, ← sub_eq_add_neg]

/-- The trace adjoint commutes with $F$-scalar multiplication. -/
@[simp] theorem traceAdjoint_smul (c : F) (f : E →ₗ[F] E) :
    (c • f).traceAdjoint = c • f.traceAdjoint := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  exact traceAdjointOfSeparable_smul c f

/-- The trace adjoint reverses composition:
`(f.comp g).traceAdjoint = g.traceAdjoint.comp f.traceAdjoint`. -/
@[simp] theorem traceAdjoint_comp (f g : E →ₗ[F] E) :
    (f.comp g).traceAdjoint = g.traceAdjoint.comp f.traceAdjoint := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  exact traceAdjointOfSeparable_comp f g

/-- The trace adjoint is an involution: `f.traceAdjoint.traceAdjoint = f`. -/
@[simp] theorem traceAdjoint_traceAdjoint (f : E →ₗ[F] E) :
    f.traceAdjoint.traceAdjoint = f := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  exact traceAdjointOfSeparable_traceAdjointOfSeparable f

private lemma pow_natCard_pow_finrank_mul (x : E) (m : ℕ) :
    x ^ (Nat.card F ^ (Module.finrank F E * m)) = x := by
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : x ^ (Nat.card F ^ Module.finrank F E) = x := by
    rw [← Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hcard]

private lemma trace_pow_natCard_pow (z : E) (k : ℕ) :
    Algebra.trace F E (z ^ (Nat.card F ^ k)) = Algebra.trace F E z := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let ψ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ k
  have hψ : ∀ w : E, ψ w = w ^ (Nat.card F ^ k) := fun w ↦ by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card]
  apply (algebraMap F E).injective
  rw [← hψ, ← AlgEquiv.commutes ψ (Algebra.trace F E z), FiniteField.algebraMap_trace_eq_sum_pow,
    FiniteField.algebraMap_trace_eq_sum_pow, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_pow, hψ]

/-- Pointwise evaluation of `f.traceAdjoint` on `x ↦ a * x ^ (Nat.card F ^ i)`. -/
theorem traceAdjoint_apply_of_forall_pow {f : E →ₗ[F] E} (a : E) (i : ℕ)
    (hf : ∀ x : E, f x = a * x ^ (Nat.card F ^ i)) (y : E) :
    f.traceAdjoint y = a ^ (Nat.card F ^ (Module.finrank F E - i % Module.finrank F E)) *
      y ^ (Nat.card F ^ (Module.finrank F E - i % Module.finrank F E)) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  set n := Module.finrank F E
  set k := n - i % n
  let g : E →ₗ[F] E := (LinearMap.mulLeft F (a ^ (Nat.card F ^ k))).comp
    ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ k).toLinearMap)
  have hg_app : ∀ w : E, g w = a ^ (Nat.card F ^ k) * w ^ (Nat.card F ^ k) := fun w ↦ by
    change a ^ (Nat.card F ^ k) *
      ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ k : E ≃ₐ[F] E) w) = _
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card]
  have hg_eq : g = f.traceAdjoint := eq_traceAdjoint_iff.mpr fun x w ↦ by
    rw [hg_app, hf, ← trace_pow_natCard_pow (a * x ^ (Nat.card F ^ i) * w) k]
    congr 1
    have hmod_lt : i % n < n := Nat.mod_lt i Module.finrank_pos
    have hx_red : x ^ (Nat.card F ^ i) = x ^ (Nat.card F ^ (i % n)) := by
      conv_lhs => rw [← Nat.div_add_mod i n, pow_add, pow_mul, pow_natCard_pow_finrank_mul]
    have hx_inv : (x ^ (Nat.card F ^ (i % n))) ^ (Nat.card F ^ k) = x := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hmod_lt.le, ← mul_one n,
        pow_natCard_pow_finrank_mul]
    rw [hx_red, mul_pow, mul_pow, hx_inv]
    ring
  rw [← hg_eq, hg_app]

/-- **Frobenius-monomial adjoint formula**. -/
theorem traceAdjoint_monomial_pow {f g : E →ₗ[F] E} (a : E) (i : ℕ)
    (hf : ∀ x : E, f x = a * x ^ (Nat.card F ^ i))
    (hg : ∀ x : E, g x = a ^ (Nat.card F ^ (Module.finrank F E - i % Module.finrank F E)) *
      x ^ (Nat.card F ^ (Module.finrank F E - i % Module.finrank F E))) :
    f.traceAdjoint = g := by
  ext y
  rw [traceAdjoint_apply_of_forall_pow a i hf, hg]

/-- **Frobenius-monomial adjoint formula (`i ≤ Module.finrank F E`)**. -/
theorem traceAdjoint_monomial_pow_of_le {f g : E →ₗ[F] E} (a : E) {i : ℕ}
    (hi : i ≤ Module.finrank F E) (hf : ∀ x : E, f x = a * x ^ (Nat.card F ^ i))
    (hg : ∀ x : E, g x = a ^ (Nat.card F ^ (Module.finrank F E - i)) *
      x ^ (Nat.card F ^ (Module.finrank F E - i))) : f.traceAdjoint = g := by
  ext y
  rw [traceAdjoint_apply_of_forall_pow a i hf, hg]
  rcases hi.lt_or_eq with hlt | rfl
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [Nat.mod_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, pow_one,
      ← mul_one (Module.finrank F E), pow_natCard_pow_finrank_mul, pow_natCard_pow_finrank_mul]

private def symplecticPair (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun u v ↦ u.1 * v.2 - u.2 * v.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private lemma symplecticPair_apply {K : Type*} [CommRing K] (u v : K × K) :
    symplecticPair K u v = u.1 * v.2 - u.2 * v.1 :=
  rfl

private lemma isAlt_symplecticPair {K : Type*} [CommRing K] : (symplecticPair K).IsAlt :=
  fun _ ↦ by dsimp only [symplecticPair, mk₂_apply]; ring

private lemma nondegenerate_symplecticPair {K : Type*} [Field K] :
    (symplecticPair K).Nondegenerate :=
  ⟨fun u hu ↦ Prod.ext (by simpa [symplecticPair_apply] using hu (0, 1))
      (by simpa [symplecticPair_apply] using hu (1, 0)),
    fun v hv ↦ Prod.ext (by simpa [symplecticPair_apply] using hv (0, 1))
      (by simpa [symplecticPair_apply] using hv (1, 0))⟩

private lemma orthogonalBilin_graph_eq_graph_traceAdjoint (f : E →ₗ[F] E) :
    (LinearMap.graph f).orthogonalBilin
        (traceComposeSesqForm F (ρF := RingHom.id F) (symplecticPair E) (fun _ ↦ rfl)) =
      LinearMap.graph f.traceAdjoint := by
  ext ⟨x₂, y₂⟩
  simp only [Submodule.mem_orthogonalBilin, mem_graph_iff, traceComposeSesqForm_apply,
    symplecticPair_apply]
  refine ⟨fun h ↦ ?_, fun h ⟨x₁, y₁⟩ hu ↦ ?_⟩
  · have hdiff : FiniteField.traceDualEquiv F E (y₂ - f.traceAdjoint x₂) = 0 := by
      ext x₁
      rw [FiniteField.traceDualEquiv_apply, LinearMap.zero_apply, mul_comm, mul_sub,
        map_sub, trace_mul_traceAdjoint, ← map_sub]
      exact h (x₁, f x₁) rfl
    exact sub_eq_zero.mp ((map_eq_zero_iff _ (FiniteField.traceDualEquiv F E).injective).mp hdiff)
  · dsimp only at hu ⊢
    rw [hu, h, map_sub, trace_mul_traceAdjoint, sub_self]

/-- **Point-weight invariance of the trace adjoint** on $\mathbb{P}_E(E \times E)$. -/
theorem linearSetWeight_graph_traceAdjoint (f : E →ₗ[F] E) (P : ℙ E (E × E)) :
    Projectivization.linearSetWeight E (LinearMap.graph f.traceAdjoint) P =
      Projectivization.linearSetWeight E (LinearMap.graph f) P := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have htr : Algebra.trace F E ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
    rw [h0, LinearMap.zero_apply] at hz
    exact zero_ne_one hz
  have hR_dim : Module.finrank E P.submodule = 1 := by
    induction P using Projectivization.ind with | h w hw =>
    rw [Projectivization.submodule_mk]
    exact finrank_span_singleton hw
  have hV_dim : Module.finrank E (E × E) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hR_orth : P.submodule.orthogonalBilin (symplecticPair E) = P.submodule := by
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · induction P using Projectivization.ind with | h w hw =>
      rw [Projectivization.submodule_mk]
      intro v hv u hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smulₛₗ₂, map_smul, isAlt_symplecticPair w, smul_zero, smul_zero]
    · have := finrank_orthogonalBilin_add_finrank_eq Function.surjective_id
        nondegenerate_symplecticPair P.submodule
      omega
  have hpolv := finrank_inf_orthogonalBilin_traceComposeSesqForm_add (F := F)
    (ρF := RingHom.id F) (B := symplecticPair E) (fun _ ↦ rfl) htr Function.surjective_id
    Function.surjective_id nondegenerate_symplecticPair P.submodule (LinearMap.graph f)
  rw [orthogonalBilin_graph_eq_graph_traceAdjoint, hR_orth,
    Projectivization.finrank_linearMap_graph, hR_dim, hV_dim, inf_comm,
    inf_comm (LinearMap.graph f)] at hpolv
  rw [Projectivization.linearSetWeight_def, Projectivization.linearSetWeight_def]
  omega

/-- **Projective linear-set invariance of the trace adjoint** in $\mathbb{P}_E(E \times E)$. -/
theorem linearSet_graph_traceAdjoint (f : E →ₗ[F] E) :
    Projectivization.linearSet E (LinearMap.graph f.traceAdjoint) =
      Projectivization.linearSet E (LinearMap.graph f) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Module.Finite F (LinearMap.graph f) := Module.Finite.of_finite
  have _ : Module.Finite F (LinearMap.graph f.traceAdjoint) := Module.Finite.of_finite
  ext P
  rw [← Projectivization.linearSetWeight_pos_iff_mem_linearSet,
    ← Projectivization.linearSetWeight_pos_iff_mem_linearSet, linearSetWeight_graph_traceAdjoint]

end TraceAdjoint

section SemilinearVecMap

variable {E : Type*} [Semiring E]

private lemma matrix_map_apply_symm (A : Matrix (Fin 2) (Fin 2) E) (τ : RingAut E) :
    (A.map τ.symm).map τ = A := by
  ext i j
  exact τ.apply_symm_apply (A i j)

/-- Natural planar semilinear map $\Psi_{M, \tau} : E \times E \to E \times E$. -/
@[expose] def semilinearVecMap (M : Matrix (Fin 2) (Fin 2) E) (τ : RingAut E)
    (p : E × E) : E × E :=
  (M 0 0 * τ p.1 + M 0 1 * τ p.2, M 1 0 * τ p.1 + M 1 1 * τ p.2)

/-- Definitional unfolding of `LinearMap.semilinearVecMap`. -/
theorem semilinearVecMap_def (M : Matrix (Fin 2) (Fin 2) E) (τ : RingAut E) (p : E × E) :
    semilinearVecMap M τ p = (M 0 0 * τ p.1 + M 0 1 * τ p.2, M 1 0 * τ p.1 + M 1 1 * τ p.2) := by
  rfl

/-- First coordinate of `LinearMap.semilinearVecMap M τ p`. -/
@[simp, grind =] theorem semilinearVecMap_fst (M : Matrix (Fin 2) (Fin 2) E) (τ : RingAut E)
    (p : E × E) : (semilinearVecMap M τ p).1 = M 0 0 * τ p.1 + M 0 1 * τ p.2 := by rfl

/-- Second coordinate of `LinearMap.semilinearVecMap M τ p`. -/
@[simp, grind =] theorem semilinearVecMap_snd (M : Matrix (Fin 2) (Fin 2) E) (τ : RingAut E)
    (p : E × E) : (semilinearVecMap M τ p).2 = M 1 0 * τ p.1 + M 1 1 * τ p.2 := by rfl

/-- `LinearMap.semilinearVecMap M τ` sends `0` to `0`. -/
@[simp] theorem semilinearVecMap_zero (M : Matrix (Fin 2) (Fin 2) E) (τ : RingAut E) :
    semilinearVecMap M τ 0 = 0 := by ext <;> simp

/-- `LinearMap.semilinearVecMap M τ` is additive on `E × E`. -/
theorem semilinearVecMap_add (M : Matrix (Fin 2) (Fin 2) E) (τ : RingAut E) (p q : E × E) :
    semilinearVecMap M τ (p + q) = semilinearVecMap M τ p + semilinearVecMap M τ q := by
  ext <;> simp [map_add, mul_add, add_add_add_comm]

/-- `LinearMap.semilinearVecMap` of the identity matrix and identity automorphism is the
identity map on `E × E`. -/
@[simp] theorem semilinearVecMap_one_one (p : E × E) :
    semilinearVecMap (1 : Matrix (Fin 2) (Fin 2) E) (1 : RingAut E) p = p := by ext <;> simp

/-- Semidirect composition law for `LinearMap.semilinearVecMap`. -/
theorem semilinearVecMap_comp (M₁ M₂ : Matrix (Fin 2) (Fin 2) E) (τ₁ τ₂ : RingAut E)
    (p : E × E) :
    semilinearVecMap M₁ τ₁ (semilinearVecMap M₂ τ₂ p) =
      semilinearVecMap (M₁ * M₂.map τ₁) (τ₁ * τ₂) p := by
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, mul_add, add_mul, mul_assoc,
    add_add_add_comm]

private lemma semilinearVecMap_inv_left (M : Matrix.GeneralLinearGroup (Fin 2) E)
    (τ : RingAut E) (p : E × E) :
    semilinearVecMap ((M⁻¹).val.map τ.symm) τ⁻¹ (semilinearVecMap M.val τ p) = p := by
  rw [semilinearVecMap_comp, inv_mul_cancel]
  have hmat : (M⁻¹).val.map τ.symm * M.val.map ⇑(τ⁻¹ : RingAut E) = 1 := by
    change (M⁻¹).val.map τ.symm * M.val.map τ.symm = 1
    ext i j
    have hij := congrFun (congrFun (Units.inv_mul M) i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at hij ⊢
    rw [← map_mul, ← map_mul, ← map_add, hij]
    rcases eq_or_ne i j with rfl | hne <;> simp [*]
  rw [hmat, semilinearVecMap_one_one]

private lemma semilinearVecMap_inv_right (M : Matrix.GeneralLinearGroup (Fin 2) E)
    (τ : RingAut E) (p : E × E) :
    semilinearVecMap M.val τ (semilinearVecMap ((M⁻¹).val.map τ.symm) τ⁻¹ p) = p := by
  rw [semilinearVecMap_comp, mul_inv_cancel, matrix_map_apply_symm, Units.mul_inv,
    semilinearVecMap_one_one]

/-- For `M : Matrix.GeneralLinearGroup (Fin 2) E`, `semilinearVecMap M.1 τ` is bijective. -/
theorem bijective_semilinearVecMap (M : Matrix.GeneralLinearGroup (Fin 2) E) (τ : RingAut E) :
    Function.Bijective (semilinearVecMap (M : Matrix (Fin 2) (Fin 2) E) τ) :=
  Function.bijective_iff_has_inverse.mpr ⟨semilinearVecMap ((M⁻¹).val.map τ.symm) τ⁻¹,
    semilinearVecMap_inv_left M τ, semilinearVecMap_inv_right M τ⟩

end SemilinearVecMap

section GammaLEquiv

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Two $F$-linear endomorphisms `f, g : E →ₗ[F] E` are **$\mathrm{\Gamma L}_2(E)$-equivalent** if
some `(M, τ)` in $\mathrm{GL}_2(E) \rtimes \mathrm{Aut}(E)$ maps `graph f` onto `graph g`. -/
@[expose] def GammaLEquiv (f g : E →ₗ[F] E) : Prop :=
  ∃ (M : Matrix.GeneralLinearGroup (Fin 2) E) (τ : RingAut E),
    semilinearVecMap (M : Matrix (Fin 2) (Fin 2) E) τ '' (LinearMap.graph f : Set (E × E)) =
      (LinearMap.graph g : Set (E × E))

/-- Definitional unfolding of `LinearMap.GammaLEquiv`. -/
theorem gammaLEquiv_def (f g : E →ₗ[F] E) : f.GammaLEquiv g =
    ∃ (M : Matrix.GeneralLinearGroup (Fin 2) E) (τ : RingAut E),
      semilinearVecMap (M : Matrix (Fin 2) (Fin 2) E) τ '' (LinearMap.graph f : Set (E × E)) =
        (LinearMap.graph g : Set (E × E)) := by rfl

/-- `LinearMap.GammaLEquiv` is reflexive. -/
theorem GammaLEquiv.refl (f : E →ₗ[F] E) : f.GammaLEquiv f := ⟨1, 1, by ext p; simp⟩

/-- `LinearMap.GammaLEquiv` is symmetric. -/
theorem GammaLEquiv.symm {f g : E →ₗ[F] E} (h : f.GammaLEquiv g) : g.GammaLEquiv f := by
  obtain ⟨M, τ, hfg⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.map τ.symm.toRingHom M⁻¹, τ⁻¹, ?_⟩
  rw [← hfg, ← Set.image_comp]
  change (semilinearVecMap ((M⁻¹).val.map τ.symm) τ⁻¹ ∘ semilinearVecMap M.val τ) '' _ = _
  rw [show semilinearVecMap ((M⁻¹).val.map τ.symm) τ⁻¹ ∘ semilinearVecMap M.val τ = fun p ↦ p
    from funext (semilinearVecMap_inv_left M τ), Set.image_id']

/-- `LinearMap.GammaLEquiv` is transitive. -/
theorem GammaLEquiv.trans {f g k : E →ₗ[F] E} (hfg : f.GammaLEquiv g) (hgk : g.GammaLEquiv k) :
    f.GammaLEquiv k := by
  obtain ⟨M₁, τ₁, h₁⟩ := hfg
  obtain ⟨M₂, τ₂, h₂⟩ := hgk
  refine ⟨M₂ * Matrix.GeneralLinearGroup.map τ₂.toRingHom M₁, τ₂ * τ₁, ?_⟩
  rw [← h₂, ← h₁, ← Set.image_comp]
  congr 1
  exact funext fun p ↦ (semilinearVecMap_comp M₂.val M₁.val τ₂ τ₁ p).symm

/-- `LinearMap.GammaLEquiv` is an equivalence relation on `E →ₗ[F] E`. -/
theorem equivalence_gammaLEquiv : Equivalence (GammaLEquiv (F := F) (E := E)) :=
  ⟨GammaLEquiv.refl, GammaLEquiv.symm, GammaLEquiv.trans⟩

private lemma ncard_graph_eq_natCard (f : E →ₗ[F] E) :
    (LinearMap.graph f : Set (E × E)).ncard = Nat.card E := by
  have hrange : (LinearMap.graph f : Set (E × E)) = Set.range (fun x : E ↦ (x, f x)) := by
    ext ⟨x, y⟩
    simp [mem_graph_iff, eq_comm]
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    Set.ncard_univ]

/-- **Pointwise functional equation for $\mathrm{\Gamma L}_2(E)$-equivalence** over finite `E`. -/
theorem gammaLEquiv_iff_forall [Finite E] {f g : E →ₗ[F] E} :
    f.GammaLEquiv g ↔ ∃ (M : Matrix.GeneralLinearGroup (Fin 2) E) (τ : RingAut E),
      ∀ x : E, g (M.val 0 0 * τ x + M.val 0 1 * τ (f x)) =
          M.val 1 0 * τ x + M.val 1 1 * τ (f x) := by
  refine ⟨fun ⟨M, τ, hfg⟩ ↦ ⟨M, τ, fun x ↦ ?_⟩, fun ⟨M, τ, hforall⟩ ↦ ⟨M, τ, ?_⟩⟩
  · have hx : semilinearVecMap M.val τ (x, f x) ∈ (LinearMap.graph g : Set (E × E)) :=
      hfg ▸ ⟨(x, f x), (mem_graph_iff f _).mpr rfl, rfl⟩
    exact ((mem_graph_iff g _).mp hx).symm
  · have hsub : semilinearVecMap M.val τ '' (LinearMap.graph f : Set (E × E)) ⊆
        (LinearMap.graph g : Set (E × E)) := by
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      rw [SetLike.mem_coe, mem_graph_iff] at hxy ⊢
      dsimp only at hxy ⊢
      rw [hxy]
      exact (hforall x).symm
    have hcard : (LinearMap.graph g : Set (E × E)).ncard ≤
        (semilinearVecMap M.val τ '' (LinearMap.graph f : Set (E × E))).ncard := by
      rw [Set.ncard_image_of_injective _ (bijective_semilinearVecMap M τ).injective,
        ncard_graph_eq_natCard, ncard_graph_eq_natCard]
    exact Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)

/-- **Prime-characteristic Frobenius characterization of $\mathrm{\Gamma L}_2(E)$-equivalence**. -/
theorem gammaLEquiv_iff_exists_pow_ringChar [Finite E] {f g : E →ₗ[F] E} :
    f.GammaLEquiv g ↔ ∃ (M : Matrix.GeneralLinearGroup (Fin 2) E) (k : ℕ), ∀ x : E,
      g (M.val 0 0 * x ^ (ringChar E ^ k) + M.val 0 1 * (f x) ^ (ringChar E ^ k)) =
        M.val 1 0 * x ^ (ringChar E ^ k) + M.val 1 1 * (f x) ^ (ringChar E ^ k) := by
  set p := ringChar E
  have _ : CharP E p := ringChar.charP E
  have _ : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  let _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional (ZMod p) E := Module.Finite.of_finite
  rw [gammaLEquiv_iff_forall]
  refine ⟨fun ⟨M, τ, h⟩ ↦ ?_, fun ⟨M, k, h⟩ ↦ ?_⟩
  · let τ' : E ≃ₐ[ZMod p] E := AlgEquiv.ofCommutes τ fun c ↦ RingHom.congr_fun
      (RingHom.ext_zmod (τ.toRingHom.comp (algebraMap (ZMod p) E)) (algebraMap (ZMod p) E)) c
    obtain ⟨k, hk⟩ :=
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (K := ZMod p) (L := E)).surjective τ'
    have hpow : ∀ z : E, τ z = z ^ (p ^ k.val) := fun z ↦ by
      have hz := AlgEquiv.congr_fun hk.symm z
      rwa [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at hz
    exact ⟨M, k.val, fun x ↦ by simpa only [hpow] using h x⟩
  · let σ : RingAut E := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E ^ k).toRingEquiv
    have hσ : ∀ z : E, σ z = z ^ (p ^ k) := fun z ↦ by
      change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E ^ k : E ≃ₐ[ZMod p] E) z) = _
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
    exact ⟨M, σ, fun x ↦ by simpa only [hσ] using h x⟩

private lemma ringAut_algebraMap_trace [Finite E] (τ : RingAut E) (z : E) :
    τ (algebraMap F E (Algebra.trace F E z)) = algebraMap F E (Algebra.trace F E (τ z)) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_pow τ z _

/-- **Adjoint preservation under $\mathrm{\Gamma L}_2(E)$-equivalence** over finite `E`. -/
theorem GammaLEquiv.traceAdjoint [Finite E] {f g : E →ₗ[F] E} (h : f.GammaLEquiv g) :
    f.traceAdjoint.GammaLEquiv g.traceAdjoint := by
  obtain ⟨M, τ, hfg⟩ := h
  have hd : M.val.det ≠ 0 := Units.ne_zero (Matrix.GeneralLinearGroup.det M)
  have hN_det : ((M.val.det)⁻¹ • M.val).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, sq, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    exact inv_ne_zero hd
  let N : Matrix.GeneralLinearGroup (Fin 2) E :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero ((M.val.det)⁻¹ • M.val) hN_det
  have hN_coe : (N : Matrix (Fin 2) (Fin 2) E) = (M.val.det)⁻¹ • M.val := rfl
  rw [gammaLEquiv_iff_forall]
  refine ⟨N, τ, fun x₂ ↦ ?_⟩
  set v' := semilinearVecMap N.val τ (x₂, f.traceAdjoint x₂)
  suffices hv' : v' ∈ LinearMap.graph g.traceAdjoint from ((mem_graph_iff _ v').mp hv').symm
  rw [← orthogonalBilin_graph_eq_graph_traceAdjoint g, Submodule.mem_orthogonalBilin]
  intro u hu
  obtain ⟨⟨x₁, y₁⟩, hx₁, rfl⟩ : u ∈ semilinearVecMap M.val τ '' (LinearMap.graph f : Set (E × E)) :=
    hfg ▸ hu
  rw [SetLike.mem_coe, mem_graph_iff] at hx₁
  dsimp only at hx₁
  subst hx₁
  rw [traceComposeSesqForm_apply, symplecticPair_apply]
  have hsymp : (semilinearVecMap M.val τ (x₁, f x₁)).1 * v'.2 -
      (semilinearVecMap M.val τ (x₁, f x₁)).2 * v'.1 = τ (x₁ * f.traceAdjoint x₂ - f x₁ * x₂) := by
    have hdet : M.val.det = M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 :=
        Matrix.det_fin_two M.val
    calc (semilinearVecMap M.val τ (x₁, f x₁)).1 * v'.2 -
          (semilinearVecMap M.val τ (x₁, f x₁)).2 * v'.1
        = (M.val.det)⁻¹ * (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0) *
            (τ x₁ * τ (f.traceAdjoint x₂) - τ (f x₁) * τ x₂) := by
          simp only [v', semilinearVecMap_fst, semilinearVecMap_snd, hN_coe, Matrix.smul_apply,
            smul_eq_mul]
          ring
      _ = τ (x₁ * f.traceAdjoint x₂ - f x₁ * x₂) := by
          rw [← hdet, inv_mul_cancel₀ hd, one_mul, map_sub, map_mul, map_mul]
  rw [hsymp]
  apply (algebraMap F E).injective
  rw [map_zero, ← ringAut_algebraMap_trace, map_sub, trace_mul_traceAdjoint, sub_self,
    map_zero, map_zero]

/-- The **$2 \times 2$ matrix graph stabilizer subring** of `f : E →ₗ[F] E`. -/
@[expose] def graphStabilizer (f : E →ₗ[F] E) : Subring (Matrix (Fin 2) (Fin 2) E) where
  carrier := {A | ∀ x : E, f (A 0 0 * x + A 0 1 * f x) = A 1 0 * x + A 1 1 * f x}
  one_mem' _ := by simp
  mul_mem' {A B} hA hB x := by
    convert hB x ▸ hA (B 0 0 * x + B 0 1 * f x) using 1
    · congr 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  zero_mem' _ := by simp
  add_mem' {A B} hA hB x := by
    rw [show (A + B) 0 0 * x + (A + B) 0 1 * f x = (A 0 0 * x + A 0 1 * f x) +
      (B 0 0 * x + B 0 1 * f x) by simp only [Matrix.add_apply]; ring, map_add, hA x, hB x]
    simp only [Matrix.add_apply]
    ring
  neg_mem' {A} hA x := by
    rw [show (-A) 0 0 * x + (-A) 0 1 * f x = -(A 0 0 * x + A 0 1 * f x) by
      simp only [Matrix.neg_apply]; ring, map_neg, hA x]
    simp only [Matrix.neg_apply]
    ring

/-- Definitional unfolding of the carrier of `LinearMap.graphStabilizer`. -/
theorem graphStabilizer_def (f : E →ₗ[F] E) : (f.graphStabilizer : Set (Matrix (Fin 2) (Fin 2) E)) =
    {A | ∀ x : E, f (A 0 0 * x + A 0 1 * f x) = A 1 0 * x + A 1 1 * f x} := by rfl

/-- Membership characterization for `LinearMap.graphStabilizer`. -/
@[simp, grind =] theorem mem_graphStabilizer_iff {f : E →ₗ[F] E}
    {A : Matrix (Fin 2) (Fin 2) E} :
    A ∈ f.graphStabilizer ↔ ∀ x : E, f (A 0 0 * x + A 0 1 * f x) = A 1 0 * x + A 1 1 * f x := by
  rfl

private lemma mem_graphStabilizer_iff_mapsTo {f : E →ₗ[F] E} {A : Matrix (Fin 2) (Fin 2) E} :
    A ∈ f.graphStabilizer ↔ Set.MapsTo (semilinearVecMap A 1)
      (LinearMap.graph f : Set (E × E)) (LinearMap.graph f : Set (E × E)) := by
  rw [mem_graphStabilizer_iff]
  refine ⟨fun h ⟨x, y⟩ hxy ↦ ?_, fun h x ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_graph_iff] at hxy ⊢
    dsimp only at hxy ⊢
    rw [hxy]
    exact (h x).symm
  · exact ((mem_graph_iff f _).mp (h ((mem_graph_iff f (x, f x)).mpr rfl))).symm

private def conjMatrixRingEquiv (M : Matrix.GeneralLinearGroup (Fin 2) E) (τ : RingAut E) :
    Matrix (Fin 2) (Fin 2) E ≃+* Matrix (Fin 2) (Fin 2) E where
  toFun A := M.val * A.map τ * (M⁻¹).val
  invFun B := ((M⁻¹).val * B * M.val).map τ.symm
  left_inv A := by
    dsimp only
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    ext i j
    exact τ.symm_apply_apply (A i j)
  right_inv B := by
    dsimp only
    rw [matrix_map_apply_symm]
    simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  map_mul' A B := by
    have h : (A * B).map τ = A.map τ * B.map τ := by
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    rw [h]
    calc M.val * (A.map τ * B.map τ) * (M⁻¹).val
      _ = M.val * A.map τ * (((M⁻¹).val * M.val) * B.map τ) * (M⁻¹).val := by
          rw [Units.inv_mul]
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = (M.val * A.map τ * (M⁻¹).val) * (M.val * B.map τ * (M⁻¹).val) := by
          simp only [Matrix.mul_assoc]
  map_add' A B := by
    have h : (A + B).map τ = A.map τ + B.map τ := by
      ext i j
      exact map_add τ (A i j) (B i j)
    rw [h, Matrix.mul_add, Matrix.add_mul]

private lemma semilinearVecMap_conjMatrixRingEquiv (M : Matrix.GeneralLinearGroup (Fin 2) E)
    (τ : RingAut E) (A : Matrix (Fin 2) (Fin 2) E) (p : E × E) :
    semilinearVecMap (conjMatrixRingEquiv M τ A) 1 p = semilinearVecMap M.val τ
      (semilinearVecMap A 1 (semilinearVecMap ((M⁻¹).val.map τ.symm) τ⁻¹ p)) := by
  rw [semilinearVecMap_comp, semilinearVecMap_comp, mul_one, mul_inv_cancel]
  congr 1
  simp only [conjMatrixRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, matrix_map_apply_symm]

/-- $\mathrm{\Gamma L}_2(E)$-equivalent endomorphisms have isomorphic graph stabilizer subrings. -/
noncomputable def GammaLEquiv.graphStabilizerRingEquiv {f g : E →ₗ[F] E} (h : f.GammaLEquiv g) :
    f.graphStabilizer ≃+* g.graphStabilizer := by
  classical
  let M := h.choose
  let τ := h.choose_spec.choose
  let Φ := conjMatrixRingEquiv M τ
  have hfg : semilinearVecMap M.val τ '' (LinearMap.graph f : Set (E × E)) =
      (LinearMap.graph g : Set (E × E)) := h.choose_spec.choose_spec
  have hmem : ∀ A, A ∈ f.graphStabilizer ↔ Φ A ∈ g.graphStabilizer := fun A ↦ by
    rw [mem_graphStabilizer_iff_mapsTo, mem_graphStabilizer_iff_mapsTo]
    refine ⟨fun hA p hp ↦ ?_, fun hΦ p hp ↦ ?_⟩
    · rw [← hfg] at hp ⊢
      obtain ⟨q, hq, rfl⟩ := hp
      rw [semilinearVecMap_conjMatrixRingEquiv, semilinearVecMap_inv_left]
      exact ⟨semilinearVecMap A 1 q, hA hq, rfl⟩
    · have himg := hΦ (by rw [← hfg]; exact ⟨p, hp, rfl⟩)
      rw [semilinearVecMap_conjMatrixRingEquiv, semilinearVecMap_inv_left, ← hfg] at himg
      obtain ⟨r, hr, heq⟩ := himg
      exact (bijective_semilinearVecMap M τ).injective heq ▸ hr
  exact { toFun := fun A ↦ ⟨Φ A.val, (hmem A.val).mp A.property⟩
          invFun := fun B ↦ ⟨Φ.symm B.val, (hmem _).mpr
              (by rw [Φ.apply_symm_apply]; exact B.property)⟩
          left_inv := fun A ↦ Subtype.ext (Φ.symm_apply_apply A.val)
          right_inv := fun B ↦ Subtype.ext (Φ.apply_symm_apply B.val)
          map_mul' := fun A B ↦ Subtype.ext (Φ.map_mul A.val B.val)
          map_add' := fun A B ↦ Subtype.ext (Φ.map_add A.val B.val) }

/-- Specification of `LinearMap.GammaLEquiv.graphStabilizerRingEquiv`: it acts by entrywise
automorphism and $\mathrm{GL}_2(E)$-conjugation witnessing `h`. -/
theorem GammaLEquiv.graphStabilizerRingEquiv_spec {f g : E →ₗ[F] E} (h : f.GammaLEquiv g) :
    ∃ (M : Matrix.GeneralLinearGroup (Fin 2) E) (τ : RingAut E),
      semilinearVecMap M.val τ '' (LinearMap.graph f : Set (E × E)) =
        (LinearMap.graph g : Set (E × E)) ∧
      ∀ A : f.graphStabilizer,
        (h.graphStabilizerRingEquiv A).val = M.val * A.val.map τ * (M⁻¹).val :=
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, fun _ ↦ rfl⟩

/-- Over finite `E`, $\mathrm{\Gamma L}_2(E)$-equivalent maps have equinumerous stabilizers. -/
theorem GammaLEquiv.natCard_graphStabilizer_eq [Finite E] {f g : E →ₗ[F] E}
    (h : f.GammaLEquiv g) : Nat.card f.graphStabilizer = Nat.card g.graphStabilizer := by
  let _ := Fintype.ofFinite f.graphStabilizer
  let _ := Fintype.ofFinite g.graphStabilizer
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_congr h.graphStabilizerRingEquiv.toEquiv

end GammaLEquiv

/-- On `GaloisField 3 2` over `ZMod 3`, `x ↦ x ^ 3` is non-identity and trace self-adjoint. -/
theorem traceAdjoint_frobenius_galoisField_three_two :
    let φ : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2 :=
      (FiniteField.frobeniusAlgHom (ZMod 3) (GaloisField 3 2)).toLinearMap
    φ ≠ LinearMap.id ∧ φ.traceAdjoint = φ := by
  intro φ
  have hφ : ∀ x : GaloisField 3 2, φ x = 1 * x ^ (Nat.card (ZMod 3) ^ 1) := fun x ↦ by
    change FiniteField.frobeniusAlgHom (ZMod 3) (GaloisField 3 2) x = _
    rw [FiniteField.coe_frobeniusAlgHom, ZMod.card, Nat.card_zmod, pow_one, one_mul]
  have hn : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := GaloisField.finrank 3 (by decide)
  refine ⟨fun heq ↦ ?_, traceAdjoint_monomial_pow_of_le 1 (by rw [hn]; decide) hφ fun x ↦ ?_⟩
  · have htop : IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 2) 1 = ⊤ := by
      ext x
      simp only [IntermediateField.mem_frobeniusPow, IntermediateField.mem_top, iff_true]
      have hx := LinearMap.congr_fun heq x
      rwa [hφ, one_mul, id_apply] at hx
    have hdeg := congrArg (fun K : IntermediateField (ZMod 3) (GaloisField 3 2) ↦
      Module.finrank (ZMod 3) ↥K)
      ((IntermediateField.frobeniusPow_one (ZMod 3) (GaloisField 3 2)).symm.trans htop)
    rw [IntermediateField.finrank_bot, IntermediateField.finrank_top', hn] at hdeg
    omega
  · rw [hn, show 2 - 1 = 1 from rfl, one_pow, hφ]

/-- On `GaloisField 3 2` over `ZMod 3`, `0` and `LinearMap.id` are distinct yet
$\mathrm{\Gamma L}_2$-equivalent. -/
theorem zero_gammaLEquiv_id_galoisField_three_two :
    (0 : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2) ≠ LinearMap.id ∧
      (0 : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2).GammaLEquiv LinearMap.id := by
  refine ⟨fun h ↦ one_ne_zero (LinearMap.congr_fun h 1).symm, ?_⟩
  let A : Matrix (Fin 2) (Fin 2) (GaloisField 3 2) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [A]
  exact gammaLEquiv_iff_forall.mpr
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, 1, fun x ↦ by simp [A]⟩

/-- On `GaloisField 3 2` over `ZMod 3`, `x ↦ x ^ 3` is not $\mathrm{\Gamma L}_2$-equivalent to
`LinearMap.id`. -/
theorem not_frobenius_gammaLEquiv_id_galoisField_three_two :
    ¬ ((FiniteField.frobeniusAlgHom (ZMod 3) (GaloisField 3 2)).toLinearMap).GammaLEquiv
      LinearMap.id := by
  set φ : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2 :=
    (FiniteField.frobeniusAlgHom (ZMod 3) (GaloisField 3 2)).toLinearMap
  rintro ⟨M, τ, hfg⟩
  have h11 : semilinearVecMap M.val τ (1, 1) ∈
      (LinearMap.graph (LinearMap.id : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2) : Set _) :=
    hfg ▸ ⟨(1, 1), (mem_graph_iff φ (1, 1)).mpr
      (map_one (FiniteField.frobeniusAlgHom (ZMod 3) (GaloisField 3 2))).symm, rfl⟩
  rw [SetLike.mem_coe, mem_graph_iff, id_apply] at h11
  refine traceAdjoint_frobenius_galoisField_three_two.1 (ext fun d ↦ ?_)
  have hscale : semilinearVecMap M.val τ (d, d) = τ d • semilinearVecMap M.val τ (1, 1) := by
    ext <;>
    · dsimp only [Prod.smul_mk, semilinearVecMap]
      rw [map_one]
      ring
  have hd : semilinearVecMap M.val τ (d, d) ∈
      semilinearVecMap M.val τ '' (LinearMap.graph φ : Set _) := by
    rw [hfg, SetLike.mem_coe, mem_graph_iff, id_apply, hscale]
    simp only [Prod.smul_snd, Prod.smul_fst, h11]
  obtain ⟨p, hp, hp_eq⟩ := hd
  rw [(bijective_semilinearVecMap M τ).injective hp_eq, SetLike.mem_coe, mem_graph_iff] at hp
  exact hp.symm

end LinearMap

namespace Projectivization

/-- The **$\mathrm{\Gamma L}$-class** of $L \subseteq \mathbb{P}_E(E \times E)$ over `E / F`. -/
@[expose] noncomputable def gammaLClass (F E : Type*) [Field F] [Field E] [Algebra F E]
    (L : Set (ℙ E (E × E))) : ℕ :=
  ({cls : Quotient (⟨LinearMap.GammaLEquiv (F := F) (E := E),
      LinearMap.equivalence_gammaLEquiv⟩ : Setoid (E →ₗ[F] E)) |
    ∃ f : E →ₗ[F] E, Quotient.mk _ f = cls ∧ linearSet E (LinearMap.graph f) = L}).ncard

/-- Definitional unfolding of `Projectivization.gammaLClass`. -/
theorem gammaLClass_def (F E : Type*) [Field F] [Field E] [Algebra F E]
    (L : Set (ℙ E (E × E))) : gammaLClass F E L =
    ({cls : Quotient (⟨LinearMap.GammaLEquiv (F := F) (E := E),
        LinearMap.equivalence_gammaLEquiv⟩ : Setoid (E →ₗ[F] E)) |
      ∃ f : E →ₗ[F] E, Quotient.mk _ f = cls ∧ linearSet E (LinearMap.graph f) = L}).ncard := by
  rfl

/-- Over finite `E`, two $\mathrm{\Gamma L}_2(E)$-inequivalent maps realizing `L` force
`2 ≤ gammaLClass F E L`. -/
theorem two_le_gammaLClass_of_not_gammaLEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {L : Set (ℙ E (E × E))} {f g : E →ₗ[F] E}
    (hf : linearSet E (LinearMap.graph f) = L) (hg : linearSet E (LinearMap.graph g) = L)
    (hne : ¬ f.GammaLEquiv g) : 2 ≤ gammaLClass F E L := by
  let s : Setoid (E →ₗ[F] E) := ⟨LinearMap.GammaLEquiv, LinearMap.equivalence_gammaLEquiv⟩
  have _ : Finite (E →ₗ[F] E) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite (Quotient s) := Quotient.finite s
  set S : Set (Quotient s) :=
    {cls | ∃ h : E →ₗ[F] E, Quotient.mk s h = cls ∧ linearSet E (LinearMap.graph h) = L}
  have hne_cls : Quotient.mk s f ≠ Quotient.mk s g := fun heq ↦ hne (Quotient.exact heq)
  have hsub : ({Quotient.mk s f, Quotient.mk s g} : Set (Quotient s)) ⊆ S :=
    Set.pair_subset_iff.mpr ⟨⟨f, rfl, hf⟩, ⟨g, rfl, hg⟩⟩
  rw [gammaLClass_def]
  exact (Set.ncard_pair hne_cls).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite S))

/-- Over finite `E`, `¬ f.GammaLEquiv f.traceAdjoint` forces
`2 ≤ gammaLClass F E (linearSet E (LinearMap.graph f))`. -/
theorem two_le_gammaLClass_of_not_gammaLEquiv_traceAdjoint {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {f : E →ₗ[F] E} (hne : ¬ f.GammaLEquiv f.traceAdjoint) :
    2 ≤ gammaLClass F E (linearSet E (LinearMap.graph f)) :=
  two_le_gammaLClass_of_not_gammaLEquiv rfl (LinearMap.linearSet_graph_traceAdjoint f) hne

end Projectivization

end
