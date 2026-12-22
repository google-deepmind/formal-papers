module

public import PaperLib.Algebra.TensorProduct.Module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.RingTheory.Semisimple.CentralCharacter

import PaperLib.RepresentationTheory.Algebra.Burnside
import Mathlib.Algebra.Central.End
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Schur-Split Simple Modules, Central Characters, and External Tensor Simplicity

Let $k$ be a commutative semiring or field and let $A$ be an associative unital $k$-algebra. Over
an arbitrary base field $k$ (not necessarily algebraically closed), a simple left $A$-module $V$ is
**Schur-split** over $k$ (`Module.IsSchurSplit k A V`) when the canonical scalar map
$k \to \mathrm{End}_A(V)$ is surjective, so that every $A$-linear endomorphism of $V$ acts by a
scalar in $k$.

Building on `TauCeti.RingTheory.Semisimple.Schur`, `TauCeti.RingTheory.Semisimple.CentralCharacter`,
`TauCeti.RingTheory.Semisimple.DoubleCentralizer`, `PaperLib.Algebra.TensorProduct.Module`, and
`PaperLib.RepresentationTheory.Algebra.Burnside`, this module develops:

1. **Schur-split predicate, endomorphism collapse, and split central characters**:
   pointwise scalar extraction (`Module.isSchurSplit_iff_forall_exists_smul`), injectivity of
   $k \to \mathrm{End}_A(V)$ on nontrivial spaces over fields, the canonical $k$-algebra
   isomorphism `Module.IsSchurSplit.endAlgEquiv` ($k \simeq_k \mathrm{End}_A(V)$), the induced
   split central character `Module.IsSchurSplit.centralCharacter` ($Z(A) \to_k k$), uniqueness on a
   single nonzero vector, and agreement with `TauCeti.centralCharacter` over algebraically closed
   fields.
2. **Characterizations, Burnside density, base change, and commutative one-dimensionality**:
   `IsSimpleModule.schurSplit_tfae` relating Schur splitting, bijectivity of
   $k \to \mathrm{End}_A(V)$, existence of $k \simeq_k \mathrm{End}_A(V)$, and guarded dimension
   $\mathrm{dim}_k \mathrm{End}_A(V) = 1$; Burnside density without algebraic closure
   (`Module.isSchurSplit_iff_lsmul_surjective`); universal scalar-extension permanence
   (`Module.IsSchurSplit.baseChange`) and the absolute-simplicity characterization across field
   extensions (`Module.isSchurSplit_iff_forall_field_isSimpleModule_baseChange`); automatic
   finite-dimensionality and $\mathrm{dim}_k V = 1$ over commutative algebras
   (`Module.IsSchurSplit.finiteDimensional_of_isMulCommutative`,
   `Module.IsSchurSplit.finrank_eq_one_of_isMulCommutative`); and transport along $A$-linear
   equivalences (`Module.IsSchurSplit.congr`, `Module.IsSchurSplit.centralCharacter_congr`).
3. **External tensor products with a finite-dimensional Schur-split module**:
   for a finite-dimensional Schur-split $A$-module $V$ and an arbitrary $B$-module $W$ (with no
   finiteness assumption on $W$, $A$, or $B$), the submodule lattice order isomorphism
   `Module.IsSchurSplit.tensorSubmoduleOrderIso`
   ($\mathrm{Sub}_B(W) \simeq \mathrm{Sub}_{A \otimes_k B}(V \otimes_k W)$), external tensor
   simplicity (`Module.IsSchurSplit.isSimpleModule_tensorProduct_iff`), the endomorphism algebra
   isomorphism `Module.IsSchurSplit.tensorEndAlgEquiv`
   ($\mathrm{End}_B(W) \simeq_k \mathrm{End}_{A \otimes_k B}(V \otimes_k W)$), and closure of
   Schur splitting under external tensor products (`Module.IsSchurSplit.tensorProduct`).
4. **Nontrivial separation witnesses over $\mathbb{Q}$**:
   `Matrix.isSchurSplit_fin_two_rat` exhibiting a $2$-dimensional Schur-split representation of
   $M_2(\mathbb{Q})$ over $\mathbb{Q}$, contrasted with
   `QuadraticAlgebra.not_isSchurSplit_neg_one_zero_rat` exhibiting $\mathbb{Q}[i]$ acting on itself
   as a $2$-dimensional simple module over $\mathbb{Q}$ that is not Schur-split.

## Main declarations

* `Module.IsSchurSplit`, `Module.isSchurSplit_def`, `Module.isSchurSplit_iff`,
  `Module.isSchurSplit_iff_forall_exists_smul`: Schur-split simple module predicate and scalar
  characterizations.
* `Module.algebraMap_end_injective`, `Module.IsSchurSplit.endAlgEquiv`,
  `Module.IsSchurSplit.centralCharacter`, `Module.IsSchurSplit.smul_eq_centralCharacter_smul`,
  `Module.IsSchurSplit.centralCharacter_eq_of_ne_zero_of_smul_eq`,
  `Module.IsSchurSplit.centralCharacter_eq_centralCharacter`: split endomorphism equivalence and
  split central character API.
* `TauCeti.BialgebraModule.baseChangeIsScalarTower`, `IsSimpleModule.schurSplit_tfae`,
  `Module.isSchurSplit_iff_lsmul_surjective`, `Module.IsSchurSplit.baseChange`,
  `Module.isSchurSplit_iff_forall_field_isSimpleModule_baseChange`,
  `Module.IsSchurSplit.of_isAlgClosed`, `Module.IsSchurSplit.finiteDimensional_of_isMulCommutative`,
  `Module.IsSchurSplit.finrank_eq_one_of_isMulCommutative`, `Module.IsSchurSplit.congr`,
  `Module.isSchurSplit_congr_iff`, `Module.IsSchurSplit.centralCharacter_congr`: characterizations,
  Burnside density, field extensions, commutative collapse, and isomorphism invariance.
* `Module.IsSchurSplit.tensorSubmoduleOrderIso`,
  `Module.IsSchurSplit.isSimpleModule_tensorProduct_iff`,
  `Module.IsSchurSplit.tensorEndAlgEquiv`, `Module.IsSchurSplit.tensorProduct`: external tensor
  submodule lattice, simplicity criterion, and endomorphism algebra isomorphism.
* `Matrix.isSchurSplit_fin_two_rat`, `QuadraticAlgebra.isSimpleModule_neg_one_zero_rat`,
  `QuadraticAlgebra.not_isSchurSplit_neg_one_zero_rat`,
  `Module.exists_isSchurSplit_and_exists_not_isSchurSplit_rat`: witnesses over $\mathbb{Q}$.
-/

public section

open scoped TensorProduct

universe u v w u' v' w'

/-! ### Base-change scalar tower compatibility for `tensorPairModule` -/

namespace TauCeti.BialgebraModule

section BaseChangeTower

variable (k : Type u) (K : Type u') {A : Type v} (V : Type w)
  [CommSemiring k] [CommSemiring K] [Algebra k K]
  [Semiring A] [Algebra k A] [AddCommMonoid V] [Module k V] [Module A V] [IsScalarTower k A V]

attribute [local instance] tensorPairModule

/-- Under `tensorPairModule k K V`, the left-factor `K`-action and the `(K ⊗[k] A)`-action on
`K ⊗[k] V` form a scalar tower `IsScalarTower K (K ⊗[k] A) (K ⊗[k] V)`. -/
theorem baseChangeIsScalarTower : IsScalarTower K (K ⊗[k] A) (K ⊗[k] V) := by
  refine IsScalarTower.of_algebraMap_smul fun r z ↦ ?_
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  induction z using TensorProduct.inductionOn with
  | tmul c v => simp [smul_eq_mul, TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]

end BaseChangeTower

end TauCeti.BialgebraModule

/-! ### Schur-split predicate and pointwise scalar extraction -/

namespace Module

section Predicate

variable (k : Type u) (A : Type v) (V : Type w)
  [CommSemiring k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- A left $A$-module $V$ carrying a compatible $k$-module structure is **Schur-split** over $k$
when $V$ is simple over $A$ and the canonical scalar map $k \to \mathrm{End}_A(V)$ is
surjective. -/
def IsSchurSplit : Prop :=
  IsSimpleModule A V ∧ Function.Surjective (algebraMap k (Module.End A V))

/-- Definitional characterization of `Module.IsSchurSplit`. -/
theorem isSchurSplit_def : IsSchurSplit k A V =
    (IsSimpleModule A V ∧ Function.Surjective (algebraMap k (Module.End A V))) := by rfl

/-- Unfolding characterization of `Module.IsSchurSplit k A V`. -/
@[simp, grind =]
theorem isSchurSplit_iff : IsSchurSplit k A V ↔
    IsSimpleModule A V ∧ Function.Surjective (algebraMap k (Module.End A V)) := by rfl

variable {k A V}

/-- Every Schur-split $A$-module over $k$ is a simple left $A$-module. -/
theorem IsSchurSplit.isSimpleModule (h : IsSchurSplit k A V) : IsSimpleModule A V := h.1

/-- For a Schur-split $A$-module over $k$, the canonical scalar homomorphism
$k \to \mathrm{End}_A(V)$ is surjective. -/
theorem IsSchurSplit.algebraMap_end_surjective (h : IsSchurSplit k A V) :
    Function.Surjective (algebraMap k (Module.End A V)) := h.2

/-- Every Schur-split $A$-module is nontrivial. -/
theorem IsSchurSplit.nontrivial (h : IsSchurSplit k A V) : Nontrivial V :=
  have := h.isSimpleModule; IsSimpleModule.nontrivial A V

/-- Pointwise scalar characterization of `Module.IsSchurSplit`: $V$ is Schur-split over $k$ if and
only if $V$ is simple over $A$ and every $f \in \mathrm{End}_A(V)$ acts as scalar multiplication by
some $c \in k$. -/
theorem isSchurSplit_iff_forall_exists_smul :
    IsSchurSplit k A V ↔
      IsSimpleModule A V ∧ ∀ f : Module.End A V, ∃ c : k, ∀ v : V, f v = c • v := by
  rw [isSchurSplit_iff]
  refine and_congr_right' ⟨fun hsurj f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hsurj f
    exact ⟨c, fun v ↦ by
      simpa only [Module.algebraMap_end_apply] using (LinearMap.congr_fun hc v).symm⟩
  · obtain ⟨c, hc⟩ := h f
    exact ⟨c, LinearMap.ext fun v ↦ by
      simpa only [Module.algebraMap_end_apply] using (hc v).symm⟩

/-- Every $A$-linear endomorphism of a Schur-split module acts by a scalar in $k$. -/
theorem IsSchurSplit.exists_smul_eq (h : IsSchurSplit k A V) (f : Module.End A V) :
    ∃ c : k, ∀ v : V, f v = c • v :=
  (isSchurSplit_iff_forall_exists_smul.mp h).2 f

end Predicate

/-! ### Transport along $A$-linear equivalences over commutative semirings -/

section CongrSemiring

variable {k : Type u} {A : Type v} {V : Type w} {W : Type w'}
  [CommSemiring k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]

/-- Transport `Module.IsSchurSplit` forward along an $A$-linear equivalence $e : V \simeq_A W$. -/
theorem IsSchurSplit.congr (hV : IsSchurSplit k A V) (e : V ≃ₗ[A] W) :
    IsSchurSplit k A W := by
  have : IsSimpleModule A W := e.isSimpleModule_iff.mp hV.isSimpleModule
  rw [isSchurSplit_iff]
  refine ⟨inferInstance, fun g ↦ ?_⟩
  have : SMulCommClass A k V := SMulCommClass.symm k A V
  have : SMulCommClass A k W := SMulCommClass.symm k A W
  obtain ⟨c, hc⟩ := hV.algebraMap_end_surjective ((e.conjAlgEquiv k).symm g)
  exact ⟨c, (e.conjAlgEquiv k).symm.injective ((AlgEquiv.commutes _ c).trans hc)⟩

/-- Two $A$-linearly isomorphic modules have identical Schur-splitting status over $k$. -/
theorem isSchurSplit_congr_iff (e : V ≃ₗ[A] W) :
    IsSchurSplit k A V ↔ IsSchurSplit k A W :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

end CongrSemiring

/-! ### Split endomorphism algebra equivalence and central character over a field -/

section SplitCentralCharacter

variable {k : Type u} {A : Type v} {V : Type w}
  [Field k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- Over a field $k$, the canonical scalar homomorphism $k \to \mathrm{End}_A(V)$ is injective
whenever $V$ is nontrivial. -/
theorem algebraMap_end_injective [Nontrivial V] :
    Function.Injective (algebraMap k (Module.End A V)) := by
  have : Nontrivial (Module.End A V) := ⟨0, 1, fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa using LinearMap.congr_fun h.symm v)⟩
  exact RingHom.injective (algebraMap k (Module.End A V))

/-- For a Schur-split $A$-module over a field $k$, the canonical map $k \to \mathrm{End}_A(V)$ is
bijective. -/
theorem IsSchurSplit.algebraMap_end_bijective (h : IsSchurSplit k A V) :
    Function.Bijective (algebraMap k (Module.End A V)) := by
  have := h.nontrivial; exact ⟨algebraMap_end_injective, h.algebraMap_end_surjective⟩

/-- The canonical $k$-algebra isomorphism $k \simeq_k \mathrm{End}_A(V)$ induced by scalar
multiplication on a Schur-split $A$-module $V$ over a field $k$. -/
noncomputable def IsSchurSplit.endAlgEquiv (h : IsSchurSplit k A V) :
    k ≃ₐ[k] Module.End A V :=
  AlgEquiv.ofBijective (Algebra.ofId k (Module.End A V)) h.algebraMap_end_bijective

/-- Definitional characterization of `Module.IsSchurSplit.endAlgEquiv` via `AlgEquiv.ofBijective`
applied to `Algebra.ofId k (Module.End A V)`. -/
theorem IsSchurSplit.endAlgEquiv_def (h : IsSchurSplit k A V) :
    h.endAlgEquiv =
      AlgEquiv.ofBijective (Algebra.ofId k (Module.End A V)) h.algebraMap_end_bijective := by rfl

/-- Scalar evaluation formula for `Module.IsSchurSplit.endAlgEquiv`. -/
@[simp, grind =]
theorem IsSchurSplit.endAlgEquiv_apply (h : IsSchurSplit k A V) (c : k) :
    h.endAlgEquiv c = algebraMap k (Module.End A V) c := by rfl

/-- Applying the inverse of `h.endAlgEquiv` to `algebraMap k (Module.End A V) c` returns `c`. -/
@[grind =]
theorem IsSchurSplit.endAlgEquiv_symm_algebraMap (h : IsSchurSplit k A V) (c : k) :
    h.endAlgEquiv.symm (algebraMap k (Module.End A V) c) = c :=
  h.endAlgEquiv.symm_apply_apply c

/-- Applying the scalar extracted by `h.endAlgEquiv.symm` from an $A$-endomorphism $f$ reproduces
the action of $f$ on every vector in $V$. -/
@[simp, grind =]
theorem IsSchurSplit.endAlgEquiv_symm_smul (h : IsSchurSplit k A V) (f : Module.End A V) (v : V) :
    h.endAlgEquiv.symm f • v = f v := by
  rw [← Module.algebraMap_end_apply (R := k) (S := A) (M := V), ← h.endAlgEquiv_apply,
    AlgEquiv.apply_symm_apply]

/-- The **split central character** $\omega_V : Z(A) \to_k k$ of a Schur-split left $A$-module $V$
over an arbitrary field $k$, obtained by composing `TauCeti.centerToEnd k A V` with the inverse of
`h.endAlgEquiv`. -/
noncomputable def IsSchurSplit.centralCharacter (h : IsSchurSplit k A V) :
    Subalgebra.center k A →ₐ[k] k :=
  h.endAlgEquiv.symm.toAlgHom.comp (TauCeti.centerToEnd k A V)

/-- Definitional characterization of `Module.IsSchurSplit.centralCharacter`. -/
theorem IsSchurSplit.centralCharacter_def (h : IsSchurSplit k A V) :
    h.centralCharacter = h.endAlgEquiv.symm.toAlgHom.comp (TauCeti.centerToEnd k A V) := by rfl

/-- Defining scalar action of the split central character: every central element $z \in Z(A)$ acts
on $V$ as scalar multiplication by `h.centralCharacter z`. -/
@[grind =]
theorem IsSchurSplit.smul_eq_centralCharacter_smul (h : IsSchurSplit k A V)
    (z : Subalgebra.center k A) (v : V) :
    (z : A) • v = h.centralCharacter z • v := by
  rw [centralCharacter_def, AlgHom.comp_apply, ← TauCeti.centerToEnd_apply k A V z v]
  exact (h.endAlgEquiv_symm_smul (TauCeti.centerToEnd k A V z) v).symm

/-- Sharp single-vector uniqueness of the split central character: if $z \in Z(A)$ acts on a single
nonzero vector $v_0 \ne 0$ by $c \in k$, then $\omega_V(z) = c$. -/
theorem IsSchurSplit.centralCharacter_eq_of_ne_zero_of_smul_eq (h : IsSchurSplit k A V)
    {z : Subalgebra.center k A} {c : k} {v₀ : V} (hv₀ : v₀ ≠ 0) (hz : (z : A) • v₀ = c • v₀) :
    h.centralCharacter z = c := by
  have hsub : (h.centralCharacter z - c) • v₀ = 0 := by
    rw [sub_smul, ← h.smul_eq_centralCharacter_smul, hz, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)

/-- Uniqueness of the split central character from its scalar action on all vectors in $V$. -/
theorem IsSchurSplit.centralCharacter_eq_of_smul_eq (h : IsSchurSplit k A V)
    {z : Subalgebra.center k A} {c : k} (hz : ∀ v : V, (z : A) • v = c • v) :
    h.centralCharacter z = c := by
  have := h.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  exact h.centralCharacter_eq_of_ne_zero_of_smul_eq hv₀ (hz v₀)

/-- Over an algebraically closed field $k$, a finite-dimensional simple left $A$-module $V$ is
automatically Schur-split over $k$. -/
theorem IsSchurSplit.of_isAlgClosed [IsAlgClosed k] [IsSimpleModule A V] [FiniteDimensional k V] :
    IsSchurSplit k A V :=
  ⟨‹_›, (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective⟩

/-- Over an algebraically closed field $k$ with $\mathrm{dim}_k V < \infty$, the split central
character `h.centralCharacter` coincides with `TauCeti.centralCharacter k A V`. -/
theorem IsSchurSplit.centralCharacter_eq_centralCharacter (h : IsSchurSplit k A V)
    [IsAlgClosed k] [FiniteDimensional k V] :
    have _ : IsSimpleModule A V := h.isSimpleModule
    h.centralCharacter = TauCeti.centralCharacter k A V := by
  have := h.isSimpleModule
  ext z
  exact h.centralCharacter_eq_of_smul_eq fun v ↦ TauCeti.smul_eq_centralCharacter_smul k A V z v

/-- Invariance of the split central character under $A$-linear isomorphism: if $e : V \simeq_A W$
is an $A$-linear equivalence, then `(hV.congr e).centralCharacter = hV.centralCharacter`. -/
theorem IsSchurSplit.centralCharacter_congr {W : Type w'}
    [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
    (hV : IsSchurSplit k A V) (e : V ≃ₗ[A] W) :
    (hV.congr e).centralCharacter = hV.centralCharacter := by
  ext z
  refine (hV.congr e).centralCharacter_eq_of_smul_eq fun w ↦ ?_
  apply e.symm.injective
  have : SMulCommClass A k V := SMulCommClass.symm k A V
  have : SMulCommClass A k W := SMulCommClass.symm k A W
  have he : e.symm (hV.centralCharacter z • w) = hV.centralCharacter z • e.symm w :=
    (e.symm.restrictScalars k).map_smul (hV.centralCharacter z) w
  rw [map_smul, hV.smul_eq_centralCharacter_smul, he]

end SplitCentralCharacter

end Module

/-! ### Characterizations of Schur-split simple modules, Burnside density, and base change -/

namespace IsSimpleModule

section TFAE

variable (k : Type u) (A : Type v) (V : Type w)
  [Field k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [IsSimpleModule A V]

/-- **Four-way characterization of Schur splitting on a simple $A$-module** over an arbitrary field
$k$: Schur splitting, bijectivity of $k \to \mathrm{End}_A(V)$, existence of a $k$-algebra
isomorphism $k \simeq_k \mathrm{End}_A(V)$, and finite-dimensionality of $\mathrm{End}_A(V)$ with
$\mathrm{dim}_k \mathrm{End}_A(V) = 1$ are equivalent. -/
theorem schurSplit_tfae :
    List.TFAE
      [ Module.IsSchurSplit k A V,
        Function.Bijective (algebraMap k (Module.End A V)),
        Nonempty (k ≃ₐ[k] Module.End A V),
        Module.Finite k (Module.End A V) ∧ Module.finrank k (Module.End A V) = 1 ] := by
  tfae_have 1 → 2 := fun h ↦ h.algebraMap_end_bijective
  tfae_have 2 → 3 := fun h ↦ ⟨AlgEquiv.ofBijective (Algebra.ofId k (Module.End A V)) h⟩
  tfae_have 3 → 4
  | ⟨e⟩ =>
    ⟨Module.Finite.equiv e.toLinearEquiv, by rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]⟩
  tfae_have 4 → 1
  | ⟨_, hfin⟩ => by
    obtain ⟨e⟩ :=
      (Module.nonempty_algEquiv_iff_finrank_eq_one (R := k) (S := Module.End A V)).mpr hfin
    refine ⟨‹_›, fun f ↦ ⟨e.symm f, ?_⟩⟩
    have he : e (e.symm f) = algebraMap k (Module.End A V) (e.symm f) := by
      simpa using e.commutes (e.symm f)
    rw [← he, AlgEquiv.apply_symm_apply]
  tfae_finish

variable {k A V}

/-- For a simple $A$-module $V$ over a field $k$, $V$ is Schur-split if and only if
$k \to \mathrm{End}_A(V)$ is bijective. -/
theorem isSchurSplit_iff_algebraMap_end_bijective :
    Module.IsSchurSplit k A V ↔ Function.Bijective (algebraMap k (Module.End A V)) :=
  (schurSplit_tfae k A V).out 1 2

/-- For a simple $A$-module $V$ over a field $k$, $V$ is Schur-split if and only if there exists a
$k$-algebra isomorphism $k \simeq_k \mathrm{End}_A(V)$. -/
theorem isSchurSplit_iff_nonempty_algEquiv_end :
    Module.IsSchurSplit k A V ↔ Nonempty (k ≃ₐ[k] Module.End A V) :=
  (schurSplit_tfae k A V).out 1 3

/-- For a simple $A$-module $V$ over a field $k$, $V$ is Schur-split if and only if
$\mathrm{End}_A(V)$ is finite-dimensional over $k$ and $\mathrm{dim}_k \mathrm{End}_A(V) = 1$. -/
theorem isSchurSplit_iff_finite_and_finrank_end_eq_one :
    Module.IsSchurSplit k A V ↔
      Module.Finite k (Module.End A V) ∧ Module.finrank k (Module.End A V) = 1 :=
  (schurSplit_tfae k A V).out 1 4

end TFAE

end IsSimpleModule

namespace Module

section BurnsideAndBaseChange

variable {k : Type u} {A : Type v} {V : Type w}
  [Field k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- **Burnside density for Schur-split modules** over an arbitrary field $k$: a nonzero
finite-dimensional $k$-vector space $V$ carrying a compatible left $A$-action is Schur-split over
$k$ if and only if the action homomorphism $\rho_V : A \to \mathrm{End}_k(V)$ is surjective. -/
theorem isSchurSplit_iff_lsmul_surjective [FiniteDimensional k V] [Nontrivial V] :
    IsSchurSplit k A V ↔
      Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) := by
  refine ⟨fun h ↦ ?_, fun hsurj ↦ ⟨PaperLib.isSimpleModule_of_lsmul_surjective hsurj, fun f ↦ ?_⟩⟩
  · have := h.isSimpleModule
    exact Algebra.lsmul_surjective_of_forall_end_eq_smul h.exists_smul_eq
  · have hf : f.restrictScalars k ∈ Subalgebra.center k (Module.End k V) := by
      rw [Subalgebra.mem_center_iff]
      intro T; obtain ⟨a, rfl⟩ := hsurj T; ext v; exact (f.map_smul a v).symm
    rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hf
    obtain ⟨c, hc⟩ := hf
    exact ⟨c, LinearMap.ext fun v ↦ by
      simpa only [Module.algebraMap_end_apply, LinearMap.coe_restrictScalars] using
        LinearMap.congr_fun hc v⟩

/-- If $V$ is a finite-dimensional Schur-split left $A$-module over a field $k$, then its action
homomorphism $A \to \mathrm{End}_k(V)$ is surjective. -/
theorem IsSchurSplit.lsmul_surjective [FiniteDimensional k V] (h : IsSchurSplit k A V) :
    Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) :=
  have := h.nontrivial; isSchurSplit_iff_lsmul_surjective.mp h

attribute [local instance] TauCeti.BialgebraModule.tensorPairModule
  TauCeti.BialgebraModule.tensorPairIsScalarTower
  TauCeti.BialgebraModule.baseChangeIsScalarTower

private theorem lsmul_baseChange_surjective [FiniteDimensional k V]
    (h : Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V))
    (K : Type u') [Field K] [Algebra k K] :
    Function.Surjective
      (Algebra.lsmul K K (K ⊗[k] V) : K ⊗[k] A →ₐ[K] Module.End K (K ⊗[k] V)) := by
  intro T
  let φ : A →ₗ[k] Module.End k V := (Algebra.lsmul k k V : A →ₐ[k] Module.End k V).toLinearMap
  have hφ : Function.Surjective (φ.lTensor K) :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k K φ).mpr h
  obtain ⟨u, hu⟩ := hφ
    ((LinearMap.baseChangeTensorHomEquiv (R := k) (A := K) (M := V) (N := V)).symm T)
  refine ⟨u, LinearMap.ext fun z ↦ ?_⟩
  have hu' : LinearMap.baseChangeTensorHomEquiv (R := k) (A := K) (M := V) (N := V)
      (φ.lTensor K u) = T := by rw [hu, LinearEquiv.apply_symm_apply]
  rw [← hu']; clear hu hu' T
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul c a =>
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul d v => simp [φ, smul_eq_mul, TensorProduct.smul_tmul']

/-- **Scalar-extension permanence of Schur splitting**: if $V$ is a finite-dimensional Schur-split
left $A$-module over $k$, then for every field extension $K / k$, the base-changed
$(K \otimes_k A)$-module $K \otimes_k V$ is Schur-split over $K$. -/
theorem IsSchurSplit.baseChange [FiniteDimensional k V] (h : IsSchurSplit k A V)
    (K : Type u') [Field K] [Algebra k K] :
    let _ : Module (K ⊗[k] A) (K ⊗[k] V) := TauCeti.BialgebraModule.tensorPairModule k K V
    have _ : IsScalarTower K (K ⊗[k] A) (K ⊗[k] V) :=
      TauCeti.BialgebraModule.baseChangeIsScalarTower k K V
    IsSchurSplit K (K ⊗[k] A) (K ⊗[k] V) :=
  have := h.nontrivial
  isSchurSplit_iff_lsmul_surjective.mpr (lsmul_baseChange_surjective h.lsmul_surjective K)

private noncomputable def endBaseChangeLinearMap (K : Type u') [CommSemiring K] [Algebra k K] :
    K ⊗[k] Module.End A V →ₗ[K] Module.End (K ⊗[k] A) (K ⊗[k] V) :=
  LinearMap.liftBaseChange K
    { toFun := fun f ↦ TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : K →ₗ[K] K) f
      map_add' := fun f g ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c v => simp [TensorProduct.tmul_add]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      map_smul' := fun r f ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c v => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
        | add x y hx hy => rw [map_add, map_add, hx, hy] }

private theorem endBaseChangeLinearMap_injective [FiniteDimensional k V]
    (K : Type u') [Field K] [Algebra k K] :
    Function.Injective (endBaseChangeLinearMap (k := k) (A := A) (V := V) K) := by
  let ι : Module.End A V →ₗ[k] Module.End k V := LinearMap.restrictScalarsₗ k A V V k
  let bcEquiv := LinearMap.baseChangeTensorHomEquiv (R := k) (A := K) (M := V) (N := V)
  let resK := LinearMap.restrictScalarsₗ K (K ⊗[k] A) (K ⊗[k] V) (K ⊗[k] V) K
  have hcomp : (resK.comp (endBaseChangeLinearMap (k := k) (A := A) (V := V) K)).restrictScalars k =
      bcEquiv.toLinearMap.restrictScalars k ∘ₗ ι.lTensor K := by
    apply TensorProduct.ext'; intro c f; apply TensorProduct.AlgebraTensorModule.ext; intro d v
    simp [endBaseChangeLinearMap, resK, bcEquiv, ι, smul_eq_mul, TensorProduct.smul_tmul']
  intro x y hxy
  have hxy' : ((resK.comp (endBaseChangeLinearMap (k := k) (A := A) (V := V) K)).restrictScalars k)
      x = ((resK.comp (endBaseChangeLinearMap (k := k) (A := A) (V := V) K)).restrictScalars k) y :=
    congrArg resK hxy
  rw [hcomp] at hxy'
  exact Module.Flat.lTensor_preserves_injective_linearMap ι
    (LinearMap.restrictScalars_injective k) (bcEquiv.injective hxy')

/-- **Absolute simplicity characterization of Schur splitting**: a finite-dimensional simple left
$A$-module $V$ over a field $k$ is Schur-split over $k$ if and only if for every field extension
$K / k$ (in the universe of $k$), the base-changed $(K \otimes_k A)$-module $K \otimes_k V$ is
simple. -/
theorem isSchurSplit_iff_forall_field_isSimpleModule_baseChange
    [IsSimpleModule A V] [FiniteDimensional k V] :
    IsSchurSplit k A V ↔
      ∀ (K : Type u) [Field K] [Algebra k K],
        @IsSimpleModule (K ⊗[k] A) _ (K ⊗[k] V) _
          (TauCeti.BialgebraModule.tensorPairModule k K V) := by
  refine ⟨fun h K _ _ ↦ (h.baseChange K).isSimpleModule, fun hall ↦ ?_⟩
  let Kbar := AlgebraicClosure k
  have hSimpleKbar : IsSimpleModule (Kbar ⊗[k] A) (Kbar ⊗[k] V) := hall Kbar
  have hSplitKbar : IsSchurSplit Kbar (Kbar ⊗[k] A) (Kbar ⊗[k] V) := IsSchurSplit.of_isAlgClosed
  obtain ⟨_, hfinKbar⟩ := (IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one
    (k := Kbar) (A := Kbar ⊗[k] A) (V := Kbar ⊗[k] V)).mp hSplitKbar
  have hEndFin : FiniteDimensional k (Module.End A V) :=
    TauCeti.finiteDimensional_linearMap_of_isSimpleModule
  have hle : Module.finrank Kbar (Kbar ⊗[k] Module.End A V) ≤
      Module.finrank Kbar (Module.End (Kbar ⊗[k] A) (Kbar ⊗[k] V)) :=
    LinearMap.finrank_le_finrank_of_injective (endBaseChangeLinearMap_injective Kbar)
  rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hfinKbar] at hle
  exact (IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one (k := k) (A := A)
    (V := V)).mpr ⟨hEndFin, Nat.le_antisymm hle TauCeti.finrank_end_pos⟩

end BurnsideAndBaseChange

/-! ### Commutative collapse: automatic finite-dimensionality and $\mathrm{dim}_k V = 1$ -/

section CommutativeCollapse

variable {k : Type u} {A : Type v} {V : Type w}
  [Field k] [Ring A] [Algebra k A] [IsMulCommutative A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

open scoped IsMulCommutative in
private theorem exists_ne_zero_and_span_eq_top_of_isMulCommutative (h : IsSchurSplit k A V) :
    ∃ v₀ : V, v₀ ≠ 0 ∧ Submodule.span k {v₀} = ⊤ := by
  have := h.isSimpleModule; have := h.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let U : Submodule A V :=
    { Submodule.span k {v₀} with
      smul_mem' := fun a w hw ↦ by
        obtain ⟨c, hc⟩ := h.exists_smul_eq (Module.toModuleEnd A V a)
        have hcw : a • w = c • w := hc w
        rw [hcw]; exact (Submodule.span k {v₀}).smul_mem c hw }
  rcases eq_bot_or_eq_top U with hU | hU
  · exact (hv₀ <| SetLike.ext_iff.mp hU v₀ |>.mp (Submodule.mem_span_singleton_self v₀)).elim
  · exact ⟨v₀, hv₀, SetLike.ext fun x ↦ SetLike.ext_iff.mp hU x⟩

/-- Every Schur-split module $V$ over a commutative $k$-algebra $A$ is automatically
finite-dimensional over $k$ (without assuming `FiniteDimensional k V` a priori). -/
theorem IsSchurSplit.finiteDimensional_of_isMulCommutative (h : IsSchurSplit k A V) :
    FiniteDimensional k V := by
  obtain ⟨v₀, -, hspan⟩ := exists_ne_zero_and_span_eq_top_of_isMulCommutative h
  exact ⟨⟨{v₀}, by simpa using hspan⟩⟩

/-- Every Schur-split module $V$ over a commutative $k$-algebra $A$ has $\mathrm{dim}_k V = 1$. -/
theorem IsSchurSplit.finrank_eq_one_of_isMulCommutative (h : IsSchurSplit k A V) :
    Module.finrank k V = 1 := by
  obtain ⟨v₀, hv₀, hspan⟩ := exists_ne_zero_and_span_eq_top_of_isMulCommutative h
  exact (finrank_eq_one_iff_of_ne_zero v₀ hv₀).mpr hspan

end CommutativeCollapse

/-! ### External tensor products with a finite-dimensional Schur-split module -/

section ExternalTensorHelpers

variable {k : Type u} {A : Type v} {B : Type v'} {V : Type w} {W : Type w'}
  [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [AddCommGroup W] [Module k W] [Module B W] [IsScalarTower k B W]

attribute [local instance] TauCeti.BialgebraModule.tensorPairModule
  TauCeti.BialgebraModule.tensorPairIsScalarTower

private theorem exists_matrixUnit_smul {ι : Type*} [DecidableEq ι]
    (hsurj : Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V))
    (b : Module.Basis ι k V) (i j : ι) :
    ∃ a : A, ∀ l : ι, a • b l = if l = j then b i else 0 := by
  obtain ⟨a, ha⟩ := hsurj (b.constr k fun l : ι ↦ if l = j then b i else 0)
  exact ⟨a, fun l ↦ by simpa [Module.Basis.constr_basis] using LinearMap.congr_fun ha (b l)⟩

private def sliceSubmodule (v₀ : V) (U : Submodule (A ⊗[k] B) (V ⊗[k] W)) : Submodule B W where
  carrier := {w : W | v₀ ⊗ₜ[k] w ∈ U}
  zero_mem' := by simp [TensorProduct.tmul_zero, U.zero_mem]
  add_mem' {w₁ w₂} hw₁ hw₂ := by
    change v₀ ⊗ₜ[k] (w₁ + w₂) ∈ U; rw [TensorProduct.tmul_add]; exact U.add_mem hw₁ hw₂
  smul_mem' c w hw := by
    change v₀ ⊗ₜ[k] (c • w) ∈ U
    have hsmul : ((1 : A) ⊗ₜ[k] c) • (v₀ ⊗ₜ[k] w) = v₀ ⊗ₜ[k] (c • w) := by simp
    rw [← hsmul]; exact U.smul_mem ((1 : A) ⊗ₜ[k] c) hw

private theorem decompose_sum_basis_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k V) (z : V ⊗[k] W) :
    (∑ i : ι, b i ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b z i) = z := by
  have hsymm := (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply z
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype] at hsymm
  · exact hsymm
  · exact fun i ↦ TensorProduct.tmul_zero W (b i)

private theorem mem_range_tensorPairMap_subtype_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι k V) (W₀ : Submodule B W) (z : V ⊗[k] W) :
    z ∈ LinearMap.range
        (TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) W₀.subtype) ↔
      ∀ i : ι, TensorProduct.equivFinsuppOfBasisLeft b z i ∈ W₀ := by
  let := Fintype.ofFinite ι
  refine ⟨?_, fun hz ↦ ⟨∑ i : ι, b i ⊗ₜ[k] ⟨TensorProduct.equivFinsuppOfBasisLeft b z i, hz i⟩,
      by simp [decompose_sum_basis_left b z]⟩⟩
  rintro ⟨x, rfl⟩ i
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [TauCeti.BialgebraModule.tensorPairMap_tmul, LinearMap.id_apply, Submodule.coe_subtype,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    exact (W₀.restrictScalars k).smul_mem (b.repr v i) w.property
  | add x y hx hy => rw [map_add, map_add, add_apply]; exact W₀.add_mem hx hy

private theorem matrixUnit_smul_decompose {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι k V) {a : A} {i j : ι}
    (ha : ∀ l : ι, a • b l = if l = j then b i else 0) (z : V ⊗[k] W) :
    (a ⊗ₜ[k] (1 : B)) • z = b i ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b z j := by
  let := Fintype.ofFinite ι
  conv_lhs => rw [← decompose_sum_basis_left b z]
  rw [Finset.smul_sum]
  have hterm : ∀ l : ι,
      (a ⊗ₜ[k] (1 : B)) • (b l ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b z l) =
        if l = j then b i ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b z j else 0 := fun l ↦ by
    rw [TauCeti.BialgebraModule.tensorPairModule_smul_tmul, one_smul, ha l]
    split_ifs with hlj
    · subst hlj; rfl
    · simp
  simp [hterm]

private noncomputable def tensorEndAlgHom :
    Module.End B W →ₐ[k] Module.End (A ⊗[k] B) (V ⊗[k] W) where
  toFun g := TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) g
  map_one' := TauCeti.BialgebraModule.tensorPairMap_id k (A := A) (B := B) (M := V) (N := W)
  map_mul' g₁ g₂ := by
    change TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) (g₁ ∘ₗ g₂) =
      TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) g₁ ∘ₗ
        TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) g₂
    rw [TauCeti.BialgebraModule.tensorPairMap_comp, LinearMap.id_comp]
  map_zero' := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v w => simp
    | add x y hx hy => simp [hx, hy]
  map_add' g₁ g₂ := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v w => simp [TensorProduct.tmul_add]
    | add x y hx hy =>
      rw [map_add, hx, hy, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
        map_add, map_add, add_add_add_comm]
  commutes' r := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      rw [Module.algebraMap_end_apply, TauCeti.BialgebraModule.tensorPairMap_tmul,
        LinearMap.id_apply, Module.algebraMap_end_apply, TensorProduct.tmul_smul]
    | add x y hx hy => simp [hx, hy]

end ExternalTensorHelpers

section ExternalTensor

variable {k : Type u} {A : Type v} {B : Type v'} {V : Type w} {W : Type w'}
  [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [Module B W] [IsScalarTower k B W]

attribute [local instance] TauCeti.BialgebraModule.tensorPairModule
  TauCeti.BialgebraModule.tensorPairIsScalarTower

/-- **External tensor submodule lattice isomorphism**: for a finite-dimensional Schur-split simple
left $A$-module $V$ and any left $B$-module $W$, mapping $W_0 \subseteq W$ to the image of
$V \otimes_k W_0 \to V \otimes_k W$ defines an order isomorphism
$\mathrm{Sub}_B(W) \simeq \mathrm{Sub}_{A \otimes_k B}(V \otimes_k W)$. -/
noncomputable def IsSchurSplit.tensorSubmoduleOrderIso (hV : IsSchurSplit k A V) :
    Submodule B W ≃o
      @Submodule (A ⊗[k] B) (V ⊗[k] W) _ _
        (TauCeti.BialgebraModule.tensorPairModule k V W) :=
  have := hV.nontrivial
  let b := Module.finBasis k V
  let i₀ : Fin (Module.finrank k V) := ⟨0, Module.finrank_pos⟩
  { toFun := fun W₀ ↦
      LinearMap.range
        (TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) W₀.subtype)
    invFun := sliceSubmodule (b i₀)
    left_inv := fun W₀ ↦ by
      ext w
      change b i₀ ⊗ₜ[k] w ∈ LinearMap.range
          (TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) W₀.subtype) ↔
        w ∈ W₀
      rw [mem_range_tensorPairMap_subtype_iff b W₀]
      refine ⟨fun h ↦ by simpa [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply] using h i₀,
        fun hw i ↦ ?_⟩
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
      exact (W₀.restrictScalars k).smul_mem (b.repr (b i₀) i) hw
    right_inv := fun U ↦ by
      ext z
      rw [mem_range_tensorPairMap_subtype_iff b (sliceSubmodule (b i₀) U)]
      refine ⟨fun hz ↦ ?_, fun hz j ↦ ?_⟩
      · rw [← decompose_sum_basis_left b z]
        refine Submodule.sum_mem U fun j _ ↦ ?_
        obtain ⟨a, ha⟩ := exists_matrixUnit_smul hV.lsmul_surjective b j i₀
        have hj : b i₀ ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b z j ∈ U := hz j
        have hsmul : (a ⊗ₜ[k] (1 : B)) •
            (b i₀ ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b z j) =
            b j ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b z j := by simp [ha i₀]
        rw [← hsmul]; exact U.smul_mem (a ⊗ₜ[k] (1 : B)) hj
      · obtain ⟨a, ha⟩ := exists_matrixUnit_smul hV.lsmul_surjective b i₀ j
        change b i₀ ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b z j ∈ U
        rw [← matrixUnit_smul_decompose (B := B) b ha z]
        exact U.smul_mem (a ⊗ₜ[k] (1 : B)) hz
    map_rel_iff' := fun {W₁ W₂} ↦ by
      refine ⟨fun h w hw ↦ ?_, fun h _ hz ↦ ?_⟩
      · have hmem : b i₀ ⊗ₜ[k] w ∈ LinearMap.range
            (TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) W₁.subtype) :=
          ⟨b i₀ ⊗ₜ[k] ⟨w, hw⟩, by simp⟩
        have hmem₂ := (mem_range_tensorPairMap_subtype_iff b W₂ _).mp (h hmem) i₀
        simpa [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply] using hmem₂
      · rcases hz with ⟨x, rfl⟩
        refine ⟨(TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V)
            (Submodule.inclusion h)) x, ?_⟩
        rw [← LinearMap.comp_apply, TauCeti.BialgebraModule.tensorPairMap_comp, LinearMap.id_comp,
          Submodule.subtype_comp_inclusion] }

/-- Evaluation formula for `Module.IsSchurSplit.tensorSubmoduleOrderIso` on a $B$-submodule
$W_0 \subseteq W$. -/
@[simp, grind =]
theorem IsSchurSplit.tensorSubmoduleOrderIso_apply (hV : IsSchurSplit k A V) (W₀ : Submodule B W) :
    hV.tensorSubmoduleOrderIso (W := W) W₀ =
      LinearMap.range
        (TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) W₀.subtype) := by rfl

/-- Inverse evaluation of `Module.IsSchurSplit.tensorSubmoduleOrderIso` slices an
$(A \otimes_k B)$-submodule along the first canonical basis vector of $V$. -/
@[simp]
theorem IsSchurSplit.mem_tensorSubmoduleOrderIso_symm_apply_iff (hV : IsSchurSplit k A V)
    (U : Submodule (A ⊗[k] B) (V ⊗[k] W)) {w : W} :
    have _ : Nontrivial V := hV.nontrivial
    w ∈ (hV.tensorSubmoduleOrderIso (W := W)).symm U ↔
      Module.finBasis k V ⟨0, Module.finrank_pos⟩ ⊗ₜ[k] w ∈ U := by rfl

/-- **External tensor simplicity criterion**: for a finite-dimensional Schur-split simple left
$A$-module $V$ and any left $B$-module $W$, the external tensor product $V \otimes_k W$ is simple
over $A \otimes_k B$ if and only if $W$ is simple over $B$. -/
theorem IsSchurSplit.isSimpleModule_tensorProduct_iff (hV : IsSchurSplit k A V) :
    IsSimpleModule (A ⊗[k] B) (V ⊗[k] W) ↔ IsSimpleModule B W := by
  rw [isSimpleModule_iff (A ⊗[k] B) (V ⊗[k] W), isSimpleModule_iff B W]
  exact (hV.tensorSubmoduleOrderIso (W := W)).symm.isSimpleOrder_iff

private theorem tensorEndAlgHom_bijective (hV : IsSchurSplit k A V) :
    Function.Bijective (tensorEndAlgHom (k := k) (A := A) (B := B) (V := V) (W := W)) := by
  have := hV.nontrivial
  let b := Module.finBasis k V
  let i₀ : Fin (Module.finrank k V) := ⟨0, Module.finrank_pos⟩
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun T ↦ ?_⟩
  · ext w
    have hgw := LinearMap.congr_fun hg (b i₀ ⊗ₜ[k] w)
    simp only [tensorEndAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TauCeti.BialgebraModule.tensorPairMap_tmul, LinearMap.id_apply] at hgw
    have hcoord := congrArg (fun z ↦ TensorProduct.equivFinsuppOfBasisLeft b z i₀) hgw
    simpa [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply] using hcoord
  · obtain ⟨a₀₀, ha₀₀⟩ := exists_matrixUnit_smul hV.lsmul_surjective b i₀ i₀
    let g_fun : W → W := fun w ↦ TensorProduct.equivFinsuppOfBasisLeft b (T (b i₀ ⊗ₜ[k] w)) i₀
    have hT_i₀ : ∀ w : W, T (b i₀ ⊗ₜ[k] w) = b i₀ ⊗ₜ[k] g_fun w := fun w ↦ by
      have hb₀ : (a₀₀ ⊗ₜ[k] (1 : B)) • (b i₀ ⊗ₜ[k] w) = b i₀ ⊗ₜ[k] w := by simp [ha₀₀ i₀]
      calc
        T (b i₀ ⊗ₜ[k] w) = T ((a₀₀ ⊗ₜ[k] (1 : B)) • (b i₀ ⊗ₜ[k] w)) := by rw [hb₀]
        _ = (a₀₀ ⊗ₜ[k] (1 : B)) • T (b i₀ ⊗ₜ[k] w) := T.map_smul _ _
        _ = b i₀ ⊗ₜ[k] g_fun w := matrixUnit_smul_decompose b ha₀₀ (T (b i₀ ⊗ₜ[k] w))
    let g : Module.End B W :=
      { toFun := g_fun
        map_add' := fun w₁ w₂ ↦ by simp only [g_fun, TensorProduct.tmul_add, map_add,
          add_apply]
        map_smul' := fun c w ↦ by
          have hc : b i₀ ⊗ₜ[k] g_fun (c • w) = b i₀ ⊗ₜ[k] (c • g_fun w) := by
            calc
              b i₀ ⊗ₜ[k] g_fun (c • w) = T (b i₀ ⊗ₜ[k] (c • w)) := (hT_i₀ (c • w)).symm
              _ = T (((1 : A) ⊗ₜ[k] c) • (b i₀ ⊗ₜ[k] w)) := by simp
              _ = ((1 : A) ⊗ₜ[k] c) • T (b i₀ ⊗ₜ[k] w) := T.map_smul _ _
              _ = ((1 : A) ⊗ₜ[k] c) • (b i₀ ⊗ₜ[k] g_fun w) := by rw [hT_i₀ w]
              _ = b i₀ ⊗ₜ[k] (c • g_fun w) := by simp
          have hcoord := congrArg (fun z ↦ TensorProduct.equivFinsuppOfBasisLeft b z i₀) hc
          simpa [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply] using hcoord }
    refine ⟨g, LinearMap.ext fun z ↦ ?_⟩
    rw [← decompose_sum_basis_left b z, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨ai₀, hai₀⟩ := exists_matrixUnit_smul hV.lsmul_surjective b i i₀
    let wi := TensorProduct.equivFinsuppOfBasisLeft b z i
    have hbi : (ai₀ ⊗ₜ[k] (1 : B)) • (b i₀ ⊗ₜ[k] wi) = b i ⊗ₜ[k] wi := by simp [hai₀ i₀]
    have hg_apply :
        tensorEndAlgHom (k := k) (A := A) (B := B) (V := V) (W := W) g (b i ⊗ₜ[k] wi) =
          b i ⊗ₜ[k] g_fun wi := by simp [tensorEndAlgHom, g]
    calc
      tensorEndAlgHom g (b i ⊗ₜ[k] wi) = b i ⊗ₜ[k] g_fun wi := hg_apply
      _ = (ai₀ ⊗ₜ[k] (1 : B)) • (b i₀ ⊗ₜ[k] g_fun wi) := by simp [hai₀ i₀]
      _ = (ai₀ ⊗ₜ[k] (1 : B)) • T (b i₀ ⊗ₜ[k] wi) := by rw [hT_i₀ wi]
      _ = T ((ai₀ ⊗ₜ[k] (1 : B)) • (b i₀ ⊗ₜ[k] wi)) := (T.map_smul _ _).symm
      _ = T (b i ⊗ₜ[k] wi) := by rw [hbi]

/-- **External tensor endomorphism algebra isomorphism**: for a finite-dimensional Schur-split
simple left $A$-module $V$ and any left $B$-module $W$, sending $g \in \mathrm{End}_B(W)$ to
$\mathrm{id}_V \otimes_k g$ gives a $k$-algebra isomorphism
$\mathrm{End}_B(W) \simeq_k \mathrm{End}_{A \otimes_k B}(V \otimes_k W)$. -/
noncomputable def IsSchurSplit.tensorEndAlgEquiv (hV : IsSchurSplit k A V) :
    Module.End B W ≃ₐ[k] Module.End (A ⊗[k] B) (V ⊗[k] W) :=
  AlgEquiv.ofBijective tensorEndAlgHom (tensorEndAlgHom_bijective hV)

/-- Definitional formula for `Module.IsSchurSplit.tensorEndAlgEquiv` via
`TauCeti.BialgebraModule.tensorPairMap`. -/
theorem IsSchurSplit.tensorEndAlgEquiv_def (hV : IsSchurSplit k A V) (g : Module.End B W) :
    hV.tensorEndAlgEquiv g =
      TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : V →ₗ[A] V) g := by rfl

/-- On pure tensors, `hV.tensorEndAlgEquiv g` sends $v \otimes w$ to $v \otimes g(w)$. -/
@[simp, grind =]
theorem IsSchurSplit.tensorEndAlgEquiv_apply_tmul (hV : IsSchurSplit k A V) (g : Module.End B W)
    (v : V) (w : W) :
    hV.tensorEndAlgEquiv g (v ⊗ₜ[k] w) = v ⊗ₜ[k] g w := by
  rw [hV.tensorEndAlgEquiv_def, TauCeti.BialgebraModule.tensorPairMap_tmul, LinearMap.id_apply]

/-- **Closure of Schur splitting under external tensor products**: if $V$ is a finite-dimensional
Schur-split left $A$-module over $k$ and $W$ is a Schur-split left $B$-module over $k$, then
$V \otimes_k W$ is Schur-split over $k$ as a left $(A \otimes_k B)$-module. -/
theorem IsSchurSplit.tensorProduct (hV : IsSchurSplit k A V) (hW : IsSchurSplit k B W) :
    IsSchurSplit k (A ⊗[k] B) (V ⊗[k] W) := by
  refine ⟨hV.isSimpleModule_tensorProduct_iff.mpr hW.isSimpleModule, fun T ↦ ?_⟩
  obtain ⟨c, hc⟩ := hW.algebraMap_end_surjective ((hV.tensorEndAlgEquiv (W := W)).symm T)
  exact ⟨c, (hV.tensorEndAlgEquiv (W := W)).symm.injective ((AlgEquiv.commutes _ c).trans hc)⟩

end ExternalTensor

end Module

/-! ### Nontrivial separation witnesses over $\mathbb{Q}$ -/

namespace Matrix

/-- Over $\mathbb{Q}$, the natural $2$-dimensional column representation $\mathbb{Q}^2$ of
$M_2(\mathbb{Q})$ is Schur-split over $\mathbb{Q}$. -/
theorem isSchurSplit_fin_two_rat :
    Module.IsSchurSplit ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) := by
  rw [Module.isSchurSplit_iff_lsmul_surjective]
  intro T
  refine ⟨(Matrix.toLinAlgEquiv' :
      Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)).symm T,
    LinearMap.ext fun v ↦ funext fun i ↦ ?_⟩
  have h := LinearMap.congr_fun
    ((Matrix.toLinAlgEquiv' :
      Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)).apply_symm_apply T) v
  simpa only [Algebra.lsmul_apply, Matrix.smul_eq_mulVec, Matrix.toLinAlgEquiv'_apply] using
    congrFun h i

end Matrix

namespace QuadraticAlgebra

private theorem fact_not_isSquare_neg_one_rat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by linarith [mul_self_nonneg r]⟩

/-- Over $\mathbb{Q}$, the Gaussian rational field
$\mathbb{Q}[i] = \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,(-1)\,0$ acting on itself by left
multiplication is a simple left module. -/
theorem isSimpleModule_neg_one_zero_rat :
    IsSimpleModule (QuadraticAlgebra ℚ (-1) 0) (QuadraticAlgebra ℚ (-1) 0) := by
  have : Fact (¬ IsSquare (-1 : ℚ)) := fact_not_isSquare_neg_one_rat
  infer_instance

/-- Over $\mathbb{Q}$, $\mathbb{Q}[i] = \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,(-1)\,0$ acting on
itself is simple and $2$-dimensional over $\mathbb{Q}$, yet is **not** Schur-split over
$\mathbb{Q}$. -/
theorem not_isSchurSplit_neg_one_zero_rat :
    ¬ Module.IsSchurSplit ℚ (QuadraticAlgebra ℚ (-1) 0) (QuadraticAlgebra ℚ (-1) 0) := fun h ↦ by
  have h1 := h.finrank_eq_one_of_isMulCommutative
  rw [QuadraticAlgebra.finrank_eq_two (-1 : ℚ) 0] at h1; omega

end QuadraticAlgebra

namespace Module

/-- Active positive and negative separation witnesses over $\mathbb{Q}$: $M_2(\mathbb{Q})$ acting on
$\mathbb{Q}^2$ is a $2$-dimensional Schur-split simple module over $\mathbb{Q}$, whereas
$\mathbb{Q}[i]$ acting on itself is a $2$-dimensional simple module over $\mathbb{Q}$ that fails to
be Schur-split. -/
theorem exists_isSchurSplit_and_exists_not_isSchurSplit_rat :
    (IsSchurSplit ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) ∧
        FiniteDimensional ℚ (Fin 2 → ℚ) ∧
        Module.finrank ℚ (Fin 2 → ℚ) = 2) ∧
      (IsSimpleModule (QuadraticAlgebra ℚ (-1) 0) (QuadraticAlgebra ℚ (-1) 0) ∧
        FiniteDimensional ℚ (QuadraticAlgebra ℚ (-1) 0) ∧
        Module.finrank ℚ (QuadraticAlgebra ℚ (-1) 0) = 2 ∧
        ¬ IsSchurSplit ℚ (QuadraticAlgebra ℚ (-1) 0) (QuadraticAlgebra ℚ (-1) 0)) :=
  ⟨⟨Matrix.isSchurSplit_fin_two_rat, inferInstance, Module.finrank_fin_fun ℚ⟩,
    ⟨QuadraticAlgebra.isSimpleModule_neg_one_zero_rat, inferInstance,
      QuadraticAlgebra.finrank_eq_two (-1 : ℚ) 0,
      QuadraticAlgebra.not_isSchurSplit_neg_one_zero_rat⟩⟩

end Module

end
