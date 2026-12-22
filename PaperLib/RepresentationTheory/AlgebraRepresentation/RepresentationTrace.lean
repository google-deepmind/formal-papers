module

public import PaperLib.Algebra.Algebra.CyclicQuotient
public import PaperLib.RepresentationTheory.AlgebraRepresentation.Contragredient
public import PaperLib.RepresentationTheory.AlgebraRepresentation.OuterTwist
public import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RingTheory.CompositionSeries.Additivity

import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.LinearAlgebra.Trace.Pi

/-!
# Algebra Representation Traces, Cyclic Descent, and Split Central Character Bridges

Let $k$ be a commutative ring or field and let $A$ be an associative unital $k$-algebra. This
module establishes the arbitrary-field Schur-splitting and split central character bridges for
homomorphism/automorphism twists (`Algebra.TwistModule`) and contragredient duals
(`Algebra.Contragredient`), introduces the representation trace functional
$\tau_M : A \to_k k$ (`Algebra.repTrace`) together with its universal cyclic descent
$\overline{\tau}_M : A / [A, A]_k \to_k k$ (`Algebra.cyclicRepTrace`), and develops the complete
structural calculus of algebra representation traces across short exact sequences, composition
series, Jordan--Hölder multiplicities, external tensor products, automorphism twists, and
contragredient duals:

1. **Arbitrary-field `Module.IsSchurSplit` and split central character bridges**:
   invariance of `Module.IsSchurSplit` under surjective scalar restriction
   (`Algebra.TwistModule.isSchurSplit_iff_of_surjective`) and algebra automorphisms
   (`Algebra.TwistModule.isSchurSplit_iff`, `Module.IsSchurSplit.twistModule`), equivariance and
   `TauCeti.OuterAlgAut` coset invariance of split central characters over arbitrary fields
   (`Module.IsSchurSplit.centralCharacter_twistModule`,
   `Module.IsSchurSplit.centralCharacter_twistModule_eq_of_outerAlgAutMk_eq`), arbitrary-field
   coordinate-projection separation on $k \times k$ (including over $\mathbb{Q}$), and
   contragredient preservation of Schur splitting and split central characters over arbitrary
   fields (`Algebra.Contragredient.isSchurSplit_iff`, `Module.IsSchurSplit.contragredient`,
   `Module.IsSchurSplit.centralCharacter_contragredient`).
2. **Algebra representation trace and cyclic quotient descent**:
   definition of `Algebra.repTrace k A M : A →ₗ[k] k` as $\mathrm{tr}_k \circ \rho_M$, cyclic
   commutation `Algebra.repTrace_mul_comm`, vanishing on `TauCeti.commutatorSubmodule k A`
   (`Algebra.repTrace_eq_zero_of_mem_commutatorSubmodule`), universal descent
   `Algebra.cyclicRepTrace k A M : TauCeti.cyclicQuotient k A →ₗ[k] k`, and faithfulness of cyclic
   descent (`Algebra.cyclicRepTrace_eq_iff`).
3. **Structural calculus of algebra representation traces**:
   identity evaluation $\tau_M(1_A) = \mathrm{finrank}_k M$ and scalar evaluation on finite free
   $k$-modules (`Algebra.repTrace_one`, `Algebra.repTrace_algebraMap`), subsingleton vanishing
   (`Algebra.repTrace_subsingleton`), $A$-linear isomorphism invariance (`Algebra.repTrace_congr`,
   `Algebra.cyclicRepTrace_congr`), short exact sequence $k$-freeness and trace additivity
   (`Algebra.free_of_exact`, `Algebra.repTrace_eq_add_of_exact`,
   `Algebra.repTrace_submodule_add_quotient`, `Algebra.repTrace_prod`, `Algebra.repTrace_pi`),
   composition-series filtration sums (`Algebra.repTrace_eq_sum_compositionSeries`),
   Jordan--Hölder multiplicity expansions (`Algebra.repTrace_eq_sum_compositionSeries_of_factors`,
   `Algebra.repTrace_eq_sum_jordanHolderMultiplicity`), external tensor multiplicativity
   (`Algebra.repTrace_tensorProduct_tmul`), homomorphism/inner/outer-twist trace identities
   (`Algebra.repTrace_twistModule_apply`, `Algebra.repTrace_twistModule_conjAlgAut`,
   `Algebra.repTrace_twistModule_eq_of_outerAlgAutMk_eq`), contragredient trace invariance
   (`Algebra.repTrace_contragredient_op`), and active separation witnesses over $\mathbb{Q}$.

## Main declarations

* `Algebra.TwistModule.isSchurSplit_iff_of_surjective`, `Algebra.TwistModule.isSchurSplit_iff`,
  `Module.IsSchurSplit.twistModule`, `Module.IsSchurSplit.centralCharacter_twistModule`,
  `Module.IsSchurSplit.centralCharacter_twistModule_eq_of_outerAlgAutMk_eq`: arbitrary-field
  Schur-splitting and split central character equivariance for twisted modules.
* `Module.IsSchurSplit.self`, `Algebra.TwistModule.isSchurSplit_fst`,
  `Algebra.TwistModule.isSchurSplit_snd`,
  `Algebra.TwistModule.centralCharacter_isSchurSplit_fst_fstIdempotentCenter`,
  `Algebra.TwistModule.centralCharacter_isSchurSplit_snd_fstIdempotentCenter`,
  `Algebra.TwistModule.centralCharacter_isSchurSplit_prodCommTwistFst_fstIdempotentCenter`:
  arbitrary-field split central character separation on $k \times k$.
* `Algebra.Contragredient.isSchurSplit_iff`, `Module.IsSchurSplit.contragredient`,
  `Module.IsSchurSplit.centralCharacter_contragredient`: contragredient Schur-splitting and split
  central character compatibility over arbitrary fields.
* `Algebra.repTrace`, `Algebra.repTrace_def`, `Algebra.repTrace_apply`,
  `Algebra.repTrace_mul_comm`, `Algebra.repTrace_eq_zero_of_mem_commutatorSubmodule`,
  `Algebra.cyclicRepTrace`, `Algebra.cyclicRepTrace_def`, `Algebra.cyclicRepTrace_mk`,
  `Algebra.cyclicRepTrace_comp_mk`, `Algebra.cyclicRepTrace_eq_iff`: algebra representation trace
  and cyclic quotient descent.
* `Algebra.repTrace_one`, `Algebra.repTrace_algebraMap`, `Algebra.repTrace_subsingleton`,
  `Algebra.repTrace_congr`, `Algebra.cyclicRepTrace_congr`: rank at $1_A$, scalar evaluation, and
  isomorphism invariance.
* `Algebra.free_of_exact`, `Algebra.repTrace_eq_add_of_exact`,
  `Algebra.repTrace_submodule_add_quotient`, `Algebra.repTrace_prod`, `Algebra.repTrace_pi`,
  `Algebra.repTrace_eq_sum_compositionSeries`,
  `Algebra.repTrace_eq_sum_compositionSeries_of_factors`,
  `Algebra.repTrace_eq_sum_jordanHolderMultiplicity`: short exact freeness and additivity,
  products, composition-series sums, and Jordan--Hölder multiplicity expansion.
* `Algebra.repTrace_tensorProduct_tmul`, `Algebra.repTrace_twistModule_apply`,
  `Algebra.repTrace_twistModule`, `Algebra.repTrace_twistModule_conjAlgAut`,
  `Algebra.repTrace_twistModule_eq_of_outerAlgAutMk_eq`, `Algebra.repTrace_contragredient_op`,
  `Algebra.repTrace_fst_ne_repTrace_snd_rat`: external tensor multiplicativity, twist pullback,
  outer coset invariance, contragredient trace invariance, and rational non-vacuity witness.
-/

public section

open scoped TensorProduct

universe u v w u' v' w'

/-! ### 1. Arbitrary-field `Module.IsSchurSplit` bridges for `TwistModule` and `Contragredient` -/

namespace Algebra.TwistModule

section SurjectiveSchurSplit

variable {k : Type u} {A : Type v} {B : Type v'} {M : Type w}
  [CommSemiring k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]

/-- When $f : A \to_k B$ is surjective, `TwistModule f M` is Schur-split over $k$ as an $A$-module
if and only if $M$ is Schur-split over $k$ as a $B$-module. -/
theorem isSchurSplit_iff_of_surjective {f : A →ₐ[k] B} (hf : Function.Surjective f) :
    Module.IsSchurSplit k A (TwistModule f M) ↔ Module.IsSchurSplit k B M := by
  rw [Module.isSchurSplit_iff, Module.isSchurSplit_iff,
    isSimpleModule_iff_of_surjective hf, algebraMap_end_surjective_iff_of_surjective hf]

end SurjectiveSchurSplit

section AutSchurSplit

variable {k : Type u} {A : Type v} {M : Type w}
  [CommSemiring k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Twisting $M$ by a $k$-algebra automorphism $\varphi : A \simeq_k A$ preserves and reflects
`Module.IsSchurSplit`. -/
@[simp high]
theorem isSchurSplit_iff (φ : A ≃ₐ[k] A) :
    Module.IsSchurSplit k A (TwistModule φ.toAlgHom M) ↔ Module.IsSchurSplit k A M :=
  isSchurSplit_iff_of_surjective φ.surjective

end AutSchurSplit

end Algebra.TwistModule

namespace Module

section TwistSchurSplit

variable {k : Type u} {A : Type v} {M : Type w}
  [CommSemiring k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- If $M$ is Schur-split over $k$, its twist `Algebra.TwistModule φ.toAlgHom M` along any
$\varphi : A \simeq_k A$ is Schur-split over $k$. -/
theorem IsSchurSplit.twistModule (h : IsSchurSplit k A M) (φ : A ≃ₐ[k] A) :
    IsSchurSplit k A (Algebra.TwistModule φ.toAlgHom M) :=
  (Algebra.TwistModule.isSchurSplit_iff φ).mpr h

end TwistSchurSplit

section TwistCentralCharacter

variable {k : Type u} {A : Type v} {M : Type w}
  [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- **Twisted split central character formula** over an arbitrary field $k$: for a Schur-split left
$A$-module $M$ and $\varphi \in \mathrm{Aut}_k(A)$, the split central character of $_\varphi M$
pulls back along $\varphi|_{Z(A)}$ via $\omega_{{}_\varphi M}(z) = \omega_M(\varphi(z))$. -/
theorem IsSchurSplit.centralCharacter_twistModule (h : IsSchurSplit k A M) (φ : A ≃ₐ[k] A)
    (z : Subalgebra.center k A) :
    (h.twistModule φ).centralCharacter z =
      h.centralCharacter (TauCeti.centerCongrMonoidHom k A φ z) := by
  refine (h.twistModule φ).centralCharacter_eq_of_smul_eq fun x ↦ ?_
  rw [← Algebra.TwistModule.symm_of_apply φ.toAlgHom M x]
  exact Algebra.TwistModule.smul_of_eq_of_centerCongr_smul_eq φ
    (h.smul_eq_centralCharacter_smul (TauCeti.centerCongrMonoidHom k A φ z)
      ((Algebra.TwistModule.of φ.toAlgHom M).symm x))

/-- **Outer invariance of split central characters** over an arbitrary field $k$: if
$\varphi, \psi \in \mathrm{Aut}_k(A)$ represent the same class in $\mathrm{Out}_k(A)$, then
$_\varphi M$ and $_\psi M$ have identical split central characters. -/
theorem IsSchurSplit.centralCharacter_twistModule_eq_of_outerAlgAutMk_eq (h : IsSchurSplit k A M)
    {φ ψ : A ≃ₐ[k] A} (ho : TauCeti.outerAlgAutMk k A φ = TauCeti.outerAlgAutMk k A ψ) :
    (h.twistModule φ).centralCharacter = (h.twistModule ψ).centralCharacter := by
  have hc : TauCeti.centerCongrMonoidHom k A φ = TauCeti.centerCongrMonoidHom k A ψ := by
    rw [← TauCeti.outerAlgAutToCenterAut_comp_outerAlgAutMk, MonoidHom.comp_apply,
      MonoidHom.comp_apply, ho]
  ext z
  rw [h.centralCharacter_twistModule φ z, h.centralCharacter_twistModule ψ z, hc]

end TwistCentralCharacter

section FieldSelfSchurSplit

/-- Over any field $k$, the regular $1$-dimensional $k$-module $k$ is Schur-split over $k$. -/
theorem IsSchurSplit.self (k : Type u) [Field k] : IsSchurSplit k k k := by
  rw [isSchurSplit_iff_lsmul_surjective]
  intro T
  refine ⟨T 1, LinearMap.ext fun c ↦ ?_⟩
  have hT := T.map_smul c (1 : k)
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at hT
  simpa only [Algebra.lsmul_apply, smul_eq_mul] using hT.symm

end FieldSelfSchurSplit

end Module

namespace Algebra.TwistModule

section ProdArbitraryField

variable (k : Type u) [Field k]

/-- Over any field $k$, the first coordinate projection module `TwistModule (AlgHom.fst k k k) k`
over $k \times k$ is Schur-split over $k$. -/
theorem isSchurSplit_fst :
    Module.IsSchurSplit k (k × k) (TwistModule (AlgHom.fst k k k) k) :=
  (isSchurSplit_iff_of_surjective Prod.fst_surjective).mpr (Module.IsSchurSplit.self k)

/-- Over any field $k$, the second coordinate projection module `TwistModule (AlgHom.snd k k k) k`
over $k \times k$ is Schur-split over $k$. -/
theorem isSchurSplit_snd :
    Module.IsSchurSplit k (k × k) (TwistModule (AlgHom.snd k k k) k) :=
  (isSchurSplit_iff_of_surjective Prod.snd_surjective).mpr (Module.IsSchurSplit.self k)

/-- Over an arbitrary field $k$, the split central character of `TwistModule (AlgHom.fst k k k) k`
evaluates to $1$ at $(1, 0) \in Z(k \times k)$. -/
@[simp, grind =]
theorem centralCharacter_isSchurSplit_fst_fstIdempotentCenter :
    (isSchurSplit_fst k).centralCharacter (fstIdempotentCenter k) = 1 :=
  (isSchurSplit_fst k).centralCharacter_eq_of_ne_zero_of_smul_eq
    ((of _ k).map_ne_zero_iff.mpr one_ne_zero) (by
      simp only [smul_of, coe_fstIdempotentCenter, AlgHom.fst_apply, smul_eq_mul, mul_one,
        one_smul])

/-- Over an arbitrary field $k$, the split central character of `TwistModule (AlgHom.snd k k k) k`
evaluates to $0$ at $(1, 0) \in Z(k \times k)$. -/
@[simp, grind =]
theorem centralCharacter_isSchurSplit_snd_fstIdempotentCenter :
    (isSchurSplit_snd k).centralCharacter (fstIdempotentCenter k) = 0 :=
  (isSchurSplit_snd k).centralCharacter_eq_of_ne_zero_of_smul_eq
    ((of _ k).map_ne_zero_iff.mpr one_ne_zero) (by
      simp only [smul_of, coe_fstIdempotentCenter, AlgHom.snd_apply, smul_eq_mul, mul_one,
        map_zero, zero_smul])

/-- Over an arbitrary field $k$ (including $\mathbb{Q}$), twisting the first projection module on
$k \times k$ by `AlgEquiv.prodComm` changes its split central character value at $(1, 0)$ from $1$
to $0$. -/
theorem centralCharacter_isSchurSplit_prodCommTwistFst_fstIdempotentCenter :
    ((isSchurSplit_fst k).twistModule
      (AlgEquiv.prodComm : (k × k) ≃ₐ[k] (k × k))).centralCharacter
        (fstIdempotentCenter k) = 0 := by
  rw [(isSchurSplit_fst k).centralCharacter_twistModule]
  exact (isSchurSplit_fst k).centralCharacter_eq_of_ne_zero_of_smul_eq
    ((of _ k).map_ne_zero_iff.mpr one_ne_zero) (by
      rw [smul_of, TauCeti.centerCongrMonoidHom_apply]
      simp [Subalgebra.centerCongr_apply_coe (R := k) AlgEquiv.prodComm (fstIdempotentCenter k)])

end ProdArbitraryField

end Algebra.TwistModule

namespace Algebra.Contragredient

section SchurSplitBridge

variable {k : Type u} {A : Type v} {M : Type w}
  [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]

/-- Over an arbitrary field $k$, for any finite-dimensional left $A$-module $M$, its contragredient
dual $M^\vee$ is Schur-split over $k$ (as a left $A^{\mathrm{op}}$-module) if and only if $M$ is
Schur-split over $k$ (as a left $A$-module). -/
@[simp high]
theorem isSchurSplit_iff :
    Module.IsSchurSplit k Aᵐᵒᵖ (Contragredient k A M) ↔ Module.IsSchurSplit k A M := by
  rw [Module.isSchurSplit_iff, Module.isSchurSplit_iff,
    isSimpleModule_iff, surjective_algebraMap_end_iff]

end SchurSplitBridge

end Algebra.Contragredient

namespace Module

section ContragredientCentralCharacter

variable {k : Type u} {A : Type v} {M : Type w}
  [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]

/-- If a finite-dimensional left $A$-module $M$ over a field $k$ is Schur-split over $k$, its
contragredient dual `Algebra.Contragredient k A M` is Schur-split over $k$ as a left
$A^{\mathrm{op}}$-module. -/
theorem IsSchurSplit.contragredient (h : IsSchurSplit k A M) :
    IsSchurSplit k Aᵐᵒᵖ (Algebra.Contragredient k A M) :=
  Algebra.Contragredient.isSchurSplit_iff.mpr h

/-- **Contragredient split central character compatibility** over an arbitrary field $k$: for any
finite-dimensional Schur-split left $A$-module $M$ and $z \in Z(A)$,
$\omega_{M^\vee}(\mathrm{op}(z)) = \omega_M(z)$. -/
theorem IsSchurSplit.centralCharacter_contragredient (h : IsSchurSplit k A M)
    (z : Subalgebra.center k A) :
    h.contragredient.centralCharacter (Subalgebra.centerOpAlgEquiv k A z) =
      h.centralCharacter z :=
  h.contragredient.centralCharacter_eq_of_smul_eq
    ((Algebra.Contragredient.forall_op_smul_eq_smul_iff (z : A) (h.centralCharacter z)).mpr
      (h.smul_eq_centralCharacter_smul z))

end ContragredientCentralCharacter

end Module

/-! ### 2. Algebra representation trace and cyclic quotient descent -/

namespace Algebra

section RepTraceDef

variable (k : Type u) (A : Type v) (M : Type w)
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The **algebra representation trace** $\tau_M : A \to_k k$ of a left $A$-module $M$ over a
commutative ring $k$, defined as the $k$-linear composite of `Algebra.lsmul k k M` with
`LinearMap.trace k M`. -/
noncomputable def repTrace : A →ₗ[k] k :=
  (LinearMap.trace k M).comp (Algebra.lsmul k k M).toLinearMap

/-- Explicit composition definition of `Algebra.repTrace`. -/
theorem repTrace_def :
    repTrace k A M = (LinearMap.trace k M).comp (Algebra.lsmul k k M).toLinearMap := by rfl

/-- Evaluating `Algebra.repTrace k A M` at $a \in A$ gives the $k$-linear trace of the left
multiplication operator `Algebra.lsmul k k M a`. -/
@[simp, grind =]
theorem repTrace_apply (a : A) :
    repTrace k A M a = LinearMap.trace k M (Algebra.lsmul k k M a) := by rfl

variable {k A M}

/-- Cyclic commutation of the representation trace: $\tau_M(a b) = \tau_M(b a)$ for all
$a, b \in A$. -/
theorem repTrace_mul_comm (a b : A) :
    repTrace k A M (a * b) = repTrace k A M (b * a) := by
  rw [repTrace_apply, repTrace_apply, map_mul (Algebra.lsmul k k M), map_mul (Algebra.lsmul k k M),
    LinearMap.trace_mul_comm]

end RepTraceDef

section CyclicRepTrace

variable (k : Type u) (A : Type v) (M : Type w)
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

variable {k A M} in
/-- The representation trace $\tau_M$ vanishes on the commutator $k$-submodule
$[A, A]_k = \mathrm{span}_k\{a b - b a \mid a, b \in A\}$. -/
theorem repTrace_eq_zero_of_mem_commutatorSubmodule {x : A}
    (hx : x ∈ TauCeti.commutatorSubmodule k A) :
    repTrace k A M x = 0 :=
  LinearMap.mem_ker.mp
    (((TauCeti.commutatorSubmodule_le_ker_iff (repTrace k A M)).mpr repTrace_mul_comm) hx)

/-- The **cyclic representation trace** $\overline{\tau}_M : A / [A, A]_k \to_k k$ descended from
`Algebra.repTrace k A M` via `TauCeti.cyclicQuotientLift`. -/
noncomputable def cyclicRepTrace : TauCeti.cyclicQuotient k A →ₗ[k] k :=
  TauCeti.cyclicQuotientLift (repTrace k A M) repTrace_mul_comm

/-- Explicit `TauCeti.cyclicQuotientLift` characterization of `Algebra.cyclicRepTrace`. -/
theorem cyclicRepTrace_def :
    cyclicRepTrace k A M = TauCeti.cyclicQuotientLift (repTrace k A M) repTrace_mul_comm := by rfl

/-- Evaluating `Algebra.cyclicRepTrace k A M` on the cyclic quotient class of $a \in A$ equals
`Algebra.repTrace k A M a`. -/
@[simp, grind =]
theorem cyclicRepTrace_mk (a : A) :
    cyclicRepTrace k A M (TauCeti.cyclicQuotientMk k A a) = repTrace k A M a := by
  rw [cyclicRepTrace_def, TauCeti.cyclicQuotientLift_mk]

/-- Precomposing `Algebra.cyclicRepTrace k A M` with `TauCeti.cyclicQuotientMk k A` recovers
`Algebra.repTrace k A M`. -/
@[simp]
theorem cyclicRepTrace_comp_mk :
    (cyclicRepTrace k A M).comp (TauCeti.cyclicQuotientMk k A) = repTrace k A M := by
  rw [cyclicRepTrace_def, TauCeti.cyclicQuotientLift_comp_mk]

variable {k A M} in
/-- Two left $A$-modules have equal cyclic representation traces on $A / [A, A]_k$ if and only if
they have equal representation traces on $A$. -/
@[simp]
theorem cyclicRepTrace_eq_iff {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
    [IsScalarTower k A N] :
    cyclicRepTrace k A M = cyclicRepTrace k A N ↔ repTrace k A M = repTrace k A N :=
  ⟨fun h ↦ by rw [← cyclicRepTrace_comp_mk k A M, h, cyclicRepTrace_comp_mk],
    fun h ↦ TauCeti.cyclicQuotient_hom_ext fun a ↦ by
      rw [cyclicRepTrace_mk, cyclicRepTrace_mk, h]⟩

end CyclicRepTrace

/-! ### 3. Structural calculus of algebra representation traces -/

section BasicCalculus

variable {k : Type u} {A : Type v} {M : Type w}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- On a finite free $k$-module $M$, the representation trace at $1_A$ equals
$(\mathrm{finrank}_k M : k)$. -/
theorem repTrace_one [Module.Free k M] [Module.Finite k M] :
    repTrace k A M 1 = (Module.finrank k M : k) := by
  rw [repTrace_apply, map_one, LinearMap.trace_one]

/-- On a finite free $k$-module $M$, scalar elements $\mathrm{algebraMap}\,k\,A\,c$ act with trace
$c \cdot (\mathrm{finrank}_k M : k)$. -/
theorem repTrace_algebraMap [Module.Free k M] [Module.Finite k M] (c : k) :
    repTrace k A M (algebraMap k A c) = c * (Module.finrank k M : k) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, repTrace_one, smul_eq_mul]

/-- The representation trace of a subsingleton module vanishes identically. -/
@[simp]
theorem repTrace_subsingleton [Subsingleton M] : repTrace k A M = 0 := by
  ext a
  rw [repTrace_apply, Subsingleton.elim (Algebra.lsmul k k M a) 0, map_zero, LinearMap.zero_apply]

end BasicCalculus

section IsomorphismInvariance

variable {k : Type u} {A : Type v} {M : Type w} {N : Type w'}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- **Isomorphism invariance of representation traces**: an $A$-linear isomorphism
$e : M \simeq_A N$ identifies $\tau_M = \tau_N$. -/
theorem repTrace_congr (e : M ≃ₗ[A] N) : repTrace k A M = repTrace k A N := by
  ext a
  rw [repTrace_apply, repTrace_apply, ← LinearMap.trace_conj' _ (e.restrictScalars k)]
  congr 1
  ext n
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.restrictScalars_symm_apply, Algebra.lsmul_apply, map_smul, e.apply_symm_apply,
    Algebra.lsmul_apply]

end IsomorphismInvariance

section CyclicCongr

variable {k : Type u} {A : Type v} {M : Type w} {N : Type w'}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- **Isomorphism invariance of cyclic representation traces**: an $A$-linear isomorphism
$e : M \simeq_A N$ identifies $\overline{\tau}_M = \overline{\tau}_N$. -/
theorem cyclicRepTrace_congr (e : M ≃ₗ[A] N) : cyclicRepTrace k A M = cyclicRepTrace k A N :=
  cyclicRepTrace_eq_iff.mpr (repTrace_congr e)

end CyclicCongr

section ExactAndProducts

variable {k : Type u} {A : Type v} {M₁ : Type w} {M₂ : Type u'} {M₃ : Type v'}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup M₁] [Module k M₁] [Module A M₁] [IsScalarTower k A M₁]
  [AddCommGroup M₂] [Module k M₂] [Module A M₂] [IsScalarTower k A M₂]
  [AddCommGroup M₃] [Module k M₃] [Module A M₃] [IsScalarTower k A M₃]

/-- In a short exact sequence $0 \to M_1 \xrightarrow{i} M_2 \xrightarrow{p} M_3 \to 0$ of left
$A$-modules whose outer terms $M_1, M_3$ are free over $k$, the middle term $M_2$ is free over
$k$. -/
theorem free_of_exact [Module.Free k M₁] [Module.Free k M₃]
    {i : M₁ →ₗ[A] M₂} {p : M₂ →ₗ[A] M₃}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p) :
    Module.Free k M₂ := by
  let ik := i.restrictScalars k
  let pk := p.restrictScalars k
  obtain ⟨s, hs⟩ := pk.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨E, -, -⟩ := (show Function.Exact ik pk from hex).splitSurjectiveEquiv hi ⟨s, hs⟩
  exact Module.Free.of_equiv E.symm

/-- **Short exact additivity of representation traces**: if
$0 \to M_1 \xrightarrow{i} M_2 \xrightarrow{p} M_3 \to 0$ is exact with $M_2$ finite over $k$ and
$M_1, M_3$ free over $k$, then $\tau_{M_2} = \tau_{M_1} + \tau_{M_3}$. -/
theorem repTrace_eq_add_of_exact [Module.Finite k M₂] [Module.Free k M₁] [Module.Free k M₃]
    {i : M₁ →ₗ[A] M₂} {p : M₂ →ₗ[A] M₃}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p) :
    repTrace k A M₂ = repTrace k A M₁ + repTrace k A M₃ := by
  ext a
  rw [repTrace_apply, LinearMap.add_apply, repTrace_apply, repTrace_apply]
  exact LinearMap.trace_eq_add_of_exact (i := i.restrictScalars k) (π := p.restrictScalars k)
    hi hp hex (f := Algebra.lsmul k k M₂ a) (fN := Algebra.lsmul k k M₁ a)
    (fQ := Algebra.lsmul k k M₃ a)
    (LinearMap.ext fun m ↦ (i.map_smul a m).symm)
    (LinearMap.ext fun m ↦ p.map_smul a m)

/-- Additivity of representation traces on binary direct products $M_1 \times M_2$ of finite free
$k$-modules. -/
@[simp]
theorem repTrace_prod [Module.Free k M₁] [Module.Finite k M₁]
    [Module.Free k M₂] [Module.Finite k M₂] :
    repTrace k A (M₁ × M₂) = repTrace k A M₁ + repTrace k A M₂ :=
  repTrace_eq_add_of_exact LinearMap.inl_injective LinearMap.snd_surjective
    Function.Exact.inl_snd

/-- Additivity of representation traces across a finite indexed product $\prod_{i \in \iota} M_i$
of finite free $k$-modules. -/
@[simp]
theorem repTrace_pi {ι : Type w'} [Fintype ι] (M : ι → Type w)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module A (M i)]
    [∀ i, IsScalarTower k A (M i)] [∀ i, Module.Free k (M i)] [∀ i, Module.Finite k (M i)] :
    repTrace k A ((i : ι) → M i) = ∑ i : ι, repTrace k A (M i) := by
  ext a
  have hpi : Algebra.lsmul k k ((i : ι) → M i) a =
      LinearMap.piMap fun i ↦ Algebra.lsmul k k (M i) a := by
    ext x i; rfl
  rw [repTrace_apply, hpi, LinearMap.trace_piMap, LinearMap.sum_apply]
  rfl

end ExactAndProducts

section SubmoduleQuotient

variable {k : Type u} {A : Type v} {M : Type w}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Module.Finite k M]

/-- For an $A$-submodule $U \subseteq M$ of a $k$-finite module $M$ such that $U$ and $M / U$ are
free over $k$, $\tau_M = \tau_U + \tau_{M / U}$. -/
theorem repTrace_submodule_add_quotient (U : Submodule A M)
    [Module.Free k U] [Module.Free k (M ⧸ U)] :
    repTrace k A M = repTrace k A U + repTrace k A (M ⧸ U) :=
  repTrace_eq_add_of_exact U.injective_subtype (Submodule.mkQ_surjective U)
    (LinearMap.exact_subtype_mkQ U)

end SubmoduleQuotient

section CompositionSeriesAndMultiplicity

variable {k : Type u} {A : Type v} {M : Type w}
  [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]

/-- **Filtration additivity along a composition series**: over a field $k$, for any
finite-dimensional left $A$-module $M$ and any composition series $s$ of $M$ running from $\bot$ to
$\top$, $\tau_M$ equals the sum of the representation traces of its simple subquotient factors. -/
theorem repTrace_eq_sum_compositionSeries
    (s : CompositionSeries (Submodule A M)) (hs_bot : s.head = ⊥) (hs_top : s.last = ⊤) :
    repTrace k A M =
      ∑ r : Fin s.length,
        repTrace k A (↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) := by
  let f : Fin s.length → A →ₗ[k] k := fun r ↦
    repTrace k A (↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc))
  have hstep : ∀ i : Fin (s.length + 1),
      repTrace k A ↥(s i) =
          ∑ r : Fin i.val, f ⟨r.val, r.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩ := by
    intro i
    refine Fin.induction ?_ ?_ i
    · have h0 : s 0 = ⊥ := s.apply_zero.trans hs_bot
      have : Subsingleton ↥(s 0) := h0 ▸ inferInstance
      rw [repTrace_subsingleton (k := k) (A := A) (M := ↥(s 0))]
      exact (Finset.sum_empty (f :=
          fun r : Fin 0 ↦ f ⟨r.val, r.isLt.trans_le (Nat.zero_le _)⟩)).symm
    · intro j ih
      have : Module.Finite k ↥(s j.succ) :=
        Module.Finite.of_injective ((s j.succ).subtype.restrictScalars k)
          (s j.succ).injective_subtype
      let W : Submodule A ↥(s j.succ) := Submodule.comap (s j.succ).subtype (s j.castSucc)
      have hle : s j.castSucc ≤ s j.succ := (s.step j).le
      have hequiv : ↥W ≃ₗ[A] ↥(s j.castSucc) :=
        { toFun := fun x ↦ ⟨x.val.val, x.property⟩
          invFun := fun y ↦ ⟨⟨y.val, hle y.property⟩, y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [repTrace_submodule_add_quotient W, repTrace_congr hequiv, ih]
      exact (Fin.sum_univ_castSucc (n := j.val)
        (fun r : Fin (j.val + 1) ↦ f ⟨r.val, r.isLt.trans_le j.isLt⟩)).symm
  have htop' : s (Fin.last s.length) = ⊤ := s.apply_last.trans hs_top
  have hM : M ≃ₗ[A] ↥(s (Fin.last s.length)) :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ htop'.symm)
  rw [repTrace_congr hM, hstep (Fin.last s.length)]
  rfl

/-- **Jordan--Hölder multiplicity expansion along a given composition series**: if $S$ is a finite
family of pairwise non-isomorphic left $A$-modules covering every factor of a composition series
$s$ of $M$ from $\bot$ to $\top$, then $\tau_M = \sum_j [M : S_j] \cdot \tau_{S_j}$. -/
theorem repTrace_eq_sum_compositionSeries_of_factors
    (s : CompositionSeries (Submodule A M)) (hs_bot : s.head = ⊥) (hs_top : s.last = ⊤)
    {ι : Type u'} [Fintype ι] (S : ι → Type w')
    [∀ j, AddCommGroup (S j)] [∀ j, Module k (S j)] [∀ j, Module A (S j)]
    [∀ j, IsScalarTower k A (S j)]
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j))
    (hcov : ∀ r : Fin s.length, ∃ j : ι, TauCeti.IsCompositionFactorAt s r (S j)) :
    have _ : IsNoetherian A M := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A M := isArtinian_of_tower k inferInstance
    repTrace k A M =
      ∑ j : ι, (TauCeti.jordanHolderMultiplicity A M (S j) : k) • repTrace k A (S j) := by
  classical
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  rw [repTrace_eq_sum_compositionSeries s hs_bot hs_top]
  have hterm : ∀ r : Fin s.length,
      repTrace k A (↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) =
        ∑ j : ι, if TauCeti.IsCompositionFactorAt s r (S j) then repTrace k A (S j) else 0 := by
    intro r
    obtain ⟨j₀, hj₀⟩ := hcov r
    have hunique : ∀ j : ι, TauCeti.IsCompositionFactorAt s r (S j) ↔ j = j₀ := by
      intro j
      refine ⟨fun hj ↦ ?_, fun h ↦ h ▸ hj₀⟩
      by_contra hne
      obtain ⟨ej⟩ := TauCeti.isCompositionFactorAt_iff.mp hj
      obtain ⟨ej₀⟩ := TauCeti.isCompositionFactorAt_iff.mp hj₀
      exact (hnoniso hne).false (ej.symm.trans ej₀)
    obtain ⟨ej₀⟩ := TauCeti.isCompositionFactorAt_iff.mp hj₀
    simp_rw [hunique]
    rw [Finset.sum_ite_eq' Finset.univ j₀,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j₀)).elim, repTrace_congr ej₀]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity s hs_bot hs_top (S j),
    TauCeti.compositionMultiplicity_eq_sum_ite, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs
  · rw [Nat.cast_one, one_smul]
  · rw [Nat.cast_zero, zero_smul]

/-- **Intrinsic Jordan--Hölder multiplicity expansion of the representation trace**: over a field
$k$, if $M$ is finite-dimensional over $k$ and $S : \iota \to \mathrm{Type}\,{w'}$ is a finite
family of pairwise non-isomorphic left $A$-modules containing an isomorphic copy of every simple
left $A$-module $Q$ with $[M : Q] \ne 0$, then
$\tau_M = \sum_{j \in \iota} [M : S_j] \cdot \tau_{S_j}$. -/
theorem repTrace_eq_sum_jordanHolderMultiplicity
    {ι : Type u'} [Fintype ι] (S : ι → Type w')
    [∀ j, AddCommGroup (S j)] [∀ j, Module k (S j)] [∀ j, Module A (S j)]
    [∀ j, IsScalarTower k A (S j)]
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j))
    (hcov : ∀ (Q : Type w) [AddCommGroup Q] [Module A Q] [IsSimpleModule A Q],
      have _ : IsNoetherian A M := isNoetherian_of_tower k inferInstance
      have _ : IsArtinian A M := isArtinian_of_tower k inferInstance
      TauCeti.jordanHolderMultiplicity A M Q ≠ 0 → ∃ j : ι, Nonempty (Q ≃ₗ[A] S j)) :
    have _ : IsNoetherian A M := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A M := isArtinian_of_tower k inferInstance
    repTrace k A M =
      ∑ j : ι, (TauCeti.jordanHolderMultiplicity A M (S j) : k) • repTrace k A (S j) := by
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  obtain ⟨s, hs_bot, hs_top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
  refine repTrace_eq_sum_compositionSeries_of_factors s hs_bot hs_top S hnoniso fun r ↦ ?_
  let Q : Type w := ↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)
  have : IsSimpleModule A Q := TauCeti.isSimpleModule_subquotient s r
  have hne : TauCeti.jordanHolderMultiplicity A M Q ≠ 0 := by
    rw [TauCeti.jordanHolderMultiplicity_ne_zero_iff s hs_bot hs_top Q]
    exact ⟨r, TauCeti.isCompositionFactorAt_iff.mpr ⟨LinearEquiv.refl A Q⟩⟩
  obtain ⟨j, ⟨e⟩⟩ := hcov Q hne
  exact ⟨j, TauCeti.isCompositionFactorAt_iff.mpr ⟨e⟩⟩

end CompositionSeriesAndMultiplicity

section TensorTwistContragredient

/-- **External tensor multiplicativity of representation traces**: for finite free $k$-modules $M$
(over $A$) and $N$ (over $B$), the $(A \otimes_k B)$-representation trace on $M \otimes_k N$
satisfies $\tau_{M \otimes_k N}(a \otimes b) = \tau_M(a)\,\tau_N(b)$. -/
theorem repTrace_tensorProduct_tmul {k : Type u} {A : Type v} {B : Type v'}
    {M : Type w} {N : Type w'} [CommRing k]
    [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [Module.Free k M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]
    [Module.Free k N] [Module.Finite k N] (a : A) (b : B) :
    let _ : Module (A ⊗[k] B) (M ⊗[k] N) := TauCeti.BialgebraModule.tensorPairModule k M N
    have _ : IsScalarTower k (A ⊗[k] B) (M ⊗[k] N) :=
      TauCeti.BialgebraModule.tensorPairIsScalarTower k M N
    repTrace k (A ⊗[k] B) (M ⊗[k] N) (a ⊗ₜ[k] b) = repTrace k A M a * repTrace k B N b := by
  let _ : Module (A ⊗[k] B) (M ⊗[k] N) := TauCeti.BialgebraModule.tensorPairModule k M N
  have _ : IsScalarTower k (A ⊗[k] B) (M ⊗[k] N) :=
    TauCeti.BialgebraModule.tensorPairIsScalarTower k M N
  change LinearMap.trace k (M ⊗[k] N) (Algebra.lsmul k k (M ⊗[k] N) (a ⊗ₜ[k] b)) =
    repTrace k A M a * repTrace k B N b
  rw [repTrace_apply, repTrace_apply]
  have heq : (Algebra.lsmul k k (M ⊗[k] N) (a ⊗ₜ[k] b) : (M ⊗[k] N) →ₗ[k] (M ⊗[k] N)) =
      _root_.TensorProduct.map (Algebra.lsmul k k M a) (Algebra.lsmul k k N b) := by
    apply _root_.TensorProduct.ext'
    intro m n
    rw [Algebra.lsmul_apply, TauCeti.BialgebraModule.tensorPairModule_smul_tmul,
      _root_.TensorProduct.map_tmul, Algebra.lsmul_apply, Algebra.lsmul_apply]
  rw [heq, LinearMap.trace_tensorProduct']

/-- **Homomorphism pullback of representation traces**: restricting $M$ along $f : A' \to_k A$
pulls $\tau_M$ back via $\tau_{{}_f M}(a') = \tau_M(f(a'))$. -/
theorem repTrace_twistModule_apply {k : Type u} {A' : Type v'} {A : Type v} {M : Type w}
    [CommRing k] [Semiring A'] [Algebra k A'] [Semiring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (f : A' →ₐ[k] A) (a' : A') :
    repTrace k A' (TwistModule f M) a' = repTrace k A M (f a') := by
  rw [repTrace_apply, repTrace_apply, ← LinearMap.trace_conj' _ (TwistModule.of f M).symm]
  congr 1
  ext m
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, Algebra.lsmul_apply,
    TwistModule.smul_of, TwistModule.of_symm_apply, Algebra.lsmul_apply]

/-- Bundled linear-map form of homomorphism pullback for representation traces:
$\tau_{{}_f M} = \tau_M \circ f$. -/
theorem repTrace_twistModule {k : Type u} {A' : Type v'} {A : Type v} {M : Type w}
    [CommRing k] [Semiring A'] [Algebra k A'] [Semiring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] (f : A' →ₐ[k] A) :
    repTrace k A' (TwistModule f M) = (repTrace k A M).comp f.toLinearMap :=
  LinearMap.ext (repTrace_twistModule_apply f)

/-- **Inner automorphism invariance of representation traces**: twisting $M$ by unit conjugation
$\mathrm{Ad}_u \in \mathrm{Inn}_k(A)$ leaves $\tau_M$ unchanged. -/
@[simp]
theorem repTrace_twistModule_conjAlgAut {k : Type u} {A : Type v} {M : Type w}
    [CommRing k] [Semiring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] (u : Aˣ) :
    repTrace k A (TwistModule (conjAlgAut k A u).toAlgHom M) = repTrace k A M :=
  repTrace_congr (TwistModule.conjAlgAutEquiv u M)

/-- **Outer-coset invariance of representation traces**: if $\varphi, \psi \in \mathrm{Aut}_k(A)$
define the same class in $\mathrm{Out}_k(A)$, then $\tau_{{}_\varphi M} = \tau_{{}_\psi M}$. -/
theorem repTrace_twistModule_eq_of_outerAlgAutMk_eq {k : Type u} {A : Type v} {M : Type w}
    [CommRing k] [Semiring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    {φ ψ : A ≃ₐ[k] A} (h : TauCeti.outerAlgAutMk k A φ = TauCeti.outerAlgAutMk k A ψ) :
    repTrace k A (TwistModule φ.toAlgHom M) = repTrace k A (TwistModule ψ.toAlgHom M) := by
  obtain ⟨e⟩ := TwistModule.nonempty_linearEquiv_of_outerAlgAutMk_eq h M
  exact repTrace_congr e

/-- **Contragredient representation trace equality**: for any finite free $k$-module $M$ carrying a
compatible left $A$-action, $\tau_{M^\vee}(\mathrm{op}(a)) = \tau_M(a)$ for all $a \in A$. -/
theorem repTrace_contragredient_op {k : Type u} {A : Type v} {M : Type w}
    [CommRing k] [Semiring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [Module.Free k M] [Module.Finite k M] (a : A) :
    repTrace k Aᵐᵒᵖ (Contragredient k A M) (MulOpposite.op a) = repTrace k A M a := by
  rw [repTrace_apply, repTrace_apply,
    ← LinearMap.trace_conj' _ (Contragredient.equivDual k A M)]
  have hconj : (Contragredient.equivDual k A M).conj
      (Algebra.lsmul k k (Contragredient k A M) (MulOpposite.op a)) =
      Module.Dual.transpose (R := k) (Algebra.lsmul k k M a) := by
    ext φ m
    rw [LinearEquiv.conj_apply_apply, Algebra.lsmul_apply,
      Contragredient.equivDual_smul_apply, LinearEquiv.apply_symm_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply, Algebra.lsmul_apply]
  rw [hconj, LinearMap.trace_transpose']

end TensorTwistContragredient

/-! ### 4. Active separation witness over $\mathbb{Q}$ -/

/-- Non-vacuity and separation witness over $\mathbb{Q} \times \mathbb{Q}$: the two Schur-split
projection modules have nonzero distinct representation traces (and distinct cyclic representation
traces), evaluating at $(1, 0)$ to $1$ and $0$ respectively. -/
theorem repTrace_fst_ne_repTrace_snd_rat :
    repTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ) ((1 : ℚ), (0 : ℚ)) = 1 ∧
      repTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.snd ℚ ℚ ℚ) ℚ) ((1 : ℚ), (0 : ℚ)) = 0 ∧
      repTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ) ≠
        repTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.snd ℚ ℚ ℚ) ℚ) ∧
      cyclicRepTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ) ≠
        cyclicRepTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.snd ℚ ℚ ℚ) ℚ) := by
  have h1 : repTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ) ((1 : ℚ), (0 : ℚ)) = 1 := by
    rw [repTrace_twistModule_apply, AlgHom.fst_apply, repTrace_one, Module.finrank_self,
      Nat.cast_one]
  have h0 : repTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.snd ℚ ℚ ℚ) ℚ) ((1 : ℚ), (0 : ℚ)) = 0 := by
    rw [repTrace_twistModule_apply, AlgHom.snd_apply, map_zero]
  have hne : repTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ) ≠
      repTrace ℚ (ℚ × ℚ) (TwistModule (AlgHom.snd ℚ ℚ ℚ) ℚ) := fun h ↦
    one_ne_zero (h1.symm.trans ((LinearMap.congr_fun h ((1 : ℚ), (0 : ℚ))).trans h0))
  exact ⟨h1, h0, hne, mt cyclicRepTrace_eq_iff.mp hne⟩

end Algebra

end
