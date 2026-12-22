module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.CentralSimple.End
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Burnside's Theorem on Endomorphism Algebras and Squared-Dimension Bounds

This module formalizes Burnside's density theorem for finite-dimensional simple modules over
associative algebras over an algebraically closed field $k$, its split Wedderburn consequences and
sharp squared-dimension inequality $(\mathrm{dim}_k V)^2 \le \mathrm{dim}_k A$, invariant-subspace
criteria for full subalgebras of $\mathrm{End}_k(V)$ and $\mathrm{Mat}_{n \times n}(k)$, and
concrete nontrivial separation witnesses.

## Main definitions

- `PaperLib.IsSimpleModule.lsmulAlgEquivEnd`: canonical $k$-algebra isomorphism
  $A \simeq_k \mathrm{End}_k(V)$ for a faithful finite-dimensional simple $A$-module $V$ over an
  algebraically closed field $k$.
- `PaperLib.Submodule.compatibleEndSubalgebra`: unital $R$-subalgebra of $\mathrm{End}_R(V)$
  consisting of all endomorphisms stabilizing a submodule $W \le V$.

## Main results

- `PaperLib.isSimpleModule_of_toModuleEnd_surjective`,
  `PaperLib.isSimpleModule_of_lsmul_surjective`: sufficiency of surjective endomorphism action for
  module simplicity over a division ring or field.
- `PaperLib.IsSimpleModule.lsmul_surjective_of_isAlgClosed`,
  `PaperLib.IsSimpleModule.lsmul_range_eq_top_of_isAlgClosed`,
  `PaperLib.isSimpleModule_iff_lsmul_surjective_of_isAlgClosed`: Burnside's theorem for
  finite-dimensional simple algebra modules over an algebraically closed field.
- `PaperLib.IsSimpleModule.lsmul_bijective_of_faithful_of_isAlgClosed`,
  `PaperLib.IsSimpleModule.isSimpleRing_of_faithful_of_isAlgClosed`,
  `PaperLib.IsSimpleModule.finiteDimensional_left_of_faithful_of_isAlgClosed`,
  `PaperLib.IsSimpleModule.finrank_eq_sq_of_faithful_of_isAlgClosed`,
  `PaperLib.IsSimpleModule.finrank_sq_le_finrank_of_isAlgClosed`,
  `PaperLib.IsSimpleModule.finrank_sq_eq_finrank_iff_faithfulSMul_of_isAlgClosed`: split Wedderburn
  consequences and the squared-dimension bound $(\mathrm{dim}_k V)^2 \le \mathrm{dim}_k A$.
- `PaperLib.Subalgebra.isSimpleModule_iff_forall_invariant_eq_bot_or_top`,
  `PaperLib.Subalgebra.eq_top_iff_isSimpleModule`,
  `PaperLib.Subalgebra.eq_top_iff_forall_invariant_eq_bot_or_top`,
  `PaperLib.Matrix.subalgebra_eq_top_iff_isSimpleModule`,
  `PaperLib.Matrix.subalgebra_eq_top_iff_forall_mulVec_mem_eq_bot_or_top`: fullness criteria for
  subalgebras of $\mathrm{End}_k(V)$ and $\mathrm{Mat}_{n \times n}(k)$.
- `PaperLib.Matrix.faithfulSMul_fin_two`, `PaperLib.Matrix.isSimpleModule_fin_two`,
  `PaperLib.Submodule.compatibleEndSubalgebra_span_fin_two_ne_top`,
  `PaperLib.Subalgebra.exists_ne_top_and_not_isSimpleModule_fin_two`,
  `PaperLib.Complex.not_lsmul_real_surjective`,
  `PaperLib.Complex.burnside_counterexample_over_real`: concrete separation witnesses for
  irreducibility, proper stabilizer subalgebras, and failure over $\mathbb{R}$.

## References

- T. Y. Lam, *Lectures on Modules and Rings*, Springer, 1999, ISBN 0-387-98428-3,
  DOI `10.1007/978-1-4612-0525-8`.
- Nathan Jacobson, *Structure of Rings*, American Mathematical Society, 1956,
  DOI `10.1090/coll/037`.
- Benson Farb and R. Keith Dennis, *Noncommutative Algebra*, Springer, 1993, ISBN 0-387-94057-X,
  DOI `10.1007/978-1-4612-0889-1`.
- Victor I. Lomonosov and Peter Rosenthal, *The simplest proof of Burnside's theorem on matrix
  algebras*, Linear Algebra and its Applications **383** (2004), 45--47,
  DOI `10.1016/j.laa.2003.08.012`.
-/

public section

namespace PaperLib

/-! ### Irreducibility from surjective endomorphism actions -/

section SurjectiveEndCriterion

/-- If a ring $A$ acts on a nonzero left vector space $V$ over a division ring $D$ by $D$-linear
endomorphisms and the action homomorphism $A \to \mathrm{End}_D(V)$ is surjective, then $V$ is a
simple left $A$-module. -/
theorem isSimpleModule_of_toModuleEnd_surjective
    {D A V : Type*} [DivisionRing D] [Ring A] [AddCommGroup V]
    [Module D V] [Module A V] [SMulCommClass A D V] [Nontrivial V]
    (h : Function.Surjective (Module.toModuleEnd D V (S := A))) :
    IsSimpleModule A V :=
  isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨‹_›, fun v hv w ↦ by
    obtain ⟨T, hT⟩ := IsSimpleModule.toSpanSingleton_surjective (Module.End D V) hv w
    obtain ⟨a, ha⟩ := h T
    refine ⟨a, ?_⟩
    rw [LinearMap.toSpanSingleton_apply] at hT ⊢
    rw [Module.End.smul_def, ← ha, Module.toModuleEnd_apply] at hT
    exact hT⟩

/-- If an associative $k$-algebra $A$ over a field $k$ acts compatibly on a nonzero $k$-vector space
$V$ and the $k$-algebra action homomorphism $A \to \mathrm{End}_k(V)$ is surjective, then $V$ is a
simple left $A$-module. -/
theorem isSimpleModule_of_lsmul_surjective
    {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V]
    [Module k V] [Module A V] [IsScalarTower k A V] [Nontrivial V]
    (h : Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V)) :
    IsSimpleModule A V := by
  have : SMulCommClass A k V := SMulCommClass.symm k A V
  exact isSimpleModule_of_toModuleEnd_surjective (D := k) fun T ↦ by
    obtain ⟨a, rfl⟩ := h T
    exact ⟨a, rfl⟩

end SurjectiveEndCriterion

/-! ### Burnside's theorem for algebra modules and squared-dimension bounds -/

namespace IsSimpleModule

section BurnsideSurjective

variable {k A V : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [FiniteDimensional k V] [IsSimpleModule A V]

/-- **Burnside's theorem for finite-dimensional irreducible algebra modules.** Over an algebraically
closed field $k$, the action homomorphism $A \to \mathrm{End}_k(V)$ of any $k$-algebra $A$ on a
finite-dimensional simple left $A$-module $V$ is surjective. -/
theorem lsmul_surjective_of_isAlgClosed :
    Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) :=
  Algebra.lsmul_surjective_of_forall_end_eq_smul fun g ↦ by
    obtain ⟨c, hc⟩ := (_root_.IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective g
    exact ⟨c, fun v ↦ by
      simpa only [Module.algebraMap_end_apply] using (LinearMap.congr_fun hc v).symm⟩

/-- Over an algebraically closed field $k$, the image subalgebra of $A \to \mathrm{End}_k(V)$ for a
finite-dimensional simple $A$-module $V$ is the full endomorphism algebra $\mathrm{End}_k(V)$. -/
@[simp, grind =]
theorem lsmul_range_eq_top_of_isAlgClosed :
    (Algebra.lsmul k k V : A →ₐ[k] Module.End k V).range = ⊤ :=
  eq_top_iff.mpr fun T _ ↦ lsmul_surjective_of_isAlgClosed T

end BurnsideSurjective

end IsSimpleModule

/-- Over an algebraically closed field $k$, a nonzero finite-dimensional $k$-vector space $V$ with a
compatible left $A$-module structure is simple over $A$ if and only if the action homomorphism
$A \to \mathrm{End}_k(V)$ is surjective. -/
theorem isSimpleModule_iff_lsmul_surjective_of_isAlgClosed
    (k : Type*) {A V : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [FiniteDimensional k V] [Nontrivial V] :
    IsSimpleModule A V ↔ Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) :=
  ⟨fun _ ↦ IsSimpleModule.lsmul_surjective_of_isAlgClosed, isSimpleModule_of_lsmul_surjective⟩

namespace IsSimpleModule

section FaithfulWedderburn

variable {k A V : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [FaithfulSMul A V] [FiniteDimensional k V] [IsSimpleModule A V]

/-- Over an algebraically closed field $k$, the action homomorphism $A \to \mathrm{End}_k(V)$ of a
$k$-algebra $A$ on a faithful finite-dimensional simple left $A$-module $V$ is bijective. -/
theorem lsmul_bijective_of_faithful_of_isAlgClosed :
    Function.Bijective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) :=
  ⟨fun _ _ h ↦ eq_of_smul_eq_smul (α := V) fun v ↦ LinearMap.congr_fun h v,
    lsmul_surjective_of_isAlgClosed⟩

variable (k A V)

/-- The canonical $k$-algebra isomorphism $A \simeq_k \mathrm{End}_k(V)$ induced by left scalar
multiplication on a faithful finite-dimensional simple left $A$-module $V$ over an algebraically
closed field $k$. -/
noncomputable def lsmulAlgEquivEnd : A ≃ₐ[k] Module.End k V :=
  AlgEquiv.ofBijective (Algebra.lsmul k k V) lsmul_bijective_of_faithful_of_isAlgClosed

/-- Definitional characterization of `PaperLib.IsSimpleModule.lsmulAlgEquivEnd` via
`AlgEquiv.ofBijective` applied to `Algebra.lsmul k k V`. -/
theorem lsmulAlgEquivEnd_def :
    lsmulAlgEquivEnd k A V =
      AlgEquiv.ofBijective (Algebra.lsmul k k V) lsmul_bijective_of_faithful_of_isAlgClosed := by
  rfl

variable {k A V}

/-- Applying `PaperLib.IsSimpleModule.lsmulAlgEquivEnd` evaluates left scalar multiplication
$a \cdot v$. -/
@[simp, grind =]
theorem lsmulAlgEquivEnd_apply (a : A) (v : V) :
    lsmulAlgEquivEnd k A V a v = a • v := by
  rfl

/-- Acting on $v \in V$ by the inverse of `PaperLib.IsSimpleModule.lsmulAlgEquivEnd` applied to $f$
recovers $f(v)$. -/
@[simp, grind =]
theorem lsmulAlgEquivEnd_symm_smul (f : Module.End k V) (v : V) :
    (lsmulAlgEquivEnd k A V).symm f • v = f v := by
  rw [← lsmulAlgEquivEnd_apply (k := k) ((lsmulAlgEquivEnd k A V).symm f) v,
    AlgEquiv.apply_symm_apply]

/-- If $V$ is a faithful finite-dimensional simple left $A$-module over an algebraically closed
field $k$, then $\mathrm{dim}_k A = (\mathrm{dim}_k V)^2$. -/
theorem finrank_eq_sq_of_faithful_of_isAlgClosed :
    Module.finrank k A = Module.finrank k V ^ 2 := by
  rw [(lsmulAlgEquivEnd k A V).toLinearEquiv.finrank_eq, Module.finrank_linearMap, sq]

end FaithfulWedderburn

/-- An associative $k$-algebra admitting a faithful finite-dimensional simple module over an
algebraically closed field $k$ is a simple ring. -/
theorem isSimpleRing_of_faithful_of_isAlgClosed (k V : Type*) {A : Type*}
    [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [FaithfulSMul A V] [FiniteDimensional k V] [IsSimpleModule A V] :
    IsSimpleRing A := by
  have : Nontrivial V := _root_.IsSimpleModule.nontrivial A V
  exact IsSimpleRing.of_ringEquiv (lsmulAlgEquivEnd k A V).symm.toRingEquiv inferInstance

/-- An associative $k$-algebra admitting a faithful finite-dimensional simple module $V$ over an
algebraically closed field $k$ is automatically finite-dimensional over $k$. -/
theorem finiteDimensional_left_of_faithful_of_isAlgClosed (V : Type*) {k A : Type*}
    [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [FaithfulSMul A V] [FiniteDimensional k V] [IsSimpleModule A V] :
    FiniteDimensional k A :=
  Module.Finite.equiv (lsmulAlgEquivEnd k A V).symm.toLinearEquiv

section DimensionBound

variable {k A V : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [FiniteDimensional k A] [FiniteDimensional k V] [IsSimpleModule A V]

/-- **Burnside's squared-dimension bound.** For any finite-dimensional $k$-algebra $A$ over an
algebraically closed field $k$ and any finite-dimensional simple left $A$-module $V$, one has
$(\mathrm{dim}_k V)^2 \le \mathrm{dim}_k A$. -/
theorem finrank_sq_le_finrank_of_isAlgClosed :
    Module.finrank k V ^ 2 ≤ Module.finrank k A := by
  have hsurj : Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V).toLinearMap :=
    lsmul_surjective_of_isAlgClosed
  calc
    Module.finrank k V ^ 2 = Module.finrank k (Module.End k V) := by
      rw [Module.finrank_linearMap, sq]
    _ ≤ Module.finrank k A := LinearMap.finrank_le_finrank_of_surjective hsurj

/-- For a finite-dimensional $k$-algebra $A$ over an algebraically closed field $k$ and a
finite-dimensional simple left $A$-module $V$, equality $(\mathrm{dim}_k V)^2 = \mathrm{dim}_k A$
holds if and only if $V$ is a faithful left $A$-module. -/
theorem finrank_sq_eq_finrank_iff_faithfulSMul_of_isAlgClosed :
    Module.finrank k V ^ 2 = Module.finrank k A ↔ FaithfulSMul A V := by
  refine ⟨fun hdim ↦ ?_, fun _ ↦ finrank_eq_sq_of_faithful_of_isAlgClosed.symm⟩
  let f : A →ₗ[k] Module.End k V := (Algebra.lsmul k k V : A →ₐ[k] Module.End k V).toLinearMap
  have hsurj : Function.Surjective f := lsmul_surjective_of_isAlgClosed
  have hrank : Module.finrank k A = Module.finrank k (Module.End k V) := by
    rw [← hdim, Module.finrank_linearMap, sq]
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  exact ⟨fun {_ _} h ↦ hinj (LinearMap.ext h)⟩

end DimensionBound

end IsSimpleModule

/-! ### Fullness criteria for endomorphism and matrix subalgebras -/

namespace Subalgebra

section EndSubalgebra

/-- A nonzero $k$-vector space $V$ is simple as a left module over a $k$-subalgebra
$S \le \mathrm{End}_k(V)$ if and only if every $S$-invariant $k$-subspace $W \le V$ is $\bot$ or
$\top$. -/
theorem isSimpleModule_iff_forall_invariant_eq_bot_or_top
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Nontrivial V]
    (S : Subalgebra k (Module.End k V)) :
    IsSimpleModule S V ↔
      ∀ W : Submodule k V, (∀ f ∈ S, ∀ w ∈ W, f w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  rw [isSimpleModule_iff]
  refine ⟨fun h W hW ↦ ?_, fun h ↦ ⟨fun U ↦ ?_⟩⟩
  · let U : Submodule S V :=
      { W with smul_mem' := fun f w hw ↦ hW f.val f.property w hw }
    rcases h.eq_bot_or_eq_top U with hU | hU
    · left
      ext x
      exact SetLike.ext_iff.mp hU x
    · right
      ext x
      exact SetLike.ext_iff.mp hU x
  · rcases h (U.restrictScalars k) (fun f hf w hw ↦ U.smul_mem ⟨f, hf⟩ hw) with hU | hU
    · left
      ext x
      exact SetLike.ext_iff.mp hU x
    · right
      ext x
      exact SetLike.ext_iff.mp hU x

/-- **Burnside's theorem for endomorphism subalgebras.** Over an algebraically closed field $k$, a
$k$-subalgebra $S \le \mathrm{End}_k(V)$ on a nonzero finite-dimensional $k$-vector space $V$ equals
$\top$ if and only if $V$ is simple as a left $S$-module. -/
theorem eq_top_iff_isSimpleModule
    {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (S : Subalgebra k (Module.End k V)) :
    S = ⊤ ↔ IsSimpleModule S V := by
  rw [isSimpleModule_iff_lsmul_surjective_of_isAlgClosed k, eq_top_iff]
  refine ⟨fun h T ↦ ?_, fun h T _ ↦ ?_⟩
  · exact ⟨⟨T, h trivial⟩, rfl⟩
  · obtain ⟨a, rfl⟩ := h T
    exact a.property

/-- Over an algebraically closed field $k$, a $k$-subalgebra $S \le \mathrm{End}_k(V)$ on a nonzero
finite-dimensional $k$-vector space $V$ equals $\top$ if and only if every $S$-invariant
$k$-subspace of $V$ is $\bot$ or $\top$. -/
theorem eq_top_iff_forall_invariant_eq_bot_or_top
    {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (S : Subalgebra k (Module.End k V)) :
    S = ⊤ ↔ ∀ W : Submodule k V, (∀ f ∈ S, ∀ w ∈ W, f w ∈ W) → W = ⊥ ∨ W = ⊤ :=
  (eq_top_iff_isSimpleModule S).trans (isSimpleModule_iff_forall_invariant_eq_bot_or_top S)

end EndSubalgebra

end Subalgebra

namespace Matrix

section MatrixSubalgebra

variable {k n : Type*} [Field k] [IsAlgClosed k] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Burnside's theorem for matrix subalgebras (invariant-subspace form).** Over an algebraically
closed field $k$ and a nonempty finite index type $n$, a $k$-subalgebra
$S \le \mathrm{Mat}_{n \times n}(k)$ equals $\top$ if and only if $k^n$ has no proper nonzero
$k$-subspace invariant under `Matrix.mulVec` by elements of $S$. -/
theorem subalgebra_eq_top_iff_forall_mulVec_mem_eq_bot_or_top
    (S : Subalgebra k (Matrix n n k)) :
    S = ⊤ ↔ ∀ W : Submodule k (n → k), (∀ M ∈ S, ∀ v ∈ W, M.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  let e : Matrix n n k ≃ₐ[k] Module.End k (n → k) := _root_.Matrix.toLinAlgEquiv'
  have htop : S = ⊤ ↔ S.map e.toAlgHom = ⊤ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, Algebra.map_top]
      exact eq_top_iff.mpr fun T _ ↦ e.surjective T
    · rw [eq_top_iff]
      intro M _
      have heM : e M ∈ S.map e.toAlgHom := by rw [h]; trivial
      obtain ⟨N, hN, hNM⟩ := _root_.Subalgebra.mem_map.mp heM
      exact e.injective hNM ▸ hN
  rw [htop, Subalgebra.eq_top_iff_forall_invariant_eq_bot_or_top]
  refine ⟨fun h W hW ↦ h W ?_, fun h W hW ↦ h W ?_⟩
  · rintro _ ⟨M, hM, rfl⟩ v hv
    change (_root_.Matrix.toLinAlgEquiv' M) v ∈ W
    rw [_root_.Matrix.toLinAlgEquiv'_apply]
    exact hW M hM v hv
  · intro M hM v hv
    have hf : e M ∈ S.map e.toAlgHom := _root_.Subalgebra.mem_map.mpr ⟨M, hM, rfl⟩
    have hmem := hW (e M) hf v hv
    change (_root_.Matrix.toLinAlgEquiv' M) v ∈ W at hmem
    rwa [_root_.Matrix.toLinAlgEquiv'_apply] at hmem

/-- **Burnside's theorem for matrix subalgebras (module form).** Over an algebraically closed field
$k$ and a nonempty finite index type $n$, a $k$-subalgebra $S \le \mathrm{Mat}_{n \times n}(k)$
equals $\top$ if and only if $k^n$ is simple as a left $S$-module under matrix-vector
multiplication. -/
theorem subalgebra_eq_top_iff_isSimpleModule
    (S : Subalgebra k (Matrix n n k)) :
    S = ⊤ ↔ IsSimpleModule S (n → k) := by
  rw [subalgebra_eq_top_iff_forall_mulVec_mem_eq_bot_or_top, isSimpleModule_iff]
  refine ⟨fun h ↦ ⟨fun U ↦ ?_⟩, fun h W hW ↦ ?_⟩
  · rcases h (U.restrictScalars k) (fun M hM v hv ↦ U.smul_mem ⟨M, hM⟩ hv) with hU | hU
    · left; ext x; exact SetLike.ext_iff.mp hU x
    · right; ext x; exact SetLike.ext_iff.mp hU x
  · let U : Submodule S (n → k) :=
      { W with smul_mem' := fun M v hv ↦ hW M.val M.property v hv }
    rcases h.eq_bot_or_eq_top U with hU | hU
    · left; ext x; exact SetLike.ext_iff.mp hU x
    · right; ext x; exact SetLike.ext_iff.mp hU x

end MatrixSubalgebra

end Matrix

/-! ### Submodule-stabilizer subalgebras and nontrivial separation witnesses -/

namespace Submodule

section CompatibleEndSubalgebra

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The unital $R$-subalgebra of $\mathrm{End}_R(V)$ consisting of all $R$-linear endomorphisms $f$
that map a submodule $W \le V$ into itself ($f(W) \subseteq W$). -/
def compatibleEndSubalgebra (W : Submodule R V) : Subalgebra R (Module.End R V) where
  carrier := W.compatibleMaps W
  add_mem' hf hg := (W.compatibleMaps W).add_mem hf hg
  mul_mem' hf hg := W.comp_mem_compatibleMaps hg hf
  algebraMap_mem' r _ hx := W.smul_mem r hx

/-- Definitional characterization of `PaperLib.Submodule.compatibleEndSubalgebra` via
`W.compatibleMaps W`. -/
lemma compatibleEndSubalgebra_def (W : Submodule R V) :
    (compatibleEndSubalgebra W : Set (Module.End R V)) =
      (W.compatibleMaps W : Set (Module.End R V)) := by
  rfl

/-- An endomorphism $f \in \mathrm{End}_R(V)$ belongs to `compatibleEndSubalgebra W` if and only if
$f(v) \in W$ for every $v \in W$. -/
@[grind =]
lemma mem_compatibleEndSubalgebra {W : Submodule R V} {f : Module.End R V} :
    f ∈ compatibleEndSubalgebra W ↔ ∀ v ∈ W, f v ∈ W := by
  rfl

/-- The underlying $R$-submodule of `compatibleEndSubalgebra W` is `W.compatibleMaps W`. -/
@[simp, grind =]
lemma toSubmodule_compatibleEndSubalgebra (W : Submodule R V) :
    _root_.Subalgebra.toSubmodule (compatibleEndSubalgebra W) = W.compatibleMaps W := by
  rfl

end CompatibleEndSubalgebra

/-- If $W$ is a proper nonzero $R$-submodule of $V$ ($\bot \ne W \ne \top$), then $V$ is not simple
as a left module over the stabilizer subalgebra `compatibleEndSubalgebra W`. -/
theorem not_isSimpleModule_compatibleEndSubalgebra
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {W : Submodule R V} (hbot : W ≠ ⊥) (htop : W ≠ ⊤) :
    ¬ IsSimpleModule (compatibleEndSubalgebra W) V := by
  intro hS
  let U : Submodule (compatibleEndSubalgebra W) V :=
    { W with smul_mem' := fun f v hv ↦ mem_compatibleEndSubalgebra.mp f.property v hv }
  rcases hS.eq_bot_or_eq_top U with hU | hU
  · apply hbot
    ext x
    exact SetLike.ext_iff.mp hU x
  · apply htop
    ext x
    exact SetLike.ext_iff.mp hU x

end Submodule

namespace Matrix

/-- Over any field $k$, the $2$-dimensional vector space $k^2$ is a faithful left module over the
full $2 \times 2$ matrix algebra $\mathrm{Mat}_{2 \times 2}(k)$ acting by `Matrix.mulVec`. -/
theorem faithfulSMul_fin_two (k : Type*) [Field k] :
    FaithfulSMul (Matrix (Fin 2) (Fin 2) k) (Fin 2 → k) :=
  ⟨fun h ↦ _root_.Matrix.ext_iff_smul.mpr h⟩

/-- Over any field $k$, the $2$-dimensional vector space $k^2$ is a simple left module over the full
$2 \times 2$ matrix algebra $\mathrm{Mat}_{2 \times 2}(k)$ acting by `Matrix.mulVec`. -/
theorem isSimpleModule_fin_two (k : Type*) [Field k] :
    IsSimpleModule (Matrix (Fin 2) (Fin 2) k) (Fin 2 → k) := by
  apply isSimpleModule_of_lsmul_surjective (k := k)
  intro T
  refine ⟨(_root_.Matrix.toLinAlgEquiv' :
      Matrix (Fin 2) (Fin 2) k ≃ₐ[k] Module.End k (Fin 2 → k)).symm T,
    LinearMap.ext fun v ↦ funext fun i ↦ ?_⟩
  have h := LinearMap.congr_fun
    ((_root_.Matrix.toLinAlgEquiv' :
      Matrix (Fin 2) (Fin 2) k ≃ₐ[k] Module.End k (Fin 2 → k)).apply_symm_apply T)
    v
  simpa only [Algebra.lsmul_apply, _root_.Matrix.smul_eq_mulVec,
    _root_.Matrix.toLinAlgEquiv'_apply] using congrFun h i

/-- Over any field $k$, the irreducible $\mathrm{Mat}_{2 \times 2}(k)$-module $k^2$ has dimension
$\mathrm{dim}_k(k^2) = 2 > 1$. -/
theorem finrank_fin_two_gt_one (k : Type*) [Field k] :
    1 < Module.finrank k (Fin 2 → k) := by
  simp

/-- Over any field $k$, the full $2 \times 2$ matrix algebra $\mathrm{Mat}_{2 \times 2}(k)$ has
dimension $4 = (\mathrm{dim}_k k^2)^2$. -/
theorem finrank_matrix_fin_two_eq_sq (k : Type*) [Field k] :
    Module.finrank k (Matrix (Fin 2) (Fin 2) k) = Module.finrank k (Fin 2 → k) ^ 2 := by
  simp [Module.finrank_matrix]

end Matrix

namespace Submodule

/-- Over any field $k$, the upper-triangular subalgebra of $\mathrm{End}_k(k^2)$ stabilizing the
first coordinate line $k \cdot (1, 0)$ is a proper subalgebra ($\ne \top$). -/
theorem compatibleEndSubalgebra_span_fin_two_ne_top (k : Type*) [Field k] :
    compatibleEndSubalgebra
      (_root_.Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)) ≠ ⊤ := by
  intro htop
  let P : Module.End k (Fin 2 → k) := LinearMap.funLeft k k (Equiv.swap (0 : Fin 2) 1)
  have hP :
      P ∈ compatibleEndSubalgebra
        (_root_.Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)) := by
    rw [htop]
    trivial
  have he0 :
      ![(1 : k), 0] ∈ (_root_.Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)) :=
    _root_.Submodule.mem_span_singleton_self _
  have hPe0 := mem_compatibleEndSubalgebra.mp hP _ he0
  obtain ⟨c, hc⟩ := _root_.Submodule.mem_span_singleton.mp hPe0
  have hc1 := congrFun hc 1
  simp [P, LinearMap.funLeft_apply] at hc1

/-- Over any field $k$, the $2$-dimensional space $k^2$ is not simple over the upper-triangular
subalgebra stabilizing the first coordinate line $k \cdot (1, 0)$. -/
theorem not_isSimpleModule_compatibleEndSubalgebra_span_fin_two (k : Type*) [Field k] :
    ¬ IsSimpleModule
      (compatibleEndSubalgebra
        (_root_.Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
      (Fin 2 → k) := by
  apply not_isSimpleModule_compatibleEndSubalgebra
  · intro hbot
    have hmem : ![(1 : k), 0] ∈ (⊥ : Submodule k (Fin 2 → k)) :=
      hbot ▸ _root_.Submodule.mem_span_singleton_self _
    rw [_root_.Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  · intro htop
    have hmem :
        ![(0 : k), 1] ∈ (_root_.Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)) := by
      rw [htop]
      trivial
    obtain ⟨c, hc⟩ := _root_.Submodule.mem_span_singleton.mp hmem
    have hc1 := congrFun hc 1
    simp at hc1

end Submodule

namespace Subalgebra

/-- Over any field $k$, there exists a proper unital $k$-subalgebra
$S \subsetneq \mathrm{End}_k(k^2)$
over which $k^2$ is not a simple module. -/
theorem exists_ne_top_and_not_isSimpleModule_fin_two (k : Type*) [Field k] :
    ∃ S : Subalgebra k (Module.End k (Fin 2 → k)), S ≠ ⊤ ∧ ¬ IsSimpleModule S (Fin 2 → k) :=
  ⟨Submodule.compatibleEndSubalgebra (_root_.Submodule.span k {![(1 : k), 0]}),
    Submodule.compatibleEndSubalgebra_span_fin_two_ne_top k,
    Submodule.not_isSimpleModule_compatibleEndSubalgebra_span_fin_two k⟩

end Subalgebra

namespace Complex

/-- Over the non-algebraically closed field $\mathbb{R}$, the action homomorphism
$\mathbb{C} \to \mathrm{End}_{\mathbb{R}}(\mathbb{C})$ of the simple $\mathbb{C}$-module
$\mathbb{C}$ is not surjective. -/
theorem not_lsmul_real_surjective :
    ¬ Function.Surjective (Algebra.lsmul ℝ ℝ ℂ : ℂ →ₐ[ℝ] Module.End ℝ ℂ) := by
  intro hsurj
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (f := (Algebra.lsmul ℝ ℝ ℂ : ℂ →ₐ[ℝ] Module.End ℝ ℂ).toLinearMap) hsurj
  rw [Module.finrank_linearMap, _root_.Complex.finrank_real_complex] at hle
  omega

/-- Over $\mathbb{R}$, the simple $\mathbb{C}$-module $\mathbb{C}$ violates the algebraically closed
squared-dimension bound since $\mathrm{dim}_{\mathbb{R}} \mathbb{C} = 2 < 4 =
(\mathrm{dim}_{\mathbb{R}} \mathbb{C})^2$. -/
theorem finrank_real_lt_finrank_real_sq :
    Module.finrank ℝ ℂ < Module.finrank ℝ ℂ ^ 2 := by
  rw [_root_.Complex.finrank_real_complex]
  omega

/-- Complete counterexample witness over $\mathbb{R}$: $\mathbb{C}$ is a faithful simple
$\mathbb{C}$-module that is finite-dimensional over $\mathbb{R}$, yet
$\mathbb{C} \to \mathrm{End}_{\mathbb{R}}(\mathbb{C})$ is not surjective and
$\mathrm{dim}_{\mathbb{R}} \mathbb{C} < (\mathrm{dim}_{\mathbb{R}} \mathbb{C})^2$. -/
theorem burnside_counterexample_over_real :
    IsSimpleModule ℂ ℂ ∧ FaithfulSMul ℂ ℂ ∧ FiniteDimensional ℝ ℂ ∧
      ¬ Function.Surjective (Algebra.lsmul ℝ ℝ ℂ : ℂ →ₐ[ℝ] Module.End ℝ ℂ) ∧
      Module.finrank ℝ ℂ < Module.finrank ℝ ℂ ^ 2 :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_lsmul_real_surjective, finrank_real_lt_finrank_real_sq⟩

end Complex

end PaperLib

end
