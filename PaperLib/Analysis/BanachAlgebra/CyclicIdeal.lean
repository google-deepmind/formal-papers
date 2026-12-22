/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

import Mathlib.RingTheory.Adjoin.Basic

/-!
# Cyclic Elements, Closed Ideals, Invariant Subspace Conjugacy, and Equivalent Algebra Norms

Reusable Banach- and topological-algebra theory connecting cyclic multiplication operators,
closed two-sided ideals in non-unital and unital Hausdorff topological algebras, automatic
commutativity of Hausdorff algebras with a cyclic element, codimension-one ideal correspondence,
equivalent Banach-algebra renorming, and similarity invariance of the closed invariant subspace
lattice:

1. **Cyclic elements, automatic commutativity, and closed ideals**
   (`NonUnitalAlgebra.IsCyclicElement`, `NonUnitalAlgebra.mul_comm_of_isCyclicElement`,
   `NonUnitalAlgebra.isClosedIdeal_iff_mul_left_invariant_of_isCyclicElement`): in any Hausdorff
   topological `𝕜`-algebra `A` with continuous multiplication, the existence of a cyclic element
   `a` (meaning `NonUnitalAlgebra.adjoin 𝕜 {a}` is dense in `A`) implies that `A` is commutative,
   and a closed `𝕜`-subspace `W` is invariant under left multiplication by `a` if and only if `W`
   is a closed two-sided ideal of `A` (`∀ b : A, ∀ x ∈ W, b * x ∈ W ∧ x * b ∈ W`). The analogous
   unital statements for `Algebra.adjoin 𝕜 {a}` (`Algebra.IsCyclicElement`,
   `Algebra.mul_comm_of_isCyclicElement`,
   `Algebra.isClosedIdeal_iff_mul_left_invariant_of_isCyclicElement`) are also provided.
2. **Codimension-one ideal correspondence** (`AlgHom.mem_ker_ideal_iff`,
   `AlgHom.submodule_ker_ideal_iff`, `AlgHom.isClosed_ker_ideal_iff`): for a `𝕜`-algebra
   homomorphism `φ : A →ₐ[𝕜] 𝕜` on a commutative `𝕜`-algebra `A`, a `𝕜`-submodule `J ≤ ker φ` is
   closed under multiplication by `ker φ` if and only if `J` is an ideal of `A` contained in
   `ker φ`; when `φ` is continuous, closedness in `ker φ` is equivalent to closedness in `A`.
3. **Closed invariant subspace lattice and similarity conjugacy**
   (`ContinuousLinearMap.closedInvtSubmodules`,
   `ContinuousLinearMap.closedInvtSubmodulesOrderIso`): the lattice of closed invariant subspaces
   of a continuous linear endomorphism and its explicit order isomorphism under bounded similarity
   `e ∘L T = S ∘L e`.
4. **Equivalent submultiplicative norm** (`NormedSpace.exists_equiv_submultiplicative_norm`):
   any normed `𝕜`-space with a jointly bounded multiplication `‖x * y‖ ≤ C * ‖x‖ * ‖y‖` admits an
   equivalent `𝕜`-homogeneous submultiplicative norm `n x = C * ‖x‖`.

## Main declarations

* `NonUnitalAlgebra.IsCyclicElement`, `NonUnitalAlgebra.IsClosedIdeal`,
  `NonUnitalAlgebra.mul_comm_of_isCyclicElement`,
  `NonUnitalAlgebra.isClosedIdeal_iff_mul_left_invariant_of_isCyclicElement`,
  `NonUnitalAlgebra.isCyclicElement_iff_dense_span_pnatPow`
* `Algebra.IsCyclicElement`, `Algebra.mul_comm_of_isCyclicElement`,
  `Algebra.isClosedIdeal_iff_mul_left_invariant_of_isCyclicElement`
* `AlgHom.mem_ker_ideal_iff`, `AlgHom.submodule_ker_ideal_iff`, `AlgHom.isClosed_ker_ideal_iff`
* `ContinuousLinearMap.IsClosedInvt`, `ContinuousLinearMap.closedInvtSubmodules`,
  `ContinuousLinearMap.mem_closedInvtSubmodules_iff_of_intertwine`,
  `ContinuousLinearMap.closedInvtSubmodulesOrderIso`
* `NormedSpace.exists_equiv_submultiplicative_norm`

## References

* Željko Čučković, Bhupendra Paudyal, *Invariant subspaces of the shift plus complex Volterra
  operator*, arXiv:1501.05985 (2015) (source licensed under CC-PDDC).
-/

@[expose] public section

open Filter Set Topology

/-! ### Section 1: Cyclic Elements and Closed Ideals in Topological Algebras -/

namespace NonUnitalAlgebra

section ClosedIdealDef

variable (𝕜 : Type*) {A : Type*} [Semiring 𝕜] [NonUnitalSemiring A] [Module 𝕜 A]
  [TopologicalSpace A]

/-- A `𝕜`-submodule `W` of a non-unital topological `𝕜`-algebra `A` is a *closed ideal* if `W` is
topologically closed and stable under both left and right multiplication by all elements of `A`. -/
def IsClosedIdeal (W : Submodule 𝕜 A) : Prop :=
  IsClosed (W : Set A) ∧ ∀ b : A, ∀ x ∈ W, b * x ∈ W ∧ x * b ∈ W

/-- Definitional formula for `NonUnitalAlgebra.IsClosedIdeal`. -/
theorem isClosedIdeal_def (W : Submodule 𝕜 A) :
    IsClosedIdeal 𝕜 W = (IsClosed (W : Set A) ∧ ∀ b : A, ∀ x ∈ W, b * x ∈ W ∧ x * b ∈ W) :=
  rfl

/-- Definitional characterization of `NonUnitalAlgebra.IsClosedIdeal`. -/
@[simp, grind =]
theorem isClosedIdeal_iff {W : Submodule 𝕜 A} :
    IsClosedIdeal 𝕜 W ↔ IsClosed (W : Set A) ∧ ∀ b : A, ∀ x ∈ W, b * x ∈ W ∧ x * b ∈ W :=
  Iff.rfl

end ClosedIdealDef

/-- In a commutative topological `𝕜`-algebra `A`, `NonUnitalAlgebra.IsClosedIdeal` reduces to
closedness and left multiplication invariance. -/
theorem isClosedIdeal_iff_left (𝕜 : Type*) {A : Type*} [Semiring 𝕜]
    [NonUnitalCommSemiring A] [Module 𝕜 A] [TopologicalSpace A] {W : Submodule 𝕜 A} :
    IsClosedIdeal 𝕜 W ↔ IsClosed (W : Set A) ∧ ∀ b : A, ∀ x ∈ W, b * x ∈ W :=
  ⟨fun ⟨hcl, hm⟩ ↦ ⟨hcl, fun b x hx ↦ (hm b x hx).1⟩,
    fun ⟨hcl, hm⟩ ↦ ⟨hcl, fun b x hx ↦ ⟨hm b x hx, mul_comm x b ▸ hm b x hx⟩⟩⟩

section CyclicElement

variable (𝕜 : Type*) {A : Type*} [CommSemiring 𝕜] [NonUnitalSemiring A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [TopologicalSpace A]

/-- An element `a` of a non-unital topological `𝕜`-algebra `A` is *cyclic* if the non-unital
subalgebra `NonUnitalAlgebra.adjoin 𝕜 {a}` generated by `a` is dense in `A`. -/
def IsCyclicElement (a : A) : Prop :=
  Dense (NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A) : Set A)

/-- Definitional formula for `NonUnitalAlgebra.IsCyclicElement`. -/
theorem isCyclicElement_def (a : A) :
    IsCyclicElement 𝕜 a = Dense (NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A) : Set A) :=
  rfl

/-- Definitional characterization of `NonUnitalAlgebra.IsCyclicElement`. -/
@[simp, grind =]
theorem isCyclicElement_iff {a : A} :
    IsCyclicElement 𝕜 a ↔ Dense (NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A) : Set A) :=
  Iff.rfl

/-- Positive powers of `a` inside any semigroup `S`:
`pnatPow a 1 = a` and `pnatPow a (n + 1) = a * pnatPow a n`. -/
def pnatPow {S : Type*} [Semigroup S] (a : S) (n : ℕ+) : S :=
  Nat.rec a (fun _ acc ↦ a * acc) (n.val - 1)

@[simp]
theorem pnatPow_one {S : Type*} [Semigroup S] (a : S) : pnatPow a 1 = a := rfl

theorem pnatPow_succ {S : Type*} [Semigroup S] (a : S) (n : ℕ+) :
    pnatPow a (n + 1) = a * pnatPow a n := by
  change Nat.rec a (fun _ acc ↦ a * acc) (n.val + 1 - 1) =
    a * Nat.rec a (fun _ acc ↦ a * acc) (n.val - 1)
  have hpos : 0 < n.val := n.property
  have h : n.val + 1 - 1 = (n.val - 1) + 1 := by omega
  rw [h]

private lemma pnatPow_add {S : Type*} [Semigroup S] (a : S) (m n : ℕ+) :
    pnatPow a (m + n) = pnatPow a m * pnatPow a n := by
  induction m using PNat.recOn with
  | one => rw [pnatPow_one, add_comm, pnatPow_succ]
  | succ k ih =>
    rw [pnatPow_succ, mul_assoc, ← ih,
      show k + 1 + n = (k + n) + 1 by apply PNat.eq; simp; omega, pnatPow_succ]

private lemma pnatPow_comm {S : Type*} [Semigroup S] (a : S) (m n : ℕ+) :
    pnatPow a m * pnatPow a n = pnatPow a n * pnatPow a m := by
  rw [← pnatPow_add, add_comm, pnatPow_add]

private lemma mem_closure_singleton_iff_pnatPow {S : Type*} [Semigroup S] (a x : S) :
    x ∈ Subsemigroup.closure ({a} : Set S) ↔ ∃ n : ℕ+, pnatPow a n = x := by
  constructor
  · intro hx
    refine Subsemigroup.closure_induction ?_ ?_ hx
    · rintro y hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨1, hy.symm⟩
    · rintro u v _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      exact ⟨m + n, pnatPow_add a m n⟩
  · rintro ⟨n, rfl⟩
    induction n using PNat.recOn with
    | one => exact Subsemigroup.subset_closure (Set.mem_singleton a)
    | succ k ih =>
      rw [pnatPow_succ]
      exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure (Set.mem_singleton a)) ih

omit [TopologicalSpace A] in
private lemma adjoin_singleton_eq_span_pnatPow (a : A) :
    (NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A)).toSubmodule =
      Submodule.span 𝕜 (Set.range fun n : ℕ+ ↦ pnatPow a n) := by
  rw [NonUnitalAlgebra.adjoin_eq_span]
  have heq : (Subsemigroup.closure ({a} : Set A) : Set A) = Set.range fun n : ℕ+ ↦ pnatPow a n := by
    ext x
    exact mem_closure_singleton_iff_pnatPow a x
  rw [heq]

/-- An element `a` is cyclic in a non-unital topological `𝕜`-algebra `A` if and only if the
`𝕜`-linear span of its positive powers `{pnatPow a n : n ∈ ℕ+}` is dense in `A`. -/
theorem isCyclicElement_iff_dense_span_pnatPow (a : A) :
    IsCyclicElement 𝕜 a ↔
      Dense (Submodule.span 𝕜 (Set.range fun n : ℕ+ ↦ pnatPow a n) : Set A) := by
  rw [isCyclicElement_iff, ← NonUnitalSubalgebra.coe_toSubmodule, adjoin_singleton_eq_span_pnatPow]

omit [TopologicalSpace A] in
private lemma adjoin_singleton_mul_comm {a : A}
    {c d : A} (hc : c ∈ NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A))
    (hd : d ∈ NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A)) :
    c * d = d * c := by
  have hc' : c ∈ Submodule.span 𝕜 (Set.range fun n : ℕ+ ↦ pnatPow a n) := by
    rw [← adjoin_singleton_eq_span_pnatPow]; exact hc
  have hd' : d ∈ Submodule.span 𝕜 (Set.range fun n : ℕ+ ↦ pnatPow a n) := by
    rw [← adjoin_singleton_eq_span_pnatPow]; exact hd
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc'
  · rintro _ ⟨m, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hd'
    · rintro _ ⟨n, rfl⟩
      exact pnatPow_comm a m n
    · simp
    · intro u v _ _ hu hv
      rw [mul_add, add_mul, hu, hv]
    · intro r u _ hu
      rw [mul_smul_comm, smul_mul_assoc, hu]
  · simp
  · intro u v _ _ hu hv
    rw [add_mul, mul_add, hu, hv]
  · intro r u _ hu
    rw [smul_mul_assoc, mul_smul_comm, hu]

/-- Any Hausdorff topological `𝕜`-algebra with continuous multiplication admitting a cyclic element
is automatically commutative. -/
theorem mul_comm_of_isCyclicElement [T2Space A] [ContinuousMul A]
    {a : A} (ha : IsCyclicElement 𝕜 a) (x y : A) : x * y = y * x := by
  have hstep1 : ∀ c ∈ NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A), ∀ b : A, c * b = b * c := by
    intro c hc
    have hcl : IsClosed {b : A | c * b = b * c} :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have hsub : (NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A) : Set A) ⊆ {b : A | c * b = b * c} :=
      fun d hd ↦ adjoin_singleton_mul_comm 𝕜 hc hd
    have huniv : {b : A | c * b = b * c} = Set.univ :=
      Set.eq_univ_of_subset (hcl.closure_subset_iff.mpr hsub) ha.closure_eq
    intro b
    have hb : b ∈ {z : A | c * z = z * c} := by rw [huniv]; trivial
    exact hb
  have hcl2 : IsClosed {c : A | c * y = y * c} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hsub2 : (NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A) : Set A) ⊆ {c : A | c * y = y * c} :=
    fun c hc ↦ hstep1 c hc y
  have huniv2 : {c : A | c * y = y * c} = Set.univ :=
    Set.eq_univ_of_subset (hcl2.closure_subset_iff.mpr hsub2) ha.closure_eq
  have hx : x ∈ {c : A | c * y = y * c} := by rw [huniv2]; trivial
  exact hx

/-- In any Hausdorff topological `𝕜`-algebra `A` with continuous multiplication, if `a` is a cyclic
element, then a closed `𝕜`-subspace `W` is invariant under left multiplication by `a` if and only
if `W` is a closed two-sided ideal of `A`. -/
theorem isClosedIdeal_iff_mul_left_invariant_of_isCyclicElement
    [T2Space A] [ContinuousMul A]
    {a : A} (ha : IsCyclicElement 𝕜 a) {W : Submodule 𝕜 A} (hW : IsClosed (W : Set A)) :
    IsClosedIdeal 𝕜 W ↔ ∀ x ∈ W, a * x ∈ W := by
  refine ⟨fun hI x hx ↦ (hI.2 a x hx).1, fun hinv ↦ ⟨hW, fun b x hx ↦ ?_⟩⟩
  have hpow : ∀ n : ℕ+, ∀ y ∈ W, pnatPow a n * y ∈ W := fun n ↦ by
    induction n using PNat.recOn with
    | one => intro y hy; rw [pnatPow_one]; exact hinv y hy
    | succ k ih =>
      intro y hy
      rw [pnatPow_succ, mul_assoc]
      exact hinv _ (ih y hy)
  have hsub : (NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A) : Set A) ⊆ {c : A | c * x ∈ W} := by
    intro c hc
    have hc' : c ∈ Submodule.span 𝕜 (Set.range fun n : ℕ+ ↦ pnatPow a n) := by
      rw [← adjoin_singleton_eq_span_pnatPow]; exact hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc'
    · rintro _ ⟨n, rfl⟩
      exact hpow n x hx
    · simp only [Set.mem_ofPred_eq, zero_mul, Submodule.zero_mem]
    · intro u v _ _ hu hv
      simp only [Set.mem_ofPred_eq, add_mul]
      exact W.add_mem hu hv
    · intro r u _ hu
      simp only [Set.mem_ofPred_eq, smul_mul_assoc]
      exact W.smul_mem r hu
  have hclosed : IsClosed {c : A | c * x ∈ W} :=
    hW.preimage (continuous_id.mul continuous_const)
  have huniv : {c : A | c * x ∈ W} = Set.univ :=
    Set.eq_univ_of_subset (hclosed.closure_subset_iff.mpr hsub) ha.closure_eq
  have hb : b * x ∈ W := by
    change b ∈ {c : A | c * x ∈ W}
    rw [huniv]; trivial
  exact ⟨hb, mul_comm_of_isCyclicElement 𝕜 ha x b ▸ hb⟩

end CyclicElement

section Witnesses

/-- Positive witness: `1 : ℂ` is a cyclic element of `ℂ` as a non-unital `ℂ`-algebra. -/
theorem isCyclicElement_complex_one : IsCyclicElement ℂ (1 : ℂ) := by
  rw [isCyclicElement_iff_dense_span_pnatPow]
  have htop : Submodule.span ℂ (Set.range fun n : ℕ+ ↦ pnatPow (1 : ℂ) n) = ⊤ := by
    refine top_unique fun z _ ↦ ?_
    have h1 : (1 : ℂ) ∈ Submodule.span ℂ (Set.range fun n : ℕ+ ↦ pnatPow (1 : ℂ) n) :=
      Submodule.subset_span ⟨1, pnatPow_one 1⟩
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ z h1
  rw [htop]
  exact dense_univ

/-- Negative witness: `0 : ℂ` is not a cyclic element of `ℂ`. -/
theorem not_isCyclicElement_complex_zero : ¬ IsCyclicElement ℂ (0 : ℂ) := by
  rw [isCyclicElement_iff_dense_span_pnatPow]
  intro hdense
  have hbot : Submodule.span ℂ (Set.range fun n : ℕ+ ↦ pnatPow (0 : ℂ) n) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨n, rfl⟩
    dsimp only
    induction n using PNat.recOn with
    | one => exact pnatPow_one 0
    | succ k _ => rw [pnatPow_succ, zero_mul]
  rw [hbot] at hdense
  have hcl : closure ((⊥ : Submodule ℂ ℂ) : Set ℂ) = {(0 : ℂ)} := by
    simp
  have h1 : (1 : ℂ) ∈ ({(0 : ℂ)} : Set ℂ) := hcl ▸ hdense.closure_eq ▸ Set.mem_univ 1
  exact one_ne_zero h1

end Witnesses

end NonUnitalAlgebra

namespace Algebra

section UnitalCyclic

variable (𝕜 : Type*) {A : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
  [TopologicalSpace A]

/-- An element `a` of a unital topological `𝕜`-algebra `A` is *unitally cyclic* if the unital
subalgebra `Algebra.adjoin 𝕜 {a}` generated by `a` is dense in `A`. -/
def IsCyclicElement (a : A) : Prop :=
  Dense (Algebra.adjoin 𝕜 ({a} : Set A) : Set A)

/-- Definitional formula for `Algebra.IsCyclicElement`. -/
theorem isCyclicElement_def (a : A) :
    IsCyclicElement 𝕜 a = Dense (Algebra.adjoin 𝕜 ({a} : Set A) : Set A) :=
  rfl

/-- Definitional characterization of `Algebra.IsCyclicElement`. -/
@[simp, grind =]
theorem isCyclicElement_iff {a : A} :
    IsCyclicElement 𝕜 a ↔ Dense (Algebra.adjoin 𝕜 ({a} : Set A) : Set A) :=
  Iff.rfl

/-- Every non-unitally cyclic element in a unital topological `𝕜`-algebra is unitally cyclic. -/
theorem isCyclicElement_of_nonUnital {a : A} (ha : NonUnitalAlgebra.IsCyclicElement 𝕜 a) :
    Algebra.IsCyclicElement 𝕜 a := by
  refine ha.mono ?_
  intro x hx
  have hsub : NonUnitalAlgebra.adjoin 𝕜 ({a} : Set A) ≤
      (Algebra.adjoin 𝕜 ({a} : Set A)).toNonUnitalSubalgebra :=
    NonUnitalAlgebra.adjoin_le (fun _ hy ↦ Algebra.subset_adjoin hy)
  exact hsub hx

omit [TopologicalSpace A] in
private lemma unital_adjoin_singleton_mul_comm {a : A}
    {c d : A} (hc : c ∈ Algebra.adjoin 𝕜 ({a} : Set A))
    (hd : d ∈ Algebra.adjoin 𝕜 ({a} : Set A)) :
    c * d = d * c := by
  have hsp : Subalgebra.toSubmodule (Algebra.adjoin 𝕜 ({a} : Set A)) =
      Submodule.span 𝕜 (Set.range fun n : ℕ ↦ a ^ n) := by
    rw [Algebra.adjoin_eq_span 𝕜 ({a} : Set A)]
    congr 1
    ext y
    simp [Submonoid.mem_closure_singleton]
  have hc' : c ∈ Submodule.span 𝕜 (Set.range fun n : ℕ ↦ a ^ n) := hsp ▸ hc
  have hd' : d ∈ Submodule.span 𝕜 (Set.range fun n : ℕ ↦ a ^ n) := hsp ▸ hd
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc'
  · rintro _ ⟨m, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hd'
    · rintro _ ⟨n, rfl⟩
      rw [← pow_add, add_comm, pow_add]
    · simp
    · intro u v _ _ hu hv
      rw [mul_add, add_mul, hu, hv]
    · intro r u _ hu
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hu]
  · simp
  · intro u v _ _ hu hv
    rw [add_mul, mul_add, hu, hv]
  · intro r u _ hu
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu]

/-- Any Hausdorff unital topological `𝕜`-algebra with continuous multiplication admitting a
unitally cyclic element is automatically commutative. -/
theorem mul_comm_of_isCyclicElement [T2Space A] [ContinuousMul A]
    {a : A} (ha : Algebra.IsCyclicElement 𝕜 a) (x y : A) : x * y = y * x := by
  have hstep1 : ∀ c ∈ Algebra.adjoin 𝕜 ({a} : Set A), ∀ b : A, c * b = b * c := by
    intro c hc
    have hcl : IsClosed {b : A | c * b = b * c} :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have hsub : (Algebra.adjoin 𝕜 ({a} : Set A) : Set A) ⊆ {b : A | c * b = b * c} :=
      fun d hd ↦ unital_adjoin_singleton_mul_comm 𝕜 hc hd
    have huniv : {b : A | c * b = b * c} = Set.univ :=
      Set.eq_univ_of_subset (hcl.closure_subset_iff.mpr hsub) ha.closure_eq
    intro b
    have hb : b ∈ {z : A | c * z = z * c} := by rw [huniv]; trivial
    exact hb
  have hcl2 : IsClosed {c : A | c * y = y * c} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hsub2 : (Algebra.adjoin 𝕜 ({a} : Set A) : Set A) ⊆ {c : A | c * y = y * c} :=
    fun c hc ↦ hstep1 c hc y
  have huniv2 : {c : A | c * y = y * c} = Set.univ :=
    Set.eq_univ_of_subset (hcl2.closure_subset_iff.mpr hsub2) ha.closure_eq
  have hx : x ∈ {c : A | c * y = y * c} := by rw [huniv2]; trivial
  exact hx

/-- In any Hausdorff unital topological `𝕜`-algebra `A` with continuous multiplication, if `a` is
unitally cyclic, then a closed `𝕜`-subspace `W` is invariant under left multiplication by `a` if
and only if `W` is a closed two-sided ideal of `A`. -/
theorem isClosedIdeal_iff_mul_left_invariant_of_isCyclicElement
    [T2Space A] [ContinuousMul A] {a : A} (ha : Algebra.IsCyclicElement 𝕜 a)
    {W : Submodule 𝕜 A} (hW : IsClosed (W : Set A)) :
    NonUnitalAlgebra.IsClosedIdeal 𝕜 W ↔ ∀ x ∈ W, a * x ∈ W := by
  refine ⟨fun hI x hx ↦ (hI.2 a x hx).1, fun hinv ↦ ⟨hW, fun b x hx ↦ ?_⟩⟩
  have hpow : ∀ n : ℕ, ∀ y ∈ W, a ^ n * y ∈ W := fun n ↦ by
    induction n with
    | zero => intro y hy; simp [hy]
    | succ k ih =>
      intro y hy
      rw [pow_succ', mul_assoc]
      exact hinv _ (ih y hy)
  have hsub : (Algebra.adjoin 𝕜 ({a} : Set A) : Set A) ⊆ {c : A | c * x ∈ W} := by
    intro c hc
    have hmem : c ∈ Submodule.span 𝕜 (Set.range fun n : ℕ ↦ a ^ n) := by
      have hsp : Subalgebra.toSubmodule (Algebra.adjoin 𝕜 ({a} : Set A)) =
          Submodule.span 𝕜 (Submonoid.closure ({a} : Set A) : Set A) :=
        Algebra.adjoin_eq_span 𝕜 ({a} : Set A)
      have hcl : (Submonoid.closure ({a} : Set A) : Set A) = Set.range fun n : ℕ ↦ a ^ n := by
        ext y
        simp [Submonoid.mem_closure_singleton]
      rw [← hcl, ← hsp]
      exact hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨n, rfl⟩
      exact hpow n x hx
    · simp only [Set.mem_ofPred_eq, zero_mul, Submodule.zero_mem]
    · intro u v _ _ hu hv
      simp only [Set.mem_ofPred_eq, add_mul]
      exact W.add_mem hu hv
    · intro r u _ hu
      simp only [Set.mem_ofPred_eq, Algebra.smul_mul_assoc]
      exact W.smul_mem r hu
  have hclosed : IsClosed {c : A | c * x ∈ W} :=
    hW.preimage (continuous_id.mul continuous_const)
  have huniv : {c : A | c * x ∈ W} = Set.univ :=
    Set.eq_univ_of_subset (hclosed.closure_subset_iff.mpr hsub) ha.closure_eq
  have hb : b * x ∈ W := by
    change b ∈ {c : A | c * x ∈ W}
    rw [huniv]; trivial
  exact ⟨hb, mul_comm_of_isCyclicElement 𝕜 ha x b ▸ hb⟩

end UnitalCyclic

end Algebra

/-! ### Section 2: Codimension-One Ideal Correspondence -/

namespace AlgHom

section CodimOneIdeal

variable {𝕜 A : Type*} [CommRing 𝕜] [CommRing A] [Algebra 𝕜 A]

/-- Every element `h : A` decomposes relative to a character `φ : A →ₐ[𝕜] 𝕜` as
`h = φ h • 1 + (h - φ h • 1)` with `h - φ h • 1 ∈ RingHom.ker φ`. -/
theorem eq_smul_one_add_sub_mem_ker (φ : A →ₐ[𝕜] 𝕜) (h : A) :
    h = φ h • (1 : A) + (h - φ h • (1 : A)) ∧ h - φ h • (1 : A) ∈ RingHom.ker φ.toRingHom := by
  refine ⟨by abel, ?_⟩
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_smul, map_one,
    smul_eq_mul, mul_one, sub_self]

/-- For a character `φ : A →ₐ[𝕜] 𝕜` on a commutative `𝕜`-algebra `A`, a `𝕜`-submodule `J` is
stable under multiplication by elements of `RingHom.ker φ.toRingHom` if and only if `J` is an
ideal of `A` (i.e. stable under multiplication by all of `A`). -/
theorem mem_ker_ideal_iff (φ : A →ₐ[𝕜] 𝕜) {J : Submodule 𝕜 A} :
    (∀ h ∈ RingHom.ker φ.toRingHom, ∀ j ∈ J, h * j ∈ J) ↔ ∀ h : A, ∀ j ∈ J, h * j ∈ J := by
  refine ⟨fun hmul h j hj ↦ ?_, fun hmul h _ j hj ↦ hmul h j hj⟩
  obtain ⟨hdecomp, hker⟩ := eq_smul_one_add_sub_mem_ker φ h
  rw [hdecomp, add_mul, smul_mul_assoc, one_mul]
  exact J.add_mem (J.smul_mem (φ h) hj) (hmul _ hker j hj)

/-- Equivalent formulation for submodules `J : Submodule 𝕜 (LinearMap.ker φ.toLinearMap)`:
`J` is closed under multiplication by elements of `LinearMap.ker φ.toLinearMap` if and only if
its image in `A` is an ideal of `A` contained in `RingHom.ker φ.toRingHom`. -/
theorem submodule_ker_ideal_iff (φ : A →ₐ[𝕜] 𝕜)
    (J : Submodule 𝕜 (LinearMap.ker φ.toLinearMap)) :
    (∀ (h : LinearMap.ker φ.toLinearMap), ∀ j ∈ J,
      (⟨(h : A) * (j : A), by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul,
          show φ (j : A) = 0 from j.property, mul_zero]⟩ : LinearMap.ker φ.toLinearMap) ∈ J) ↔
      ∃ I : Ideal A, (∀ x ∈ I, x ∈ RingHom.ker φ.toRingHom) ∧
        (I : Set A) = ((↑) : LinearMap.ker φ.toLinearMap → A) ''
          (J : Set (LinearMap.ker φ.toLinearMap)) := by
  constructor
  · intro hmul
    let J' : Submodule 𝕜 A := J.map (Submodule.subtype (LinearMap.ker φ.toLinearMap))
    have hJ'_le : ∀ x ∈ J', x ∈ RingHom.ker φ.toRingHom := by
      rintro x ⟨y, _, rfl⟩
      exact y.property
    have hJ'_mul : ∀ h : A, ∀ j ∈ J', h * j ∈ J' := (mem_ker_ideal_iff φ).mp <| by
      rintro h hh _ ⟨j, hj, rfl⟩
      exact ⟨⟨h * (j : A), by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul,
          show φ (j : A) = 0 from j.property, mul_zero]⟩, hmul ⟨h, hh⟩ j hj, rfl⟩
    refine ⟨{
      carrier := (J' : Set A)
      add_mem' := J'.add_mem'
      zero_mem' := J'.zero_mem'
      smul_mem' := fun a _ hx ↦ hJ'_mul a _ hx }, hJ'_le, rfl⟩
  · rintro ⟨I, _, hI_eq⟩ h j hj
    have hjI : (j : A) ∈ I := by
      rw [← SetLike.mem_coe, hI_eq]
      exact ⟨j, hj, rfl⟩
    have hhjI : (h : A) * (j : A) ∈ I := I.mul_mem_left (h : A) hjI
    rw [← SetLike.mem_coe, hI_eq] at hhjI
    rcases hhjI with ⟨k, hk, hkeq⟩
    have heq : (⟨(h : A) * (j : A), by
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul,
        show φ (j : A) = 0 from j.property, mul_zero]⟩ : LinearMap.ker φ.toLinearMap) = k :=
      Subtype.ext hkeq.symm
    rwa [heq]

/-- If `φ : A →ₐ[𝕜] 𝕜` is continuous (with `T1Space 𝕜`), then `LinearMap.ker φ.toLinearMap` is
closed in `A`, and a subset `J` of `LinearMap.ker φ.toLinearMap` is closed in the subspace
topology if and only if its image in `A` is closed in `A`. -/
theorem isClosed_ker_ideal_iff [TopologicalSpace 𝕜] [T1Space 𝕜] [TopologicalSpace A]
    (φ : A →ₐ[𝕜] 𝕜) (hφ : Continuous φ) (J : Submodule 𝕜 (LinearMap.ker φ.toLinearMap)) :
    IsClosed (J : Set (LinearMap.ker φ.toLinearMap)) ↔
      IsClosed (((↑) : LinearMap.ker φ.toLinearMap → A) ''
        (J : Set (LinearMap.ker φ.toLinearMap))) := by
  have hker_closed : IsClosed (LinearMap.ker φ.toLinearMap : Set A) := by
    have : (LinearMap.ker φ.toLinearMap : Set A) = φ ⁻¹' {0} := by
      ext x; simp [LinearMap.mem_ker]
    rw [this]
    exact isClosed_singleton.preimage hφ
  exact ⟨hker_closed.isClosedEmbedding_subtypeVal.isClosedMap _,
    fun hcl ↦ by
      have : (J : Set (LinearMap.ker φ.toLinearMap)) =
          ((↑) : LinearMap.ker φ.toLinearMap → A) ⁻¹'
            (((↑) : LinearMap.ker φ.toLinearMap → A) ''
              (J : Set (LinearMap.ker φ.toLinearMap))) :=
        (Set.preimage_image_eq _ Subtype.val_injective).symm
      rw [this]
      exact hcl.preimage continuous_subtypeVal⟩

end CodimOneIdeal

end AlgHom

/-! ### Section 3: Closed Invariant Subspace Lattice and Similarity Conjugacy -/

namespace ContinuousLinearMap

section ClosedInvtSubmodules

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- A `𝕜`-submodule `W` is a *closed invariant subspace* of a continuous linear map `T : E →L[𝕜] E`
if `W` is closed in `E` and `T x ∈ W` for every `x ∈ W`. -/
def IsClosedInvt (T : E →L[𝕜] E) (W : Submodule 𝕜 E) : Prop :=
  IsClosed (W : Set E) ∧ ∀ x ∈ W, T x ∈ W

/-- Definitional formula for `ContinuousLinearMap.IsClosedInvt`. -/
theorem isClosedInvt_def (T : E →L[𝕜] E) (W : Submodule 𝕜 E) :
    IsClosedInvt T W = (IsClosed (W : Set E) ∧ ∀ x ∈ W, T x ∈ W) :=
  rfl

/-- Definitional characterization of `ContinuousLinearMap.IsClosedInvt`. -/
@[simp, grind =]
theorem isClosedInvt_iff {T : E →L[𝕜] E} {W : Submodule 𝕜 E} :
    IsClosedInvt T W ↔ IsClosed (W : Set E) ∧ ∀ x ∈ W, T x ∈ W :=
  Iff.rfl

/-- The set `Lat T` of all closed invariant `𝕜`-subspaces of `T : E →L[𝕜] E`. -/
def closedInvtSubmodules (T : E →L[𝕜] E) : Set (Submodule 𝕜 E) :=
  {W : Submodule 𝕜 E | IsClosedInvt T W}

/-- Definitional formula for `ContinuousLinearMap.closedInvtSubmodules`. -/
theorem closedInvtSubmodules_def (T : E →L[𝕜] E) :
    closedInvtSubmodules T = {W : Submodule 𝕜 E | IsClosedInvt T W} :=
  rfl

/-- Membership characterization for `ContinuousLinearMap.closedInvtSubmodules`. -/
@[simp, grind =]
theorem mem_closedInvtSubmodules_iff {T : E →L[𝕜] E} {W : Submodule 𝕜 E} :
    W ∈ closedInvtSubmodules T ↔ IsClosed (W : Set E) ∧ ∀ x ∈ W, T x ∈ W :=
  Iff.rfl

/-- Connection with `Module.End.invtSubmodule`: a submodule belongs to `closedInvtSubmodules T`
iff it is closed and belongs to `Module.End.invtSubmodule (T : Module.End 𝕜 E)`. -/
theorem mem_closedInvtSubmodules_iff_mem_invtSubmodule {T : E →L[𝕜] E} {W : Submodule 𝕜 E} :
    W ∈ closedInvtSubmodules T ↔
      IsClosed (W : Set E) ∧ W ∈ Module.End.invtSubmodule (T : Module.End 𝕜 E) :=
  Iff.rfl

/-- Similarity transfer of closed invariant subspaces: if `e : E ≃L[𝕜] F` intertwines `T` and `S`
via `e (T x) = S (e x)`, then `W ∈ Lat T` iff `e '' W ∈ Lat S`. -/
theorem mem_closedInvtSubmodules_map_iff_of_intertwine
    {T : E →L[𝕜] E} {S : F →L[𝕜] F} (e : E ≃L[𝕜] F)
    (hinter : ∀ x : E, e (T x) = S (e x)) (W : Submodule 𝕜 E) :
    W.map (e : E →ₗ[𝕜] F) ∈ closedInvtSubmodules S ↔ W ∈ closedInvtSubmodules T := by
  have hcl : IsClosed (W.map (e : E →ₗ[𝕜] F) : Set F) ↔ IsClosed (W : Set E) := by
    change IsClosed (e '' (W : Set E)) ↔ IsClosed (W : Set E)
    exact e.toHomeomorph.isClosed_image
  constructor
  · rintro ⟨hWcl, hWinv⟩
    refine ⟨hcl.mp hWcl, fun x hx ↦ ?_⟩
    have h1 : S (e x) ∈ W.map (e : E →ₗ[𝕜] F) := hWinv (e x) ⟨x, hx, rfl⟩
    rw [← hinter x] at h1
    rcases h1 with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy
  · rintro ⟨hWcl, hWinv⟩
    refine ⟨hcl.mpr hWcl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change S (e x) ∈ W.map (e : E →ₗ[𝕜] F)
    rw [← hinter x]
    exact ⟨T x, hWinv x hx, rfl⟩

/-- Explicit description of `Lat T` under similarity `e ∘L T = S ∘L e`: a submodule `W` of `E`
belongs to `Lat T` if and only if `W = e⁻¹(U)` for some `U ∈ Lat S`. -/
theorem mem_closedInvtSubmodules_iff_of_intertwine
    {T : E →L[𝕜] E} {S : F →L[𝕜] F} (e : E ≃L[𝕜] F)
    (hinter : ∀ x : E, e (T x) = S (e x)) (W : Submodule 𝕜 E) :
    W ∈ closedInvtSubmodules T ↔
      ∃ U ∈ closedInvtSubmodules S, W = U.map (e.symm : F →ₗ[𝕜] E) := by
  constructor
  · intro hW
    refine ⟨W.map (e : E →ₗ[𝕜] F),
      (mem_closedInvtSubmodules_map_iff_of_intertwine e hinter W).mpr hW, ?_⟩
    ext x
    simp only [Submodule.mem_map]
    exact ⟨fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩, by
      rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
      change e.symm (e y) = x at hyx
      rw [e.symm_apply_apply] at hyx
      exact hyx ▸ hy⟩
  · rintro ⟨U, hU, rfl⟩
    rw [← mem_closedInvtSubmodules_map_iff_of_intertwine e hinter]
    have heq : (U.map (e.symm : F →ₗ[𝕜] E)).map (e : E →ₗ[𝕜] F) = U := by
      ext y
      simp only [Submodule.mem_map]
      exact ⟨by
          rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          change e (e.symm u) ∈ U
          simpa using hu,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    rwa [heq]

/-- Order isomorphism between the lattices of closed invariant subspaces of similar bounded
operators `e ∘L T = S ∘L e`. -/
def closedInvtSubmodulesOrderIso
    {T : E →L[𝕜] E} {S : F →L[𝕜] F} (e : E ≃L[𝕜] F)
    (hinter : ∀ x : E, e (T x) = S (e x)) :
    closedInvtSubmodules T ≃o closedInvtSubmodules S where
  toFun W := ⟨W.val.map (e : E →ₗ[𝕜] F),
    (mem_closedInvtSubmodules_map_iff_of_intertwine e hinter W.val).mpr W.property⟩
  invFun U := ⟨U.val.map (e.symm : F →ₗ[𝕜] E),
    (mem_closedInvtSubmodules_iff_of_intertwine e hinter _).mpr ⟨U.val, U.property, rfl⟩⟩
  left_inv W := Subtype.ext <| by
    ext x
    simp only [Submodule.mem_map]
    exact ⟨by
        rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
        change e.symm (e y) = x at hyx
        rw [e.symm_apply_apply] at hyx
        exact hyx ▸ hy,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv U := Subtype.ext <| by
    ext y
    simp only [Submodule.mem_map]
    exact ⟨by
        rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        change e (e.symm u) ∈ U.val
        simpa using hu,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  map_rel_iff' {W₁ W₂} := by
    change W₁.val.map (e : E →ₗ[𝕜] F) ≤ W₂.val.map (e : E →ₗ[𝕜] F) ↔ W₁.val ≤ W₂.val
    refine ⟨fun h x hx ↦ ?_, fun h ↦ Submodule.map_mono h⟩
    rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy

@[simp]
theorem closedInvtSubmodulesOrderIso_apply
    {T : E →L[𝕜] E} {S : F →L[𝕜] F} (e : E ≃L[𝕜] F)
    (hinter : ∀ x : E, e (T x) = S (e x)) (W : closedInvtSubmodules T) :
    (closedInvtSubmodulesOrderIso e hinter W : Submodule 𝕜 F) = W.val.map (e : E →ₗ[𝕜] F) :=
  rfl

@[simp]
theorem closedInvtSubmodulesOrderIso_symm_apply
    {T : E →L[𝕜] E} {S : F →L[𝕜] F} (e : E ≃L[𝕜] F)
    (hinter : ∀ x : E, e (T x) = S (e x)) (U : closedInvtSubmodules S) :
    ((closedInvtSubmodulesOrderIso e hinter).symm U : Submodule 𝕜 E) =
      U.val.map (e.symm : F →ₗ[𝕜] E) :=
  rfl

end ClosedInvtSubmodules

end ContinuousLinearMap

/-! ### Section 4: Equivalent Submultiplicative Algebra Norm -/

namespace NormedSpace

section EquivalentBanachAlgebraNorm

/-- If a normed `𝕜`-space `A` carries a multiplication satisfying `‖x * y‖ ≤ C * ‖x‖ * ‖y‖` for a
positive constant `C > 0`, then the rescaled norm `n x = C * ‖x‖` is a `𝕜`-homogeneous norm
equivalent to `‖·‖` and strictly submultiplicative (`n (x * y) ≤ n x * n y`), making `A` a Banach
algebra under an equivalent norm whenever `A` is complete. -/
theorem exists_equiv_submultiplicative_norm
    (𝕜 : Type*) [NormedField 𝕜] {A : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A] [Mul A]
    {C : ℝ} (hC : 0 < C) (hmul : ∀ x y : A, ‖x * y‖ ≤ C * ‖x‖ * ‖y‖) :
    ∃ (n : A → ℝ),
      (∀ x, 0 ≤ n x) ∧
      (∀ x, n x = 0 ↔ x = 0) ∧
      (∀ x, n (-x) = n x) ∧
      (∀ (c : 𝕜) (x : A), n (c • x) = ‖c‖ * n x) ∧
      (∀ x y, n (x + y) ≤ n x + n y) ∧
      (∀ x y, n (x * y) ≤ n x * n y) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x, c₁ * ‖x‖ ≤ n x ∧ n x ≤ c₂ * ‖x‖) := by
  refine ⟨fun x ↦ C * ‖x‖,
    fun x ↦ mul_nonneg hC.le (norm_nonneg x),
    fun x ↦ by simp only [mul_eq_zero, hC.ne', false_or, norm_eq_zero],
    fun x ↦ by dsimp only; rw [norm_neg],
    fun c x ↦ by dsimp only; rw [norm_smul]; ring,
    fun x y ↦ by
      dsimp only
      calc C * ‖x + y‖ ≤ C * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left (norm_add_le x y) hC.le
        _ = C * ‖x‖ + C * ‖y‖ := mul_add C ‖x‖ ‖y‖,
    fun x y ↦ by
      dsimp only
      calc C * ‖x * y‖ ≤ C * (C * ‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (hmul x y) hC.le
        _ = (C * ‖x‖) * (C * ‖y‖) := by ring,
    ⟨C, C, hC, hC, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩⟩

end EquivalentBanachAlgebraNorm

end NormedSpace
