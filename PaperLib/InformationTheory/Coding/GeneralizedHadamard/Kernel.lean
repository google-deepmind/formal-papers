/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Translation Kernels, Linear Span Rank, and Equivalence Invariance of Codes

This module develops the unbundled linearity predicate, linear span rank $r(C)$, and translation
kernel $\mathrm{K}(C) = \{ x : x + C = C \}$ for unrestricted codes $C \subseteq F^{\iota}$,
together with the $\mathbb{Z}_p$-submodule structure and kernel dimension $k(C)$ for $p$-ary codes
over $\mathbb{Z}_p$, proved under standard Lean axioms. It establishes the subcode inequality
$k(C) \le r(C)$ when $0 \in C$, the exact kernel characterization
$C \text{ is } \mathbb{Z}_p\text{-linear} \iff \mathrm{K}(C) = C$ (under which $r(C) = k(C)$),
and invariance of $r(C)$, $\mathrm{K}(C)$, and $k(C)$ under ambient linear equivalences,
monomial equivalences, and coordinate permutations.

## Main definitions

* `Coding.IsLinearCode`: unbundled linearity predicate for unrestricted codes
  `C : Set (ι → F)` over a semiring `F`.
* `Coding.codeRank`: the linear span rank $r(C) = \dim_F \langle C \rangle_F$.
* `Coding.codeKernel`, `Coding.codeKernelAddSubgroup`: the translation kernel
  $\mathrm{K}(C) = \{x \in M : x + C = C\}$ of a subset `C : Set M` in an additive commutative
  group `M` and its `AddSubgroup` structure.
* `Coding.zmodCodeKernelSubmodule`, `Coding.codeKernelDim`: the
  $\mathbb{Z}_p$-submodule $\mathrm{K}(C) \le \mathbb{Z}_p^{\iota}$ and kernel dimension $k(C)$.
* `Coding.evenWeightCode`, `Coding.nonlinearKernelCode`: concrete binary
  linear and nonlinear codes in $\mathbb{Z}_2^3$.

## Main results

* `Coding.isLinearCode_iff_zero_add_smul`: closure characterization of `IsLinearCode`
  under `0`, `+`, and `•`.
* `Coding.codeKernel_subset_self`, `Coding.codeKernelDim_le_codeRank`: the
  subcode inclusion $\mathrm{K}(C) \subseteq C$ and inequality $k(C) \le r(C)$ when $p$ is prime,
  $\iota$ is finite, and $0 \in C$.
* `Coding.codeKernel_eq_self_of_isLinearCode`,
  `Coding.zmodCodeKernelSubmodule_eq_span_of_isLinearCode`,
  `Coding.codeRank_eq_codeKernelDim_of_isLinearCode`,
  `Coding.isLinearCode_iff_codeKernel_eq_self`: linearity characterization via the
  translation kernel and equality $r(C) = k(C)$ for linear codes.
* `Coding.codeKernel_image_linearEquiv`, `Coding.codeRank_image_linearEquiv`,
  `Coding.codeKernelDim_image_linearEquiv`, `Coding.codeRank_image_monomialEquiv`,
  `Coding.codeKernelDim_image_monomialEquiv`, `Coding.codeRank_image_perm`,
  `Coding.codeKernelDim_image_perm`: invariance of the translation kernel, code rank, and
  kernel dimension under linear equivalences, monomial equivalences, and coordinate permutations.
* `Coding.evenWeightCode_rank_and_kernelDim`, `Coding.nonlinearKernelCode_witness`: separation
  computations showing $k(C) = r(C) = 2$ for the $[3, 2, 2]$ even-weight code and
  $0 < k(D) = 1 < 3 = r(D)$ for a nonlinear binary code containing $0$.

## References

* W. Cary Huffman and Vera Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7.
* Kevin T. Phelps, Josep Rifà, and Mercè Villanueva, *On the additive ($\mathbb{Z}_4$-linear and
  non-$\mathbb{Z}_4$-linear) Hadamard codes: rank and kernel*, IEEE Transactions on Information
  Theory, 2005, doi:10.1109/TIT.2005.860464.
* Steven T. Dougherty, Josep Rifà, and Mercè Villanueva, *Ranks and Kernels of Codes From
  Generalized Hadamard Matrices*, IEEE Transactions on Information Theory, 2015,
  doi:10.1109/TIT.2015.2509061.
* Steven T. Dougherty, *Algebraic Coding Theory Over Finite Commutative Rings*, Springer, 2017,
  doi:10.1007/978-3-319-59806-2.
* Dipak K. Bhunia, Cristina Fernández-Córdoba, Mercè Villanueva, *Construction and Linearity of
  Z_pZ_{p^2}-Linear Generalized Hadamard Codes*, arXiv:2203.15657 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace Coding

open TauCeti (monomialEquiv)

/-! ### 1. Unbundled linearity and linear span rank -/

section LinearityAndRank

/-- An unrestricted code `C : Set (ι → F)` over a semiring `F` is *linear* if it is the
underlying set of some `F`-submodule of the ambient word space `ι → F`. -/
def IsLinearCode (F : Type*) {ι : Type*} [Semiring F] (C : Set (ι → F)) : Prop :=
  ∃ L : Submodule F (ι → F), (L : Set (ι → F)) = C

/-- Definitional unfolding of `Coding.IsLinearCode`. -/
theorem isLinearCode_def (F : Type*) {ι : Type*} [Semiring F] (C : Set (ι → F)) :
    IsLinearCode F C ↔ ∃ L : Submodule F (ι → F), (L : Set (ι → F)) = C :=
  Iff.rfl

/-- An unrestricted code over a semiring `F` is linear if and only if it contains `0` and is
closed under addition and scalar multiplication. -/
theorem isLinearCode_iff_zero_add_smul (F : Type*) {ι : Type*} [Semiring F]
    (C : Set (ι → F)) :
    IsLinearCode F C ↔
      (0 : ι → F) ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧ (∀ (a : F), ∀ x ∈ C, a • x ∈ C) := by
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨L.zero_mem, fun _ hx _ hy ↦ L.add_mem hx hy, fun a _ hx ↦ L.smul_mem a hx⟩
  · rintro ⟨h0, hadd, hsmul⟩
    exact ⟨{
      carrier := C
      zero_mem' := h0
      add_mem' := fun hx hy ↦ hadd _ hx _ hy
      smul_mem' := fun a _ hx ↦ hsmul a _ hx }, rfl⟩

/-- The underlying set of an `F`-submodule is a linear code over `F`. -/
@[simp]
theorem isLinearCode_coe_submodule (F : Type*) {ι : Type*} [Semiring F]
    (L : Submodule F (ι → F)) : IsLinearCode F (L : Set (ι → F)) :=
  ⟨L, rfl⟩

/-- The zero code `{0}` is linear over any semiring. -/
@[simp]
theorem isLinearCode_singleton_zero (F : Type*) {ι : Type*} [Semiring F] :
    IsLinearCode F ({(0 : ι → F)} : Set (ι → F)) :=
  ⟨⊥, by simp⟩

/-- The empty set is never a linear code because every linear code contains `0`. -/
@[simp]
theorem not_isLinearCode_empty (F : Type*) {ι : Type*} [Semiring F] :
    ¬ IsLinearCode F (∅ : Set (ι → F)) := by
  rintro ⟨L, hL⟩
  have h0 : (0 : ι → F) ∈ (∅ : Set (ι → F)) := hL ▸ L.zero_mem
  exact Set.notMem_empty 0 h0

/-- For any linear code `C`, the `F`-linear span `Submodule.span F C` has underlying set `C`. -/
theorem IsLinearCode.coe_span {F : Type*} {ι : Type*} [Semiring F] {C : Set (ι → F)}
    (hC : IsLinearCode F C) : (Submodule.span F C : Set (ι → F)) = C := by
  obtain ⟨L, rfl⟩ := hC
  simp

/-- The *linear span rank* $r(C) = \dim_F \langle C \rangle_F$ of an unrestricted code
`C : Set (ι → F)` over a semiring `F`. -/
def codeRank (F : Type*) {ι : Type*} [Semiring F] (C : Set (ι → F)) : ℕ :=
  Module.finrank F (Submodule.span F C)

/-- Definitional formula for `Coding.codeRank`. -/
theorem codeRank_def (F : Type*) {ι : Type*} [Semiring F] (C : Set (ι → F)) :
    codeRank F C = Module.finrank F (Submodule.span F C) :=
  (rfl)

/-- For a linear code given by a submodule `L`, `codeRank F (L : Set (ι → F))` equals
`Module.finrank F L`. -/
@[simp]
theorem codeRank_coe_submodule (F : Type*) {ι : Type*} [Semiring F]
    (L : Submodule F (ι → F)) :
    codeRank F (L : Set (ι → F)) = Module.finrank F L := by
  rw [codeRank_def, Submodule.span_eq]

/-- The empty code over a nontrivial semiring has rank `0`. -/
@[simp]
theorem codeRank_empty (F : Type*) {ι : Type*} [Semiring F] [Nontrivial F] :
    codeRank F (∅ : Set (ι → F)) = 0 := by
  rw [codeRank_def, Submodule.span_empty, finrank_bot]

/-- The zero code `{0}` over a nontrivial semiring has rank `0`. -/
@[simp]
theorem codeRank_singleton_zero (F : Type*) {ι : Type*} [Semiring F] [Nontrivial F] :
    codeRank F ({(0 : ι → F)} : Set (ι → F)) = 0 := by
  rw [codeRank_def, Submodule.span_zero_singleton, finrank_bot]

/-- Code rank is monotone under inclusion on finite-dimensional coordinate spaces over a
division ring. -/
@[gcongr]
theorem codeRank_mono {F : Type*} {ι : Type*} [DivisionRing F] [Finite ι]
    {C D : Set (ι → F)} (hCD : C ⊆ D) : codeRank F C ≤ codeRank F D := by
  rw [codeRank_def, codeRank_def]
  exact Submodule.finrank_mono (Submodule.span_mono hCD)

/-- The linear span rank of any code in `ι → F` is at most `Fintype.card ι`. -/
theorem codeRank_le_card {F : Type*} {ι : Type*} [DivisionRing F] [Fintype ι]
    (C : Set (ι → F)) : codeRank F C ≤ Fintype.card ι := by
  rw [codeRank_def]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card F)

end LinearityAndRank

/-! ### 2. Translation kernel, additive subgroup, and `ZMod p` kernel submodule -/

section TranslationKernel

/-- The *translation kernel* $\mathrm{K}(C) = \{ x \in M : x + C = C \}$ of a subset `C : Set M`
in an additive commutative group `M`. -/
def codeKernel {M : Type*} [AddCommGroup M] (C : Set M) : Set M :=
  {x | (fun y ↦ x + y) '' C = C}

/-- Definitional formula for `Coding.codeKernel`. -/
theorem codeKernel_def {M : Type*} [AddCommGroup M] (C : Set M) :
    codeKernel C = {x | (fun y ↦ x + y) '' C = C} :=
  (rfl)

/-- Membership in `Coding.codeKernel C`. -/
@[simp, grind =]
theorem mem_codeKernel_iff {M : Type*} [AddCommGroup M] {C : Set M} {x : M} :
    x ∈ codeKernel C ↔ (fun y ↦ x + y) '' C = C :=
  Iff.rfl

/-- Characterization of `x ∈ codeKernel C` by forward and backward translation closure. -/
theorem mem_codeKernel_iff_forall {M : Type*} [AddCommGroup M] {C : Set M} {x : M} :
    x ∈ codeKernel C ↔ (∀ y ∈ C, x + y ∈ C) ∧ (∀ y ∈ C, -x + y ∈ C) := by
  rw [mem_codeKernel_iff]
  constructor
  · intro hx
    refine ⟨fun y hy ↦ hx ▸ ⟨y, hy, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ : y ∈ (fun z ↦ x + z) '' C := hx.symm ▸ hy
    simpa using hz
  · rintro ⟨hadd, hneg⟩
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hadd z hz, fun hy ↦ ⟨-x + y, hneg y hy, by simp⟩⟩

/-- Adding an element of `codeKernel C` to an element of `C` stays in `C`. -/
theorem add_mem_of_mem_codeKernel {M : Type*} [AddCommGroup M] {C : Set M} {x y : M}
    (hx : x ∈ codeKernel C) (hy : y ∈ C) : x + y ∈ C :=
  (mem_codeKernel_iff_forall.mp hx).1 y hy

/-- `0` always lies in the translation kernel of any subset `C`. -/
theorem zero_mem_codeKernel {M : Type*} [AddCommGroup M] (C : Set M) : (0 : M) ∈ codeKernel C := by
  simp [mem_codeKernel_iff]

/-- The translation kernel is closed under addition. -/
theorem add_mem_codeKernel {M : Type*} [AddCommGroup M] {C : Set M} {x y : M}
    (hx : x ∈ codeKernel C) (hy : y ∈ codeKernel C) : x + y ∈ codeKernel C := by
  rw [mem_codeKernel_iff] at hx hy ⊢
  have hcomp : (fun z ↦ (x + y) + z) = (fun w ↦ x + w) ∘ (fun z ↦ y + z) := by
    ext z; simp [add_assoc]
  rw [hcomp, Set.image_comp, hy, hx]

/-- The translation kernel is closed under negation. -/
theorem neg_mem_codeKernel {M : Type*} [AddCommGroup M] {C : Set M} {x : M}
    (hx : x ∈ codeKernel C) : -x ∈ codeKernel C := by
  rw [mem_codeKernel_iff] at hx ⊢
  have hinv : (fun y ↦ -x + y) '' ((fun y ↦ x + y) '' C) = C := by
    rw [← Set.image_comp]
    have hid : (fun y ↦ -x + y) ∘ (fun y ↦ x + y) = id := by ext y; simp
    rw [hid, Set.image_id]
  simpa [hx] using hinv

/-- The translation kernel `Coding.codeKernel C` packaged as an `AddSubgroup M`. -/
def codeKernelAddSubgroup {M : Type*} [AddCommGroup M] (C : Set M) : AddSubgroup M where
  carrier := codeKernel C
  zero_mem' := zero_mem_codeKernel C
  add_mem' := add_mem_codeKernel
  neg_mem' := neg_mem_codeKernel

/-- Definitional structure equality for `Coding.codeKernelAddSubgroup`. -/
theorem codeKernelAddSubgroup_def {M : Type*} [AddCommGroup M] (C : Set M) :
    codeKernelAddSubgroup C =
      { carrier := codeKernel C
        zero_mem' := zero_mem_codeKernel C
        add_mem' := add_mem_codeKernel
        neg_mem' := neg_mem_codeKernel } :=
  (rfl)

/-- The underlying set of `Coding.codeKernelAddSubgroup C` is `Coding.codeKernel C`. -/
@[simp]
theorem coe_codeKernelAddSubgroup {M : Type*} [AddCommGroup M] (C : Set M) :
    (codeKernelAddSubgroup C : Set M) = codeKernel C :=
  (rfl)

/-- Membership in `Coding.codeKernelAddSubgroup C`. -/
@[simp, grind =]
theorem mem_codeKernelAddSubgroup_iff {M : Type*} [AddCommGroup M] {C : Set M} {x : M} :
    x ∈ codeKernelAddSubgroup C ↔ x ∈ codeKernel C :=
  Iff.rfl

/-- If `0 ∈ C`, then the translation kernel `codeKernel C` is contained in `C`. -/
theorem codeKernel_subset_self {M : Type*} [AddCommGroup M] {C : Set M}
    (h0 : (0 : M) ∈ C) : codeKernel C ⊆ C := fun x hx ↦
  add_zero x ▸ add_mem_of_mem_codeKernel hx h0

/-- For any `p : ℕ` and code `C : Set (ι → ZMod p)`, the translation kernel `codeKernel C` is a
$\mathbb{Z}_p$-submodule of `ι → ZMod p`. -/
def zmodCodeKernelSubmodule (p : ℕ) {ι : Type*} (C : Set (ι → ZMod p)) :
    Submodule (ZMod p) (ι → ZMod p) :=
  AddSubgroup.toZModSubmodule p (codeKernelAddSubgroup C)

/-- Definitional formula for `Coding.zmodCodeKernelSubmodule`. -/
theorem zmodCodeKernelSubmodule_def (p : ℕ) {ι : Type*} (C : Set (ι → ZMod p)) :
    zmodCodeKernelSubmodule p C = AddSubgroup.toZModSubmodule p (codeKernelAddSubgroup C) :=
  (rfl)

/-- The underlying set of `Coding.zmodCodeKernelSubmodule p C` is `Coding.codeKernel C`. -/
@[simp]
theorem coe_zmodCodeKernelSubmodule (p : ℕ) {ι : Type*} (C : Set (ι → ZMod p)) :
    (zmodCodeKernelSubmodule p C : Set (ι → ZMod p)) = codeKernel C :=
  (rfl)

/-- Membership in `Coding.zmodCodeKernelSubmodule p C`. -/
@[simp, grind =]
theorem mem_zmodCodeKernelSubmodule_iff {p : ℕ} {ι : Type*} {C : Set (ι → ZMod p)}
    {x : ι → ZMod p} :
    x ∈ zmodCodeKernelSubmodule p C ↔ x ∈ codeKernel C :=
  Iff.rfl

/-- If `0 ∈ C`, then the kernel submodule `zmodCodeKernelSubmodule p C` is a subcode of `C`. -/
theorem zmodCodeKernelSubmodule_subset_self {p : ℕ} {ι : Type*} {C : Set (ι → ZMod p)}
    (h0 : (0 : ι → ZMod p) ∈ C) : (zmodCodeKernelSubmodule p C : Set (ι → ZMod p)) ⊆ C :=
  codeKernel_subset_self h0

/-- If `0 ∈ C`, then `zmodCodeKernelSubmodule p C ≤ Submodule.span (ZMod p) C`. -/
theorem zmodCodeKernelSubmodule_le_span {p : ℕ} {ι : Type*} {C : Set (ι → ZMod p)}
    (h0 : (0 : ι → ZMod p) ∈ C) :
    zmodCodeKernelSubmodule p C ≤ Submodule.span (ZMod p) C := fun _ hx ↦
  Submodule.subset_span (zmodCodeKernelSubmodule_subset_self h0 hx)

/-- The *kernel dimension* $k(C) = \dim_{\mathbb{Z}_p} \mathrm{K}(C)$ of a $p$-ary code
`C : Set (ι → ZMod p)`. -/
def codeKernelDim (p : ℕ) {ι : Type*} (C : Set (ι → ZMod p)) : ℕ :=
  Module.finrank (ZMod p) (zmodCodeKernelSubmodule p C)

/-- Definitional formula for `Coding.codeKernelDim`. -/
theorem codeKernelDim_def (p : ℕ) {ι : Type*} (C : Set (ι → ZMod p)) :
    codeKernelDim p C = Module.finrank (ZMod p) (zmodCodeKernelSubmodule p C) :=
  (rfl)

/-- When `p` is prime, `ι` is finite, and `0 ∈ C`, the kernel dimension $k(C)$ is at most the
linear span rank $r(C)$. -/
theorem codeKernelDim_le_codeRank {p : ℕ} {ι : Type*} [Fact p.Prime] [Finite ι]
    {C : Set (ι → ZMod p)} (h0 : (0 : ι → ZMod p) ∈ C) :
    codeKernelDim p C ≤ codeRank (ZMod p) C := by
  have := Fintype.ofFinite ι
  rw [codeKernelDim_def, codeRank_def]
  exact Submodule.finrank_mono (zmodCodeKernelSubmodule_le_span h0)

end TranslationKernel

/-! ### 3. Kernel characterization of linear codes -/

section LinearityCharacterization

/-- For any linear code `C` over a ring `F`, its translation kernel `codeKernel C` equals `C`. -/
theorem codeKernel_eq_self_of_isLinearCode {F : Type*} {ι : Type*} [Ring F]
    {C : Set (ι → F)} (hC : IsLinearCode F C) : codeKernel C = C := by
  obtain ⟨L, rfl⟩ := hC
  ext x
  rw [mem_codeKernel_iff_forall]
  refine ⟨fun ⟨hadd, _⟩ ↦ ?_, fun hx ↦
    ⟨fun y hy ↦ L.add_mem hx hy, fun y hy ↦ L.add_mem (L.neg_mem hx) hy⟩⟩
  simpa using hadd 0 L.zero_mem

/-- For a $\mathbb{Z}_p$-linear code `C`, its kernel submodule `zmodCodeKernelSubmodule p C`
coincides with its linear span `Submodule.span (ZMod p) C`. -/
theorem zmodCodeKernelSubmodule_eq_span_of_isLinearCode {p : ℕ} {ι : Type*}
    {C : Set (ι → ZMod p)} (hC : IsLinearCode (ZMod p) C) :
    zmodCodeKernelSubmodule p C = Submodule.span (ZMod p) C := by
  ext x
  rw [mem_zmodCodeKernelSubmodule_iff, codeKernel_eq_self_of_isLinearCode hC,
    ← SetLike.mem_coe, hC.coe_span]

/-- For any $\mathbb{Z}_p$-linear code `C`, its linear span rank $r(C)$ equals its kernel
dimension $k(C)$. -/
theorem codeRank_eq_codeKernelDim_of_isLinearCode {p : ℕ} {ι : Type*}
    {C : Set (ι → ZMod p)} (hC : IsLinearCode (ZMod p) C) :
    codeRank (ZMod p) C = codeKernelDim p C := by
  rw [codeRank_def, codeKernelDim_def, zmodCodeKernelSubmodule_eq_span_of_isLinearCode hC]

/-- A $p$-ary code `C : Set (ι → ZMod p)` is $\mathbb{Z}_p$-linear if and only if
`codeKernel C = C`. -/
theorem isLinearCode_iff_codeKernel_eq_self {p : ℕ} {ι : Type*} {C : Set (ι → ZMod p)} :
    IsLinearCode (ZMod p) C ↔ codeKernel C = C :=
  ⟨codeKernel_eq_self_of_isLinearCode, fun hk ↦ ⟨zmodCodeKernelSubmodule p C, hk⟩⟩

/-- A nonempty $p$-ary code `C : Set (ι → ZMod p)` is $\mathbb{Z}_p$-linear if and only if
`C ⊆ codeKernel C`. -/
theorem isLinearCode_iff_subset_codeKernel {p : ℕ} {ι : Type*} {C : Set (ι → ZMod p)}
    (hC : C.Nonempty) : IsLinearCode (ZMod p) C ↔ C ⊆ codeKernel C := by
  constructor
  · intro hlin; rw [codeKernel_eq_self_of_isLinearCode hlin]
  · intro hsub
    obtain ⟨c, hc⟩ := hC
    have h0 : (0 : ι → ZMod p) ∈ C := by
      simpa using add_mem_of_mem_codeKernel (neg_mem_codeKernel (hsub hc)) hc
    exact isLinearCode_iff_codeKernel_eq_self.mpr (le_antisymm (codeKernel_subset_self h0) hsub)

end LinearityCharacterization

/-! ### 4. Equivalence invariance of `codeKernel`, `codeRank`, and `codeKernelDim` -/

section EquivalenceInvariance

/-- Any additive equivalence `e : M ≃+ N` commutes with taking translation kernels:
`codeKernel (e '' C) = e '' codeKernel C`. -/
@[simp]
theorem codeKernel_image_addEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (C : Set M) : codeKernel (e '' C) = e '' codeKernel C := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image, mem_codeKernel_iff, mem_codeKernel_iff]
  have hcomp : (fun z ↦ e x + z) ∘ e = e ∘ (fun w ↦ x + w) := by ext w; simp
  rw [← Set.image_comp, hcomp, Set.image_comp, Set.image_eq_image e.injective]

/-- Any $R$-linear equivalence `e : M ≃ₗ[R] N` commutes with taking translation kernels:
`codeKernel (e '' C) = e '' codeKernel C`. -/
@[simp]
theorem codeKernel_image_linearEquiv {R M N : Type*} [Semiring R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (C : Set M) : codeKernel (e '' C) = e '' codeKernel C :=
  codeKernel_image_addEquiv e.toAddEquiv C

/-- Linear span rank is invariant under ambient linear equivalences `e : (ι → F) ≃ₗ[F] (κ → F)`. -/
@[simp]
theorem codeRank_image_linearEquiv {F : Type*} {ι κ : Type*} [Semiring F]
    (e : (ι → F) ≃ₗ[F] (κ → F)) (C : Set (ι → F)) : codeRank F (e '' C) = codeRank F C := by
  rw [codeRank_def, codeRank_def]
  change Module.finrank F (Submodule.span F ((e : (ι → F) →ₗ[F] (κ → F)) '' C)) = _
  rw [Submodule.span_image, LinearEquiv.finrank_map_eq]

/-- Mapping `zmodCodeKernelSubmodule p C` along a $\mathbb{Z}_p$-linear equivalence `e` yields
`zmodCodeKernelSubmodule p (e '' C)`. -/
@[simp]
theorem zmodCodeKernelSubmodule_map_linearEquiv {p : ℕ} {ι κ : Type*}
    (e : (ι → ZMod p) ≃ₗ[ZMod p] (κ → ZMod p)) (C : Set (ι → ZMod p)) :
    (zmodCodeKernelSubmodule p C).map (e : (ι → ZMod p) →ₗ[ZMod p] (κ → ZMod p)) =
      zmodCodeKernelSubmodule p (e '' C) := by
  apply SetLike.coe_injective
  rw [Submodule.map_coe, coe_zmodCodeKernelSubmodule, coe_zmodCodeKernelSubmodule,
    codeKernel_image_linearEquiv]
  rfl

/-- Kernel dimension $k(C)$ is invariant under $\mathbb{Z}_p$-linear equivalences
`e : (ι → ZMod p) ≃ₗ[ZMod p] (κ → ZMod p)`. -/
@[simp]
theorem codeKernelDim_image_linearEquiv {p : ℕ} {ι κ : Type*}
    (e : (ι → ZMod p) ≃ₗ[ZMod p] (κ → ZMod p)) (C : Set (ι → ZMod p)) :
    codeKernelDim p (e '' C) = codeKernelDim p C := by
  rw [codeKernelDim_def, codeKernelDim_def, ← zmodCodeKernelSubmodule_map_linearEquiv e C,
    LinearEquiv.finrank_map_eq]

/-- Linear span rank is invariant under monomial equivalences `TauCeti.monomialEquiv u σ`. -/
theorem codeRank_image_monomialEquiv {F : Type*} {ι κ : Type*} [CommSemiring F]
    (u : ι → Fˣ) (σ : ι ≃ κ) (C : Set (ι → F)) :
    codeRank F (monomialEquiv u σ '' C) = codeRank F C :=
  codeRank_image_linearEquiv (monomialEquiv u σ) C

/-- Kernel dimension $k(C)$ is invariant under monomial equivalences
`TauCeti.monomialEquiv u σ`. -/
theorem codeKernelDim_image_monomialEquiv {p : ℕ} {ι κ : Type*}
    (u : ι → (ZMod p)ˣ) (σ : ι ≃ κ) (C : Set (ι → ZMod p)) :
    codeKernelDim p (monomialEquiv u σ '' C) = codeKernelDim p C :=
  codeKernelDim_image_linearEquiv (monomialEquiv u σ) C

/-- Linear span rank is invariant under coordinate permutations
`LinearEquiv.funCongrLeft F F σ.symm`. -/
theorem codeRank_image_perm {F : Type*} {ι κ : Type*} [Semiring F]
    (σ : ι ≃ κ) (C : Set (ι → F)) :
    codeRank F (LinearEquiv.funCongrLeft F F σ.symm '' C) = codeRank F C :=
  codeRank_image_linearEquiv (LinearEquiv.funCongrLeft F F σ.symm) C

/-- Kernel dimension $k(C)$ is invariant under coordinate permutations
`LinearEquiv.funCongrLeft (ZMod p) (ZMod p) σ.symm`. -/
theorem codeKernelDim_image_perm {p : ℕ} {ι κ : Type*}
    (σ : ι ≃ κ) (C : Set (ι → ZMod p)) :
    codeKernelDim p (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) σ.symm '' C) =
      codeKernelDim p C :=
  codeKernelDim_image_linearEquiv (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) σ.symm) C

end EquivalenceInvariance

/-! ### 5. Concrete binary linear and nonlinear witnesses -/

section ConcreteWitnesses

/-- The `[3, 2, 2]` binary even-weight linear code `{x : Fin 3 → ZMod 2 | x 0 + x 1 + x 2 = 0}`. -/
def evenWeightCode : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {x | x 0 + x 1 + x 2 = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hx hy ⊢
    calc (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2)
        = (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) := by ring
      _ = 0 := by rw [hx, hy, add_zero]
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    calc c * x 0 + c * x 1 + c * x 2 = c * (x 0 + x 1 + x 2) := by ring
      _ = 0 := by rw [hx, mul_zero]

/-- Definitional carrier formula for `Coding.evenWeightCode`. -/
theorem evenWeightCode_def :
    (evenWeightCode : Set (Fin 3 → ZMod 2)) = {x : Fin 3 → ZMod 2 | x 0 + x 1 + x 2 = 0} :=
  (rfl)

/-- Membership in `Coding.evenWeightCode`. -/
@[simp, grind =]
theorem mem_evenWeightCode_iff {x : Fin 3 → ZMod 2} :
    x ∈ evenWeightCode ↔ x 0 + x 1 + x 2 = 0 :=
  Iff.rfl

/-- The binary even-weight code has linear span rank `2` and kernel dimension `2`. -/
theorem evenWeightCode_rank_and_kernelDim :
    codeRank (ZMod 2) (evenWeightCode : Set (Fin 3 → ZMod 2)) = 2 ∧
      codeKernelDim 2 (evenWeightCode : Set (Fin 3 → ZMod 2)) = 2 := by
  let φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : evenWeightCode = LinearMap.ker φ := by ext x; rfl
  have hsurj : Function.Surjective φ := fun a ↦ ⟨fun _ ↦ a, by
    change a + a + a = a; fin_cases a <;> rfl⟩
  have hrk : Module.finrank (ZMod 2) evenWeightCode = 2 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hker] at hsum
    omega
  have hcr : codeRank (ZMod 2) (evenWeightCode : Set (Fin 3 → ZMod 2)) = 2 := by
    rw [codeRank_coe_submodule, hrk]
  exact ⟨hcr, by
    rw [← codeRank_eq_codeKernelDim_of_isLinearCode (isLinearCode_coe_submodule _ _), hcr]⟩

/-- A nonlinear binary code in `Fin 3 → ZMod 2` containing `0` with a 1-dimensional translation
kernel and full 3-dimensional linear span: `{x | ¬ (x 1 = 1 ∧ x 2 = 1)}`. -/
def nonlinearKernelCode : Set (Fin 3 → ZMod 2) :=
  {x | ¬ (x 1 = 1 ∧ x 2 = 1)}

/-- Definitional formula for `Coding.nonlinearKernelCode`. -/
theorem nonlinearKernelCode_def :
    nonlinearKernelCode = {x : Fin 3 → ZMod 2 | ¬ (x 1 = 1 ∧ x 2 = 1)} :=
  (rfl)

/-- Membership in `Coding.nonlinearKernelCode`. -/
@[simp, grind =]
theorem mem_nonlinearKernelCode_iff {x : Fin 3 → ZMod 2} :
    x ∈ nonlinearKernelCode ↔ ¬ (x 1 = 1 ∧ x 2 = 1) :=
  Iff.rfl

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma mem_codeKernel_nonlinearKernelCode_iff {x : Fin 3 → ZMod 2} :
    x ∈ codeKernel nonlinearKernelCode ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [mem_codeKernel_iff_forall]
  constructor
  · intro ⟨hadd, _⟩
    have hx0 : ¬ (x 1 = 1 ∧ x 2 = 1) := by
      simpa [mem_nonlinearKernelCode_iff] using hadd 0 (by simp [mem_nonlinearKernelCode_iff])
    have hx1 : ¬ (x 1 + 1 = 1 ∧ x 2 = 1) := by
      simpa [mem_nonlinearKernelCode_iff] using
        hadd (Pi.single 1 1) (by simp [mem_nonlinearKernelCode_iff])
    have hx2 : ¬ (x 1 = 1 ∧ x 2 + 1 = 1) := by
      simpa [mem_nonlinearKernelCode_iff] using
        hadd (Pi.single 2 1) (by simp [mem_nonlinearKernelCode_iff])
    rcases zmod_two_eq_zero_or_one (x 1) with h1 | h1 <;>
      rcases zmod_two_eq_zero_or_one (x 2) with h2 | h2
    · exact ⟨h1, h2⟩
    · exfalso; apply hx1; simp [h1, h2]
    · exfalso; apply hx2; simp [h1, h2]
    · exfalso; exact hx0 ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun y hy ↦ by simpa [mem_nonlinearKernelCode_iff, h1, h2] using hy,
      fun y hy ↦ by simpa [mem_nonlinearKernelCode_iff, h1, h2] using hy⟩

private def coordZeroLineEquiv :
    ZMod 2 ≃ₗ[ZMod 2] zmodCodeKernelSubmodule 2 nonlinearKernelCode where
  toFun c := ⟨Pi.single 0 c, mem_zmodCodeKernelSubmodule_iff.mpr
    (mem_codeKernel_nonlinearKernelCode_iff.mpr (by simp))⟩
  invFun x := x.val 0
  left_inv c := by simp
  right_inv x := by
    ext i
    have hx :=
      mem_codeKernel_nonlinearKernelCode_iff.mp (mem_zmodCodeKernelSubmodule_iff.mp x.property)
    fin_cases i <;> simp [hx.1, hx.2]
  map_add' c d := by ext i; simp [Pi.single_add]
  map_smul' a c := by ext i; simp only [RingHom.id_apply, SetLike.mk_smul_mk, ← Pi.single_smul]

/-- `Coding.nonlinearKernelCode` is a nonlinear binary code containing `0` with nontrivial
kernel dimension `1` strictly smaller than its linear span rank `3`. -/
theorem nonlinearKernelCode_witness :
    ¬ IsLinearCode (ZMod 2) nonlinearKernelCode ∧
      codeKernelDim 2 nonlinearKernelCode = 1 ∧
      codeRank (ZMod 2) nonlinearKernelCode = 3 := by
  have hkdim : codeKernelDim 2 nonlinearKernelCode = 1 := by
    rw [codeKernelDim_def, ← coordZeroLineEquiv.finrank_eq, Module.finrank_self]
  have hspan : Submodule.span (ZMod 2) nonlinearKernelCode = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hdecomp : x = ∑ i : Fin 3, x i • (Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2) := by
      ext j; simp [Pi.single_apply]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    fin_cases i <;> simp [mem_nonlinearKernelCode_iff]
  have hrk : codeRank (ZMod 2) nonlinearKernelCode = 3 := by
    rw [codeRank_def, hspan, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨fun hlin ↦ ?_, hkdim, hrk⟩
  have heq := codeRank_eq_codeKernelDim_of_isLinearCode hlin
  omega

end ConcreteWitnesses

end Coding

namespace PaperLib.Coding

open _root_.Coding

/-- The translation kernel of the empty set is `Set.univ`. -/
@[simp]
theorem codeKernel_empty {M : Type*} [AddCommGroup M] :
    codeKernel (∅ : Set M) = Set.univ := by
  ext x; simp

/-- The translation kernel of `Set.univ` is `Set.univ`. -/
@[simp]
theorem codeKernel_univ {M : Type*} [AddCommGroup M] :
    codeKernel (Set.univ : Set M) = Set.univ := by
  ext x
  simp only [mem_codeKernel_iff, Set.image_univ, Set.mem_univ, iff_true]
  exact (Equiv.addLeft x).range_eq_univ

/-- The translation kernel of a singleton `{a}` is `{0}`. -/
@[simp]
theorem codeKernel_singleton {M : Type*} [AddCommGroup M] (a : M) :
    codeKernel ({a} : Set M) = {0} := by
  ext x; simp

/-- The kernel dimension of any $p$-ary code in `ι → ZMod p` is at most `Fintype.card ι`. -/
theorem codeKernelDim_le_card {p : ℕ} {ι : Type*} [Fact p.Prime] [Fintype ι]
    (C : Set (ι → ZMod p)) : codeKernelDim p C ≤ Fintype.card ι := by
  rw [codeKernelDim_def]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card (ZMod p))

end PaperLib.Coding
