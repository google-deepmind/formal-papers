/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Computability.AutomaticSequence.Kernel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Bounded $k$-Kernels and $(R, k)$-Regular Sequences

This module develops Allouche–Shallit $(R, k)$-regular sequences on top of
`TauCeti.kernel` (`TauCeti.Computability.AutomaticSequence.Kernel`):

- `PaperLib.Computability.boundedKernel`: the $E$-bounded $k$-kernel
  $\{n \mapsto s(k^e n + r) \mid e \le E,\; r < k^e\}$ of a sequence `s : ℕ → Δ`.
- `PaperLib.Computability.IsKRegular`: a sequence `s : ℕ → M` into an `R`-module is
  `(R, k)`-regular if `Submodule.span R (TauCeti.kernel k s)` is finitely generated
  (`Submodule.FG`).
- **One-step and finite-exponent characterizations**:
  `PaperLib.Computability.isKRegular_iff_exists_finset_subset`,
  `PaperLib.Computability.isKRegular_of_oneStep_boundedKernel`,
  `PaperLib.Computability.isKRegular_iff_exists_boundedKernel`, and
  `PaperLib.Computability.isKRegular_iff_exists_linearCombination`.
- **Algebraic closure without Noetherian hypotheses**: over any commutative ring `R` (via Hilbert's
  basis theorem on finitely generated subrings), `(R, k)`-regular sequences into an `R`-module
  are closed under addition, subtraction, scalar multiplication, finite sums, kernel elements, and
  arbitrary affine decimations `n ↦ s (m * n + c)`. Sequences `ℕ → R` form an `R`-submodule
  `PaperLib.Computability.isKRegularSubmodule`, subring
  `PaperLib.Computability.isKRegularSubring`, and `R`-subalgebra
  `PaperLib.Computability.isKRegularSubalgebra`, and are functorial under semilinear maps and ring
  homomorphisms (`PaperLib.Computability.IsKRegular.comp_semilinear`,
  `PaperLib.Computability.IsKRegular.map_ringHom`).
- **Automaticity bridge and separating witnesses**:
  `PaperLib.Computability.IsAutomatic.isKRegular`,
  `PaperLib.Computability.isKRegular_iff_isAutomatic_of_finite`,
  `PaperLib.Computability.isKRegular_natCast`, `PaperLib.Computability.not_isKRegular_nat_id`,
  `PaperLib.Computability.not_isKRegular_pow_int`, and
  `PaperLib.Computability.not_isKRegular_two_pow_sq`.

## Main definitions

- `PaperLib.Computability.boundedKernel`
- `PaperLib.Computability.IsKRegular`
- `PaperLib.Computability.isKRegularSubmodule`
- `PaperLib.Computability.isKRegularSubring`
- `PaperLib.Computability.isKRegularSubalgebra`

## Main results

- `PaperLib.Computability.isKRegular_iff_exists_finset_subset`
- `PaperLib.Computability.boundedKernel_zero`, `PaperLib.Computability.boundedKernel_succ`,
  `PaperLib.Computability.kernel_eq_iUnion_boundedKernel`,
  `PaperLib.Computability.finite_boundedKernel`
- `PaperLib.Computability.span_boundedKernel_eq_span_kernel_of_oneStep`,
  `PaperLib.Computability.isKRegular_of_oneStep_boundedKernel`,
  `PaperLib.Computability.IsKRegular.exists_boundedKernel_span_eq`,
  `PaperLib.Computability.isKRegular_iff_exists_boundedKernel`,
  `PaperLib.Computability.isKRegular_iff_exists_linearCombination`
- `PaperLib.Computability.IsKRegular.comp_semilinear`,
  `PaperLib.Computability.IsKRegular.add`, `PaperLib.Computability.IsKRegular.neg`,
  `PaperLib.Computability.IsKRegular.sub`, `PaperLib.Computability.IsKRegular.smul`,
  `PaperLib.Computability.IsKRegular.mul`, `PaperLib.Computability.IsKRegular.pow`,
  `PaperLib.Computability.IsKRegular.finset_sum`, `PaperLib.Computability.IsKRegular.finset_prod`,
  `PaperLib.Computability.IsKRegular.map_ringHom`
- `PaperLib.Computability.IsKRegular.of_mem_kernel`,
  `PaperLib.Computability.IsKRegular.comp_pow_mul_add`,
  `PaperLib.Computability.IsKRegular.comp_mul_add`,
  `PaperLib.Computability.IsKRegular.comp_add_right`,
  `PaperLib.Computability.IsKRegular.comp_add_one`
- `PaperLib.Computability.IsAutomatic.isKRegular`,
  `PaperLib.Computability.IsKRegular.isAutomatic_of_finite`,
  `PaperLib.Computability.isKRegular_iff_isAutomatic_of_finite`
- `PaperLib.Computability.isKRegular_natCast`, `PaperLib.Computability.isKRegular_natCast_int`,
  `PaperLib.Computability.not_isAutomatic_natCast_int`,
  `PaperLib.Computability.not_isKRegular_nat_id`, `PaperLib.Computability.not_isKRegular_pow_int`,
  `PaperLib.Computability.not_isKRegular_two_pow`,
  `PaperLib.Computability.not_isKRegular_two_pow_sq`

## References

- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences*, Theoretical Computer Science
  **98** (1992), 163–197, `doi:10.1016/0304-3975(92)90001-v`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, Cambridge, 2003, Chapter 16, `doi:10.1017/cbo9780511546563`,
  ISBN 978-0-521-82332-6.
* Anton Shakov, *A $2$-Regular Sequence That Counts The Divisors of $n^2 + 1$*, arXiv:2510.22805
  (2025) (source licensed under CC BY 4.0).

## Tags

k-regular sequence, k-kernel, bounded kernel, Allouche-Shallit, automatic sequence, Hadamard product
-/

public section

namespace PaperLib.Computability

open TauCeti

/-! ### Bounded `k`-kernels -/

section BoundedKernel

variable {Δ : Type*}

/-- The `E`-bounded `k`-kernel of a sequence `s : ℕ → Δ`: the set of subsequences
`n ↦ s (k ^ e * n + r)` with `e ≤ E` and `r < k ^ e`. -/
@[expose]
def boundedKernel (k E : ℕ) (s : ℕ → Δ) : Set (ℕ → Δ) :=
  {b | ∃ e ≤ E, ∃ r < k ^ e, b = fun n ↦ s (k ^ e * n + r)}

/-- Definitional unfolding of `PaperLib.Computability.boundedKernel`. -/
theorem boundedKernel_def (k E : ℕ) (s : ℕ → Δ) :
    boundedKernel k E s = {b | ∃ e ≤ E, ∃ r < k ^ e, b = fun n ↦ s (k ^ e * n + r)} := by
  rfl

/-- Membership characterization for `PaperLib.Computability.boundedKernel`. -/
@[grind =]
theorem mem_boundedKernel {k E : ℕ} {s : ℕ → Δ} {b : ℕ → Δ} :
    b ∈ boundedKernel k E s ↔ ∃ e ≤ E, ∃ r < k ^ e, b = fun n ↦ s (k ^ e * n + r) := by
  rfl

/-- At bound `E = 0`, `boundedKernel k 0 s` is the singleton `{s}`. -/
@[simp]
theorem boundedKernel_zero (k : ℕ) (s : ℕ → Δ) :
    boundedKernel k 0 s = {s} := by
  ext b
  simp only [mem_boundedKernel, Nat.le_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, rfl, r, hr, rfl⟩
    obtain rfl : r = 0 := by simpa using hr
    simp
  · rintro rfl
    exact ⟨0, rfl, 0, by simp, by simp⟩

/-- Every bounded `k`-kernel is contained in the full `k`-kernel `TauCeti.kernel`. -/
theorem boundedKernel_subset_kernel (k E : ℕ) (s : ℕ → Δ) :
    boundedKernel k E s ⊆ kernel k s := by
  rintro b hb
  obtain ⟨e, _, r, hr, rfl⟩ := mem_boundedKernel.mp hb
  exact mem_kernel.mpr ⟨e, r, hr, rfl⟩

/-- Monotonicity of `PaperLib.Computability.boundedKernel` in the exponent bound `E`. -/
@[gcongr]
theorem boundedKernel_mono {k E₁ E₂ : ℕ} (hE : E₁ ≤ E₂) (s : ℕ → Δ) :
    boundedKernel k E₁ s ⊆ boundedKernel k E₂ s := by
  rintro b hb
  obtain ⟨e, he, r, hr, rfl⟩ := mem_boundedKernel.mp hb
  exact mem_boundedKernel.mpr ⟨e, he.trans hE, r, hr, rfl⟩

/-- Expanding `boundedKernel k (E + 1) s` into `boundedKernel k E s` together with level `E + 1`. -/
theorem boundedKernel_succ (k E : ℕ) (s : ℕ → Δ) :
    boundedKernel k (E + 1) s =
      boundedKernel k E s ∪ {b | ∃ r < k ^ (E + 1), b = fun n ↦ s (k ^ (E + 1) * n + r)} := by
  ext b
  simp only [mem_boundedKernel, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, r, hr, hb⟩
    rcases Nat.lt_or_eq_of_le he with hlt | rfl
    · exact Or.inl ⟨e, Nat.lt_succ_iff.mp hlt, r, hr, hb⟩
    · exact Or.inr ⟨r, hr, hb⟩
  · rintro (⟨e, he, r, hr, hb⟩ | ⟨r, hr, hb⟩)
    · exact ⟨e, he.trans (Nat.le_succ E), r, hr, hb⟩
    · exact ⟨E + 1, le_rfl, r, hr, hb⟩

/-- The full `k`-kernel is the union of `boundedKernel k E s` over all bounds `E : ℕ`. -/
theorem kernel_eq_iUnion_boundedKernel (k : ℕ) (s : ℕ → Δ) :
    kernel k s = ⋃ E : ℕ, boundedKernel k E s := by
  ext b
  simp only [mem_kernel, Set.mem_iUnion, mem_boundedKernel]
  exact ⟨fun ⟨e, r, hr, hb⟩ ↦ ⟨e, e, le_rfl, r, hr, hb⟩,
    fun ⟨_, e, _, r, hr, hb⟩ ↦ ⟨e, r, hr, hb⟩⟩

/-- For every `k, E : ℕ`, the original sequence `s` belongs to `boundedKernel k E s`. -/
theorem self_mem_boundedKernel (k E : ℕ) (s : ℕ → Δ) :
    s ∈ boundedKernel k E s :=
  mem_boundedKernel.mpr ⟨0, Nat.zero_le E, 0, by simp, by simp⟩

/-- For every `k, E : ℕ`, the `E`-bounded `k`-kernel of any sequence is finite. -/
theorem finite_boundedKernel (k E : ℕ) (s : ℕ → Δ) : (boundedKernel k E s).Finite := by
  let idx : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (E + 1)).sigma fun e ↦ Finset.range (k ^ e)
  refine (idx.finite_toSet.image fun p n ↦ s (k ^ p.1 * n + p.2)).subset ?_
  rintro b hb
  obtain ⟨e, he, r, hr, rfl⟩ := mem_boundedKernel.mp hb
  exact ⟨⟨e, r⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he), Finset.mem_range.mpr hr⟩, rfl⟩

end BoundedKernel

/-! ### `(R, k)`-regular sequences and finite-exponent characterizations -/

section Definition

variable (R : Type*) [Semiring R] (k : ℕ) {M : Type*} [AddCommMonoid M] [Module R M]

/-- A sequence `s : ℕ → M` into an `R`-module is `(R, k)`-regular (in the sense of Allouche and
Shallit) if the `R`-submodule of `ℕ → M` generated by `TauCeti.kernel k s` is finitely
generated. -/
@[expose]
def IsKRegular (s : ℕ → M) : Prop :=
  (Submodule.span R (kernel k s)).FG

/-- Definitional unfolding of `PaperLib.Computability.IsKRegular`. -/
theorem isKRegular_def (s : ℕ → M) :
    IsKRegular R k s = (Submodule.span R (kernel k s)).FG := by
  rfl

/-- Characterization of `PaperLib.Computability.IsKRegular` in terms of `Submodule.FG`. -/
theorem isKRegular_iff (s : ℕ → M) :
    IsKRegular R k s ↔ (Submodule.span R (kernel k s)).FG := by
  rfl

variable {R k}

/-- A sequence `s : ℕ → M` is `(R, k)`-regular if and only if some finite subset `S` of
`kernel k s` already spans `Submodule.span R (kernel k s)`. -/
theorem isKRegular_iff_exists_finset_subset {s : ℕ → M} :
    IsKRegular R k s ↔
      ∃ S : Finset (ℕ → M), (S : Set (ℕ → M)) ⊆ kernel k s ∧
        Submodule.span R (kernel k s) = Submodule.span R (S : Set (ℕ → M)) :=
  Submodule.fg_span_iff_fg_span_finset_subset (R := R) (kernel k s)

/-- When `k = 0` or `k = 1`, every sequence `s : ℕ → Δ` has a singleton `k`-kernel `{s}`. -/
private lemma finite_kernel_of_le_one {Δ : Type*} {k : ℕ} (hk : k ≤ 1) (s : ℕ → Δ) :
    (kernel k s).Finite := by
  refine (Set.finite_singleton s).subset ?_
  intro b hb
  rw [mem_kernel] at hb
  obtain ⟨e, r, hr, rfl⟩ := hb
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · cases e with
    | zero =>
      obtain rfl : r = 0 := by simpa using hr
      simp
    | succ e => simp at hr
  · obtain rfl : r = 0 := by simpa using hr
    simp

/-- For degenerate bases `k ≤ 1`, the `k`-kernel of any sequence is `{s}`, so every sequence is
`(R, k)`-regular. -/
theorem isKRegular_of_le_one {k : ℕ} (hk : k ≤ 1) (s : ℕ → M) : IsKRegular R k s :=
  Submodule.fg_span (finite_kernel_of_le_one hk s)

private def decimateStep (S : Type*) [Semiring S] {N : Type*} [AddCommMonoid N] [Module S N]
    (k d : ℕ) : (ℕ → N) →ₗ[S] (ℕ → N) where
  toFun b n := b (k * n + d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma span_boundedKernel_closed_of_oneStep {k E : ℕ} {s : ℕ → M}
    (h : ∀ r < k ^ (E + 1),
      (fun n ↦ s (k ^ (E + 1) * n + r)) ∈ Submodule.span R (boundedKernel k E s))
    {b : ℕ → M} (hb : b ∈ Submodule.span R (boundedKernel k E s)) {d : ℕ} (hd : d < k) :
    (fun n ↦ b (k * n + d)) ∈ Submodule.span R (boundedKernel k E s) := by
  change decimateStep R k d b ∈ Submodule.span R (boundedKernel k E s)
  refine (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    (Submodule.mem_map_of_mem hb)
  rintro u hu
  obtain ⟨f, hf, r', hr', rfl⟩ := mem_boundedKernel.mp hu
  have hrem : k ^ f * d + r' < k ^ (f + 1) := by
    calc k ^ f * d + r' < k ^ f * d + k ^ f := by omega
      _ = k ^ f * (d + 1) := by ring
      _ ≤ k ^ f * k := Nat.mul_le_mul_left _ hd
      _ = k ^ (f + 1) := (pow_succ k f).symm
  have heq : decimateStep R k d (fun n ↦ s (k ^ f * n + r')) =
      fun n ↦ s (k ^ (f + 1) * n + (k ^ f * d + r')) := by
    funext n
    change s (k ^ f * (k * n + d) + r') = s (k ^ (f + 1) * n + (k ^ f * d + r'))
    congr 1
    rw [pow_succ]
    ring
  rw [SetLike.mem_coe, Submodule.mem_comap, heq]
  rcases Nat.lt_or_eq_of_le hf with hlt | hf_eq
  · exact Submodule.subset_span (mem_boundedKernel.mpr
      ⟨f + 1, Nat.succ_le_of_lt hlt, k ^ f * d + r', hrem, rfl⟩)
  · subst hf_eq
    exact h (k ^ f * d + r') hrem

/-- If every `k ^ (E + 1)`-decimation of `s` lies in the `R`-span of `boundedKernel k E s`, then
`Submodule.span R (boundedKernel k E s)` already equals `Submodule.span R (kernel k s)`. -/
theorem span_boundedKernel_eq_span_kernel_of_oneStep {k E : ℕ} {s : ℕ → M}
    (h : ∀ r < k ^ (E + 1),
      (fun n ↦ s (k ^ (E + 1) * n + r)) ∈ Submodule.span R (boundedKernel k E s)) :
    Submodule.span R (boundedKernel k E s) = Submodule.span R (kernel k s) := by
  refine le_antisymm (Submodule.span_mono (boundedKernel_subset_kernel k E s))
    (Submodule.span_le.mpr ?_)
  exact kernel_subset_of_mem_of_forall (Submodule.subset_span (self_mem_boundedKernel k E s))
    fun b hb d hd ↦ span_boundedKernel_closed_of_oneStep h hb hd

/-- **One-step Allouche–Shallit cutoff criterion**: if every `k ^ (E + 1)`-decimation of `s`
belongs to the `R`-span of `boundedKernel k E s`, then `s` is `(R, k)`-regular. -/
theorem isKRegular_of_oneStep_boundedKernel {k E : ℕ} {s : ℕ → M}
    (h : ∀ r < k ^ (E + 1),
      (fun n ↦ s (k ^ (E + 1) * n + r)) ∈ Submodule.span R (boundedKernel k E s)) :
    IsKRegular R k s := by
  rw [isKRegular_iff, ← span_boundedKernel_eq_span_kernel_of_oneStep h]
  exact Submodule.fg_span (finite_boundedKernel k E s)

private lemma exists_bound_of_finset_subset_kernel {Δ : Type*} {k : ℕ} {s : ℕ → Δ}
    (S : Finset (ℕ → Δ)) (hS : (S : Set (ℕ → Δ)) ⊆ kernel k s) :
    ∃ E : ℕ, (S : Set (ℕ → Δ)) ⊆ boundedKernel k E s := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert b S _ ih =>
    have hb : b ∈ kernel k s := hS (Finset.mem_coe.mpr (Finset.mem_insert_self b S))
    have hS' : (S : Set (ℕ → Δ)) ⊆ kernel k s :=
      Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert b S)) hS
    obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hb
    obtain ⟨E, hE⟩ := ih hS'
    refine ⟨max e E, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    refine ⟨boundedKernel_mono (le_max_left e E) s
      (mem_boundedKernel.mpr ⟨e, le_rfl, r, hr, rfl⟩),
      Set.Subset.trans hE (boundedKernel_mono (le_max_right e E) s)⟩

/-- If `s` is `(R, k)`-regular, then some bounded kernel `boundedKernel k E s` spans the same
`R`-submodule as the full `k`-kernel. -/
theorem IsKRegular.exists_boundedKernel_span_eq {k : ℕ} {s : ℕ → M} (hs : IsKRegular R k s) :
    ∃ E : ℕ, Submodule.span R (boundedKernel k E s) = Submodule.span R (kernel k s) := by
  obtain ⟨S, hS_sub, hS_span⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (kernel k s)).mp ((isKRegular_iff R k s).mp hs)
  obtain ⟨E, hE⟩ := exists_bound_of_finset_subset_kernel S hS_sub
  refine ⟨E, le_antisymm (Submodule.span_mono (boundedKernel_subset_kernel k E s)) ?_⟩
  rw [hS_span]
  exact Submodule.span_mono hE

/-- Finite-exponent generation characterization of `(R, k)`-regularity: `s` is `(R, k)`-regular
if and only if there exists `E : ℕ` such that every `k`-kernel element with exponent `e > E` lies
in the `R`-span of `boundedKernel k E s`. -/
theorem isKRegular_iff_exists_boundedKernel {s : ℕ → M} :
    IsKRegular R k s ↔
      ∃ E : ℕ, ∀ e > E, ∀ r < k ^ e,
        (fun n ↦ s (k ^ e * n + r)) ∈ Submodule.span R (boundedKernel k E s) := by
  constructor
  · intro hs
    obtain ⟨E, hE⟩ := hs.exists_boundedKernel_span_eq
    refine ⟨E, fun e _ r hr ↦ ?_⟩
    rw [hE]
    exact Submodule.subset_span (mem_kernel.mpr ⟨e, r, hr, rfl⟩)
  · rintro ⟨E, hE⟩
    exact isKRegular_of_oneStep_boundedKernel (hE (E + 1) (Nat.lt_succ_self E))

/-- Explicit finite `R`-linear-combination characterization of `(R, k)`-regularity matching the
Allouche–Shallit definition: `s` is `(R, k)`-regular iff there exists `E : ℕ` such that
every `s (k ^ e * · + r)` with `e > E` and `r < k ^ e` equals a finite `R`-linear combination
`∑ i, c i • s (k ^ f i * · + b i)` with `f i ≤ E` and `b i < k ^ f i`. -/
theorem isKRegular_iff_exists_linearCombination {s : ℕ → M} :
    IsKRegular R k s ↔
      ∃ E : ℕ, ∀ e > E, ∀ r < k ^ e,
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → R) (f b : ι → ℕ),
          (∀ i, f i ≤ E ∧ b i < k ^ f i) ∧
            ∀ n, s (k ^ e * n + r) = ∑ i, c i • s (k ^ f i * n + b i) := by
  rw [isKRegular_iff_exists_boundedKernel]
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨E, fun e he r hr ↦ ?_⟩
    obtain ⟨c, hc, hsum⟩ := Submodule.mem_span_set.mp (hE e he r hr)
    classical
    let eqv : c.support ≃ Fin c.support.card := c.support.equivFin
    choose f hfe b hbr heq using fun g : c.support ↦ mem_boundedKernel.mp (hc g.property)
    refine ⟨Fin c.support.card, inferInstance, fun i ↦ c (eqv.symm i).val,
      fun i ↦ f (eqv.symm i), fun i ↦ b (eqv.symm i),
      fun i ↦ ⟨hfe (eqv.symm i), hbr (eqv.symm i)⟩, fun n ↦ ?_⟩
    have heval := congrFun hsum n
    rw [← heval]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
    rw [← Finset.sum_coe_sort c.support, ← Equiv.sum_comp eqv.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (c (eqv.symm i).val • ·) (congrFun (heq (eqv.symm i)) n)
  · rintro ⟨E, hE⟩
    refine ⟨E, fun e he r hr ↦ ?_⟩
    obtain ⟨ι, _, c, f, b, hfb, hsum⟩ := hE e he r hr
    have hfun : (fun n ↦ s (k ^ e * n + r)) =
        ∑ i : ι, c i • fun n ↦ s (k ^ f i * n + b i) := by
      funext n
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact hsum n
    rw [hfun]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _
        (Submodule.subset_span (mem_boundedKernel.mpr ⟨f i, (hfb i).1, b i, (hfb i).2, rfl⟩))

/-- If the `k`-kernel of `s` is finite, then `s` is `(R, k)`-regular over any semiring `R`. -/
theorem isKRegular_of_finite_kernel {s : ℕ → M} (h : (kernel k s).Finite) :
    IsKRegular R k s :=
  Submodule.fg_span h

/-- Every `k`-automatic sequence (`k ≥ 1`) with values in an `R`-module is `(R, k)`-regular. -/
theorem IsAutomatic.isKRegular {k : ℕ} [NeZero k] {s : ℕ → M} (hs : IsAutomatic k s) :
    IsKRegular R k s :=
  isKRegular_of_finite_kernel hs.finite_kernel

/-- Every `k`-automatic sequence (`k ≥ 1`) with values in an `R`-module is `(R, k)`-regular. -/
theorem isKRegular_of_isAutomatic {k : ℕ} [NeZero k] {s : ℕ → M} (hs : IsAutomatic k s) :
    IsKRegular R k s :=
  IsAutomatic.isKRegular hs

end Definition

/-! ### Basic regular sequences -/

section BasicConstructions

variable {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- Every constant sequence is `(R, k)`-regular over any semiring `R` and any `k : ℕ`. -/
@[simp]
theorem isKRegular_const (k : ℕ) (x : M) : IsKRegular R k (fun _ ↦ x) := by
  rw [isKRegular_iff, kernel_const]
  exact Submodule.fg_span_singleton _

/-- The zero sequence is `(R, k)`-regular over any semiring `R` and any `k : ℕ`. -/
@[simp]
theorem isKRegular_zero (k : ℕ) : IsKRegular R k (0 : ℕ → M) :=
  isKRegular_const k (0 : M)

/-- Every point-mass (Kronecker delta) sequence `Pi.single m x` is `(R, k)`-regular over any
semiring `R` and any `k : ℕ`. -/
theorem isKRegular_single (k m : ℕ) (x : M) : IsKRegular R k (Pi.single m x) := by
  refine isKRegular_of_finite_kernel ?_
  rcases le_or_gt k 1 with hk | hk
  · exact finite_kernel_of_le_one hk _
  · refine ((finite_boundedKernel k m (Pi.single m x)).union
      ((Set.finite_singleton (Pi.single 0 x)).union (Set.finite_singleton (0 : ℕ → M)))).subset ?_
    intro b hb
    rw [mem_kernel] at hb
    obtain ⟨e, r, hr, rfl⟩ := hb
    rcases le_or_gt e m with hem | hme
    · exact Or.inl (mem_boundedKernel.mpr ⟨e, hem, r, hr, rfl⟩)
    · have hmk : m < k ^ e := lt_of_lt_of_le hme (Nat.lt_pow_self hk).le
      classical
      by_cases hrm : r = m
      · subst hrm
        right; left
        funext n
        cases n with
        | zero => simp
        | succ n =>
          have hne : k ^ e * (n + 1) + r ≠ r := by
            have hpos : 0 < k ^ e * (n + 1) := mul_pos (pow_pos (by omega) e) (Nat.succ_pos n)
            omega
          exact Pi.single_eq_of_ne (M := fun _ ↦ M) hne x
      · right; right
        funext n
        have hne : k ^ e * n + r ≠ m := by
          rcases eq_or_ne n 0 with rfl | hn0
          · simpa using hrm
          · have hge : k ^ e ≤ k ^ e * n := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn0)
            omega
        exact Pi.single_eq_of_ne (M := fun _ ↦ M) hne x

/-- Every finitely supported sequence `s : ℕ → M` has a finite `k`-kernel and is therefore
`(R, k)`-regular over any semiring `R`. -/
theorem isKRegular_of_finite_support (k : ℕ) {s : ℕ → M} (hs : s.support.Finite) :
    IsKRegular R k s := by
  refine isKRegular_of_finite_kernel ?_
  rcases le_or_gt k 1 with hk | hk
  · exact finite_kernel_of_le_one hk _
  · classical
    let S : Finset ℕ := hs.toFinset
    let E : ℕ := S.sup id + 1
    refine ((finite_boundedKernel k E s).union
      ((Set.finite_singleton (0 : ℕ → M)).union
        (S.finite_toSet.image fun r ↦ Pi.single 0 (s r)))).subset ?_
    intro b hb
    rw [mem_kernel] at hb
    obtain ⟨e, r, hr, rfl⟩ := hb
    rcases le_or_gt e E with heE | hEe
    · exact Or.inl (mem_boundedKernel.mpr ⟨e, heE, r, hr, rfl⟩)
    · have hpow : ∀ m ∈ S, m < k ^ e := fun m hm ↦ by
        have hmE : m < E := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
        exact lt_of_lt_of_le hmE (le_trans (le_of_lt hEe) (Nat.lt_pow_self hk).le)
      have hzero : ∀ n, 1 ≤ n → s (k ^ e * n + r) = 0 := fun n hn ↦ by
        by_contra hne
        have hmem : k ^ e * n + r ∈ S := hs.mem_toFinset.mpr hne
        have hlt := hpow _ hmem
        have hge : k ^ e ≤ k ^ e * n := Nat.le_mul_of_pos_right _ hn
        omega
      by_cases hrS : r ∈ S
      · right; right
        refine ⟨r, hrS, ?_⟩
        funext n
        cases n with
        | zero => simp
        | succ n =>
          have hs0 : s (k ^ e * (n + 1) + r) = 0 := hzero (n + 1) (Nat.succ_pos n)
          exact (Pi.single_eq_of_ne (M := fun _ ↦ M) (Nat.succ_ne_zero n) (s r)).trans hs0.symm
      · right; left
        funext n
        cases n with
        | zero =>
          by_contra hne
          exact hrS (hs.mem_toFinset.mpr (by simpa using hne))
        | succ n =>
          exact hzero (n + 1) (Nat.succ_pos n)

end BasicConstructions

/-! ### Algebraic closure without Noetherian hypotheses -/

section AlgebraicClosure

private lemma kernel_comp_eq {Δ₁ Δ₂ : Type*} (k : ℕ) (f : Δ₁ → Δ₂) (a : ℕ → Δ₁) :
    kernel k (fun n ↦ f (a n)) = (fun b n ↦ f (b n)) '' kernel k a := by
  ext c
  constructor
  · intro hc
    obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hc
    exact ⟨fun n ↦ a (k ^ e * n + r), mem_kernel.mpr ⟨e, r, hr, rfl⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hb
    exact mem_kernel.mpr ⟨e, r, hr, rfl⟩

/-- Post-composing an `(R, k)`-regular sequence `s : ℕ → M` with a semilinear map
`f : M →ₛₗ[σ] P` along any ring homomorphism `σ : R →+* S` yields an `(S, k)`-regular sequence. -/
theorem IsKRegular.comp_semilinear {k : ℕ} {R S M P : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module S P] {σ : R →+* S}
    {s : ℕ → M} (hs : IsKRegular R k s) (f : M →ₛₗ[σ] P) :
    IsKRegular S k fun n ↦ f (s n) := by
  classical
  obtain ⟨u, hu_sub, hu_span⟩ := isKRegular_iff_exists_finset_subset.mp hs
  let φ : (ℕ → M) → (ℕ → P) := fun b n ↦ f (b n)
  let u' : Finset (ℕ → P) := u.image φ
  have hu'_sub : (u' : Set (ℕ → P)) ⊆ kernel k fun n ↦ f (s n) := by
    rintro _ hmem
    rw [Finset.coe_image] at hmem
    obtain ⟨g, hg, rfl⟩ := hmem
    rw [kernel_comp_eq]
    exact ⟨g, hu_sub hg, rfl⟩
  have hspan_eq : Submodule.span S (kernel k fun n ↦ f (s n)) =
      Submodule.span S (u' : Set (ℕ → P)) := by
    refine le_antisymm ?_ (Submodule.span_mono hu'_sub)
    refine Submodule.span_le.mpr ?_
    rw [kernel_comp_eq]
    rintro _ ⟨b, hb, rfl⟩
    have hb_span : b ∈ Submodule.span R (u : Set (ℕ → M)) :=
      hu_span ▸ Submodule.subset_span hb
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hb_span
    change φ b ∈ Submodule.span S (u' : Set (ℕ → P))
    have hcomb : φ b = ∑ g ∈ u, σ (c g) • φ g := by
      ext n
      have hbn : (∑ g ∈ u, c g • g) n = b n := congrFun hc n
      dsimp only [φ]
      rw [← hbn]
      simp [Finset.sum_apply, map_sum, map_smulₛₗ]
    rw [hcomb]
    refine Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hg))
  exact isKRegular_iff_exists_finset_subset.mpr ⟨u', hu'_sub, hspan_eq⟩

/-- Negation preserves `(R, k)`-regularity over any ring `R`. -/
theorem IsKRegular.neg {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M] {k : ℕ}
    {s : ℕ → M} (hs : IsKRegular R k s) : IsKRegular R k (-s) :=
  hs.comp_semilinear (-LinearMap.id : M →ₗ[R] M)

/-- Constant scalar multiplication preserves `(R, k)`-regularity over any commutative semiring
`R`. -/
theorem IsKRegular.smul {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    {k : ℕ} {s : ℕ → M} (hs : IsKRegular R k s) (c : R) : IsKRegular R k (c • s) :=
  hs.comp_semilinear (c • (LinearMap.id : M →ₗ[R] M))

private lemma fg_span_of_subset_span_subring {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {R₀ : Subring R} [IsNoetherianRing R₀]
    {S₀ K : Set M} (hS₀ : S₀.Finite) (hK : K ⊆ Submodule.span R₀ S₀) :
    (Submodule.span R K).FG := by
  have hN₀ : IsNoetherian R₀ (Submodule.span R₀ S₀) := isNoetherian_span_of_finite R₀ hS₀
  let N₀ : Submodule R₀ M := Submodule.span R₀ S₀
  let K₀ : Submodule R₀ M := Submodule.span R₀ K
  have hK₀_le : K₀ ≤ N₀ := Submodule.span_le.mpr hK
  have hcomap : (K₀.comap N₀.subtype).FG := IsNoetherian.noetherian _
  have hmap : (K₀.comap N₀.subtype).map N₀.subtype = K₀ := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hK₀_le]
  have hK₀_fg : K₀.FG := hmap ▸ hcomap.map N₀.subtype
  obtain ⟨G, hGK, hspanG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset K).mp hK₀_fg
  refine ⟨G, le_antisymm (Submodule.span_mono hGK) (Submodule.span_le.mpr fun x hx ↦ ?_)⟩
  have hxG : x ∈ Submodule.span R₀ (G : Set M) := by
    rw [← hspanG]
    exact Submodule.subset_span hx
  have hmem : x ∈ (Submodule.span R (G : Set M)).restrictScalars R₀ :=
    (Submodule.span_le (p := (Submodule.span R (G : Set M)).restrictScalars R₀)).mpr
      Submodule.subset_span hxG
  exact hmem

private lemma kernel_subset_span_subring_of_finset {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {k : ℕ} {s : ℕ → M} {S : Finset (ℕ → M)} {R₀ : Subring R}
    (hsS : s ∈ S)
    (hstep : ∀ u : S, ∀ d : Fin k,
      (fun n ↦ u.val (k * n + d.val)) ∈ Submodule.span R₀ (S : Set (ℕ → M))) :
    kernel k s ⊆ Submodule.span R₀ (S : Set (ℕ → M)) := by
  refine kernel_subset_of_mem_of_forall (Submodule.subset_span (Finset.mem_coe.mpr hsS)) ?_
  intro b hb d hd
  change decimateStep R₀ k d b ∈ Submodule.span R₀ (S : Set (ℕ → M))
  refine (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    (Submodule.mem_map_of_mem hb)
  intro u hu
  exact hstep ⟨u, hu⟩ ⟨d, hd⟩

private lemma exists_boundedKernel_transition_coeffs {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {k E₀ E : ℕ} {s : ℕ → M}
    (hE₀ : Submodule.span R (boundedKernel k E₀ s) = Submodule.span R (kernel k s))
    (hle : E₀ ≤ E) :
    let S : Finset (ℕ → M) := (finite_boundedKernel k E s).toFinset
    ∀ (u : S) (d : Fin k), ∃ c : S → R, ∑ v : S, c v • v.val = fun n ↦ u.val (k * n + d.val) := by
  intro S u d
  have hS_span : kernel k s ⊆ Submodule.span R (S : Set (ℕ → M)) := by
    intro x hx
    have hx' : x ∈ Submodule.span R (boundedKernel k E₀ s) := by
      rw [hE₀]
      exact Submodule.subset_span hx
    have hsub : boundedKernel k E₀ s ⊆ (S : Set (ℕ → M)) := by
      intro y hy
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact boundedKernel_mono hle s hy
    exact Submodule.span_mono hsub hx'
  have hu_ker : u.val ∈ kernel k s :=
    boundedKernel_subset_kernel k E s ((Set.Finite.mem_toFinset _).mp u.property)
  exact Submodule.mem_span_finset'.mp
    (hS_span (kernel_subset hu_ker (apply_mul_add_mem_kernel d.isLt)))

private lemma exists_joint_subring_kernel_subset {R : Type*} [CommRing R] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {k : ℕ}
    {s₁ : ℕ → M₁} {s₂ : ℕ → M₂} (hs₁ : IsKRegular R k s₁) (hs₂ : IsKRegular R k s₂) :
    ∃ (S₁ : Finset (ℕ → M₁)) (S₂ : Finset (ℕ → M₂)) (R₀ : Subring R),
      IsNoetherianRing R₀ ∧
        kernel k s₁ ⊆ Submodule.span R₀ (S₁ : Set (ℕ → M₁)) ∧
          kernel k s₂ ⊆ Submodule.span R₀ (S₂ : Set (ℕ → M₂)) := by
  classical
  obtain ⟨E₁, hE₁⟩ := hs₁.exists_boundedKernel_span_eq
  obtain ⟨E₂, hE₂⟩ := hs₂.exists_boundedKernel_span_eq
  let E := max E₁ E₂
  let S₁ : Finset (ℕ → M₁) := (finite_boundedKernel k E s₁).toFinset
  let S₂ : Finset (ℕ → M₂) := (finite_boundedKernel k E s₂).toFinset
  choose c₁ hc₁ using exists_boundedKernel_transition_coeffs hE₁ (le_max_left E₁ E₂)
  choose c₂ hc₂ using exists_boundedKernel_transition_coeffs hE₂ (le_max_right E₁ E₂)
  let T : Set R :=
    Set.range (fun p : S₁ × Fin k × S₁ ↦ c₁ p.1 p.2.1 p.2.2) ∪
      Set.range (fun p : S₂ × Fin k × S₂ ↦ c₂ p.1 p.2.1 p.2.2)
  let R₀ : Subring R := Subring.closure T
  have hNoeth : IsNoetherianRing R₀ :=
    is_noetherian_subring_closure T ((Set.finite_range _).union (Set.finite_range _))
  have hs₁S : s₁ ∈ S₁ := (Set.Finite.mem_toFinset _).mpr (self_mem_boundedKernel k E s₁)
  have hs₂S : s₂ ∈ S₂ := (Set.Finite.mem_toFinset _).mpr (self_mem_boundedKernel k E s₂)
  have hker₁ : kernel k s₁ ⊆ Submodule.span R₀ (S₁ : Set (ℕ → M₁)) := by
    refine kernel_subset_span_subring_of_finset hs₁S fun u d ↦ ?_
    rw [Submodule.mem_span_finset']
    refine ⟨fun v ↦ ⟨c₁ u d v, Subring.subset_closure (Or.inl ⟨(u, d, v), rfl⟩)⟩, ?_⟩
    simpa [Subring.smul_def] using hc₁ u d
  have hker₂ : kernel k s₂ ⊆ Submodule.span R₀ (S₂ : Set (ℕ → M₂)) := by
    refine kernel_subset_span_subring_of_finset hs₂S fun u d ↦ ?_
    rw [Submodule.mem_span_finset']
    refine ⟨fun v ↦ ⟨c₂ u d v, Subring.subset_closure (Or.inr ⟨(u, d, v), rfl⟩)⟩, ?_⟩
    simpa [Subring.smul_def] using hc₂ u d
  exact ⟨S₁, S₂, R₀, hNoeth, hker₁, hker₂⟩

private lemma exists_subring_kernel_subset {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {k : ℕ} {s : ℕ → M} (hs : IsKRegular R k s) :
    ∃ (S : Finset (ℕ → M)) (R₀ : Subring R),
      IsNoetherianRing R₀ ∧ kernel k s ⊆ Submodule.span R₀ (S : Set (ℕ → M)) := by
  obtain ⟨S, _, R₀, hNoeth, hker, _⟩ := exists_joint_subring_kernel_subset hs hs
  exact ⟨S, R₀, hNoeth, hker⟩

/-- The pointwise sum of two `(R, k)`-regular sequences over any commutative ring `R` is
`(R, k)`-regular. -/
theorem IsKRegular.add {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {k : ℕ} {a b : ℕ → M} (ha : IsKRegular R k a) (hb : IsKRegular R k b) :
    IsKRegular R k (a + b) := by
  obtain ⟨S_a, S_b, R₀, hNoeth, hker_a, hker_b⟩ := exists_joint_subring_kernel_subset ha hb
  refine fg_span_of_subset_span_subring (R₀ := R₀)
    (S₀ := (S_a : Set (ℕ → M)) ∪ (S_b : Set (ℕ → M)))
    (S_a.finite_toSet.union S_b.finite_toSet) ?_
  rintro g hg
  obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hg
  have ha_mem : (fun n ↦ a (k ^ e * n + r)) ∈
      Submodule.span R₀ ((S_a : Set (ℕ → M)) ∪ (S_b : Set (ℕ → M))) :=
    Submodule.span_mono Set.subset_union_left (hker_a (mem_kernel.mpr ⟨e, r, hr, rfl⟩))
  have hb_mem : (fun n ↦ b (k ^ e * n + r)) ∈
      Submodule.span R₀ ((S_a : Set (ℕ → M)) ∪ (S_b : Set (ℕ → M))) :=
    Submodule.span_mono Set.subset_union_right (hker_b (mem_kernel.mpr ⟨e, r, hr, rfl⟩))
  exact Submodule.add_mem _ ha_mem hb_mem

/-- The pointwise difference of two `(R, k)`-regular sequences over any commutative ring `R` is
`(R, k)`-regular. -/
theorem IsKRegular.sub {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {k : ℕ} {a b : ℕ → M} (ha : IsKRegular R k a) (hb : IsKRegular R k b) :
    IsKRegular R k (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Pointwise finite sums indexed by a `Finset` preserve `(R, k)`-regularity over any commutative
ring `R`. -/
theorem IsKRegular.finset_sum {ι R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {k : ℕ} (s : Finset ι) {f : ι → ℕ → M}
    (hf : ∀ i ∈ s, IsKRegular R k (f i)) :
    IsKRegular R k fun n ↦ ∑ i ∈ s, f i n := by
  classical
  have heq : (fun n ↦ ∑ i ∈ s, f i n) = ∑ i ∈ s, f i :=
    funext fun n ↦ (Finset.sum_apply n s f).symm
  rw [heq]
  clear heq
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The pointwise (Hadamard) product of two `(R, k)`-regular sequences over any commutative ring
`R` is `(R, k)`-regular. -/
theorem IsKRegular.mul {R : Type*} [CommRing R] {k : ℕ} {a b : ℕ → R}
    (ha : IsKRegular R k a) (hb : IsKRegular R k b) : IsKRegular R k (a * b) := by
  obtain ⟨S_a, S_b, R₀, hNoeth, hker_a, hker_b⟩ := exists_joint_subring_kernel_subset ha hb
  let S_ab : Set (ℕ → R) := Set.image2 (· * ·) (S_a : Set (ℕ → R)) (S_b : Set (ℕ → R))
  have hS_ab : S_ab.Finite := S_a.finite_toSet.image2 _ S_b.finite_toSet
  refine fg_span_of_subset_span_subring (R₀ := R₀) hS_ab ?_
  have hmul : ∀ x ∈ Submodule.span R₀ (S_a : Set (ℕ → R)),
      ∀ y ∈ Submodule.span R₀ (S_b : Set (ℕ → R)),
        x * y ∈ Submodule.span R₀ S_ab := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span ⟨u, hu, v, hv, rfl⟩
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rw [mul_add]
        exact Submodule.add_mem _ ih₁ ih₂
      | smul c y _ ih =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c ih
    | zero =>
      intro y _
      simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      intro y hy
      rw [add_mul]
      exact Submodule.add_mem _ (ih₁ y hy) (ih₂ y hy)
    | smul c x _ ih =>
      intro y hy
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c (ih y hy)
  rintro g hg
  obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hg
  exact hmul _ (hker_a (mem_kernel.mpr ⟨e, r, hr, rfl⟩))
    _ (hker_b (mem_kernel.mpr ⟨e, r, hr, rfl⟩))

/-- Pointwise natural powers preserve `(R, k)`-regularity over any commutative ring `R`. -/
theorem IsKRegular.pow {R : Type*} [CommRing R] {k : ℕ} {a : ℕ → R}
    (ha : IsKRegular R k a) (m : ℕ) : IsKRegular R k (a ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact isKRegular_const k (1 : R)
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul ha

/-- The `R`-submodule of `(R, k)`-regular sequences valued in `R`. -/
@[expose]
def isKRegularSubmodule (R : Type*) [CommRing R] (k : ℕ) : Submodule R (ℕ → R) where
  carrier := {a | IsKRegular R k a}
  zero_mem' := isKRegular_zero k
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul c

/-- Membership characterization for `isKRegularSubmodule`. -/
@[simp, grind =]
theorem mem_isKRegularSubmodule_iff {R : Type*} [CommRing R] {k : ℕ} {a : ℕ → R} :
    a ∈ isKRegularSubmodule R k ↔ IsKRegular R k a :=
  Iff.rfl

/-- The subring of `(R, k)`-regular sequences valued in a commutative ring `R`. -/
@[expose]
def isKRegularSubring (R : Type*) [CommRing R] (k : ℕ) : Subring (ℕ → R) where
  carrier := {a | IsKRegular R k a}
  zero_mem' := isKRegular_zero k
  one_mem' := isKRegular_const k 1
  add_mem' ha hb := ha.add hb
  neg_mem' ha := ha.neg
  mul_mem' ha hb := ha.mul hb

/-- Membership characterization for `isKRegularSubring`. -/
@[simp, grind =]
theorem mem_isKRegularSubring_iff {R : Type*} [CommRing R] {k : ℕ} {a : ℕ → R} :
    a ∈ isKRegularSubring R k ↔ IsKRegular R k a :=
  Iff.rfl

/-- The `R`-subalgebra of `(R, k)`-regular sequences valued in a commutative ring `R`. -/
@[expose]
def isKRegularSubalgebra (R : Type*) [CommRing R] (k : ℕ) : Subalgebra R (ℕ → R) where
  carrier := {a | IsKRegular R k a}
  zero_mem' := isKRegular_zero k
  one_mem' := isKRegular_const k 1
  add_mem' ha hb := ha.add hb
  mul_mem' ha hb := ha.mul hb
  algebraMap_mem' r := isKRegular_const k r

/-- Membership characterization for `isKRegularSubalgebra`. -/
@[simp, grind =]
theorem mem_isKRegularSubalgebra_iff {R : Type*} [CommRing R] {k : ℕ} {a : ℕ → R} :
    a ∈ isKRegularSubalgebra R k ↔ IsKRegular R k a :=
  Iff.rfl

/-- Pointwise finite products indexed by a `Finset` preserve `(R, k)`-regularity over any
commutative ring `R`. -/
theorem IsKRegular.finset_prod {ι R : Type*} [CommRing R] {k : ℕ} (s : Finset ι)
    {f : ι → ℕ → R} (hf : ∀ i ∈ s, IsKRegular R k (f i)) :
    IsKRegular R k fun n ↦ ∏ i ∈ s, f i n := by
  have hmem : (∏ i ∈ s, f i) ∈ isKRegularSubring R k :=
    Subring.prod_mem _ fun i hi ↦ hf i hi
  have heq : (fun n ↦ ∏ i ∈ s, f i n) = ∏ i ∈ s, f i :=
    funext fun n ↦ (Finset.prod_apply n s f).symm
  rwa [heq]

/-- Post-composition with any ring homomorphism `f : R →+* S` preserves regularity. -/
theorem IsKRegular.map_ringHom {R S : Type*} [Semiring R] [Semiring S] {k : ℕ}
    {a : ℕ → R} (ha : IsKRegular R k a) (f : R →+* S) :
    IsKRegular S k (f ∘ a) := by
  let φ : R →ₛₗ[f] S :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x ↦ f.map_mul r x }
  exact ha.comp_semilinear φ

end AlgebraicClosure

/-! ### Closure under kernel elements, shifts, and affine decimations -/

section Decimations

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {k : ℕ}

/-- Every sequence in the `k`-kernel of an `(R, k)`-regular sequence `s` is itself
`(R, k)`-regular. -/
theorem IsKRegular.of_mem_kernel {s b : ℕ → M} (hs : IsKRegular R k s) (hb : b ∈ kernel k s) :
    IsKRegular R k b := by
  obtain ⟨S, R₀, hNoeth, hker⟩ := exists_subring_kernel_subset hs
  exact fg_span_of_subset_span_subring (R₀ := R₀) S.finite_toSet ((kernel_subset hb).trans hker)

/-- Every `k ^ e`-decimation `n ↦ s (k ^ e * n + r)` (`r < k ^ e`) of an `(R, k)`-regular
sequence is `(R, k)`-regular. -/
theorem IsKRegular.comp_pow_mul_add {e r : ℕ} {s : ℕ → M} (hs : IsKRegular R k s) (hr : r < k ^ e) :
    IsKRegular R k fun n ↦ s (k ^ e * n + r) :=
  hs.of_mem_kernel (mem_kernel.mpr ⟨e, r, hr, rfl⟩)

/-- Arbitrary affine decimations `n ↦ s (m * n + c)` preserve `(R, k)`-regularity over any
commutative ring `R`. -/
theorem IsKRegular.comp_mul_add {s : ℕ → M} (hs : IsKRegular R k s) (m c : ℕ) :
    IsKRegular R k fun n ↦ s (m * n + c) := by
  rcases le_or_gt k 1 with hk | hk
  · exact isKRegular_of_le_one hk _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨S, R₀, hNoeth, hker⟩ := exists_subring_kernel_subset hs
  let S_dec : Set (ℕ → M) :=
    ⋃ j ∈ Set.Iio (m + c), decimateStep R₀ m j '' (S : Set (ℕ → M))
  have hS_dec : S_dec.Finite :=
    (Set.finite_lt_nat (m + c)).biUnion fun j _ ↦ S.finite_toSet.image (decimateStep R₀ m j)
  refine fg_span_of_subset_span_subring (R₀ := R₀) hS_dec ?_
  let F : Set (ℕ → M) :=
    {g | ∃ b ∈ kernel k s, ∃ j < m + c, g = fun n ↦ b (m * n + j)}
  have hker_sub_F : kernel k (fun n ↦ s (m * n + c)) ⊆ F := by
    refine kernel_subset_of_mem_of_forall ⟨s, self_mem_kernel k s, c, by omega, rfl⟩ ?_
    rintro _ ⟨b, hb, j, hj, rfl⟩ d hd
    have hpos_k : 0 < k := by omega
    have hq_lt : (m * d + j) / k < m + c := by
      rw [Nat.div_lt_iff_lt_mul hpos_k]
      nlinarith
    have hr_lt : (m * d + j) % k < k := Nat.mod_lt _ hpos_k
    refine ⟨fun t ↦ b (k * t + (m * d + j) % k),
      kernel_subset hb (apply_mul_add_mem_kernel hr_lt), (m * d + j) / k, hq_lt, ?_⟩
    funext n
    dsimp only
    congr 1
    have hdiv := Nat.div_add_mod (m * d + j) k
    calc m * (k * n + d) + j = m * k * n + (m * d + j) := by ring
      _ = m * k * n + (k * ((m * d + j) / k) + (m * d + j) % k) := by rw [hdiv]
      _ = k * (m * n + (m * d + j) / k) + (m * d + j) % k := by ring
  refine hker_sub_F.trans ?_
  rintro _ ⟨b, hb, j, hj, rfl⟩
  have hsub : Submodule.span R₀ (S : Set (ℕ → M)) ≤
      (Submodule.span R₀ S_dec).comap (decimateStep R₀ m j) :=
    Submodule.span_le.mpr fun u hu ↦ Submodule.subset_span (Set.mem_biUnion hj ⟨u, hu, rfl⟩)
  exact hsub (hker hb)

/-- Forward translations `n ↦ s (n + c)` preserve `(R, k)`-regularity over any commutative
ring `R`. -/
theorem IsKRegular.comp_add_right {s : ℕ → M} (hs : IsKRegular R k s) (c : ℕ) :
    IsKRegular R k fun n ↦ s (n + c) := by
  simpa only [one_mul] using hs.comp_mul_add 1 c

/-- The unit forward shift `n ↦ s (n + 1)` of an `(R, k)`-regular sequence is `(R, k)`-regular
over any commutative ring `R`. -/
theorem IsKRegular.comp_add_one {s : ℕ → M} (hs : IsKRegular R k s) :
    IsKRegular R k fun n ↦ s (n + 1) :=
  hs.comp_add_right 1

end Decimations

/-! ### Automaticity bridge and concrete witnesses -/

section BridgeAndWitnesses

/-- An `(R, k)`-regular sequence over a finite semiring `R` has a finite `k`-kernel, and hence is
`k`-automatic whenever `2 ≤ k`. -/
theorem IsKRegular.isAutomatic_of_finite {R : Type*} [Semiring R] [Finite R] {k : ℕ} [NeZero k]
    (hk : 2 ≤ k) {M : Type*} [AddCommMonoid M] [Module R M] {s : ℕ → M}
    (hs : IsKRegular R k s) : IsAutomatic k s := by
  classical
  obtain ⟨E, hE⟩ := hs.exists_boundedKernel_span_eq
  let S : Finset (ℕ → M) := (finite_boundedKernel k E s).toFinset
  have hfin_span : (Submodule.span R (boundedKernel k E s) : Set (ℕ → M)).Finite := by
    have hrange : (Set.range fun c : S → R ↦ ∑ b : S, c b • b.val).Finite := Set.finite_range _
    refine hrange.subset fun x hx ↦ ?_
    have hx' : x ∈ Submodule.span R (S : Set (ℕ → M)) := by
      simpa [S, Set.Finite.coe_toFinset] using hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.mp hx'
    exact ⟨c, hc⟩
  have hfin_ker : (kernel k s).Finite :=
    hfin_span.subset (fun b hb ↦ hE ▸ Submodule.subset_span hb)
  exact isAutomatic_of_finite_kernel hk hfin_ker

/-- Over a finite semiring `R` and in any base `k ≥ 2`, `(R, k)`-regularity is equivalent to
`k`-automaticity. -/
theorem isKRegular_iff_isAutomatic_of_finite {R : Type*} [Semiring R] [Finite R] {k : ℕ}
    [NeZero k] (hk : 2 ≤ k) {M : Type*} [AddCommMonoid M] [Module R M] {s : ℕ → M} :
    IsKRegular R k s ↔ IsAutomatic k s :=
  ⟨fun hs ↦ hs.isAutomatic_of_finite hk, IsAutomatic.isKRegular (R := R)⟩

/-- For any ring `R` and any radix `k : ℕ`, the sequence `n ↦ (n : R)` is `(R, k)`-regular. -/
theorem isKRegular_natCast (R : Type*) [Ring R] (k : ℕ) :
    IsKRegular R k (fun n : ℕ ↦ (n : R)) := by
  rcases le_or_gt k 1 with hk | hk
  · exact isKRegular_of_le_one hk _
  · refine isKRegular_iff_exists_boundedKernel.mpr ⟨1, fun e _ r _ ↦ ?_⟩
    let idSeq : ℕ → R := fun n ↦ (n : R)
    let f0 : ℕ → R := fun n ↦ ((k * n : ℕ) : R)
    let f1 : ℕ → R := fun n ↦ ((k * n + 1 : ℕ) : R)
    have hid : idSeq ∈ Submodule.span R (boundedKernel k 1 idSeq) :=
      Submodule.subset_span (mem_boundedKernel.mpr ⟨0, zero_le_one, 0, by simp, by simp [idSeq]⟩)
    have hf0 : f0 ∈ Submodule.span R (boundedKernel k 1 idSeq) :=
      Submodule.subset_span
        (mem_boundedKernel.mpr ⟨1, le_rfl, 0, by simp; omega, by simp [f0, idSeq]⟩)
    have hf1 : f1 ∈ Submodule.span R (boundedKernel k 1 idSeq) :=
      Submodule.subset_span
        (mem_boundedKernel.mpr ⟨1, le_rfl, 1, by simp; omega, by simp [f1, idSeq]⟩)
    have hconst : (fun _ : ℕ ↦ (1 : R)) ∈ Submodule.span R (boundedKernel k 1 idSeq) := by
      have hsub : f1 - f0 = fun _ : ℕ ↦ (1 : R) := by
        funext n
        simp only [Pi.sub_apply, f1, f0, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
      rw [← hsub]
      exact Submodule.sub_mem _ hf1 hf0
    have hcomb : (fun n : ℕ ↦ ((k ^ e * n + r : ℕ) : R)) =
        ((k ^ e : ℕ) : R) • idSeq + (r : R) • (fun _ : ℕ ↦ (1 : R)) := by
      funext n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, idSeq, Nat.cast_add, Nat.cast_mul,
        mul_one]
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hid) (Submodule.smul_mem _ _ hconst)

/-- The integer-valued sequence `n ↦ (n : ℤ)` is `(ℤ, k)`-regular for every base `k`. -/
theorem isKRegular_natCast_int (k : ℕ) : IsKRegular ℤ k fun n : ℕ ↦ (n : ℤ) :=
  isKRegular_natCast ℤ k

/-- Positive benchmark witness: the cast identity sequence `n ↦ (n : ℤ)` is `(ℤ, 2)`-regular. -/
theorem isKRegular_two_natCastInt : IsKRegular ℤ 2 (fun n : ℕ ↦ (n : ℤ)) :=
  isKRegular_natCast ℤ 2

/-- Separation from automatic sequences: `n ↦ (n : ℤ)` is not `k`-automatic in any nonzero base
`k`, whereas it is `(ℤ, k)`-regular. -/
theorem not_isAutomatic_natCast_int {k : ℕ} [NeZero k] :
    ¬ IsAutomatic k fun n : ℕ ↦ (n : ℤ) := fun h ↦
  Set.infinite_range_of_injective Nat.cast_injective h.finite_range

/-- Over the semiring `ℕ` (without additive inverses), the identity sequence `n ↦ n` is not
`(ℕ, 2)`-regular, showing that `[Ring R]` in `PaperLib.Computability.isKRegular_natCast` cannot be
weakened to `[Semiring R]`. -/
theorem not_isKRegular_nat_id : ¬ IsKRegular ℕ 2 (fun n : ℕ ↦ n) := by
  intro hreg
  obtain ⟨E, hE⟩ := isKRegular_iff_exists_linearCombination.mp hreg
  have hpow_pos : 0 < 2 ^ (E + 1) := by positivity
  obtain ⟨ι, _, c, f, b, hfb, hsum⟩ :=
    hE (E + 1) (Nat.lt_succ_self E) (2 ^ (E + 1) - 1) (Nat.sub_lt hpow_pos zero_lt_one)
  have h0 : 2 ^ (E + 1) - 1 = ∑ i : ι, c i * b i := by
    simpa [smul_eq_mul] using hsum 0
  have h1 : 2 ^ (E + 1) = ∑ i : ι, c i * 2 ^ f i := by
    have heval := hsum 1
    simp only [mul_one, smul_eq_mul, mul_add, Finset.sum_add_distrib] at heval
    rw [← h0] at heval
    omega
  have hP : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hterm : ∀ i : ι,
      2 ^ E * (c i * b i) ≤ (2 ^ E - 1) * (c i * 2 ^ f i) := fun i ↦ by
    have hf : 2 ^ f i ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (hfb i).1
    have hb : b i + 1 ≤ 2 ^ f i := (hfb i).2
    have hbase : 2 ^ E * b i ≤ (2 ^ E - 1) * 2 ^ f i := by
      have hsub : 2 ^ E - 1 + 1 = 2 ^ E := Nat.sub_add_cancel hP
      nlinarith
    calc
      2 ^ E * (c i * b i) = c i * (2 ^ E * b i) := by ring
      _ ≤ c i * ((2 ^ E - 1) * 2 ^ f i) := Nat.mul_le_mul_left (c i) hbase
      _ = (2 ^ E - 1) * (c i * 2 ^ f i) := by ring
  have hsum_le : 2 ^ E * (2 ^ (E + 1) - 1) ≤ (2 ^ E - 1) * 2 ^ (E + 1) := by
    calc
      2 ^ E * (2 ^ (E + 1) - 1)
        = ∑ i : ι, 2 ^ E * (c i * b i) := by rw [h0, Finset.mul_sum]
      _ ≤ ∑ i : ι, (2 ^ E - 1) * (c i * 2 ^ f i) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (2 ^ E - 1) * 2 ^ (E + 1) := by rw [← Finset.mul_sum, ← h1]
  have hpow_succ : 2 ^ (E + 1) = 2 * 2 ^ E := pow_succ' 2 E
  have hsubE : 2 ^ E - 1 + 1 = 2 ^ E := Nat.sub_add_cancel hP
  have hsubE1 : 2 ^ (E + 1) - 1 + 1 = 2 ^ (E + 1) := Nat.sub_add_cancel (by omega)
  nlinarith

/-- Exponential sequences `n ↦ (b ^ n : ℤ)` with `b ≥ 2` are not `(ℤ, k)`-regular in any base
`k ≥ 2`. -/
theorem not_isKRegular_pow_int {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) :
    ¬ IsKRegular ℤ k fun n : ℕ ↦ (b ^ n : ℤ) := by
  classical
  intro ha
  let a : ℕ → ℤ := fun n ↦ (b ^ n : ℤ)
  obtain ⟨E, hE⟩ := isKRegular_iff_exists_boundedKernel.mp ha
  have hpos : 0 < k ^ (E + 1) := pow_pos (by omega) _
  have hmem : (fun n ↦ a (k ^ (E + 1) * n + 0)) ∈ Submodule.span ℤ (boundedKernel k E a) :=
    hE (E + 1) (Nat.lt_succ_self E) 0 hpos
  let S : Finset (ℕ → ℤ) := (finite_boundedKernel k E a).toFinset
  have hmemS : (fun n ↦ a (k ^ (E + 1) * n + 0)) ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) := by
    simpa [S, Set.Finite.coe_toFinset] using hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.mp hmemS
  let C : ℤ := ∑ u : S, |c u|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun u _ ↦ abs_nonneg (c u)
  have hbound_u : ∀ u : S, ∀ n : ℕ, 0 ≤ u.val n ∧ u.val n ≤ (b ^ (k ^ E * n + k ^ E) : ℤ) := by
    intro u n
    obtain ⟨f, hf, r, hr, hu⟩ := mem_boundedKernel.mp ((Set.Finite.mem_toFinset _).mp u.property)
    have hpow_le : k ^ f ≤ k ^ E := Nat.pow_le_pow_right (by omega) hf
    have hr_le : r ≤ k ^ E := hr.le.trans hpow_le
    have hexp : k ^ f * n + r ≤ k ^ E * n + k ^ E :=
      Nat.add_le_add (Nat.mul_le_mul_right n hpow_le) hr_le
    have hb_pos : 1 ≤ b := by omega
    rw [hu]
    refine ⟨by positivity, ?_⟩
    dsimp only [a]
    exact_mod_cast Nat.pow_le_pow_right hb_pos hexp
  have hmain_int : ∀ n : ℕ, (b ^ (k ^ (E + 1) * n) : ℤ) ≤ C * (b ^ (k ^ E * n + k ^ E) : ℤ) := by
    intro n
    have hpt := congrFun hc n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_zero, a] at hpt
    rw [← hpt]
    calc ∑ u : S, c u * u.val n
        ≤ ∑ u : S, |c u| * (b ^ (k ^ E * n + k ^ E) : ℤ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have ⟨hu0, hu_le⟩ := hbound_u u n
          calc c u * u.val n ≤ |c u| * u.val n := mul_le_mul_of_nonneg_right (le_abs_self _) hu0
            _ ≤ |c u| * (b ^ (k ^ E * n + k ^ E) : ℤ) :=
              mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
      _ = C * (b ^ (k ^ E * n + k ^ E) : ℤ) := (Finset.sum_mul _ _ _).symm
  let n₀ : ℕ := C.natAbs * b ^ (k ^ E) + 1
  have hnat_le : b ^ (k ^ (E + 1) * n₀) ≤ C.natAbs * b ^ (k ^ E * n₀ + k ^ E) := by
    have h1 := hmain_int n₀
    have hC_eq : C = (C.natAbs : ℤ) := (Int.natAbs_of_nonneg hC_nonneg).symm
    rw [hC_eq] at h1
    exact_mod_cast h1
  have hsplit_lhs : b ^ (k ^ E * n₀) * b ^ (k ^ E * n₀) ≤ b ^ (k ^ (E + 1) * n₀) := by
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by omega) ?_
    have hexp : 2 * k ^ E ≤ k ^ (E + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (k ^ E) hk
    calc k ^ E * n₀ + k ^ E * n₀ = 2 * k ^ E * n₀ := by ring
      _ ≤ k ^ (E + 1) * n₀ := Nat.mul_le_mul_right n₀ hexp
  have hsplit_rhs : C.natAbs * b ^ (k ^ E * n₀ + k ^ E) =
      (C.natAbs * b ^ (k ^ E)) * b ^ (k ^ E * n₀) := by
    rw [pow_add, mul_assoc, mul_comm (b ^ (k ^ E * n₀)) (b ^ (k ^ E)), ← mul_assoc]
  have hstep : b ^ (k ^ E * n₀) * b ^ (k ^ E * n₀) ≤
      (C.natAbs * b ^ (k ^ E)) * b ^ (k ^ E * n₀) :=
    hsplit_lhs.trans (hnat_le.trans_eq hsplit_rhs)
  have hpow_pos : 0 < b ^ (k ^ E * n₀) := pow_pos (by omega) _
  have hupper : b ^ (k ^ E * n₀) ≤ C.natAbs * b ^ (k ^ E) :=
    Nat.le_of_mul_le_mul_right hstep hpow_pos
  have hlt_pow : C.natAbs * b ^ (k ^ E) < b ^ (k ^ E * n₀) :=
    calc C.natAbs * b ^ (k ^ E)
        < n₀ := Nat.lt_succ_self _
      _ ≤ k ^ E * n₀ := Nat.le_mul_of_pos_left n₀ (pow_pos (by omega) E)
      _ < b ^ (k ^ E * n₀) := Nat.lt_pow_self (by omega)
  exact absurd hupper (not_le.mpr hlt_pow)

/-- The sequence `n ↦ (2 ^ n : ℤ)` is not `(ℤ, 2)`-regular. -/
theorem not_isKRegular_two_pow : ¬ IsKRegular ℤ 2 fun n : ℕ ↦ (2 ^ n : ℤ) :=
  not_isKRegular_pow_int (le_refl 2) (le_refl 2)

/-- Negative benchmark witness: the super-exponential sequence `n ↦ (2 ^ (n ^ 2) : ℤ)` is not
`(ℤ, 2)`-regular. -/
theorem not_isKRegular_two_pow_sq : ¬ IsKRegular ℤ 2 (fun n : ℕ ↦ (2 ^ (n ^ 2) : ℤ)) := by
  intro hreg
  obtain ⟨E, hE⟩ := isKRegular_iff_exists_linearCombination.mp hreg
  obtain ⟨ι, _, c, f, b, hfb, hsum⟩ := hE (E + 1) (Nat.lt_succ_self E) 0 (by positivity)
  let M : ℕ := ∑ i : ι, (c i).natAbs
  let n : ℕ := M + 2
  have hn2 : 2 ≤ n := by omega
  have hle : ∀ i : ι, 2 ^ (f i) * n + b i ≤ 2 ^ E * (n + 1) := fun i ↦ by
    have h1 : 2 ^ f i ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (hfb i).1
    have h2 : b i + 1 ≤ 2 ^ f i := (hfb i).2
    nlinarith
  have hterm : ∀ i : ι,
      c i * (2 ^ ((2 ^ (f i) * n + b i) ^ 2) : ℤ) ≤
        ((c i).natAbs : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) := fun i ↦ by
    have hpos : (0 : ℤ) ≤ 2 ^ ((2 ^ (f i) * n + b i) ^ 2) := by positivity
    have hpow : (2 ^ ((2 ^ (f i) * n + b i) ^ 2) : ℤ) ≤ 2 ^ ((2 ^ E * (n + 1)) ^ 2) := by
      gcongr
      · norm_num
      · exact hle i
    calc
      c i * (2 ^ ((2 ^ (f i) * n + b i) ^ 2) : ℤ)
        ≤ |c i| * (2 ^ ((2 ^ (f i) * n + b i) ^ 2) : ℤ) := by
          exact mul_le_mul_of_nonneg_right (le_abs_self (c i)) hpos
      _ = ((c i).natAbs : ℤ) * (2 ^ ((2 ^ (f i) * n + b i) ^ 2) : ℤ) := by
          rw [Int.natCast_natAbs]
      _ ≤ ((c i).natAbs : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) := by
          exact mul_le_mul_of_nonneg_left hpow (Int.natCast_nonneg _)
  have hupper : (2 ^ ((2 ^ (E + 1) * n) ^ 2) : ℤ) ≤
      (M : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) := by
    have heval := hsum n
    simp only [smul_eq_mul, add_zero] at heval
    calc
      (2 ^ ((2 ^ (E + 1) * n) ^ 2) : ℤ)
        = ∑ i : ι, c i * (2 ^ ((2 ^ (f i) * n + b i) ^ 2) : ℤ) := heval
      _ ≤ ∑ i : ι, ((c i).natAbs : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (M : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) := by
          rw [← Finset.sum_mul]
          congr 1
          simp [M]
  have hexp : (2 ^ E * (n + 1)) ^ 2 + n ≤ (2 ^ (E + 1) * n) ^ 2 := by
    have h1 : (2 ^ (E + 1) * n) ^ 2 = 4 * (2 ^ E) ^ 2 * n ^ 2 := by
      rw [pow_succ']
      ring
    have h2 : (2 ^ E * (n + 1)) ^ 2 = (2 ^ E) ^ 2 * (n ^ 2 + 2 * n + 1) := by ring
    have h2E : 1 ≤ (2 ^ E) ^ 2 := Nat.one_le_pow 2 (2 ^ E) Nat.one_le_two_pow
    have hquad : n ^ 2 + 2 * n + 1 + n ≤ 4 * n ^ 2 := by nlinarith
    rw [h1, h2]
    nlinarith
  have hlower : ((M + 1 : ℕ) : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) <
      (2 ^ ((2 ^ (E + 1) * n) ^ 2) : ℤ) := by
    have hpow_n : (M + 1 : ℤ) < (2 ^ n : ℤ) := by
      have hlt : M + 1 < 2 ^ n := lt_trans (by omega : M + 1 < n) Nat.lt_two_pow_self
      exact_mod_cast hlt
    have hpow_pos : (0 : ℤ) < (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) := by positivity
    calc
      ((M + 1 : ℕ) : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ)
        < (2 ^ n : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) := by
          push_cast
          exact mul_lt_mul_of_pos_right hpow_n hpow_pos
      _ = (2 ^ ((2 ^ E * (n + 1)) ^ 2 + n) : ℤ) := by
          rw [← pow_add, add_comm n]
      _ ≤ (2 ^ ((2 ^ (E + 1) * n) ^ 2) : ℤ) := by
          gcongr
          norm_num
  have hMlt : (M : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) <
      ((M + 1 : ℕ) : ℤ) * (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) := by
    have hpow_pos : (0 : ℤ) < (2 ^ ((2 ^ E * (n + 1)) ^ 2) : ℤ) := by positivity
    exact mul_lt_mul_of_pos_right (by push_cast; linarith) hpow_pos
  linarith

end BridgeAndWitnesses

end PaperLib.Computability
