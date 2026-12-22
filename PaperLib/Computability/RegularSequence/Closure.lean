module

public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.RegularSequence.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.Computability.AutomaticSequence.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Multiplicity
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Computability.AutomaticSequence.PowerBase

/-!
# Closure Properties, Shifts, Finite Modifications, and Dyadic Recurrences

This module develops structural closure properties of `(R, k)`-regular sequences over
left-Noetherian rings on top of `PaperLib.Computability.RegularSequence.Basic`:

- `PaperLib.Computability.isKRegular_of_kernel_subset_fg`,
  `PaperLib.Computability.isKRegular_iff_exists_fg_kernel_subset`,
  `PaperLib.Computability.isKRegular_iff_exists_submodule_fg`: over a left-Noetherian ring `R`
  and any `k : ℕ`, a sequence `s : ℕ → M` is `(R, k)`-regular iff its `k`-kernel lies in a finitely
  generated `R`-submodule, iff `s` lies in a finitely generated `R`-submodule of `ℕ → M` closed
  under all decimations `b ↦ (n ↦ b (k * n + d))` (`d < k`).
- `PaperLib.Computability.regularSubmodule`, `PaperLib.Computability.mem_regularSubmodule`,
  `PaperLib.Computability.IsKRegular.add_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.sub_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.finset_sum_of_isNoetherianRing`,
  `PaperLib.Computability.isKRegular_pow_iff`: module closure and radix-power base invariance
  (`k ^ m ↔ k`) of `(R, k)`-regular sequences over left-Noetherian rings and the commutative-ring
  submodule of regular sequences into an arbitrary module.
- `PaperLib.Computability.IsKRegular.comp_add_one_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.comp_add_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.comp_add_left_of_isNoetherianRing`,
  `PaperLib.Computability.isKRegular_comp_add_iff`,
  `PaperLib.Computability.isKRegular_comp_add_left_iff`,
  `PaperLib.Computability.IsKRegular.shiftRightPad`,
  `PaperLib.Computability.isKRegular_shiftRightPad_iff`,
  `PaperLib.Computability.IsKRegular.comp_sub`,
  `PaperLib.Computability.isKRegular_comp_sub_iff`: forward and right-padded / truncated backward
  shift invariance.
- `PaperLib.Computability.isKRegular_of_finite_ne`,
  `PaperLib.Computability.IsKRegular.of_finite_ne`,
  `PaperLib.Computability.isKRegular_congr_of_finite_ne`,
  `PaperLib.Computability.isKRegular_congr_of_eventually_eq`: invariance under modifying finitely
  many terms.
- `PaperLib.Computability.isKRegular_of_dyadic_recurrence`,
  `PaperLib.Computability.isKRegular_two_multiplicity`,
  `PaperLib.Computability.isKRegular_two_multiplicity_succ`: dyadic block-recurrence criterion and
  `(ℤ, 2)`-regularity of the `2`-adic valuation.

## Main definitions

- `PaperLib.Computability.regularSubmodule`

## Main results

- `PaperLib.Computability.isKRegular_of_finite_ne`
- `PaperLib.Computability.isKRegular_of_kernel_subset_fg`,
  `PaperLib.Computability.isKRegular_iff_exists_fg_kernel_subset`,
  `PaperLib.Computability.isKRegular_iff_exists_submodule_fg`
- `PaperLib.Computability.mem_regularSubmodule`
- `PaperLib.Computability.IsKRegular.add_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.sub_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.finset_sum_of_isNoetherianRing`,
  `PaperLib.Computability.isKRegular_pow_iff`
- `PaperLib.Computability.IsKRegular.comp_add_one_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.comp_add_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.comp_add_left_of_isNoetherianRing`,
  `PaperLib.Computability.isKRegular_comp_add_iff`,
  `PaperLib.Computability.isKRegular_comp_add_left_iff`,
  `PaperLib.Computability.IsKRegular.shiftRightPad`,
  `PaperLib.Computability.isKRegular_shiftRightPad_iff`,
  `PaperLib.Computability.IsKRegular.comp_sub`,
  `PaperLib.Computability.isKRegular_comp_sub_iff`
- `PaperLib.Computability.IsKRegular.of_finite_ne`,
  `PaperLib.Computability.isKRegular_congr_of_finite_ne`,
  `PaperLib.Computability.isKRegular_congr_of_eventually_eq`
- `PaperLib.Computability.isKRegular_of_dyadic_recurrence`,
  `PaperLib.Computability.isKRegular_two_multiplicity`,
  `PaperLib.Computability.isKRegular_two_multiplicity_succ`

## References

- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences*, Theoretical Computer Science
  **98** (1992), 163–197, `doi:10.1016/0304-3975(92)90001-v`.
- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences, II*, Theoretical Computer
  Science (2003), `doi:10.1016/s0304-3975(03)00090-2`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, Cambridge, 2003, Chapter 16, `doi:10.1017/cbo9780511546563`,
  ISBN 978-0-521-82332-6.
* Anton Shakov, *A $2$-Regular Sequence That Counts The Divisors of $n^2 + 1$*, arXiv:2510.22805
  (2025) (source licensed under CC BY 4.0).

## Tags

k-regular sequence, Noetherian ring, shift invariance, 2-adic valuation, Allouche-Shallit
-/

public section

namespace PaperLib.Computability

open TauCeti

/-! ### Sequences agreeing with a constant outside a finite set -/

section FiniteNeSemiring

/-- Every sequence agreeing with a constant outside a finite index set is `(R, k)`-regular over
any semiring `R` and any radix `k : ℕ`. -/
theorem isKRegular_of_finite_ne {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    {k : ℕ} (c : M) {s : ℕ → M} (hfin : {n : ℕ | s n ≠ c}.Finite) : IsKRegular R k s := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact isKRegular_of_le_one (by omega) s
  · have : NeZero k := ⟨hk0⟩
    exact IsAutomatic.isKRegular (isAutomatic_of_finite_ne (c := c) hfin)

end FiniteNeSemiring

/-! ### Invariant finitely generated submodule characterization -/

section SubmoduleCharacterization

/-- The `R`-linear decimation operator `b ↦ (n ↦ b (k * n + d))` on `ℕ → M`. -/
private def decimateLinearMap (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (k d : ℕ) : (ℕ → M) →ₗ[R] (ℕ → M) where
  toFun b n := b (k * n + d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Over a left-Noetherian ring `R`, any sequence whose `k`-kernel lies inside a finitely generated
`R`-submodule of `ℕ → M` is `(R, k)`-regular. -/
theorem isKRegular_of_kernel_subset_fg [IsNoetherianRing R] {k : ℕ} {s : ℕ → M}
    {N : Submodule R (ℕ → M)} (hN : N.FG) (hsub : kernel k s ⊆ N) : IsKRegular R k s := by
  have : IsNoetherian R N := isNoetherian_of_fg_of_noetherian N hN
  have hle : Submodule.span R (kernel k s) ≤ N := Submodule.span_le.mpr hsub
  have hfg : ((Submodule.span R (kernel k s)).comap N.subtype).FG := IsNoetherian.noetherian _
  have hmap : Submodule.map N.subtype ((Submodule.span R (kernel k s)).comap N.subtype) =
      Submodule.span R (kernel k s) :=
    Submodule.map_comap_eq_self (by simpa only [Submodule.range_subtype] using hle)
  rw [isKRegular_iff, ← hmap]
  exact hfg.map N.subtype

/-- Over a left-Noetherian ring `R`, `s : ℕ → M` is `(R, k)`-regular if and only if its `k`-kernel
is contained in some finitely generated `R`-submodule of `ℕ → M`. -/
theorem isKRegular_iff_exists_fg_kernel_subset [IsNoetherianRing R] {k : ℕ} {s : ℕ → M} :
    IsKRegular R k s ↔ ∃ N : Submodule R (ℕ → M), N.FG ∧ kernel k s ⊆ N :=
  ⟨fun hs ↦ ⟨Submodule.span R (kernel k s), hs, Submodule.subset_span⟩,
    fun ⟨_, hN, hsub⟩ ↦ isKRegular_of_kernel_subset_fg hN hsub⟩

/-- Over a left-Noetherian ring `R`, a sequence `s : ℕ → M` is `(R, k)`-regular if and only if
there exists a finitely generated `R`-submodule `N` of `ℕ → M` containing `s` that is invariant
under all decimation operators `b ↦ (n ↦ b (k * n + d))` for `d < k`. -/
theorem isKRegular_iff_exists_submodule_fg [IsNoetherianRing R] {k : ℕ} {s : ℕ → M} :
    IsKRegular R k s ↔
      ∃ N : Submodule R (ℕ → M),
        N.FG ∧ s ∈ N ∧ ∀ b ∈ N, ∀ d < k, (fun n ↦ b (k * n + d)) ∈ N := by
  constructor
  · intro hs
    refine ⟨Submodule.span R (kernel k s), hs,
      Submodule.subset_span (self_mem_kernel k s), fun b hb d hd ↦ ?_⟩
    have hcomap : Submodule.span R (kernel k s) ≤
        (Submodule.span R (kernel k s)).comap
          (LinearMap.funLeft R M (fun n ↦ k * n + d)) := by
      refine Submodule.span_le.mpr fun g hg ↦ ?_
      exact Submodule.subset_span (kernel_subset hg (apply_mul_add_mem_kernel hd))
    exact hcomap hb
  · rintro ⟨N, hN, hsN, hclosed⟩
    exact isKRegular_of_kernel_subset_fg hN (kernel_subset_of_mem_of_forall hsN hclosed)

end SubmoduleCharacterization

/-! ### Module closure operations and radix-power base change -/

section ModuleClosure

variable {R : Type*} [Ring R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {k : ℕ}

/-- Pointwise sum of two `(R, k)`-regular sequences is `(R, k)`-regular over a left-Noetherian
ring `R`. -/
theorem IsKRegular.add_of_isNoetherianRing {s t : ℕ → M} (hs : IsKRegular R k s)
    (ht : IsKRegular R k t) :
    IsKRegular R k (s + t) := by
  refine isKRegular_of_kernel_subset_fg (hs.sup ht) ?_
  intro g hg
  obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hg
  have h1 : (fun n ↦ s (k ^ e * n + r)) ∈ Submodule.span R (kernel k s) :=
    Submodule.subset_span (mem_kernel.mpr ⟨e, r, hr, rfl⟩)
  have h2 : (fun n ↦ t (k ^ e * n + r)) ∈ Submodule.span R (kernel k t) :=
    Submodule.subset_span (mem_kernel.mpr ⟨e, r, hr, rfl⟩)
  exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)

/-- Pointwise difference of two `(R, k)`-regular sequences is `(R, k)`-regular over a
left-Noetherian ring `R`. -/
theorem IsKRegular.sub_of_isNoetherianRing {s t : ℕ → M} (hs : IsKRegular R k s)
    (ht : IsKRegular R k t) :
    IsKRegular R k (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add_of_isNoetherianRing ht.neg

/-- Finite sums of `(R, k)`-regular sequences are `(R, k)`-regular over a left-Noetherian
ring `R`. -/
theorem IsKRegular.finset_sum_of_isNoetherianRing {ι : Type*} (I : Finset ι) {f : ι → ℕ → M}
    (hf : ∀ i ∈ I, IsKRegular R k (f i)) :
    IsKRegular R k (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [isKRegular_zero]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i I)).add_of_isNoetherianRing
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Over a left-Noetherian ring `R`, a sequence `s : ℕ → M` is `(R, k ^ m)`-regular if and only if
it is `(R, k)`-regular (`[NeZero k]`, `0 < m`). -/
theorem isKRegular_pow_iff {k m : ℕ} [NeZero k] (hm : 0 < m) {s : ℕ → M} :
    IsKRegular R (k ^ m) s ↔ IsKRegular R k s := by
  constructor
  · intro hs
    let S₀ := Submodule.span R (kernel (k ^ m) s)
    let T (p : Σ j : Fin m, Fin (k ^ j.val)) : (ℕ → M) →ₗ[R] (ℕ → M) :=
      LinearMap.funLeft R M (fun n ↦ k ^ p.1.val * n + p.2.val)
    let N : Submodule R (ℕ → M) := ⨆ p, S₀.map (T p)
    have hN : N.FG := Submodule.fg_iSup _ fun p ↦ hs.map (T p)
    refine isKRegular_of_kernel_subset_fg hN ?_
    intro b hb
    obtain ⟨c, hc, j, hj, r, hr, rfl⟩ := (mem_kernel_iff_exists_mem_kernel_pow hm).mp hb
    have hmem : T ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ c ∈ S₀.map (T ⟨⟨j, hj⟩, ⟨r, hr⟩⟩) :=
      Submodule.mem_map_of_mem (Submodule.subset_span hc)
    exact Submodule.mem_iSup_of_mem ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ hmem
  · intro hs
    exact isKRegular_of_kernel_subset_fg hs fun b hb ↦
      Submodule.subset_span (kernel_pow_subset k m s hb)

end ModuleClosure

section CommRingClosure

/-- The `S`-submodule of `(S, k)`-regular sequences in `ℕ → N` over any commutative ring `S`. -/
def regularSubmodule (S : Type*) [CommRing S] (k : ℕ) (N : Type*)
    [AddCommGroup N] [Module S N] : Submodule S (ℕ → N) where
  carrier := {s : ℕ → N | IsKRegular S k s}
  zero_mem' := isKRegular_zero k
  add_mem' hs ht := hs.add ht
  smul_mem' c _ hs := hs.smul c

/-- Membership characterization for `PaperLib.Computability.regularSubmodule`. -/
@[simp, grind =]
theorem mem_regularSubmodule {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] {k : ℕ} {s : ℕ → N} :
    s ∈ regularSubmodule S k N ↔ IsKRegular S k s := by
  rfl

end CommRingClosure

/-! ### Forward shifts, backward shifts, and finite modifications -/

section ShiftsAndFiniteModifications

variable {R : Type*} [Ring R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {k : ℕ}

/-- Shifting a `(R, k)`-regular sequence left by one step (`n ↦ s (n + 1)`) preserves
`(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.comp_add_one_of_isNoetherianRing {s : ℕ → M} (hs : IsKRegular R k s) :
    IsKRegular R k (fun n ↦ s (n + 1)) := by
  let S : (ℕ → M) →ₗ[R] (ℕ → M) := LinearMap.funLeft R M Nat.succ
  refine isKRegular_of_kernel_subset_fg (hs.sup (hs.map S)) ?_
  intro g hg
  rcases kernel_add_one_subset s hg with hg0 | ⟨b, hb, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span hg0)
  · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (Submodule.subset_span hb))

/-- Shifting a `(R, k)`-regular sequence left by any offset `c : ℕ` (`n ↦ s (n + c)`) preserves
`(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.comp_add_of_isNoetherianRing {s : ℕ → M} (hs : IsKRegular R k s) (c : ℕ) :
    IsKRegular R k (fun n ↦ s (n + c)) := by
  induction c with
  | zero => simpa using hs
  | succ c ih => simpa [Nat.add_assoc, Nat.add_comm 1 c] using ih.comp_add_one_of_isNoetherianRing

/-- Left-added index translation `n ↦ s (c + n)` preserves `(R, k)`-regularity over a
left-Noetherian ring `R`. -/
theorem IsKRegular.comp_add_left_of_isNoetherianRing {s : ℕ → M} (hs : IsKRegular R k s) (c : ℕ) :
    IsKRegular R k (fun n ↦ s (c + n)) := by
  simpa [Nat.add_comm c] using hs.comp_add_of_isNoetherianRing c

/-- Modifying an `(R, k)`-regular sequence on a finite set of indices preserves `(R, k)`-regularity
over a left-Noetherian ring `R`. -/
theorem IsKRegular.of_finite_ne {s t : ℕ → M} (hs : IsKRegular R k s)
    (hfin : {n : ℕ | s n ≠ t n}.Finite) : IsKRegular R k t := by
  have hdiff : IsKRegular R k (t - s) := by
    refine isKRegular_of_finite_ne (0 : M) (hfin.subset fun n hn ↦ ?_)
    exact fun hst ↦ hn (sub_eq_zero.mpr hst.symm)
  simpa using hs.add_of_isNoetherianRing hdiff

/-- Modifying a sequence on a finite set of indices preserves `(R, k)`-regularity over a
left-Noetherian ring `R`. -/
theorem isKRegular_congr_of_finite_ne {s t : ℕ → M} (h : {n | s n ≠ t n}.Finite) :
    IsKRegular R k s ↔ IsKRegular R k t :=
  ⟨fun hs ↦ hs.of_finite_ne h, fun ht ↦ ht.of_finite_ne (by simpa [ne_comm] using h)⟩

/-- Eventually equal sequences are simultaneously `(R, k)`-regular over a left-Noetherian
ring `R`. -/
theorem isKRegular_congr_of_eventually_eq {s t : ℕ → M} (N : ℕ) (h : ∀ n ≥ N, s n = t n) :
    IsKRegular R k s ↔ IsKRegular R k t :=
  isKRegular_congr_of_finite_ne <|
    (Set.finite_lt_nat N).subset fun n hne ↦ by
      by_contra hle
      exact hne (h n (Nat.not_lt.mp hle))

private lemma isKRegular_shiftRightPad_zero_one [NeZero k] {s : ℕ → M} (hs : IsKRegular R k s) :
    IsKRegular R k (shiftRightPad 1 (0 : M) s) := by
  let S : (ℕ → M) →ₗ[R] (ℕ → M) :=
    { toFun := shiftRightPad 1 (0 : M)
      map_add' := fun x y ↦ by
        ext n
        cases n <;> simp [shiftRightPad_def]
      map_smul' := fun r x ↦ by
        ext n
        cases n <;> simp [shiftRightPad_def] }
  refine isKRegular_of_kernel_subset_fg (hs.sup (hs.map S)) ?_
  intro g hg
  rcases kernel_shiftRightPad_one_subset (0 : M) s hg with hg0 | ⟨b, hb, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span hg0)
  · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (Submodule.subset_span hb))

/-- Right-shifting an `(R, k)`-regular sequence by `c` positions with arbitrary padding `x₀`
preserves `(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.shiftRightPad (c : ℕ) (x₀ : M) {s : ℕ → M} (hs : IsKRegular R k s) :
    IsKRegular R k (TauCeti.shiftRightPad c x₀ s) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact isKRegular_of_le_one (by omega) _
  · have : NeZero k := ⟨hk0⟩
    have hzero : IsKRegular R k (TauCeti.shiftRightPad c (0 : M) s) := by
      induction c with
      | zero => simpa using hs
      | succ c ih =>
        rw [shiftRightPad_succ]
        exact isKRegular_shiftRightPad_zero_one ih
    have hdiff : IsKRegular R k (fun n ↦ if n < c then x₀ else 0) :=
      isKRegular_of_finite_ne (0 : M)
        ((Set.finite_lt_nat c).subset fun n hn ↦ by
          by_contra hle
          exact hn (ite_eq_right (fun hlt ↦ hle hlt)))
    convert hzero.add_of_isNoetherianRing hdiff using 1
    ext n
    by_cases hn : n < c <;> simp [TauCeti.shiftRightPad_def, hn]

/-- A sequence is `(R, k)`-regular if and only if its right-padded shift `shiftRightPad c x₀ s`
is `(R, k)`-regular over a left-Noetherian ring `R`. -/
theorem isKRegular_shiftRightPad_iff (c : ℕ) (x₀ : M) {s : ℕ → M} :
    IsKRegular R k (shiftRightPad c x₀ s) ↔ IsKRegular R k s :=
  ⟨fun h ↦ by simpa using h.comp_add_of_isNoetherianRing c, fun hs ↦ hs.shiftRightPad c x₀⟩

/-- Precomposing an `(R, k)`-regular sequence with truncating subtraction `n ↦ n - c` preserves
`(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.comp_sub {s : ℕ → M} (hs : IsKRegular R k s) (c : ℕ) :
    IsKRegular R k (fun n ↦ s (n - c)) :=
  (isKRegular_congr_of_eventually_eq c fun _ hn ↦
    shiftRightPad_of_le hn (s 0) s).mp (hs.shiftRightPad c (s 0))

/-- A sequence is `(R, k)`-regular if and only if `n ↦ s (n - c)` is `(R, k)`-regular over a
left-Noetherian ring `R`. -/
theorem isKRegular_comp_sub_iff (c : ℕ) {s : ℕ → M} :
    IsKRegular R k (fun n ↦ s (n - c)) ↔ IsKRegular R k s :=
  ⟨fun h ↦ by simpa using h.comp_add_of_isNoetherianRing c, fun hs ↦ hs.comp_sub c⟩

/-- A sequence is `(R, k)`-regular if and only if its left shift `n ↦ s (n + c)` is
`(R, k)`-regular over a left-Noetherian ring `R`. -/
theorem isKRegular_comp_add_iff (c : ℕ) {s : ℕ → M} :
    IsKRegular R k (fun n ↦ s (n + c)) ↔ IsKRegular R k s := by
  refine ⟨fun h ↦ ?_, fun hs ↦ hs.comp_add_of_isNoetherianRing c⟩
  exact (isKRegular_congr_of_eventually_eq c fun n hn ↦
    congrArg s (Nat.sub_add_cancel hn)).mp (h.comp_sub c)

/-- A sequence is `(R, k)`-regular if and only if `n ↦ s (c + n)` is `(R, k)`-regular over a
left-Noetherian ring `R`. -/
theorem isKRegular_comp_add_left_iff (c : ℕ) {s : ℕ → M} :
    IsKRegular R k (fun n ↦ s (c + n)) ↔ IsKRegular R k s := by
  simp_rw [Nat.add_comm c]
  exact isKRegular_comp_add_iff c

end ShiftsAndFiniteModifications

/-! ### Dyadic block recurrences and `2`-adic valuation -/

section DyadicExamples

variable {R : Type*} [Ring R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Eventual dyadic block-recurrence criterion: if `1 ≤ E` and every block `s (2 ^ E * n + r)`
(`r < 2 ^ E`) eventually (`n ≥ N`) coincides with an element of
`Submodule.span R (boundedKernel 2 (E - 1) s)`, then `s` is `(R, 2)`-regular. -/
theorem isKRegular_of_dyadic_recurrence {s : ℕ → M} {E N : ℕ} (hE : 1 ≤ E)
    (hrec : ∀ r < 2 ^ E, ∃ g ∈ Submodule.span R (boundedKernel 2 (E - 1) s),
      ∀ n ≥ N, s (2 ^ E * n + r) = g n) :
    IsKRegular R 2 s := by
  classical
  let W : Submodule R (ℕ → M) := Submodule.span R (boundedKernel 2 (E - 1) s)
  have hWFG : W.FG := Submodule.fg_span (finite_boundedKernel 2 (E - 1) s)
  choose g hgW hgn using fun r : Fin (2 ^ E) ↦ hrec r.val r.isLt
  let dSeq : Fin (2 ^ E) → (ℕ → M) := fun r n ↦ s (2 ^ E * n + r.val) - g r n
  have hd_supp : ∀ r : Fin (2 ^ E), (dSeq r).support.Finite := fun r ↦ by
    refine (Set.finite_Iio N).subset fun n hn ↦ ?_
    by_contra hge
    exact hn (sub_eq_zero.mpr (hgn r n (Nat.le_of_not_lt hge)))
  have hd_reg : ∀ r : Fin (2 ^ E), IsKRegular R 2 (dSeq r) :=
    fun r ↦ isKRegular_of_finite_support 2 (hd_supp r)
  choose Dr hDrFG hdrDr hDrCl using fun r : Fin (2 ^ E) ↦
    isKRegular_iff_exists_submodule_fg.mp (hd_reg r)
  let D : Submodule R (ℕ → M) := ⨆ r : Fin (2 ^ E), Dr r
  have hDFG : D.FG := Submodule.fg_iSup Dr hDrFG
  let Nstar : Submodule R (ℕ → M) := W ⊔ D
  have hNstarFG : Nstar.FG := hWFG.sup hDFG
  have hs_mem : s ∈ Nstar :=
    Submodule.mem_sup_left (Submodule.subset_span (self_mem_boundedKernel 2 (E - 1) s))
  have hDcl : ∀ b ∈ D, ∀ d < 2, (fun n ↦ b (2 * n + d)) ∈ D := by
    intro b hb d hd
    have hmap : D.map (decimateLinearMap R 2 d) ≤ D := by
      simp only [D, Submodule.map_iSup]
      refine iSup_le fun r ↦ ?_
      refine le_trans ?_ (le_iSup Dr r)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact hDrCl r x hx d hd
    exact hmap (Submodule.mem_map_of_mem hb)
  have hWcl : ∀ b ∈ W, ∀ d < 2, (fun n ↦ b (2 * n + d)) ∈ Nstar := by
    intro b hb d hd
    have hmap : W.map (decimateLinearMap R 2 d) ≤ Nstar := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      intro y hy
      rw [SetLike.mem_coe, Submodule.mem_comap]
      obtain ⟨e, he, r, hr, rfl⟩ := mem_boundedKernel.mp hy
      have heq : decimateLinearMap R 2 d (fun n ↦ s (2 ^ e * n + r)) =
          fun n ↦ s (2 ^ (e + 1) * n + (2 ^ e * d + r)) := by
        funext n
        simp only [decimateLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        rw [pow_succ']
        ring
      have hr' : 2 ^ e * d + r < 2 ^ (e + 1) := by
        rw [pow_succ']
        have : d ≤ 1 := by omega
        nlinarith
      rw [heq]
      rcases lt_or_eq_of_le he with hlt | he_eq
      · refine Submodule.mem_sup_left (Submodule.subset_span (mem_boundedKernel.mpr ?_))
        exact ⟨e + 1, by omega, 2 ^ e * d + r, hr', rfl⟩
      · have he1 : e + 1 = E := by omega
        let rFin : Fin (2 ^ E) := ⟨2 ^ e * d + r, he1 ▸ hr'⟩
        have hdecomp : (fun n ↦ s (2 ^ (e + 1) * n + (2 ^ e * d + r))) =
            g rFin + dSeq rFin := by
          funext n
          simp [dSeq, rFin, he1]
        rw [hdecomp]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (hgW rFin))
          (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem rFin (hdrDr rFin)))
    exact hmap (Submodule.mem_map_of_mem hb)
  refine isKRegular_iff_exists_submodule_fg.mpr ⟨Nstar, hNstarFG, hs_mem, ?_⟩
  intro b hb d hd
  obtain ⟨bw, hbw, bd, hbd, rfl⟩ := Submodule.mem_sup.mp hb
  have hsplit : (fun n ↦ (bw + bd) (2 * n + d)) =
      (fun n ↦ bw (2 * n + d)) + (fun n ↦ bd (2 * n + d)) := rfl
  rw [hsplit]
  exact Submodule.add_mem _ (hWcl bw hbw d hd) (Submodule.mem_sup_right (hDcl bd hbd d hd))

private lemma multiplicity_two_two_mul {n : ℕ} (hn : 1 ≤ n) :
    multiplicity 2 (2 * n) = multiplicity 2 n + 1 := by
  have hfin : FiniteMultiplicity 2 (2 * n) := Nat.finiteMultiplicity_iff.mpr ⟨by omega, by omega⟩
  have hfin2 : FiniteMultiplicity 2 2 := Nat.finiteMultiplicity_iff.mpr ⟨by omega, by omega⟩
  rw [multiplicity_mul Nat.prime_two.prime hfin, multiplicity_self hfin2, add_comm]

private lemma multiplicity_two_two_mul_add_one (n : ℕ) :
    multiplicity 2 (2 * n + 1) = 0 :=
  multiplicity_eq_zero_of_not_dvd (by omega)

/-- The `2`-adic valuation `n ↦ (multiplicity 2 n : ℤ)` is `(ℤ, 2)`-regular on `ℕ`. -/
theorem isKRegular_two_multiplicity :
    IsKRegular ℤ 2 (fun n : ℕ ↦ (multiplicity 2 n : ℤ)) := by
  let v : ℕ → ℤ := fun n ↦ (multiplicity 2 n : ℤ)
  refine isKRegular_of_dyadic_recurrence (E := 3) (N := 0) (by omega) fun r hr ↦ ?_
  have hv0 : v ∈ Submodule.span ℤ (boundedKernel 2 2 v) :=
    Submodule.subset_span (self_mem_boundedKernel 2 2 v)
  have hv20 : (fun n ↦ v (2 * n)) ∈ Submodule.span ℤ (boundedKernel 2 2 v) :=
    Submodule.subset_span (mem_boundedKernel.mpr ⟨1, by omega, 0, by omega, by simp [v]⟩)
  have hv42 : (fun n ↦ v (4 * n + 2)) ∈ Submodule.span ℤ (boundedKernel 2 2 v) :=
    Submodule.subset_span (mem_boundedKernel.mpr ⟨2, by omega, 2, by omega, by simp [v]⟩)
  have hv40_eq : ∀ n, v (4 * n) = 2 * v (2 * n) - v n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [v]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have h2n1 : 1 ≤ 2 * n := by omega
      have h4 : 4 * n = 2 * (2 * n) := by ring
      simp only [v, h4, multiplicity_two_two_mul h2n1, multiplicity_two_two_mul hn1]
      push_cast
      ring
  have hv80_eq : ∀ n, v (8 * n) = 3 * v (2 * n) - 2 * v n := by
    intro n
    have h8 : 8 * n = 4 * (2 * n) := by ring
    have h4 : 2 * (2 * n) = 4 * n := by ring
    rw [h8, hv40_eq (2 * n), h4, hv40_eq n]
    ring
  have hv42_eq : ∀ n, v (4 * n + 2) = 1 := by
    intro n
    have h42 : 4 * n + 2 = 2 * (2 * n + 1) := by ring
    simp [v, h42, multiplicity_two_two_mul (Nat.succ_pos (2 * n)),
      multiplicity_two_two_mul_add_one n]
  have hv84_eq : ∀ n, v (8 * n + 4) = 2 := by
    intro n
    have h84 : 8 * n + 4 = 2 * (2 * (2 * n + 1)) := by ring
    simp [v, h84, multiplicity_two_two_mul (by omega : 1 ≤ 2 * (2 * n + 1)),
      multiplicity_two_two_mul (Nat.succ_pos (2 * n)), multiplicity_two_two_mul_add_one n]
  have hodd : ∀ m, v (2 * m + 1) = 0 := fun m ↦ by
    simp [v, multiplicity_two_two_mul_add_one m]
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨3 • (fun n ↦ v (2 * n)) - 2 • v,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hv20) (Submodule.smul_mem _ _ hv0),
      fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 0) = (3 • (fun m ↦ v (2 * m)) - 2 • v) n
    have hidx : 2 ^ 3 * n + 0 = 8 * n := by ring
    rw [hidx, hv80_eq n]
    simp [zsmul_eq_mul]
  · refine ⟨0, Submodule.zero_mem _, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 1) = 0
    have hidx : 2 ^ 3 * n + 1 = 2 * (4 * n) + 1 := by ring
    rw [hidx, hodd]
  · refine ⟨fun n ↦ v (4 * n + 2), hv42, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 2) = v (4 * n + 2)
    have hidx : 2 ^ 3 * n + 2 = 4 * (2 * n) + 2 := by ring
    rw [hidx, hv42_eq (2 * n), hv42_eq n]
  · refine ⟨0, Submodule.zero_mem _, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 3) = 0
    have hidx : 2 ^ 3 * n + 3 = 2 * (4 * n + 1) + 1 := by ring
    rw [hidx, hodd]
  · refine ⟨2 • (fun n ↦ v (4 * n + 2)), Submodule.smul_mem _ _ hv42, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 4) = (2 • fun m ↦ v (4 * m + 2)) n
    have hidx : 2 ^ 3 * n + 4 = 8 * n + 4 := by ring
    rw [hidx, hv84_eq n]
    simp [hv42_eq n]
  · refine ⟨0, Submodule.zero_mem _, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 5) = 0
    have hidx : 2 ^ 3 * n + 5 = 2 * (4 * n + 2) + 1 := by ring
    rw [hidx, hodd]
  · refine ⟨fun n ↦ v (4 * n + 2), hv42, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 6) = v (4 * n + 2)
    have hidx : 2 ^ 3 * n + 6 = 4 * (2 * n + 1) + 2 := by ring
    rw [hidx, hv42_eq (2 * n + 1), hv42_eq n]
  · refine ⟨0, Submodule.zero_mem _, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 7) = 0
    have hidx : 2 ^ 3 * n + 7 = 2 * (4 * n + 3) + 1 := by ring
    rw [hidx, hodd]

/-- The `1`-shifted `2`-adic valuation `n ↦ (multiplicity 2 (n + 1) : ℤ)` is `(ℤ, 2)`-regular. -/
theorem isKRegular_two_multiplicity_succ :
    IsKRegular ℤ 2 (fun n : ℕ ↦ (multiplicity 2 (n + 1) : ℤ)) :=
  isKRegular_two_multiplicity.comp_add_one_of_isNoetherianRing

end DyadicExamples

end PaperLib.Computability
