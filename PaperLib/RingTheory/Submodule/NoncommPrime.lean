module

public import PaperLib.RingTheory.Submodule.Prime
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.LinearAlgebra.Matrix.Action

import Mathlib.Data.ZMod.Basic

/-!
# Noncommutative Prime Submodules, One-Sided Prime Ideals, and Prime Modules

This module extends the commutative prime submodule theory of
`PaperLib.RingTheory.Submodule.Prime` to arbitrary associative unital (possibly noncommutative)
rings `[Ring R]`, connecting prime submodules directly to `TwoSidedIdeal.IsPrime` and
`IsPrimeRing` from `PaperLib.RingTheory.TwoSidedIdeal.Prime`.

Over a noncommutative ring $R$, the commutative scalar-absorption condition $r \cdot m \in N$ is
replaced by the sandwich condition: a proper submodule $N \subsetneq M$ is *prime*
(`Submodule.IsNoncommPrime`) if whenever $(r a) \cdot m \in N$ for all $a \in R$, either
$r \cdot M \subseteq N$ (i.e., $r \in N.\mathrm{colonTwoSided}$) or $m \in N$. This yields:
- the full two-sided colon/annihilator ideal `Submodule.colonTwoSided` of a submodule, which is a
  prime two-sided ideal whenever $N$ is prime (`Submodule.IsNoncommPrime.isPrime_colonTwoSided`);
- exact compatibility with commutative prime submodules (`Submodule.isNoncommPrime_iff_isPrime`);
- one-sided prime left and right ideals via the elementwise sandwich condition
  `∀ r : R, a * r * b ∈ U → a ∈ U ∨ b ∈ U`, matching `TwoSidedIdeal.IsPrime` on two-sided ideals;
- prime modules (`IsPrimeModule R M`), characterizing `N.IsNoncommPrime` via
  `IsPrimeModule R (M ⧸ N)` and `IsPrimeRing R` via `IsPrimeModule R R` and `IsPrimeModule Rᵐᵒᵖ R`;
- concrete noncommutative and separating witnesses over `Matrix (Fin 2) (Fin 2) ℚ` and `ZMod 4`.

## Main declarations

- `Submodule.colonTwoSided`, `Submodule.colonTwoSided_def`, `Submodule.mem_colonTwoSided_iff`,
  `Submodule.colonTwoSided_eq_top_iff`, `Submodule.colonTwoSided_ne_top_iff`,
  `Submodule.asIdeal_colonTwoSided`, `Submodule.colonTwoSided_comap_of_surjective`,
  `Submodule.colonTwoSided_comap_equiv`, `Submodule.colonTwoSided_map_equiv`,
  `Submodule.colonTwoSided_comap_mkQ`, `Submodule.colonTwoSided_map_mkQ`,
  `Submodule.colonTwoSided_bot_quotient`, `TwoSidedIdeal.asIdeal_colonTwoSided`:
  two-sided residual/annihilator ideal $(N :_R M)$ of a submodule over a ring.
- `Submodule.IsNoncommPrime`, `Submodule.isNoncommPrime_def`, `Submodule.isNoncommPrime_iff`,
  `Submodule.isNoncommPrime_iff_colonTwoSided`, `Submodule.IsNoncommPrime.ne_top`,
  `Submodule.IsNoncommPrime.mem_or_mem`, `Submodule.IsNoncommPrime.mem_colonTwoSided_or_mem`,
  `Submodule.IsNoncommPrime.mem_of_forall_mul_smul_mem`,
  `Submodule.IsNoncommPrime.mem_colonTwoSided_of_forall_mul_smul_mem`,
  `Submodule.IsNoncommPrime.isPrime_colonTwoSided`, `Submodule.not_isNoncommPrime_top`,
  `Submodule.not_exists_isNoncommPrime_of_subsingleton`,
  `Submodule.isNoncommPrime_comap_iff_of_surjective`, `Submodule.isNoncommPrime_comap_equiv_iff`,
  `Submodule.isNoncommPrime_map_equiv_iff`, `Submodule.isNoncommPrime_comap_mkQ_iff`,
  `Submodule.isNoncommPrime_map_mkQ_iff`, `Submodule.isNoncommPrime_bot_quotient_iff`,
  `Submodule.isNoncommPrime_op_iff`, `Submodule.isNoncommPrime_iff_isPrime`:
  noncommutative prime submodules, associated prime two-sided ideal, functoriality, right-module
  form, and commutative compatibility.
- `Ideal.isNoncommPrime_iff_forall_mul_mul_mem`,
  `Submodule.isNoncommPrime_rightIdeal_iff_forall_mul_mul_mem`, `TwoSidedIdeal.asRightIdeal`,
  `TwoSidedIdeal.asRightIdeal_def`, `TwoSidedIdeal.mem_asRightIdeal`,
  `TwoSidedIdeal.isPrime_iff_asIdeal_isNoncommPrime`,
  `TwoSidedIdeal.isPrime_iff_asRightIdeal_isNoncommPrime`:
  one-sided prime left and right ideals and bridges to `TwoSidedIdeal.IsPrime`.
- `IsPrimeModule`, `isPrimeModule_iff_isNoncommPrime_bot`, `isPrimeModule_iff`,
  `isPrimeModule_op_iff`, `IsPrimeModule.nontrivial`,
  `IsPrimeModule.isPrime_colonTwoSided_bot`, `Submodule.isNoncommPrime_iff_isPrimeModule_quotient`,
  `isPrimeRing_iff_isPrimeModule_self`, `isPrimeRing_iff_isPrimeModule_op_self`:
  prime left and right modules, quotient characterization, and prime ring equivalence.
- `isPrimeModule_matrix_rat`, `Submodule.firstRowRightIdealMatrixRat`,
  `Submodule.mem_firstRowRightIdealMatrixRat_iff`,
  `Submodule.isNoncommPrime_firstRowRightIdeal_matrix_rat`,
  `Submodule.not_mul_mem_left_firstRowRightIdeal_matrix_rat`, `not_isPrimeModule_zmod_four`:
  concrete noncommutative witnesses over `Matrix (Fin 2) (Fin 2) ℚ` and negative witness `ZMod 4`.

## References

* Mete Burak Calci, Sait Halicioglu, Abdullah Harmanci, Burcu Ungor, *Prime Structures in a
  Morita Context*, arXiv:1812.02920 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### 1. Two-sided annihilator/colon ideal of a submodule -/

namespace Submodule

section ColonTwoSided

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The two-sided colon (residual/annihilator) ideal
$(N :_R M) = \{r \in R \mid r \cdot M \subseteq N\}$ of a submodule $N \le M$ over an associative
unital ring $R$. -/
def colonTwoSided (N : Submodule R M) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r : R | ∀ x : M, r • x ∈ N}
    (fun _ ↦ by simp)
    (fun {r s} hr hs x ↦ by
      rw [add_smul]
      exact N.add_mem (hr x) (hs x))
    (fun {r} hr x ↦ by
      rw [neg_smul]
      exact N.neg_mem (hr x))
    (fun {a r} hr x ↦ by
      rw [mul_smul]
      exact N.smul_mem a (hr x))
    (fun {r a} hr x ↦ by
      rw [mul_smul]
      exact hr (a • x))

/-- Definitional unfolding of `Submodule.colonTwoSided`. -/
theorem colonTwoSided_def (N : Submodule R M) :
    N.colonTwoSided =
      TwoSidedIdeal.mk' {r : R | ∀ x : M, r • x ∈ N}
        (fun _ ↦ by simp)
        (fun {r s} hr hs x ↦ by
          rw [add_smul]
          exact N.add_mem (hr x) (hs x))
        (fun {r} hr x ↦ by
          rw [neg_smul]
          exact N.neg_mem (hr x))
        (fun {a r} hr x ↦ by
          rw [mul_smul]
          exact N.smul_mem a (hr x))
        (fun {r a} hr x ↦ by
          rw [mul_smul]
          exact hr (a • x)) :=
  rfl

/-- An element $r \in R$ belongs to `N.colonTwoSided` if and only if $r \cdot x \in N$ for every
$x \in M$. -/
@[simp, grind =]
theorem mem_colonTwoSided_iff {N : Submodule R M} {r : R} :
    r ∈ N.colonTwoSided ↔ ∀ x : M, r • x ∈ N :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ r

/-- Viewing `N.colonTwoSided` as a left ideal recovers `N.colon Set.univ`. -/
theorem asIdeal_colonTwoSided (N : Submodule R M) :
    N.colonTwoSided.asIdeal = N.colon Set.univ := by
  ext r
  rw [TwoSidedIdeal.mem_asIdeal, mem_colonTwoSided_iff, mem_colon_univ_iff]

/-- The two-sided colon ideal `N.colonTwoSided` equals `⊤` if and only if `N = ⊤`. -/
theorem colonTwoSided_eq_top_iff {N : Submodule R M} :
    N.colonTwoSided = ⊤ ↔ N = ⊤ := by
  rw [← TwoSidedIdeal.asIdeal_injective.eq_iff, asIdeal_colonTwoSided, TwoSidedIdeal.top_asIdeal,
    colon_univ_eq_top_iff]

/-- The two-sided colon ideal `N.colonTwoSided` is proper if and only if `N` is proper. -/
theorem colonTwoSided_ne_top_iff {N : Submodule R M} :
    N.colonTwoSided ≠ ⊤ ↔ N ≠ ⊤ :=
  colonTwoSided_eq_top_iff.not

/-- Pulling back a submodule along a surjective $R$-linear map preserves `colonTwoSided`. -/
theorem colonTwoSided_comap_of_surjective {M' : Type*} [AddCommGroup M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) (P : Submodule R M') :
    (P.comap f).colonTwoSided = P.colonTwoSided :=
  TwoSidedIdeal.asIdeal_injective <| by
    rw [asIdeal_colonTwoSided, asIdeal_colonTwoSided, colon_univ_comap_of_surjective hf P]

/-- Pulling back a submodule along an $R$-linear equivalence preserves `colonTwoSided`. -/
@[simp]
theorem colonTwoSided_comap_equiv {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') (N' : Submodule R M') :
    (N'.comap e.toLinearMap).colonTwoSided = N'.colonTwoSided :=
  colonTwoSided_comap_of_surjective e.surjective N'

/-- Pushing forward a submodule along an $R$-linear equivalence preserves `colonTwoSided`. -/
@[simp]
theorem colonTwoSided_map_equiv {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') (N : Submodule R M) :
    (N.map e.toLinearMap).colonTwoSided = N.colonTwoSided := by
  rw [← colonTwoSided_comap_equiv e (N.map e.toLinearMap), comap_map_eq_of_injective e.injective]

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves `colonTwoSided`. -/
@[simp]
theorem colonTwoSided_comap_mkQ (N : Submodule R M) (P : Submodule R (M ⧸ N)) :
    (P.comap N.mkQ).colonTwoSided = P.colonTwoSided :=
  colonTwoSided_comap_of_surjective (mkQ_surjective N) P

/-- For submodules $N \le K \le M$, the two-sided colon ideal of $K / N$ in $M / N$ equals
`K.colonTwoSided`. -/
theorem colonTwoSided_map_mkQ {N K : Submodule R M} (hNK : N ≤ K) :
    (K.map N.mkQ).colonTwoSided = K.colonTwoSided := by
  rw [← colonTwoSided_comap_mkQ N (K.map N.mkQ), comap_map_mkQ, sup_eq_right.mpr hNK]

/-- The two-sided colon ideal of `⊥` in the quotient $M / N$ equals `N.colonTwoSided`. -/
@[simp]
theorem colonTwoSided_bot_quotient (N : Submodule R M) :
    (⊥ : Submodule R (M ⧸ N)).colonTwoSided = N.colonTwoSided := by
  rw [← mkQ_map_self N, colonTwoSided_map_mkQ le_rfl]

end ColonTwoSided

end Submodule

namespace TwoSidedIdeal

/-- For a two-sided ideal `I` of a unital ring `R`, the two-sided colon ideal of `I.asIdeal` viewed
as a left `R`-submodule of `R` is `I` itself. -/
@[simp]
theorem asIdeal_colonTwoSided {R : Type*} [Ring R] (I : TwoSidedIdeal R) :
    I.asIdeal.colonTwoSided = I := by
  ext r
  rw [Submodule.mem_colonTwoSided_iff]
  exact ⟨fun h ↦ by simpa using (mem_asIdeal.mp (h 1)),
    fun hr x ↦ mem_asIdeal.mpr (I.mul_mem_right r x hr)⟩

end TwoSidedIdeal

/-! ### 2. Noncommutative prime submodules -/

namespace Submodule

section NoncommPrime

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A submodule $N$ of a left $R$-module $M$ over an associative unital ring $R$ is *prime*
(in the noncommutative sense) if $N \neq \top$ and whenever $(r a) \cdot m \in N$ for all $a \in R$,
either $r \cdot M \subseteq N$ or $m \in N$. -/
protected def IsNoncommPrime (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ a : R, (r * a) • m ∈ N) → (∀ x : M, r • x ∈ N) ∨ m ∈ N

/-- Definitional unfolding of `Submodule.IsNoncommPrime`. -/
theorem isNoncommPrime_def {N : Submodule R M} :
    N.IsNoncommPrime =
      (N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ a : R, (r * a) • m ∈ N) → (∀ x : M, r • x ∈ N) ∨ m ∈ N) :=
  rfl

/-- Characterization of `Submodule.IsNoncommPrime` in terms of properness and sandwich
absorption. -/
theorem isNoncommPrime_iff {N : Submodule R M} :
    N.IsNoncommPrime ↔
      N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ a : R, (r * a) • m ∈ N) → (∀ x : M, r • x ∈ N) ∨ m ∈ N :=
  Iff.rfl

/-- Characterization of `Submodule.IsNoncommPrime` phrased using `N.colonTwoSided`. -/
theorem isNoncommPrime_iff_colonTwoSided {N : Submodule R M} :
    N.IsNoncommPrime ↔
      N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ a : R, (r * a) • m ∈ N) → r ∈ N.colonTwoSided ∨ m ∈ N := by
  simp only [isNoncommPrime_iff, mem_colonTwoSided_iff]

/-- A noncommutative prime submodule is proper. -/
theorem IsNoncommPrime.ne_top {N : Submodule R M} (hN : N.IsNoncommPrime) : N ≠ ⊤ :=
  hN.1

/-- Sandwich elimination for a noncommutative prime submodule: if `(r * a) • m ∈ N` for all `a : R`,
then either `∀ x : M, r • x ∈ N` or `m ∈ N`. -/
theorem IsNoncommPrime.mem_or_mem {N : Submodule R M} (hN : N.IsNoncommPrime) {r : R} {m : M}
    (h : ∀ a : R, (r * a) • m ∈ N) : (∀ x : M, r • x ∈ N) ∨ m ∈ N :=
  hN.2 h

/-- Sandwich elimination phrased with `N.colonTwoSided`: if `(r * a) • m ∈ N` for all `a : R`, then
either `r ∈ N.colonTwoSided` or `m ∈ N`. -/
theorem IsNoncommPrime.mem_colonTwoSided_or_mem {N : Submodule R M} (hN : N.IsNoncommPrime)
    {r : R} {m : M} (h : ∀ a : R, (r * a) • m ∈ N) : r ∈ N.colonTwoSided ∨ m ∈ N :=
  (isNoncommPrime_iff_colonTwoSided.mp hN).2 h

/-- If `(r * a) • m ∈ N` for all `a : R` and `r ∉ N.colonTwoSided`, then `m ∈ N`. -/
theorem IsNoncommPrime.mem_of_forall_mul_smul_mem {N : Submodule R M} (hN : N.IsNoncommPrime)
    {r : R} {m : M} (h : ∀ a : R, (r * a) • m ∈ N) (hr : r ∉ N.colonTwoSided) : m ∈ N :=
  (hN.mem_colonTwoSided_or_mem h).resolve_left hr

/-- If `(r * a) • m ∈ N` for all `a : R` and `m ∉ N`, then `r ∈ N.colonTwoSided`. -/
theorem IsNoncommPrime.mem_colonTwoSided_of_forall_mul_smul_mem {N : Submodule R M}
    (hN : N.IsNoncommPrime) {r : R} {m : M} (h : ∀ a : R, (r * a) • m ∈ N) (hm : m ∉ N) :
    r ∈ N.colonTwoSided :=
  (hN.mem_colonTwoSided_or_mem h).resolve_right hm

/-- **Annihilator primality theorem**: if `N` is a noncommutative prime submodule of `M`, then its
two-sided colon ideal `N.colonTwoSided` is a prime two-sided ideal of `R`. -/
theorem IsNoncommPrime.isPrime_colonTwoSided {N : Submodule R M} (hN : N.IsNoncommPrime) :
    N.colonTwoSided.IsPrime := by
  rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
  refine ⟨colonTwoSided_ne_top_iff.mpr hN.ne_top,
    fun r s hrs ↦ or_iff_not_imp_right.mpr fun hs ↦ ?_⟩
  rw [mem_colonTwoSided_iff, not_forall] at hs
  obtain ⟨x, hsx⟩ := hs
  refine hN.mem_colonTwoSided_of_forall_mul_smul_mem (m := s • x) (fun a ↦ ?_) hsx
  rw [← mul_smul]
  exact mem_colonTwoSided_iff.mp (hrs a) x

/-- The improper submodule `⊤` is never noncommutative prime. -/
@[simp]
theorem not_isNoncommPrime_top : ¬ (⊤ : Submodule R M).IsNoncommPrime :=
  fun h ↦ h.ne_top rfl

/-- A subsingleton module admits no noncommutative prime submodules. -/
theorem not_exists_isNoncommPrime_of_subsingleton [Subsingleton M] :
    ¬ ∃ N : Submodule R M, N.IsNoncommPrime := by
  rintro ⟨N, hN⟩
  refine hN.ne_top (eq_top_iff'.mpr fun x ↦ ?_)
  rw [Subsingleton.elim x 0]
  exact N.zero_mem

/-- Pulling back a submodule along a surjective $R$-linear map preserves and reflects
noncommutative primality. -/
theorem isNoncommPrime_comap_iff_of_surjective {M' : Type*} [AddCommGroup M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) {P : Submodule R M'} :
    (P.comap f).IsNoncommPrime ↔ P.IsNoncommPrime := by
  rw [isNoncommPrime_iff_colonTwoSided, isNoncommPrime_iff_colonTwoSided,
    colonTwoSided_comap_of_surjective hf P]
  refine and_congr ?_ ⟨fun h r y hry ↦ ?_, fun h r x hrx ↦ ?_⟩
  · exact (comap_injective_of_surjective hf).ne_iff' (comap_top f)
  · obtain ⟨x, rfl⟩ := hf y
    exact h fun a ↦ by simpa only [mem_comap, map_smul] using hry a
  · exact h fun a ↦ by simpa only [mem_comap, map_smul] using hrx a

/-- Pulling back a submodule along an $R$-linear equivalence preserves and reflects noncommutative
primality. -/
@[simp, grind =]
theorem isNoncommPrime_comap_equiv_iff {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') {P' : Submodule R M'} :
    (P'.comap e.toLinearMap).IsNoncommPrime ↔ P'.IsNoncommPrime :=
  isNoncommPrime_comap_iff_of_surjective e.surjective

/-- Pushing forward a submodule along an $R$-linear equivalence preserves and reflects
noncommutative primality. -/
@[simp, grind =]
theorem isNoncommPrime_map_equiv_iff {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') {P : Submodule R M} :
    (P.map e.toLinearMap).IsNoncommPrime ↔ P.IsNoncommPrime := by
  rw [← isNoncommPrime_comap_equiv_iff e, comap_map_eq_of_injective e.injective]

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects noncommutative
primality. -/
@[simp, grind =]
theorem isNoncommPrime_comap_mkQ_iff {N : Submodule R M} {P : Submodule R (M ⧸ N)} :
    (P.comap N.mkQ).IsNoncommPrime ↔ P.IsNoncommPrime :=
  isNoncommPrime_comap_iff_of_surjective (mkQ_surjective N)

/-- For submodules $N \le K \le M$, the image $K / N$ in $M / N$ is noncommutative prime if and
only if $K$ is noncommutative prime in $M$. -/
theorem isNoncommPrime_map_mkQ_iff {N K : Submodule R M} (hNK : N ≤ K) :
    (K.map N.mkQ).IsNoncommPrime ↔ K.IsNoncommPrime := by
  rw [← isNoncommPrime_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNK]

/-- The zero submodule of the quotient $M / N$ is noncommutative prime if and only if $N$ is
noncommutative prime in $M$. -/
theorem isNoncommPrime_bot_quotient_iff {N : Submodule R M} :
    (⊥ : Submodule R (M ⧸ N)).IsNoncommPrime ↔ N.IsNoncommPrime := by
  rw [← mkQ_map_self N, isNoncommPrime_map_mkQ_iff le_rfl]

end NoncommPrime

section RightModuleForm

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Explicit right-module formulation of `Submodule.IsNoncommPrime` for a right `R`-module
(`Module Rᵐᵒᵖ M`): `N` is prime iff `N ≠ ⊤` and whenever `op (a * r) • m ∈ N` for all `a : R`
(i.e. `m · a · r ∈ N`), either `op r • x ∈ N` for all `x : M` (i.e. `M · r ⊆ N`) or `m ∈ N`. -/
theorem isNoncommPrime_op_iff {N : Submodule Rᵐᵒᵖ M} :
    N.IsNoncommPrime ↔
      N ≠ ⊤ ∧ ∀ ⦃m : M⦄ ⦃r : R⦄,
        (∀ a : R, MulOpposite.op (a * r) • m ∈ N) →
          (∀ x : M, MulOpposite.op r • x ∈ N) ∨ m ∈ N := by
  rw [isNoncommPrime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m r hm ↦ ?_, fun h r m hm ↦ ?_⟩
  · refine h (r := MulOpposite.op r) (m := m) fun a ↦ ?_
    have heq : MulOpposite.op r * a = MulOpposite.op (a.unop * r) := by
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
    rw [heq]
    exact hm a.unop
  · obtain ⟨r', rfl⟩ := MulOpposite.op_surjective r
    refine h (m := m) (r := r') fun a ↦ ?_
    have heq : MulOpposite.op (a * r') = MulOpposite.op r' * MulOpposite.op a :=
      MulOpposite.op_mul a r'
    rw [heq]
    exact hm (MulOpposite.op a)

end RightModuleForm

section CommCompatibility

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, `Submodule.IsNoncommPrime` coincides with the commutative prime
submodule predicate `Submodule.IsPrime`. -/
theorem isNoncommPrime_iff_isPrime (N : Submodule R M) :
    N.IsNoncommPrime ↔ N.IsPrime := by
  rw [isNoncommPrime_iff, isPrime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h r m hrm ↦ ?_, fun h r m hram ↦ ?_⟩
  · have hall : ∀ a : R, (r * a) • m ∈ N := fun a ↦ by
      rw [mul_comm, mul_smul]
      exact N.smul_mem a hrm
    rcases h hall with hr | hm
    · exact Or.inr (mem_colon_univ_iff.mpr hr)
    · exact Or.inl hm
  · have hrm : r • m ∈ N := by simpa using hram 1
    rcases h hrm with hm | hr
    · exact Or.inr hm
    · exact Or.inl (mem_colon_univ_iff.mp hr)

end CommCompatibility

end Submodule

/-! ### 3. One-sided prime ideals (left and right ideals) -/

section OneSidedPrimeIdeals

variable {R : Type*} [Ring R]

/-- A left ideal `L : Ideal R` is a noncommutative prime left `R`-submodule of `R` if and only if
`L ≠ ⊤` and `(∀ r : R, a * r * b ∈ L) → a ∈ L ∨ b ∈ L` for all `a, b : R`. -/
theorem Ideal.isNoncommPrime_iff_forall_mul_mul_mem (L : Ideal R) :
    L.IsNoncommPrime ↔ L ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ L) → a ∈ L ∨ b ∈ L := by
  rw [Submodule.isNoncommPrime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ ?_, fun h r m hrm ↦ ?_⟩
  · have h' : (∀ x : R, a • x ∈ L) ∨ b ∈ L :=
      h (r := a) (m := b) fun c ↦ by simpa [smul_eq_mul] using hab c
    exact h'.imp (fun ha ↦ by simpa [smul_eq_mul] using ha 1) id
  · by_cases hm : m ∈ L
    · exact Or.inr hm
    · left
      intro x
      rw [smul_eq_mul]
      have hrx : ∀ c : R, (r * x) * c * m ∈ L := fun c ↦ by
        rw [mul_assoc r x c]
        simpa [smul_eq_mul] using hrm (x * c)
      exact (h (r * x) m hrx).resolve_right hm

/-- A right ideal `U : Submodule Rᵐᵒᵖ R` is a noncommutative prime right `R`-submodule of `R`
if and only if `U ≠ ⊤` and `(∀ r : R, a * r * b ∈ U) → a ∈ U ∨ b ∈ U` for all `a, b : R`. -/
theorem Submodule.isNoncommPrime_rightIdeal_iff_forall_mul_mul_mem (U : Submodule Rᵐᵒᵖ R) :
    U.IsNoncommPrime ↔ U ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ U) → a ∈ U ∨ b ∈ U := by
  rw [Submodule.isNoncommPrime_op_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ ?_, fun h m r hmr ↦ ?_⟩
  · have h' : (∀ x : R, MulOpposite.op b • x ∈ U) ∨ a ∈ U :=
      h (m := a) (r := b) fun c ↦ by
        simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc] using hab c
    exact h'.symm.imp id fun hb ↦ by
      simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] using hb 1
  · by_cases hm : m ∈ U
    · exact Or.inr hm
    · left
      intro x
      rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      have hxr : ∀ c : R, m * c * (x * r) ∈ U := fun c ↦ by
        have := hmr (c * x)
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
        simpa only [mul_assoc] using this
      exact (h m (x * r) hxr).resolve_left hm

end OneSidedPrimeIdeals

namespace TwoSidedIdeal

section AsRightIdeal

variable {R : Type*} [Ring R]

/-- View a two-sided ideal `I` of a unital ring `R` as a right ideal (`Submodule Rᵐᵒᵖ R`). -/
def asRightIdeal (I : TwoSidedIdeal R) : Submodule Rᵐᵒᵖ R where
  carrier := I
  add_mem' := I.add_mem
  zero_mem' := I.zero_mem
  smul_mem' r x hx := by
    rw [MulOpposite.smul_eq_mul_unop]
    exact I.mul_mem_right x r.unop hx

/-- Definitional unfolding of `TwoSidedIdeal.asRightIdeal`. -/
theorem asRightIdeal_def (I : TwoSidedIdeal R) :
    I.asRightIdeal =
      { carrier := I
        add_mem' := I.add_mem
        zero_mem' := I.zero_mem
        smul_mem' := fun r x hx ↦ by
          rw [MulOpposite.smul_eq_mul_unop]
          exact I.mul_mem_right x r.unop hx } :=
  rfl

/-- Membership in `I.asRightIdeal` coincides with membership in `I`. -/
@[simp, grind =]
theorem mem_asRightIdeal {I : TwoSidedIdeal R} {x : R} :
    x ∈ I.asRightIdeal ↔ x ∈ I :=
  Iff.rfl

/-- A two-sided ideal `P` is prime (`TwoSidedIdeal.IsPrime`) if and only if its underlying left
ideal `P.asIdeal` is a noncommutative prime submodule of `R`. -/
theorem isPrime_iff_asIdeal_isNoncommPrime (P : TwoSidedIdeal R) :
    P.IsPrime ↔ P.asIdeal.IsNoncommPrime := by
  rw [isPrime_iff_forall_mul_mul_mem, Ideal.isNoncommPrime_iff_forall_mul_mul_mem,
    ← top_asIdeal, asIdeal_injective.ne_iff]
  simp only [mem_asIdeal]

/-- A two-sided ideal `P` is prime (`TwoSidedIdeal.IsPrime`) if and only if its underlying right
ideal `P.asRightIdeal` is a noncommutative prime right `R`-submodule of `R`. -/
theorem isPrime_iff_asRightIdeal_isNoncommPrime (P : TwoSidedIdeal R) :
    P.IsPrime ↔ P.asRightIdeal.IsNoncommPrime := by
  rw [isPrime_iff_forall_mul_mul_mem,
    Submodule.isNoncommPrime_rightIdeal_iff_forall_mul_mul_mem]
  have htop : P ≠ ⊤ ↔ P.asRightIdeal ≠ ⊤ := not_congr
    ⟨fun h ↦ by ext x; simp [h],
     fun h ↦ by
       ext x
       have hx : x ∈ P.asRightIdeal := h ▸ Submodule.mem_top
       simpa using hx⟩
  rw [htop]
  simp only [mem_asRightIdeal]

end AsRightIdeal

end TwoSidedIdeal

/-! ### 4. Prime modules -/

section PrimeModule

/-- A left `R`-module `M` over an associative unital ring `R` is a *prime module* if its zero
submodule `(⊥ : Submodule R M)` is a noncommutative prime submodule (equivalently `M` is nontrivial
and whenever `(r * a) • m = 0` for all `a : R`, either `r` annihilates all of `M` or `m = 0`). -/
class IsPrimeModule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop where
  /-- The zero submodule of a prime module is noncommutative prime. -/
  isNoncommPrime_bot : (⊥ : Submodule R M).IsNoncommPrime

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Equivalence between `IsPrimeModule R M` and noncommutative primality of `⊥ ≤ M`. -/
@[grind =]
theorem isPrimeModule_iff_isNoncommPrime_bot :
    IsPrimeModule R M ↔ (⊥ : Submodule R M).IsNoncommPrime :=
  ⟨fun h ↦ h.isNoncommPrime_bot, fun h ↦ ⟨h⟩⟩

/-- Elementwise characterization of prime left `R`-modules: `IsPrimeModule R M` holds iff `M` is
nontrivial and `(∀ a : R, (r * a) • m = 0) → (∀ x : M, r • x = 0) ∨ m = 0`. -/
theorem isPrimeModule_iff :
    IsPrimeModule R M ↔
      Nontrivial M ∧ ∀ ⦃r : R⦄ ⦃m : M⦄, (∀ a : R, (r * a) • m = 0) →
        (∀ x : M, r • x = 0) ∨ m = 0 := by
  rw [isPrimeModule_iff_isNoncommPrime_bot, Submodule.isNoncommPrime_iff]
  have hnt : (⊥ : Submodule R M) ≠ ⊤ ↔ Nontrivial M := by
    rw [← not_subsingleton_iff_nontrivial]
    exact not_congr
      ⟨fun h ↦ ⟨fun x y ↦ by
        have hx : x = 0 := (Submodule.mem_bot R).mp (h.symm ▸ Submodule.mem_top)
        have hy : y = 0 := (Submodule.mem_bot R).mp (h.symm ▸ Submodule.mem_top)
        rw [hx, hy]⟩,
       fun h ↦ eq_top_iff.mpr fun x _ ↦ (Submodule.mem_bot R).mpr (h.elim x 0)⟩
  simp only [hnt, Submodule.mem_bot]

/-- Elementwise characterization of prime right `R`-modules (`Module Rᵐᵒᵖ M'`):
`IsPrimeModule Rᵐᵒᵖ M'` holds iff `M'` is nontrivial and
`(∀ a : R, op (a * r) • m = 0) → (∀ x : M', op r • x = 0) ∨ m = 0`. -/
theorem isPrimeModule_op_iff {M' : Type*} [AddCommGroup M'] [Module Rᵐᵒᵖ M'] :
    IsPrimeModule Rᵐᵒᵖ M' ↔
      Nontrivial M' ∧ ∀ ⦃m : M'⦄ ⦃r : R⦄, (∀ a : R, MulOpposite.op (a * r) • m = 0) →
        (∀ x : M', MulOpposite.op r • x = 0) ∨ m = 0 := by
  rw [isPrimeModule_iff_isNoncommPrime_bot, Submodule.isNoncommPrime_op_iff]
  have hnt : (⊥ : Submodule Rᵐᵒᵖ M') ≠ ⊤ ↔ Nontrivial M' := by
    rw [← not_subsingleton_iff_nontrivial]
    exact not_congr
      ⟨fun h ↦ ⟨fun x y ↦ by
        have hx : x = 0 := (Submodule.mem_bot Rᵐᵒᵖ).mp (h.symm ▸ Submodule.mem_top)
        have hy : y = 0 := (Submodule.mem_bot Rᵐᵒᵖ).mp (h.symm ▸ Submodule.mem_top)
        rw [hx, hy]⟩,
       fun h ↦ eq_top_iff.mpr fun x _ ↦ (Submodule.mem_bot Rᵐᵒᵖ).mpr (h.elim x 0)⟩
  simp only [hnt, Submodule.mem_bot]

variable (R M) in
/-- Every prime module is nontrivial (analogous to `IsSimpleModule.nontrivial`; kept as a theorem
rather than a global `Nontrivial M` instance because the scalar ring `R` is not determined
by `M`). -/
theorem IsPrimeModule.nontrivial [h : IsPrimeModule R M] : Nontrivial M :=
  (isPrimeModule_iff.mp h).1

variable (R M) in
/-- The annihilator `(⊥ : Submodule R M).colonTwoSided` of a prime `R`-module `M` is a prime
two-sided ideal of `R`. -/
theorem IsPrimeModule.isPrime_colonTwoSided_bot [h : IsPrimeModule R M] :
    (⊥ : Submodule R M).colonTwoSided.IsPrime :=
  h.isNoncommPrime_bot.isPrime_colonTwoSided

/-- A submodule `N ≤ M` is noncommutative prime if and only if the quotient module `M ⧸ N` is a
prime `R`-module. -/
theorem Submodule.isNoncommPrime_iff_isPrimeModule_quotient (N : Submodule R M) :
    N.IsNoncommPrime ↔ IsPrimeModule R (M ⧸ N) := by
  rw [isPrimeModule_iff_isNoncommPrime_bot, Submodule.isNoncommPrime_bot_quotient_iff]

/-- A unital ring `R` is a prime ring if and only if `R` is a prime left `R`-module. -/
theorem isPrimeRing_iff_isPrimeModule_self :
    IsPrimeRing R ↔ IsPrimeModule R R := by
  rw [isPrimeRing_iff_isPrime_bot, TwoSidedIdeal.isPrime_iff_asIdeal_isNoncommPrime,
    TwoSidedIdeal.bot_asIdeal, isPrimeModule_iff_isNoncommPrime_bot]

/-- A unital ring `R` is a prime ring if and only if `R` is a prime right `R`-module
(`IsPrimeModule Rᵐᵒᵖ R`). -/
theorem isPrimeRing_iff_isPrimeModule_op_self :
    IsPrimeRing R ↔ IsPrimeModule Rᵐᵒᵖ R := by
  rw [isPrimeRing_iff_isPrime_bot, TwoSidedIdeal.isPrime_iff_asRightIdeal_isNoncommPrime,
    isPrimeModule_iff_isNoncommPrime_bot]
  have hbot : (⊥ : TwoSidedIdeal R).asRightIdeal = (⊥ : Submodule Rᵐᵒᵖ R) := by
    ext x
    simp [TwoSidedIdeal.mem_asRightIdeal]
  rw [hbot]

end PrimeModule

/-! ### 5. Concrete noncommutative and separating witnesses -/

section Witnesses

/-- Concrete noncommutative prime module witness: `Fin 2 → ℚ` is a prime left module over the
noncommutative matrix ring `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem isPrimeModule_matrix_rat :
    IsPrimeModule (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) := by
  rw [isPrimeModule_iff]
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congr_fun h 0⟩, fun {A} {v} hAv ↦ ?_⟩
  by_cases hv : v = 0
  · exact Or.inr hv
  · left
    intro w
    have hvne : ∃ j : Fin 2, v j ≠ 0 := by
      by_contra! h0
      exact hv (funext h0)
    obtain ⟨j₀, hj₀⟩ := hvne
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if j = j₀ then w i / v j₀ else 0
    have hBv : B • v = w := by
      ext i
      simp only [Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact div_mul_cancel₀ (w i) hj₀
    have h0 := hAv B
    rwa [mul_smul, hBv] at h0

/-- The proper right ideal of `Matrix (Fin 2) (Fin 2) ℚ` consisting of matrices whose second row
vanishes: `{A : Matrix (Fin 2) (Fin 2) ℚ | A 1 0 = 0 ∧ A 1 1 = 0}`. -/
def Submodule.firstRowRightIdealMatrixRat :
    Submodule (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {A | A 1 0 = 0 ∧ A 1 1 = 0}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.add_apply, hA.1, hA.2, hB.1, hB.2, add_zero, and_self]
  zero_mem' := by simp
  smul_mem' B A hA := by
    simp only [Set.mem_ofPred_eq, MulOpposite.smul_eq_mul_unop, Matrix.mul_apply, Fin.sum_univ_two,
      hA.1, hA.2, zero_mul, add_zero, and_self]

/-- Membership characterization for `Submodule.firstRowRightIdealMatrixRat`. -/
@[simp, grind =]
theorem Submodule.mem_firstRowRightIdealMatrixRat_iff {A : Matrix (Fin 2) (Fin 2) ℚ} :
    A ∈ Submodule.firstRowRightIdealMatrixRat ↔ A 1 0 = 0 ∧ A 1 1 = 0 :=
  Iff.rfl

/-- Concrete noncommutative one-sided prime ideal witness: the first-row right ideal
`{A | A 1 0 = 0 ∧ A 1 1 = 0}` is a noncommutative prime right ideal of
`Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem Submodule.isNoncommPrime_firstRowRightIdeal_matrix_rat :
    Submodule.firstRowRightIdealMatrixRat.IsNoncommPrime := by
  rw [Submodule.isNoncommPrime_rightIdeal_iff_forall_mul_mul_mem]
  refine ⟨fun htop ↦ ?_, fun A B hAB ↦ ?_⟩
  · have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ Submodule.firstRowRightIdealMatrixRat :=
      htop ▸ Submodule.mem_top
    have h11 : (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := h1.2
    norm_num at h11
  · by_cases hA : A ∈ Submodule.firstRowRightIdealMatrixRat
    · exact Or.inl hA
    · right
      rw [Submodule.mem_firstRowRightIdealMatrixRat_iff] at hA ⊢
      have hAne : ∃ k : Fin 2, A 1 k ≠ 0 := by
        by_contra! h0
        exact hA ⟨h0 0, h0 1⟩
      obtain ⟨k₀, hk₀⟩ := hAne
      constructor
      · have h0 := (hAB (Matrix.single k₀ 1 1)).1
        have h1 : A 1 k₀ * B 1 0 = 0 := by
          fin_cases k₀ <;>
            simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] using h0
        exact (mul_eq_zero.mp h1).resolve_left hk₀
      · have h0 := (hAB (Matrix.single k₀ 1 1)).2
        have h1 : A 1 k₀ * B 1 1 = 0 := by
          fin_cases k₀ <;>
            simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] using h0
        exact (mul_eq_zero.mp h1).resolve_left hk₀

/-- Separation witness showing that `Submodule.firstRowRightIdealMatrixRat` is strictly a
one-sided right ideal, not closed under left multiplication in `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem Submodule.not_mul_mem_left_firstRowRightIdeal_matrix_rat :
    ∃ (L A : Matrix (Fin 2) (Fin 2) ℚ),
      A ∈ Submodule.firstRowRightIdealMatrixRat ∧
        L * A ∉ Submodule.firstRowRightIdealMatrixRat := by
  refine ⟨Matrix.single 1 0 1, Matrix.single 0 0 1, ?_, ?_⟩
  · simp [Submodule.mem_firstRowRightIdealMatrixRat_iff]
  · intro h
    have h10 : (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) *
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) 1 0 = 0 := h.1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h10

/-- Negative witness: `ZMod 4` is not a prime module over itself (since `2 * a * 2 = 0` for all
`a : ZMod 4`, whereas `2 ≠ 0`). -/
theorem not_isPrimeModule_zmod_four : ¬ IsPrimeModule (ZMod 4) (ZMod 4) := by
  rw [isPrimeModule_iff]
  rintro ⟨_, h⟩
  have h2 : ∀ a : ZMod 4, ((2 : ZMod 4) * a) • (2 : ZMod 4) = 0 := fun a ↦ by
    have : ((2 : ZMod 4) * a) * (2 : ZMod 4) = (2 * 2) * a := by ring
    change ((2 : ZMod 4) * a) * (2 : ZMod 4) = 0
    rw [this]
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h4, zero_mul]
  rcases h (r := (2 : ZMod 4)) (m := (2 : ZMod 4)) h2 with h0 | h0
  · have h21 : (2 : ZMod 4) • (1 : ZMod 4) = 0 := h0 1
    revert h21
    decide
  · revert h0
    decide

end Witnesses
