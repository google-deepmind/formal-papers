module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Ideal.Colon

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Colon Ideals, Prime, Semiprime, and Weakly Primary Submodules

For a module $M$ over a semiring or commutative semiring $R$ and a submodule $N \le M$, the full
module colon ideal $(N :_R M)$ is represented canonically by `N.colon Set.univ` (`Submodule.colon`).
This module develops the structural API of `N.colon Set.univ` across surjective pullbacks, linear
equivalences, binary module products, and quotients, and introduces prime submodules
(`Submodule.IsPrime`), semiprime submodules (`Submodule.IsSemiprime`), and weakly primary
submodules (`Submodule.IsWeaklyPrimary`).

## Main declarations

- `Submodule.mem_colon_univ_iff`, `Submodule.colon_univ_eq_top_iff`,
  `Submodule.colon_univ_ne_top_iff`, `Submodule.bot_colon_univ_eq_bot_of_isTorsionFree`,
  `Submodule.radical_bot_colon_univ_eq_bot_of_isTorsionFree`,
  `Submodule.colon_univ_comap_of_surjective`, `Submodule.colon_univ_map_equiv`,
  `Submodule.colon_univ_comap_equiv`, `Submodule.colon_univ_prod`,
  `Submodule.radical_colon_univ_prod`, `Submodule.colon_univ_comap_mkQ`,
  `Submodule.colon_univ_map_mkQ`, `Submodule.bot_colon_univ_quotient`:
  structural identities for $(N :_R M)$ (`N.colon Set.univ`).
- `Submodule.IsPrime`: predicate that a proper submodule $P < M$ over a commutative semiring $R$
  satisfies $r \cdot x \in P \implies x \in P \vee r \in (P :_R M)$, together with associated
  prime ideal (`Submodule.IsPrime.isPrime_colon_univ`), ideal specialization
  (`Submodule.isPrime_iff_idealIsPrime`), torsion-free zero submodule primality
  (`Submodule.isPrime_bot_of_isTorsionFree`, `Submodule.isPrime_bot_self`), coatom primality
  (`Submodule.IsPrime.of_isCoatom`), pullback/equivalence/quotient transfers, equal-colon
  intersections (`Submodule.IsPrime.inf`), and binary product characterizations
  (`Submodule.isPrime_prod_left_top_iff`, `Submodule.isPrime_prod_top_right_iff`,
  `Submodule.isPrime_prod_self_iff`, `Submodule.IsPrime.prod`).
- `Submodule.IsSemiprime`: predicate that a proper submodule $P < M$ satisfies
  $r^2 \cdot x \in P \implies r \cdot x \in P$, with arbitrary positive-exponent characterization
  (`Submodule.IsSemiprime.smul_mem_of_pow_smul_mem`, `Submodule.isSemiprime_iff_pow_smul_mem`),
  radical colon ideal (`Submodule.IsSemiprime.isRadical_colon_univ`), ideal specialization
  (`Submodule.isSemiprime_iff_ideal`), prime-to-semiprime implication
  (`Submodule.IsPrime.isSemiprime`), unconditional binary intersections
  (`Submodule.IsSemiprime.inf`), and pullback/equivalence/product/quotient transfers.
- `Submodule.IsWeaklyPrimary`: predicate that a proper submodule $N < M$ satisfies
  $0 \neq r \cdot x \in N \implies x \in N \vee r \in \sqrt{(N :_R M)}$, with subsingleton
  non-existence (`Submodule.not_exists_isWeaklyPrimary_of_subsingleton`), zero-submodule
  universal witness (`Submodule.isWeaklyPrimary_bot`), and linear equivalence transfers
  (`Submodule.isWeaklyPrimary_map_equiv_iff`, `Submodule.isWeaklyPrimary_comap_equiv_iff`).
- `Submodule.exists_isPrime_int`, `Submodule.exists_not_isPrime_int`,
  `Submodule.exists_isSemiprime_int`, `Submodule.exists_not_isSemiprime_int`,
  `Submodule.exists_isWeaklyPrimary_int`, `Submodule.exists_not_isWeaklyPrimary_int`:
  non-vacuity and non-tautology witnesses over $\mathbb{Z}$.

## References

* Jaka Cimprič, *Prime and semiprime submodules of $R^n$ and a related Nullstellensatz for
  $M_n(R)$*, arXiv:2102.04786 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Submodule

/-! ### Full-module colon ideals `(N : M) = N.colon Set.univ` -/

section ColonSemiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- An element $r \in R$ belongs to the full-module colon ideal $N.\mathrm{colon}\,\mathrm{univ}$
if and only if $r \cdot x \in N$ for every $x \in M$. -/
@[simp, grind =]
theorem mem_colon_univ_iff {N : Submodule R M} {r : R} :
    r ∈ N.colon Set.univ ↔ ∀ x : M, r • x ∈ N := by
  simp [mem_colon]

/-- The colon ideal $N.\mathrm{colon}\,\mathrm{univ}$ equals the unit ideal $\top$ if and only if
$N = \top$. -/
theorem colon_univ_eq_top_iff {N : Submodule R M} :
    N.colon Set.univ = ⊤ ↔ N = ⊤ := by
  rw [colon_eq_top_iff_subset, Set.univ_subset_iff, coe_eq_univ]

/-- The colon ideal $N.\mathrm{colon}\,\mathrm{univ}$ is proper if and only if $N$ is a proper
submodule of $M$. -/
theorem colon_univ_ne_top_iff {N : Submodule R M} :
    N.colon Set.univ ≠ ⊤ ↔ N ≠ ⊤ :=
  colon_univ_eq_top_iff.not

/-- Pulling back a submodule along a surjective $R$-linear map preserves the full-module colon
ideal. -/
theorem colon_univ_comap_of_surjective {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) (P : Submodule R M') :
    (P.comap f).colon Set.univ = P.colon Set.univ := by
  ext r
  simp only [mem_colon_univ_iff, mem_comap, map_smul]
  exact (hf.forall (p := fun y ↦ r • y ∈ P)).symm

/-- Pulling back a submodule along an $R$-linear equivalence preserves the full-module colon
ideal. -/
@[simp]
theorem colon_univ_comap_equiv {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') (N' : Submodule R M') :
    (N'.comap e.toLinearMap).colon Set.univ = N'.colon Set.univ :=
  colon_univ_comap_of_surjective e.surjective N'

/-- Pushing forward a submodule along an $R$-linear equivalence preserves the full-module colon
ideal. -/
@[simp]
theorem colon_univ_map_equiv {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') (N : Submodule R M) :
    (N.map e.toLinearMap).colon Set.univ = N.colon Set.univ := by
  rw [← colon_univ_comap_equiv e (N.map e.toLinearMap), comap_map_eq_of_injective e.injective]

/-- Over a semiring $R$ satisfying `IsCancelMulZero R` (in particular, any domain), the
full-module colon ideal of $\bot$ in a nontrivial torsion-free $R$-module $M$ is $\bot$. -/
theorem bot_colon_univ_eq_bot_of_isTorsionFree [IsCancelMulZero R] [Nontrivial M]
    [Module.IsTorsionFree R M] :
    (⊥ : Submodule R M).colon Set.univ = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hrm : r • m = 0 := (mem_bot R).mp (mem_colon_univ_iff.mp hr m)
  exact (mem_bot R).mpr ((smul_eq_zero_iff_left hm).mp hrm)

end ColonSemiring

section ColonCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Over a commutative semiring $R$ satisfying `IsCancelMulZero R` (in particular, any commutative
domain), the radical of the full-module colon ideal of $\bot$ in a nontrivial torsion-free
$R$-module $M$ is $\bot$. -/
theorem radical_bot_colon_univ_eq_bot_of_isTorsionFree [IsCancelMulZero R] [Nontrivial M]
    [Module.IsTorsionFree R M] :
    ((⊥ : Submodule R M).colon Set.univ).radical = ⊥ := by
  rw [bot_colon_univ_eq_bot_of_isTorsionFree, Ideal.radical_bot_of_isReduced]

end ColonCommSemiring

section ColonProdSemiring

variable {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]

/-- The full-module colon ideal of a product submodule $N_1 \times N_2 \le M_1 \times M_2$ is the
intersection of the component colon ideals. -/
@[simp]
theorem colon_univ_prod (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) :
    (N₁.prod N₂).colon Set.univ = N₁.colon Set.univ ⊓ N₂.colon Set.univ := by
  rw [LinearMap.prod_eq_inf_comap, inf_colon,
    colon_univ_comap_of_surjective LinearMap.fst_surjective,
    colon_univ_comap_of_surjective LinearMap.snd_surjective]

end ColonProdSemiring

section ColonProdCommSemiring

variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]

/-- Over a commutative semiring, the radical of the colon ideal of a product submodule
$N_1 \times N_2$ equals the intersection of the radicals of the component colon ideals. -/
theorem radical_colon_univ_prod (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) :
    ((N₁.prod N₂).colon Set.univ).radical =
      (N₁.colon Set.univ).radical ⊓ (N₂.colon Set.univ).radical := by
  rw [colon_univ_prod, Ideal.radical_inf]

end ColonProdCommSemiring

section ColonQuotientRing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Pulling back a submodule of a quotient module $M / N$ along the canonical projection
`Submodule.mkQ` preserves the full-module colon ideal. -/
@[simp]
theorem colon_univ_comap_mkQ (N : Submodule R M) (P : Submodule R (M ⧸ N)) :
    (P.comap N.mkQ).colon Set.univ = P.colon Set.univ :=
  colon_univ_comap_of_surjective (mkQ_surjective N) P

/-- For submodules $N \le K \le M$, the full-module colon ideal of $K / N$ in $M / N$ equals the
full-module colon ideal of $K$ in $M$. -/
theorem colon_univ_map_mkQ {N K : Submodule R M} (hNK : N ≤ K) :
    (K.map N.mkQ).colon Set.univ = K.colon Set.univ := by
  rw [← colon_univ_comap_mkQ N (K.map N.mkQ), comap_map_mkQ, sup_eq_right.mpr hNK]

/-- The full-module colon ideal of the zero submodule in the quotient $M / N$ equals the
full-module colon ideal of $N$ in $M$. -/
@[simp]
theorem bot_colon_univ_quotient (N : Submodule R M) :
    (⊥ : Submodule R (M ⧸ N)).colon Set.univ = N.colon Set.univ := by
  rw [← mkQ_map_self N, colon_univ_map_mkQ le_rfl]

end ColonQuotientRing

/-! ### Prime submodules -/

section PrimeCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A submodule $P$ of an $R$-module $M$ over a commutative semiring $R$ is *prime* if $P \neq \top$
and whenever $r \cdot x \in P$ for $r \in R$ and $x \in M$, either $x \in P$ or
$r \in (P :_R M)$. -/
protected def IsPrime (P : Submodule R M) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, r • x ∈ P → x ∈ P ∨ r ∈ P.colon Set.univ

/-- Definitional unfolding of `Submodule.IsPrime`. -/
theorem isPrime_def {P : Submodule R M} :
    P.IsPrime = (P ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, r • x ∈ P → x ∈ P ∨ r ∈ P.colon Set.univ) :=
  rfl

/-- Characterization of `Submodule.IsPrime` in terms of properness and scalar-multiplication
absorption. -/
theorem isPrime_iff {P : Submodule R M} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, r • x ∈ P → x ∈ P ∨ r ∈ P.colon Set.univ :=
  Iff.rfl

/-- A prime submodule is proper. -/
theorem IsPrime.ne_top {P : Submodule R M} (hP : P.IsPrime) : P ≠ ⊤ :=
  hP.1

/-- If $r \cdot x \in P$ for a prime submodule $P$, then $x \in P$ or $r \in (P :_R M)$. -/
theorem IsPrime.mem_or_mem {P : Submodule R M} (hP : P.IsPrime) {r : R} {x : M}
    (h : r • x ∈ P) : x ∈ P ∨ r ∈ P.colon Set.univ :=
  hP.2 h

/-- If $r \cdot x \in P$ for a prime submodule $P$ and $r \notin (P :_R M)$, then $x \in P$. -/
theorem IsPrime.mem_of_smul_mem {P : Submodule R M} (hP : P.IsPrime) {r : R} {x : M}
    (h : r • x ∈ P) (hr : r ∉ P.colon Set.univ) : x ∈ P :=
  (hP.mem_or_mem h).resolve_right hr

/-- If $r \cdot x \in P$ for a prime submodule $P$ and $x \notin P$, then $r \in (P :_R M)$. -/
theorem IsPrime.mem_colon_univ_of_smul_mem {P : Submodule R M} (hP : P.IsPrime) {r : R} {x : M}
    (h : r • x ∈ P) (hx : x ∉ P) : r ∈ P.colon Set.univ :=
  (hP.mem_or_mem h).resolve_left hx

/-- The colon ideal $(P :_R M)$ of a prime submodule $P$ is a proper ideal of $R$. -/
theorem IsPrime.colon_univ_ne_top {P : Submodule R M} (hP : P.IsPrime) :
    P.colon Set.univ ≠ ⊤ :=
  colon_univ_ne_top_iff.mpr hP.ne_top

/-- If $P$ is a prime submodule of $M$, then its colon ideal $(P :_R M)$ is a prime ideal of
$R$. -/
theorem IsPrime.isPrime_colon_univ {P : Submodule R M} (hP : P.IsPrime) :
    (P.colon Set.univ).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨hP.colon_univ_ne_top, fun {a b} hab ↦ or_iff_not_imp_right.mpr fun hb ↦ ?_⟩
  rw [mem_colon_univ_iff, not_forall] at hb
  obtain ⟨x, hbx⟩ := hb
  have habx : a • (b • x) ∈ P := by
    rw [← mul_smul]
    exact mem_colon_univ_iff.mp hab x
  exact hP.mem_colon_univ_of_smul_mem habx hbx

/-- The improper submodule $\top$ is never prime. -/
@[simp]
theorem not_isPrime_top : ¬ (⊤ : Submodule R M).IsPrime :=
  fun h ↦ h.ne_top rfl

/-- A subsingleton module admits no prime submodules. -/
theorem not_exists_isPrime_of_subsingleton [Subsingleton M] :
    ¬ ∃ P : Submodule R M, P.IsPrime := by
  rintro ⟨P, hP⟩
  refine hP.ne_top (eq_top_iff'.mpr fun x ↦ ?_)
  rw [Subsingleton.elim x 0]
  exact P.zero_mem

/-- Over a domain $R$, the zero submodule $\bot$ of a nontrivial torsion-free $R$-module $M$ is
prime. -/
theorem isPrime_bot_of_isTorsionFree [IsDomain R] [Nontrivial M] [Module.IsTorsionFree R M] :
    (⊥ : Submodule R M).IsPrime := by
  refine ⟨?_, fun {r x} hrx ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact fun h ↦ hm ((mem_bot R).mp (h.symm ▸ mem_top))
  · rcases smul_eq_zero.mp ((mem_bot R).mp hrx) with rfl | rfl
    · exact Or.inr (zero_mem _)
    · exact Or.inl (zero_mem _)

/-- Viewing an ideal $I$ of a commutative semiring $R$ as an $R$-submodule of $R$,
`Submodule.IsPrime` coincides with `Ideal.IsPrime`. -/
theorem isPrime_iff_idealIsPrime {I : Ideal R} :
    Submodule.IsPrime (I : Submodule R R) ↔ Ideal.IsPrime I := by
  refine ⟨fun h ↦ colon_univ (I := I) ▸ h.isPrime_colon_univ,
    fun h ↦ ⟨h.ne_top, fun {r x} hrx ↦ ?_⟩⟩
  rw [smul_eq_mul] at hrx
  rw [colon_univ]
  exact (h.mem_or_mem hrx).symm

/-- Pulling back a submodule along a surjective $R$-linear map preserves and reflects primality. -/
theorem isPrime_comap_iff_of_surjective {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) {P : Submodule R M'} :
    (P.comap f).IsPrime ↔ P.IsPrime := by
  rw [isPrime_iff, isPrime_iff, colon_univ_comap_of_surjective hf P]
  refine and_congr ?_ ⟨fun h r y hry ↦ ?_, fun h r x hrx ↦ ?_⟩
  · exact (comap_injective_of_surjective hf).ne_iff' (comap_top f)
  · obtain ⟨x, rfl⟩ := hf y
    exact h (by simpa only [mem_comap, map_smul] using hry)
  · exact h (by simpa only [mem_comap, map_smul] using hrx)

/-- Pulling back a submodule along an $R$-linear equivalence preserves and reflects primality. -/
@[simp, grind =]
theorem isPrime_comap_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {P' : Submodule R M'} :
    (P'.comap e.toLinearMap).IsPrime ↔ P'.IsPrime :=
  isPrime_comap_iff_of_surjective e.surjective

/-- Pushing forward a submodule along an $R$-linear equivalence preserves and reflects primality. -/
@[simp, grind =]
theorem isPrime_map_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {P : Submodule R M} :
    (P.map e.toLinearMap).IsPrime ↔ P.IsPrime := by
  rw [← isPrime_comap_equiv_iff e, comap_map_eq_of_injective e.injective]

/-- The intersection of two prime submodules sharing the same colon ideal is again prime. -/
protected theorem IsPrime.inf {P₁ P₂ : Submodule R M} (h₁ : P₁.IsPrime) (h₂ : P₂.IsPrime)
    (hcol : P₁.colon Set.univ = P₂.colon Set.univ) : (P₁ ⊓ P₂).IsPrime := by
  refine ⟨fun h ↦ h₁.ne_top (top_unique (h.symm.le.trans inf_le_left)), fun {r x} hrx ↦ ?_⟩
  rw [inf_colon, hcol, inf_idem]
  refine or_iff_not_imp_right.mpr fun hr₂ ↦ ?_
  have hr₁ : r ∉ P₁.colon Set.univ := hcol ▸ hr₂
  exact ⟨h₁.mem_of_smul_mem hrx.1 hr₁, h₂.mem_of_smul_mem hrx.2 hr₂⟩

end PrimeCommSemiring

section PrimeField

/-- For any field $F$, the zero subspace $\bot \le F$ is a prime submodule. -/
theorem isPrime_bot_self (F : Type*) [Field F] : (⊥ : Submodule F F).IsPrime :=
  isPrime_bot_of_isTorsionFree

end PrimeField

section PrimeProdCommSemiring

variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]

/-- A product submodule $P_1 \times \top \le M_1 \times M_2$ is prime if and only if $P_1$ is
prime. -/
@[simp, grind =]
theorem isPrime_prod_left_top_iff {P₁ : Submodule R M₁} :
    (P₁.prod (⊤ : Submodule R M₂)).IsPrime ↔ P₁.IsPrime := by
  rw [← comap_fst, isPrime_comap_iff_of_surjective LinearMap.fst_surjective]

/-- A product submodule $\top \times P_2 \le M_1 \times M_2$ is prime if and only if $P_2$ is
prime. -/
@[simp, grind =]
theorem isPrime_prod_top_right_iff {P₂ : Submodule R M₂} :
    ((⊤ : Submodule R M₁).prod P₂).IsPrime ↔ P₂.IsPrime := by
  rw [← comap_snd, isPrime_comap_iff_of_surjective LinearMap.snd_surjective]

/-- The product $P_1 \times P_2 \le M_1 \times M_2$ of two prime submodules sharing the same colon
ideal is prime. -/
protected theorem IsPrime.prod {P₁ : Submodule R M₁} {P₂ : Submodule R M₂}
    (h₁ : P₁.IsPrime) (h₂ : P₂.IsPrime) (hcol : P₁.colon Set.univ = P₂.colon Set.univ) :
    (P₁.prod P₂).IsPrime := by
  rw [LinearMap.prod_eq_inf_comap]
  refine IsPrime.inf
    ((isPrime_comap_iff_of_surjective LinearMap.fst_surjective).mpr h₁)
    ((isPrime_comap_iff_of_surjective LinearMap.snd_surjective).mpr h₂) ?_
  rw [colon_univ_comap_of_surjective LinearMap.fst_surjective,
    colon_univ_comap_of_surjective LinearMap.snd_surjective, hcol]

/-- For an ideal $I$ of a commutative semiring $R$, the diagonal product $I \times I \le R \times R$
is a prime submodule if and only if $I$ is a prime ideal. -/
theorem isPrime_prod_self_iff {I : Ideal R} :
    (Submodule.prod I I : Submodule R (R × R)).IsPrime ↔ Ideal.IsPrime I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcol := h.isPrime_colon_univ
    rwa [colon_univ_prod, colon_univ, inf_idem] at hcol
  · have hI : Submodule.IsPrime (I : Submodule R R) := isPrime_iff_idealIsPrime.mpr h
    exact hI.prod hI rfl

end PrimeProdCommSemiring

section PrimeCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every maximal submodule (coatom in the submodule lattice) over a commutative ring is prime. -/
theorem IsPrime.of_isCoatom {M' : Submodule R M} (hM' : IsCoatom M') : M'.IsPrime := by
  refine ⟨hM'.1,
    fun {r x} hrx ↦ or_iff_not_imp_left.mpr fun hx ↦ mem_colon_univ_iff.mpr fun y ↦ ?_⟩
  have hlt : M' < M' ⊔ span R {x} :=
    lt_of_le_of_ne le_sup_left fun h ↦ hx (h ▸ mem_sup_right (mem_span_singleton_self x))
  have hy : y ∈ M' ⊔ span R {x} := (hM'.2 _ hlt).symm ▸ mem_top
  obtain ⟨m, hm, z, hz, rfl⟩ := mem_sup.mp hy
  obtain ⟨s, rfl⟩ := mem_span_singleton.mp hz
  rw [smul_add, smul_comm r s x]
  exact M'.add_mem (M'.smul_mem r hm) (M'.smul_mem s hrx)

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects primality. -/
@[simp, grind =]
theorem isPrime_comap_mkQ_iff {N : Submodule R M} {P : Submodule R (M ⧸ N)} :
    (P.comap N.mkQ).IsPrime ↔ P.IsPrime :=
  isPrime_comap_iff_of_surjective (mkQ_surjective N)

/-- For submodules $N \le K \le M$, the image $K / N$ in $M / N$ is prime if and only if $K$ is
prime in $M$. -/
theorem isPrime_map_mkQ_iff {N K : Submodule R M} (hNK : N ≤ K) :
    (K.map N.mkQ).IsPrime ↔ K.IsPrime := by
  rw [← isPrime_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNK]

/-- The zero submodule of the quotient $M / N$ is prime if and only if $N$ is a prime submodule of
$M$. -/
theorem isPrime_bot_quotient_iff {N : Submodule R M} :
    (⊥ : Submodule R (M ⧸ N)).IsPrime ↔ N.IsPrime := by
  rw [← mkQ_map_self N, isPrime_map_mkQ_iff le_rfl]

end PrimeCommRing

/-! ### Semiprime submodules -/

section SemiprimeCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A submodule $P$ of an $R$-module $M$ over a commutative semiring $R$ is *semiprime* if
$P \neq \top$ and whenever $r^2 \cdot x \in P$ for $r \in R$ and $x \in M$, one has
$r \cdot x \in P$. -/
protected def IsSemiprime (P : Submodule R M) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, (r ^ 2) • x ∈ P → r • x ∈ P

/-- Definitional unfolding of `Submodule.IsSemiprime`. -/
theorem isSemiprime_def {P : Submodule R M} :
    P.IsSemiprime = (P ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, (r ^ 2) • x ∈ P → r • x ∈ P) :=
  rfl

/-- Characterization of `Submodule.IsSemiprime` in terms of properness and square-scalar
reduction. -/
theorem isSemiprime_iff {P : Submodule R M} :
    P.IsSemiprime ↔ P ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, (r ^ 2) • x ∈ P → r • x ∈ P :=
  Iff.rfl

/-- A semiprime submodule is proper. -/
theorem IsSemiprime.ne_top {P : Submodule R M} (hP : P.IsSemiprime) : P ≠ ⊤ :=
  hP.1

/-- If $r^2 \cdot x \in P$ for a semiprime submodule $P$, then $r \cdot x \in P$. -/
theorem IsSemiprime.smul_mem_of_sq_smul_mem {P : Submodule R M} (hP : P.IsSemiprime)
    {r : R} {x : M} (h : (r ^ 2) • x ∈ P) : r • x ∈ P :=
  hP.2 h

private lemma smul_mem_of_two_pow_smul_mem {P : Submodule R M} (hP : P.IsSemiprime) {r : R}
    {x : M} : ∀ k : ℕ, (r ^ (2 ^ k)) • x ∈ P → r • x ∈ P
  | 0, h => by rwa [pow_zero, pow_one] at h
  | k + 1, h => by
    rw [pow_succ, pow_mul] at h
    exact smul_mem_of_two_pow_smul_mem hP k (hP.smul_mem_of_sq_smul_mem h)

private lemma nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
    rw [pow_succ]
    have h₁ : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h₂ : n ≤ 2 ^ n := nat_le_two_pow n
    omega

/-- If $r^n \cdot x \in P$ for a semiprime submodule $P$ and a nonzero exponent $n \neq 0$, then
$r \cdot x \in P$. -/
theorem IsSemiprime.smul_mem_of_pow_smul_mem {P : Submodule R M} (hP : P.IsSemiprime)
    {r : R} {x : M} {n : ℕ} (hn : n ≠ 0) (h : (r ^ n) • x ∈ P) : r • x ∈ P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (nat_le_two_pow (m + 1))
  apply smul_mem_of_two_pow_smul_mem hP (m + 1)
  rw [hd, add_comm, pow_add, mul_smul]
  exact P.smul_mem (r ^ d) h

/-- A submodule $P$ is semiprime if and only if $P \neq \top$ and $r^n \cdot x \in P$ implies
$r \cdot x \in P$ for every nonzero exponent $n \neq 0$. -/
theorem isSemiprime_iff_pow_smul_mem {P : Submodule R M} :
    P.IsSemiprime ↔
      P ≠ ⊤ ∧ ∀ ⦃n : ℕ⦄, n ≠ 0 → ∀ ⦃r : R⦄ ⦃x : M⦄, (r ^ n) • x ∈ P → r • x ∈ P :=
  ⟨fun hP ↦ ⟨hP.ne_top, fun {_} hn {_ _} h ↦ hP.smul_mem_of_pow_smul_mem hn h⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun {_ _} hsq ↦ h (by decide) hsq⟩⟩

/-- The colon ideal $(P :_R M)$ of a semiprime submodule $P$ is a radical ideal of $R$. -/
theorem IsSemiprime.isRadical_colon_univ {P : Submodule R M} (hP : P.IsSemiprime) :
    (P.colon Set.univ).IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
  intro r hr
  exact mem_colon_univ_iff.mpr fun x ↦
    hP.smul_mem_of_sq_smul_mem (mem_colon_univ_iff.mp hr x)

/-- Viewing an ideal $I$ of a commutative semiring $R$ as an $R$-submodule of $R$,
`Submodule.IsSemiprime` holds if and only if $I \neq \top$ and $I$ is radical. -/
theorem isSemiprime_iff_ideal {I : Ideal R} :
    Submodule.IsSemiprime (I : Submodule R R) ↔ I ≠ ⊤ ∧ I.IsRadical := by
  refine ⟨fun h ↦ ⟨h.ne_top, colon_univ (I := I) ▸ h.isRadical_colon_univ⟩,
    fun ⟨hne, hrad⟩ ↦ ⟨hne, fun {r x} hrx ↦ ?_⟩⟩
  rw [smul_eq_mul] at hrx ⊢
  have hsq : (r * x) ^ 2 ∈ I := by
    have heq : (r * x) ^ 2 = x * (r ^ 2 * x) := by
      rw [sq, sq, mul_assoc, mul_left_comm r x (r * x), ← mul_assoc r r x]
    rw [heq]
    exact I.mul_mem_left x hrx
  exact hrad ⟨2, hsq⟩

/-- The improper submodule $\top$ is never semiprime. -/
@[simp]
theorem not_isSemiprime_top : ¬ (⊤ : Submodule R M).IsSemiprime :=
  fun h ↦ h.ne_top rfl

/-- A subsingleton module admits no semiprime submodules. -/
theorem not_exists_isSemiprime_of_subsingleton [Subsingleton M] :
    ¬ ∃ P : Submodule R M, P.IsSemiprime := by
  rintro ⟨P, hP⟩
  refine hP.ne_top (eq_top_iff'.mpr fun x ↦ ?_)
  rw [Subsingleton.elim x 0]
  exact P.zero_mem

/-- Every prime submodule is semiprime. -/
theorem IsPrime.isSemiprime {P : Submodule R M} (hP : P.IsPrime) : P.IsSemiprime := by
  refine ⟨hP.ne_top, fun {r x} hrx ↦ ?_⟩
  rw [sq, mul_smul] at hrx
  rcases hP.mem_or_mem hrx with h | h
  · exact h
  · exact mem_colon_univ_iff.mp h x

/-- Over a domain $R$, the zero submodule $\bot$ of a nontrivial torsion-free $R$-module $M$ is
semiprime. -/
theorem isSemiprime_bot_of_isTorsionFree [IsDomain R] [Nontrivial M] [Module.IsTorsionFree R M] :
    (⊥ : Submodule R M).IsSemiprime :=
  isPrime_bot_of_isTorsionFree.isSemiprime

/-- The intersection of any two semiprime submodules is semiprime. -/
protected theorem IsSemiprime.inf {P₁ P₂ : Submodule R M}
    (h₁ : P₁.IsSemiprime) (h₂ : P₂.IsSemiprime) : (P₁ ⊓ P₂).IsSemiprime :=
  ⟨fun h ↦ h₁.ne_top (top_unique (h.symm.le.trans inf_le_left)),
    fun {_ _} hrx ↦ ⟨h₁.smul_mem_of_sq_smul_mem hrx.1, h₂.smul_mem_of_sq_smul_mem hrx.2⟩⟩

/-- Pulling back a submodule along a surjective $R$-linear map preserves and reflects
semiprimality. -/
theorem isSemiprime_comap_iff_of_surjective {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) {P : Submodule R M'} :
    (P.comap f).IsSemiprime ↔ P.IsSemiprime := by
  rw [isSemiprime_iff, isSemiprime_iff]
  refine and_congr ((comap_injective_of_surjective hf).ne_iff' (comap_top f))
    ⟨fun h r y hry ↦ ?_, fun h r x hrx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    simpa only [mem_comap, map_smul] using h (by simpa only [mem_comap, map_smul] using hry)
  · simpa only [mem_comap, map_smul] using h (by simpa only [mem_comap, map_smul] using hrx)

/-- Pulling back a submodule along an $R$-linear equivalence preserves and reflects
semiprimality. -/
@[simp, grind =]
theorem isSemiprime_comap_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {P' : Submodule R M'} :
    (P'.comap e.toLinearMap).IsSemiprime ↔ P'.IsSemiprime :=
  isSemiprime_comap_iff_of_surjective e.surjective

/-- Pushing forward a submodule along an $R$-linear equivalence preserves and reflects
semiprimality. -/
@[simp, grind =]
theorem isSemiprime_map_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {P : Submodule R M} :
    (P.map e.toLinearMap).IsSemiprime ↔ P.IsSemiprime := by
  rw [← isSemiprime_comap_equiv_iff e, comap_map_eq_of_injective e.injective]

end SemiprimeCommSemiring

section SemiprimeProdCommSemiring

variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]

/-- A product submodule $P_1 \times \top \le M_1 \times M_2$ is semiprime if and only if $P_1$ is
semiprime. -/
@[simp, grind =]
theorem isSemiprime_prod_left_top_iff {P₁ : Submodule R M₁} :
    (P₁.prod (⊤ : Submodule R M₂)).IsSemiprime ↔ P₁.IsSemiprime := by
  rw [← comap_fst, isSemiprime_comap_iff_of_surjective LinearMap.fst_surjective]

/-- A product submodule $\top \times P_2 \le M_1 \times M_2$ is semiprime if and only if $P_2$ is
semiprime. -/
@[simp, grind =]
theorem isSemiprime_prod_top_right_iff {P₂ : Submodule R M₂} :
    ((⊤ : Submodule R M₁).prod P₂).IsSemiprime ↔ P₂.IsSemiprime := by
  rw [← comap_snd, isSemiprime_comap_iff_of_surjective LinearMap.snd_surjective]

/-- The product $P_1 \times P_2 \le M_1 \times M_2$ of any two semiprime submodules is semiprime. -/
protected theorem IsSemiprime.prod {P₁ : Submodule R M₁} {P₂ : Submodule R M₂}
    (h₁ : P₁.IsSemiprime) (h₂ : P₂.IsSemiprime) : (P₁.prod P₂).IsSemiprime := by
  rw [LinearMap.prod_eq_inf_comap]
  exact IsSemiprime.inf
    ((isSemiprime_comap_iff_of_surjective LinearMap.fst_surjective).mpr h₁)
    ((isSemiprime_comap_iff_of_surjective LinearMap.snd_surjective).mpr h₂)

/-- For an ideal $I$ of a commutative semiring $R$, the diagonal product $I \times I \le R \times R$
is semiprime if and only if $I \neq \top$ and $I$ is radical. -/
theorem isSemiprime_prod_self_iff {I : Ideal R} :
    (Submodule.prod I I : Submodule R (R × R)).IsSemiprime ↔ I ≠ ⊤ ∧ I.IsRadical := by
  refine ⟨fun h ↦ ⟨fun htop ↦ h.ne_top (by simp [htop]), ?_⟩, fun h ↦ ?_⟩
  · have hrad := h.isRadical_colon_univ
    rwa [colon_univ_prod, colon_univ, inf_idem] at hrad
  · have hI : Submodule.IsSemiprime (I : Submodule R R) := isSemiprime_iff_ideal.mpr h
    exact hI.prod hI

end SemiprimeProdCommSemiring

section SemiprimeCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every maximal submodule (coatom in the submodule lattice) over a commutative ring is
semiprime. -/
theorem IsSemiprime.of_isCoatom {M' : Submodule R M} (hM' : IsCoatom M') : M'.IsSemiprime :=
  (IsPrime.of_isCoatom hM').isSemiprime

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects
semiprimality. -/
@[simp, grind =]
theorem isSemiprime_comap_mkQ_iff {N : Submodule R M} {P : Submodule R (M ⧸ N)} :
    (P.comap N.mkQ).IsSemiprime ↔ P.IsSemiprime :=
  isSemiprime_comap_iff_of_surjective (mkQ_surjective N)

/-- For submodules $N \le K \le M$, the image $K / N$ in $M / N$ is semiprime if and only if $K$ is
semiprime in $M$. -/
theorem isSemiprime_map_mkQ_iff {N K : Submodule R M} (hNK : N ≤ K) :
    (K.map N.mkQ).IsSemiprime ↔ K.IsSemiprime := by
  rw [← isSemiprime_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNK]

/-- The zero submodule of the quotient $M / N$ is semiprime if and only if $N$ is a semiprime
submodule of $M$. -/
theorem isSemiprime_bot_quotient_iff {N : Submodule R M} :
    (⊥ : Submodule R (M ⧸ N)).IsSemiprime ↔ N.IsSemiprime := by
  rw [← mkQ_map_self N, isSemiprime_map_mkQ_iff le_rfl]

end SemiprimeCommRing

/-! ### Weakly primary submodules -/

section WeaklyPrimaryCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A submodule $N$ of an $R$-module $M$ over a commutative semiring $R$ is *weakly primary* if
$N \neq \top$ and whenever $0 \neq r \cdot x \in N$ for $r \in R$ and $x \in M$, either $x \in N$ or
$r \in \sqrt{(N :_R M)}$. -/
protected def IsWeaklyPrimary (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, r • x ≠ 0 → r • x ∈ N → x ∈ N ∨ r ∈ (N.colon Set.univ).radical

/-- Definitional unfolding of `Submodule.IsWeaklyPrimary`. -/
theorem isWeaklyPrimary_def {N : Submodule R M} :
    N.IsWeaklyPrimary =
      (N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄,
        r • x ≠ 0 → r • x ∈ N → x ∈ N ∨ r ∈ (N.colon Set.univ).radical) :=
  rfl

/-- Characterization of `Submodule.IsWeaklyPrimary`. -/
theorem isWeaklyPrimary_iff {N : Submodule R M} :
    N.IsWeaklyPrimary ↔
      N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄,
        r • x ≠ 0 → r • x ∈ N → x ∈ N ∨ r ∈ (N.colon Set.univ).radical :=
  Iff.rfl

/-- A weakly primary submodule is proper. -/
theorem IsWeaklyPrimary.ne_top {N : Submodule R M} (hN : N.IsWeaklyPrimary) : N ≠ ⊤ :=
  hN.1

/-- If $0 \neq r \cdot x \in N$ for a weakly primary submodule $N$, then $x \in N$ or
$r \in \sqrt{(N :_R M)}$. -/
theorem IsWeaklyPrimary.mem_or_mem {N : Submodule R M} (hN : N.IsWeaklyPrimary) {r : R} {x : M}
    (hne : r • x ≠ 0) (h : r • x ∈ N) : x ∈ N ∨ r ∈ (N.colon Set.univ).radical :=
  hN.2 hne h

/-- The improper submodule $\top$ is never weakly primary. -/
@[simp]
theorem not_isWeaklyPrimary_top : ¬ (⊤ : Submodule R M).IsWeaklyPrimary :=
  fun h ↦ h.ne_top rfl

/-- A subsingleton module admits no weakly primary submodules. -/
theorem not_exists_isWeaklyPrimary_of_subsingleton [Subsingleton M] :
    ¬ ∃ N : Submodule R M, N.IsWeaklyPrimary :=
  fun ⟨N, hN⟩ ↦ hN.ne_top (Subsingleton.elim N ⊤)

/-- In any nontrivial module $M$ over a commutative semiring $R$, the zero submodule $\bot$ is
weakly primary. -/
theorem isWeaklyPrimary_bot [Nontrivial M] : (⊥ : Submodule R M).IsWeaklyPrimary := by
  refine ⟨?_, fun {_ _} hne hmem ↦ (hne ((mem_bot R).mp hmem)).elim⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact fun h ↦ hm ((mem_bot R).mp (h.symm ▸ mem_top))

/-- Pulling back a submodule along an $R$-linear equivalence preserves and reflects weak
primarity. -/
@[simp, grind =]
theorem isWeaklyPrimary_comap_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {N' : Submodule R M'} :
    (N'.comap e.toLinearMap).IsWeaklyPrimary ↔ N'.IsWeaklyPrimary := by
  rw [isWeaklyPrimary_iff, isWeaklyPrimary_iff, colon_univ_comap_equiv e N']
  refine and_congr ((comap_injective_of_surjective e.surjective).ne_iff' (comap_top e.toLinearMap))
    ⟨fun h r y hne hry ↦ ?_, fun h r x hne hrx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hne' : r • x ≠ 0 := fun h0 ↦ hne (by rw [← map_smul, h0, map_zero])
    exact h hne' (by simpa only [mem_comap, LinearEquiv.coe_toLinearMap, map_smul] using hry)
  · have hne' : r • e x ≠ 0 := by
      rw [← map_smul]
      exact (map_ne_zero_iff e e.injective).mpr hne
    exact h hne' (by simpa only [mem_comap, LinearEquiv.coe_toLinearMap, map_smul] using hrx)

/-- Pushing forward a submodule along an $R$-linear equivalence preserves and reflects weak
primarity. -/
@[simp, grind =]
theorem isWeaklyPrimary_map_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {N : Submodule R M} :
    (N.map e.toLinearMap).IsWeaklyPrimary ↔ N.IsWeaklyPrimary := by
  rw [← isWeaklyPrimary_comap_equiv_iff e, comap_map_eq_of_injective e.injective]

end WeaklyPrimaryCommSemiring

/-! ### Non-vacuity and non-tautology witnesses over `ℤ` -/

section IntWitnesses

/-- The zero submodule of $\mathbb{Z}$ is a prime $\mathbb{Z}$-submodule. -/
theorem exists_isPrime_int : ∃ P : Submodule ℤ ℤ, P.IsPrime :=
  ⟨⊥, isPrime_bot_of_isTorsionFree⟩

/-- The improper submodule $\top \le \mathbb{Z}$ is not a prime $\mathbb{Z}$-submodule. -/
theorem exists_not_isPrime_int : ∃ P : Submodule ℤ ℤ, ¬ P.IsPrime :=
  ⟨⊤, not_isPrime_top⟩

/-- The zero submodule of $\mathbb{Z}$ is a semiprime $\mathbb{Z}$-submodule. -/
theorem exists_isSemiprime_int : ∃ P : Submodule ℤ ℤ, P.IsSemiprime :=
  ⟨⊥, isSemiprime_bot_of_isTorsionFree⟩

/-- The improper submodule $\top \le \mathbb{Z}$ is not a semiprime $\mathbb{Z}$-submodule. -/
theorem exists_not_isSemiprime_int : ∃ P : Submodule ℤ ℤ, ¬ P.IsSemiprime :=
  ⟨⊤, not_isSemiprime_top⟩

/-- The zero submodule of $\mathbb{Z}$ is a weakly primary $\mathbb{Z}$-submodule. -/
theorem exists_isWeaklyPrimary_int : ∃ P : Submodule ℤ ℤ, P.IsWeaklyPrimary :=
  ⟨⊥, isWeaklyPrimary_bot⟩

/-- The improper submodule $\top \le \mathbb{Z}$ is not a weakly primary $\mathbb{Z}$-submodule. -/
theorem exists_not_isWeaklyPrimary_int : ∃ P : Submodule ℤ ℤ, ¬ P.IsWeaklyPrimary :=
  ⟨⊤, not_isWeaklyPrimary_top⟩

end IntWitnesses

end Submodule
