module

public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.RingTheory.Ideal.IsPrimary

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Primary Submodules, the Prime–Primary–Semiprime Hierarchy, and Separating `ℤ`-Witnesses

For a submodule $N \le M$ over a commutative semiring $R$, Mathlib defines `Submodule.IsPrimary`
using pointwise nilpotency on $\top$. This module bridges `Submodule.IsPrimary` directly to the
radical of the full-module colon ideal $(N :_R M)$ (`N.colon Set.univ`), establishes its
transfer properties across surjective linear maps, linear equivalences, quotients, maximal-radical
criteria, and direct products, proves the equivalences relating `Submodule.IsPrime`,
`Submodule.IsPrimary`, `Submodule.IsSemiprime`, and `Submodule.IsWeaklyPrimary`, and constructs
concrete separating proper submodules over $\mathbb{Z}$.

## Main declarations

- `Submodule.isPrimary_iff`, `Submodule.IsPrimary.mem_of_smul_mem`,
  `Submodule.IsPrimary.mem_radical_colon_univ_of_smul_mem`,
  `Submodule.IsPrimary.colon_univ_ne_top`, `Submodule.IsPrimary.radical_colon_univ_ne_top`,
  `Submodule.isPrimary_iff_idealIsPrimary`, `Submodule.isPrimary_iff_ideal`:
  radical-colon API and ideal specialization for `Submodule.IsPrimary`.
- `Submodule.isPrimary_comap_iff_of_surjective`, `Submodule.isPrimary_comap_equiv_iff`,
  `Submodule.isPrimary_map_equiv_iff`, `Submodule.isPrimary_of_isMaximal_radical_colon_univ`,
  `Submodule.isPrimary_prod_left_top_iff`, `Submodule.isPrimary_prod_top_right_iff`,
  `Submodule.isPrimary_prod_self_iff`, `Submodule.IsPrimary.prod`,
  `Submodule.isPrimary_comap_mkQ_iff`, `Submodule.isPrimary_map_mkQ_iff`,
  `Submodule.isPrimary_bot_quotient_iff`: pullback, equivalence, maximal-radical, product, and
  quotient invariance of primary submodules.
- `Submodule.IsPrime.isPrimary`, `Submodule.IsPrimary.isWeaklyPrimary`,
  `Submodule.isPrime_of_isPrimary_of_isRadical_colon_univ`,
  `Submodule.isPrime_iff_isPrimary_and_isRadical_colon_univ`,
  `Submodule.isPrime_iff_isPrimary_and_isSemiprime`, `Submodule.isPrime_tfae`,
  `Submodule.IsPrimary.of_isCoatom`, `Submodule.IsWeaklyPrimary.of_isCoatom`:
  implication hierarchy and prime–primary–semiprime `List.TFAE` equivalence.
- `Submodule.isCoatom_span_singleton_two_int`,
  `Submodule.isPrime_prod_span_singleton_two_int`,
  `Submodule.isWeaklyPrimary_prod_span_singleton_two_int`,
  `Submodule.radical_colon_univ_span_singleton_four_int`,
  `Submodule.isPrimary_span_singleton_four_int`, `Submodule.isSemiprime_span_singleton_six_int`,
  `Submodule.isWeaklyPrimary_bot_quotient_span_six_int`,
  `Submodule.not_isPrime_bot_quotient_span_six_int`,
  `Submodule.not_isCoatom_bot_quotient_span_six_int`,
  `Submodule.isWeaklyPrimary_bot_quotient_span_twelve_int`,
  `Submodule.not_isPrime_bot_quotient_span_twelve_int`,
  `Submodule.not_isCoatom_bot_quotient_span_twelve_int`: separating proper
  $\mathbb{Z}$-submodule witnesses across coatoms, prime, primary, semiprime, and weakly primary
  submodules ($2\mathbb{Z} \le \mathbb{Z}$,
  $2\mathbb{Z} \times 2\mathbb{Z} \le \mathbb{Z} \times \mathbb{Z}$,
  $4\mathbb{Z} \le \mathbb{Z}$, $6\mathbb{Z} \le \mathbb{Z}$,
  $\bot \le \mathbb{Z} / 6\mathbb{Z}$, and $\bot \le \mathbb{Z} / 12\mathbb{Z}$).

## References

* Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
  *$\phi$-$\delta$-$S$-primary submodule*, arXiv:2307.16175 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Submodule

/-! ### Primary submodule radical-colon API and boundary cases -/

section PrimaryCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Characterization of `Submodule.IsPrimary` in terms of properness and membership in the radical
of the full-module colon ideal $(N :_R M)$. -/
theorem isPrimary_iff {N : Submodule R M} :
    N.IsPrimary ↔
      N ≠ ⊤ ∧ ∀ ⦃r : R⦄ ⦃x : M⦄, r • x ∈ N → x ∈ N ∨ r ∈ (N.colon Set.univ).radical :=
  ⟨fun h ↦ ⟨h.ne_top, fun {_ _} hrx ↦ h.mem_or_mem hrx⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun {_ _} hrx ↦ h hrx⟩⟩

/-- If $r \cdot x \in N$ for a primary submodule $N$ and $r \notin \sqrt{(N :_R M)}$, then
$x \in N$. -/
theorem IsPrimary.mem_of_smul_mem {N : Submodule R M} (hN : N.IsPrimary) {r : R} {x : M}
    (h : r • x ∈ N) (hr : r ∉ (N.colon Set.univ).radical) : x ∈ N :=
  (hN.mem_or_mem h).resolve_right hr

/-- If $r \cdot x \in N$ for a primary submodule $N$ and $x \notin N$, then
$r \in \sqrt{(N :_R M)}$. -/
theorem IsPrimary.mem_radical_colon_univ_of_smul_mem {N : Submodule R M} (hN : N.IsPrimary)
    {r : R} {x : M} (h : r • x ∈ N) (hx : x ∉ N) : r ∈ (N.colon Set.univ).radical :=
  (hN.mem_or_mem h).resolve_left hx

/-- The colon ideal $(N :_R M)$ of a primary submodule $N$ is proper. -/
theorem IsPrimary.colon_univ_ne_top {N : Submodule R M} (hN : N.IsPrimary) :
    N.colon Set.univ ≠ ⊤ :=
  colon_univ_ne_top_iff.mpr hN.ne_top

/-- The radical $\sqrt{(N :_R M)}$ of the colon ideal of a primary submodule $N$ is proper. -/
theorem IsPrimary.radical_colon_univ_ne_top {N : Submodule R M} (hN : N.IsPrimary) :
    (N.colon Set.univ).radical ≠ ⊤ :=
  hN.isPrime_radical_colon.ne_top

/-- The improper submodule $\top$ is never primary. -/
@[simp]
theorem not_isPrimary_top : ¬ (⊤ : Submodule R M).IsPrimary :=
  fun h ↦ h.ne_top rfl

/-- A subsingleton module admits no primary submodules. -/
theorem not_exists_isPrimary_of_subsingleton [Subsingleton M] :
    ¬ ∃ P : Submodule R M, P.IsPrimary := by
  rintro ⟨P, hP⟩
  refine hP.ne_top (eq_top_iff'.mpr fun x ↦ ?_)
  rw [Subsingleton.elim x 0]
  exact P.zero_mem

/-- Over a domain $R$, the zero submodule $\bot$ of a nontrivial torsion-free $R$-module $M$ is
primary. -/
theorem isPrimary_bot_of_isTorsionFree [IsDomain R] [Nontrivial M] [Module.IsTorsionFree R M] :
    (⊥ : Submodule R M).IsPrimary := by
  rw [isPrimary_iff]
  refine ⟨isPrime_bot_of_isTorsionFree.ne_top, fun {r x} hrx ↦ ?_⟩
  rcases smul_eq_zero.mp ((mem_bot R).mp hrx) with rfl | rfl
  · exact Or.inr (zero_mem _)
  · exact Or.inl (zero_mem _)

/-- Viewing an ideal $I$ of a commutative semiring $R$ as an $R$-submodule of $R$,
`Submodule.IsPrimary` coincides with `Ideal.IsPrimary`. -/
theorem isPrimary_iff_idealIsPrimary {I : Ideal R} :
    Submodule.IsPrimary (I : Submodule R R) ↔ Ideal.IsPrimary I :=
  Iff.rfl

/-- Viewing an ideal $I$ of a commutative semiring $R$ as an $R$-submodule of $R$, `I` is primary
if and only if $I \neq \top$ and $a b \in I$ implies $b \in I$ or $a \in \sqrt{I}$. -/
theorem isPrimary_iff_ideal {I : Ideal R} :
    Submodule.IsPrimary (I : Submodule R R) ↔
      I ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ I → b ∈ I ∨ a ∈ I.radical := by
  rw [isPrimary_iff, colon_univ]
  simp only [smul_eq_mul]

/-! ### Invariance, maximal radical criterion, and direct products -/

/-- Pulling back a submodule along a surjective $R$-linear map preserves and reflects
primarity. -/
theorem isPrimary_comap_iff_of_surjective {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) {P : Submodule R M'} :
    (P.comap f).IsPrimary ↔ P.IsPrimary := by
  rw [isPrimary_iff, isPrimary_iff, colon_univ_comap_of_surjective hf P]
  refine and_congr ((comap_injective_of_surjective hf).ne_iff' (comap_top f))
    ⟨fun h r y hry ↦ ?_, fun h r x hrx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    exact h (by simpa only [mem_comap, map_smul] using hry)
  · exact h (by simpa only [mem_comap, map_smul] using hrx)

/-- Pulling back a submodule along an $R$-linear equivalence preserves and reflects primarity. -/
@[simp, grind =]
theorem isPrimary_comap_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {N' : Submodule R M'} :
    (N'.comap e.toLinearMap).IsPrimary ↔ N'.IsPrimary :=
  isPrimary_comap_iff_of_surjective e.surjective

/-- Pushing forward a submodule along an $R$-linear equivalence preserves and reflects
primarity. -/
@[simp, grind =]
theorem isPrimary_map_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {N : Submodule R M} :
    (N.map e.toLinearMap).IsPrimary ↔ N.IsPrimary := by
  rw [← isPrimary_comap_equiv_iff e, comap_map_eq_of_injective e.injective]

/-- Any submodule $N$ whose colon radical $\sqrt{(N :_R M)}$ is a maximal ideal of $R$ is
primary. -/
theorem isPrimary_of_isMaximal_radical_colon_univ {N : Submodule R M}
    (hmax : (N.colon Set.univ).radical.IsMaximal) : N.IsPrimary := by
  rw [isPrimary_iff]
  refine ⟨?_, fun {r x} hrx ↦ ?_⟩
  · rintro rfl
    have htop : ((⊤ : Submodule R M).colon Set.univ).radical = ⊤ := by
      rw [colon_univ_eq_top_iff.mpr rfl, Ideal.radical_top]
    exact hmax.ne_top htop
  · by_cases hJ : (N.colon {x}).radical = ⊤
    · rw [Ideal.radical_eq_top, colon_eq_top_iff_subset, Set.singleton_subset_iff] at hJ
      exact Or.inl hJ
    · have hle : (N.colon Set.univ).radical ≤ (N.colon {x}).radical :=
        Ideal.radical_mono (colon_mono le_rfl (Set.subset_univ {x}))
      have heq : (N.colon Set.univ).radical = (N.colon {x}).radical := hmax.eq_of_le hJ hle
      exact Or.inr (heq.symm ▸ Ideal.le_radical (mem_colon_singleton.mpr hrx))

/-- A product submodule $N_1 \times \top \le M_1 \times M_2$ is primary if and only if $N_1$ is
primary. -/
@[simp, grind =]
theorem isPrimary_prod_left_top_iff {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module R M₁] [Module R M₂] {N₁ : Submodule R M₁} :
    (N₁.prod (⊤ : Submodule R M₂)).IsPrimary ↔ N₁.IsPrimary := by
  rw [← comap_fst, isPrimary_comap_iff_of_surjective LinearMap.fst_surjective]

/-- A product submodule $\top \times N_2 \le M_1 \times M_2$ is primary if and only if $N_2$ is
primary. -/
@[simp, grind =]
theorem isPrimary_prod_top_right_iff {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module R M₁] [Module R M₂] {N₂ : Submodule R M₂} :
    ((⊤ : Submodule R M₁).prod N₂).IsPrimary ↔ N₂.IsPrimary := by
  rw [← comap_snd, isPrimary_comap_iff_of_surjective LinearMap.snd_surjective]

/-- The product $N_1 \times N_2 \le M_1 \times M_2$ of two primary submodules whose colon ideals
share the same radical is primary. -/
protected theorem IsPrimary.prod {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module R M₁] [Module R M₂] {N₁ : Submodule R M₁} {N₂ : Submodule R M₂}
    (h₁ : N₁.IsPrimary) (h₂ : N₂.IsPrimary)
    (hrad : (N₁.colon Set.univ).radical = (N₂.colon Set.univ).radical) :
    (N₁.prod N₂).IsPrimary := by
  rw [LinearMap.prod_eq_inf_comap]
  refine IsPrimary.inf
    ((isPrimary_comap_iff_of_surjective LinearMap.fst_surjective).mpr h₁)
    ((isPrimary_comap_iff_of_surjective LinearMap.snd_surjective).mpr h₂) ?_
  rw [colon_univ_comap_of_surjective LinearMap.fst_surjective,
    colon_univ_comap_of_surjective LinearMap.snd_surjective, hrad]

/-- For a primary ideal $I$ of a commutative semiring $R$, the diagonal product
$I \times I \le R \times R$ is a primary submodule. -/
theorem isPrimary_prod_self {I : Ideal R} (hI : I.IsPrimary) :
    (Submodule.prod I I : Submodule R (R × R)).IsPrimary :=
  (isPrimary_iff_idealIsPrimary.mpr hI).prod (isPrimary_iff_idealIsPrimary.mpr hI) rfl

/-- For an ideal $I$ of a commutative semiring $R$, the diagonal product $I \times I \le R \times R$
is a primary submodule if and only if $I$ is a primary ideal. -/
theorem isPrimary_prod_self_iff {I : Ideal R} :
    (Submodule.prod I I : Submodule R (R × R)).IsPrimary ↔ I.IsPrimary := by
  refine ⟨fun h ↦ isPrimary_iff_idealIsPrimary.mp (isPrimary_iff_ideal.mpr ⟨?_, ?_⟩),
    isPrimary_prod_self⟩
  · rintro rfl
    exact h.ne_top (by simp)
  · intro a b hab
    have hsmul : a • ((b, (0 : R)) : R × R) ∈ (Submodule.prod I I : Submodule R (R × R)) := by
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mem_prod]
      exact ⟨hab, I.zero_mem⟩
    rcases h.mem_or_mem hsmul with hb | ha
    · exact Or.inl hb.1
    · rw [colon_univ_prod, colon_univ, inf_idem] at ha
      exact Or.inr ha

/-! ### Implication hierarchy and prime–primary–semiprime equivalence -/

/-- Every prime submodule is primary. -/
theorem IsPrime.isPrimary {P : Submodule R M} (hP : P.IsPrime) : P.IsPrimary :=
  isPrimary_iff.mpr ⟨hP.ne_top,
    fun {_ _} hrx ↦ (hP.mem_or_mem hrx).imp id fun hr ↦ Ideal.le_radical hr⟩

/-- Every primary submodule is weakly primary. -/
theorem IsPrimary.isWeaklyPrimary {N : Submodule R M} (hN : N.IsPrimary) : N.IsWeaklyPrimary :=
  isWeaklyPrimary_iff.mpr ⟨hN.ne_top, fun {_ _} _ hrx ↦ hN.mem_or_mem hrx⟩

/-- A primary submodule whose colon ideal $(P :_R M)$ is radical is prime. -/
theorem isPrime_of_isPrimary_of_isRadical_colon_univ {P : Submodule R M}
    (hprim : P.IsPrimary) (hrad : (P.colon Set.univ).IsRadical) : P.IsPrime :=
  isPrime_iff.mpr ⟨hprim.ne_top, fun {_ _} hrx ↦ hrad.radical ▸ hprim.mem_or_mem hrx⟩

/-- A submodule $P$ is prime if and only if $P$ is primary and $(P :_R M)$ is a radical ideal. -/
theorem isPrime_iff_isPrimary_and_isRadical_colon_univ {P : Submodule R M} :
    P.IsPrime ↔ P.IsPrimary ∧ (P.colon Set.univ).IsRadical :=
  ⟨fun hP ↦ ⟨hP.isPrimary, hP.isSemiprime.isRadical_colon_univ⟩,
    fun ⟨hprim, hrad⟩ ↦ isPrime_of_isPrimary_of_isRadical_colon_univ hprim hrad⟩

/-- A submodule $P$ is prime if and only if $P$ is both primary and semiprime. -/
theorem isPrime_iff_isPrimary_and_isSemiprime {P : Submodule R M} :
    P.IsPrime ↔ P.IsPrimary ∧ P.IsSemiprime :=
  ⟨fun hP ↦ ⟨hP.isPrimary, hP.isSemiprime⟩,
    fun ⟨hprim, hsemi⟩ ↦
      isPrime_of_isPrimary_of_isRadical_colon_univ hprim hsemi.isRadical_colon_univ⟩

/-- For a submodule $P \le M$ over a commutative semiring $R$, the following are equivalent:
(1) $P$ is prime; (2) $P$ is primary and semiprime; (3) $P$ is primary and $(P :_R M)$ is a radical
ideal. -/
theorem isPrime_tfae (P : Submodule R M) :
    List.TFAE [P.IsPrime, P.IsPrimary ∧ P.IsSemiprime,
      P.IsPrimary ∧ (P.colon Set.univ).IsRadical] := by
  tfae_have 1 ↔ 2 := isPrime_iff_isPrimary_and_isSemiprime
  tfae_have 1 ↔ 3 := isPrime_iff_isPrimary_and_isRadical_colon_univ
  tfae_finish

end PrimaryCommSemiring

section PrimaryField

/-- For any field $F$, the zero subspace $\bot \le F$ is a primary submodule. -/
theorem isPrimary_bot_self (F : Type*) [Field F] : (⊥ : Submodule F F).IsPrimary :=
  isPrimary_bot_of_isTorsionFree

end PrimaryField

section PrimaryCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects primarity. -/
@[simp, grind =]
theorem isPrimary_comap_mkQ_iff {N : Submodule R M} {P : Submodule R (M ⧸ N)} :
    (P.comap N.mkQ).IsPrimary ↔ P.IsPrimary :=
  isPrimary_comap_iff_of_surjective (mkQ_surjective N)

/-- For submodules $N \le K \le M$, the image $K / N$ in $M / N$ is primary if and only if $K$ is
primary in $M$. -/
theorem isPrimary_map_mkQ_iff {N K : Submodule R M} (hNK : N ≤ K) :
    (K.map N.mkQ).IsPrimary ↔ K.IsPrimary := by
  rw [← isPrimary_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNK]

/-- The zero submodule of the quotient $M / N$ is primary if and only if $N$ is a primary submodule
of $M$. -/
theorem isPrimary_bot_quotient_iff {N : Submodule R M} :
    (⊥ : Submodule R (M ⧸ N)).IsPrimary ↔ N.IsPrimary := by
  rw [← mkQ_map_self N, isPrimary_map_mkQ_iff le_rfl]

/-- Every maximal submodule (coatom in the submodule lattice) over a commutative ring is
primary. -/
theorem IsPrimary.of_isCoatom {M' : Submodule R M} (hM' : IsCoatom M') : M'.IsPrimary :=
  (IsPrime.of_isCoatom hM').isPrimary

/-- Every maximal submodule (coatom in the submodule lattice) over a commutative ring is weakly
primary. -/
theorem IsWeaklyPrimary.of_isCoatom {M' : Submodule R M} (hM' : IsCoatom M') :
    M'.IsWeaklyPrimary :=
  (IsPrimary.of_isCoatom hM').isWeaklyPrimary

end PrimaryCommRing

/-! ### Separating proper submodules over `ℤ` -/

section SeparatingIntWitnesses

private lemma span_singleton_int_ne_bot {n : ℤ} (hn : n ≠ 0) :
    span ℤ {n} ≠ ⊥ :=
  fun h ↦ hn ((mem_bot ℤ).mp (h ▸ mem_span_singleton_self n))

private lemma span_singleton_int_ne_top {n : ℤ} (hn : ¬ n ∣ 1) :
    span ℤ {n} ≠ ⊤ := by
  intro h
  have h1 : (1 : ℤ) ∈ Ideal.span {n} := by simp [h]
  exact hn (Ideal.mem_span_singleton.mp h1)

private lemma bot_quotient_ne_top_of_ne_top {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {N : Submodule R M} (hN : N ≠ ⊤) :
    (⊥ : Submodule R (M ⧸ N)) ≠ ⊤ := by
  have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
  obtain ⟨x, hx⟩ := exists_ne (0 : M ⧸ N)
  exact fun h ↦ hx ((mem_bot R).mp (h.symm ▸ mem_top))

/-! #### (1) `2ℤ ≤ ℤ`: coatom, prime, primary, semiprime, and weakly primary -/

/-- The submodule $2\mathbb{Z} \le \mathbb{Z}$ is nonzero. -/
theorem span_singleton_two_int_ne_bot : span ℤ {(2 : ℤ)} ≠ ⊥ :=
  span_singleton_int_ne_bot (by decide)

/-- The submodule $2\mathbb{Z} \le \mathbb{Z}$ is proper. -/
theorem span_singleton_two_int_ne_top : span ℤ {(2 : ℤ)} ≠ ⊤ :=
  span_singleton_int_ne_top (by decide)

/-- The submodule $2\mathbb{Z} \le \mathbb{Z}$ is maximal (a coatom in `Submodule ℤ ℤ`). -/
theorem isCoatom_span_singleton_two_int : IsCoatom (span ℤ {(2 : ℤ)}) :=
  Ideal.isMaximal_def.mp
    (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible)

/-- The submodule $2\mathbb{Z} \le \mathbb{Z}$ is prime. -/
theorem isPrime_span_singleton_two_int : (span ℤ {(2 : ℤ)}).IsPrime :=
  IsPrime.of_isCoatom isCoatom_span_singleton_two_int

/-- The submodule $2\mathbb{Z} \le \mathbb{Z}$ is primary. -/
theorem isPrimary_span_singleton_two_int : (span ℤ {(2 : ℤ)}).IsPrimary :=
  isPrime_span_singleton_two_int.isPrimary

/-- The submodule $2\mathbb{Z} \le \mathbb{Z}$ is semiprime. -/
theorem isSemiprime_span_singleton_two_int : (span ℤ {(2 : ℤ)}).IsSemiprime :=
  isPrime_span_singleton_two_int.isSemiprime

/-- The submodule $2\mathbb{Z} \le \mathbb{Z}$ is weakly primary. -/
theorem isWeaklyPrimary_span_singleton_two_int : (span ℤ {(2 : ℤ)}).IsWeaklyPrimary :=
  isPrimary_span_singleton_two_int.isWeaklyPrimary

/-! #### (2) `2ℤ × 2ℤ ≤ ℤ × ℤ`: prime, primary, semiprime, weakly primary, but not maximal -/

/-- For any proper ideal $I$ of a semiring $R$, the pair $(1, 0)$ does not lie in the diagonal
product submodule $I \times I \le R \times R$. -/
theorem one_zero_notMem_prod_self {R : Type*} [Semiring R] {I : Ideal R} (hI : I ≠ ⊤) :
    ((1 : R), (0 : R)) ∉ (Submodule.prod I I : Submodule R (R × R)) :=
  fun h ↦ hI ((Ideal.eq_top_iff_one I).mpr h.1)

/-- The diagonal submodule $2\mathbb{Z} \times 2\mathbb{Z} \le \mathbb{Z} \times \mathbb{Z}$ is
nonzero. -/
theorem prod_span_singleton_two_int_ne_bot :
    (span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)}) ≠ ⊥ := by
  intro h
  have hmem : ((2 : ℤ), (0 : ℤ)) ∈ (span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)}) :=
    ⟨mem_span_singleton_self 2, zero_mem _⟩
  exact absurd ((mem_bot ℤ).mp (h ▸ hmem)) (by decide)

/-- The diagonal submodule $2\mathbb{Z} \times 2\mathbb{Z} \le \mathbb{Z} \times \mathbb{Z}$ is
proper. -/
theorem prod_span_singleton_two_int_ne_top :
    (span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)}) ≠ ⊤ :=
  fun h ↦ one_zero_notMem_prod_self span_singleton_two_int_ne_top (h.symm ▸ mem_top)

/-- The diagonal submodule $2\mathbb{Z} \times 2\mathbb{Z} \le \mathbb{Z} \times \mathbb{Z}$ is
prime. -/
theorem isPrime_prod_span_singleton_two_int :
    ((span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)})).IsPrime :=
  isPrime_span_singleton_two_int.prod isPrime_span_singleton_two_int rfl

/-- The diagonal submodule $2\mathbb{Z} \times 2\mathbb{Z} \le \mathbb{Z} \times \mathbb{Z}$ is
primary. -/
theorem isPrimary_prod_span_singleton_two_int :
    ((span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)})).IsPrimary :=
  isPrime_prod_span_singleton_two_int.isPrimary

/-- The diagonal submodule $2\mathbb{Z} \times 2\mathbb{Z} \le \mathbb{Z} \times \mathbb{Z}$ is
semiprime. -/
theorem isSemiprime_prod_span_singleton_two_int :
    ((span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)})).IsSemiprime :=
  isPrime_prod_span_singleton_two_int.isSemiprime

/-- The diagonal submodule $2\mathbb{Z} \times 2\mathbb{Z} \le \mathbb{Z} \times \mathbb{Z}$ is
weakly primary. -/
theorem isWeaklyPrimary_prod_span_singleton_two_int :
    ((span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)})).IsWeaklyPrimary :=
  isPrimary_prod_span_singleton_two_int.isWeaklyPrimary

/-- The prime submodule $2\mathbb{Z} \times 2\mathbb{Z} \le \mathbb{Z} \times \mathbb{Z}$ is not
maximal, as it is strictly contained in $\mathbb{Z} \times 2\mathbb{Z}$. -/
theorem not_isCoatom_prod_span_singleton_two_int :
    ¬ IsCoatom ((span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)})) := by
  intro hmax
  let K : Submodule ℤ (ℤ × ℤ) := (⊤ : Submodule ℤ ℤ).prod (span ℤ {(2 : ℤ)})
  have hlt : (span ℤ {(2 : ℤ)}).prod (span ℤ {(2 : ℤ)}) < K := by
    refine lt_of_le_of_ne (prod_mono le_top le_rfl) fun h ↦ ?_
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ K := ⟨mem_top, zero_mem _⟩
    exact one_zero_notMem_prod_self span_singleton_two_int_ne_top (h.symm ▸ hmem)
  exact (isPrime_prod_top_right_iff.mpr isPrime_span_singleton_two_int).ne_top (hmax.2 K hlt)

/-! #### (3) `4ℤ ≤ ℤ`: primary and weakly primary, but neither semiprime nor prime -/

/-- The submodule $4\mathbb{Z} \le \mathbb{Z}$ is nonzero. -/
theorem span_singleton_four_int_ne_bot : span ℤ {(4 : ℤ)} ≠ ⊥ :=
  span_singleton_int_ne_bot (by decide)

/-- The submodule $4\mathbb{Z} \le \mathbb{Z}$ is proper. -/
theorem span_singleton_four_int_ne_top : span ℤ {(4 : ℤ)} ≠ ⊤ :=
  span_singleton_int_ne_top (by decide)

/-- The radical of the colon ideal $(4\mathbb{Z} :_{\mathbb{Z}} \mathbb{Z})$ equals
$2\mathbb{Z}$. -/
theorem radical_colon_univ_span_singleton_four_int :
    ((span ℤ {(4 : ℤ)}).colon Set.univ).radical = span ℤ {(2 : ℤ)} := by
  have h4 : (span ℤ {(4 : ℤ)} : Ideal ℤ) = (Ideal.span {(2 : ℤ)}) ^ 2 := by
    rw [Ideal.span_singleton_pow]
    norm_num
  rw [colon_univ, h4, Ideal.radical_pow _ (by decide)]
  exact (isSemiprime_iff_ideal.mp isSemiprime_span_singleton_two_int).2.radical

/-- The submodule $4\mathbb{Z} \le \mathbb{Z}$ is primary. -/
theorem isPrimary_span_singleton_four_int : (span ℤ {(4 : ℤ)}).IsPrimary := by
  apply isPrimary_of_isMaximal_radical_colon_univ
  rw [radical_colon_univ_span_singleton_four_int]
  exact Ideal.isMaximal_def.mpr isCoatom_span_singleton_two_int

/-- The submodule $4\mathbb{Z} \le \mathbb{Z}$ is weakly primary. -/
theorem isWeaklyPrimary_span_singleton_four_int : (span ℤ {(4 : ℤ)}).IsWeaklyPrimary :=
  isPrimary_span_singleton_four_int.isWeaklyPrimary

/-- The primary submodule $4\mathbb{Z} \le \mathbb{Z}$ is not semiprime. -/
theorem not_isSemiprime_span_singleton_four_int : ¬ (span ℤ {(4 : ℤ)}).IsSemiprime := by
  intro h
  have h4 : ((2 : ℤ) ^ 2) • (1 : ℤ) ∈ span ℤ {(4 : ℤ)} := mem_span_singleton_self 4
  have h2 : (2 : ℤ) • (1 : ℤ) ∈ span ℤ {(4 : ℤ)} := h.smul_mem_of_sq_smul_mem h4
  exact absurd (Ideal.mem_span_singleton.mp h2) (by decide)

/-- The primary submodule $4\mathbb{Z} \le \mathbb{Z}$ is not prime. -/
theorem not_isPrime_span_singleton_four_int : ¬ (span ℤ {(4 : ℤ)}).IsPrime :=
  fun h ↦ not_isSemiprime_span_singleton_four_int h.isSemiprime

/-- The submodule $4\mathbb{Z} \le \mathbb{Z}$ is not maximal. -/
theorem not_isCoatom_span_singleton_four_int : ¬ IsCoatom (span ℤ {(4 : ℤ)}) :=
  fun h ↦ not_isPrime_span_singleton_four_int (IsPrime.of_isCoatom h)

/-! #### (4) `6ℤ ≤ ℤ`: semiprime, but not weakly primary, primary, or prime -/

/-- The submodule $6\mathbb{Z} \le \mathbb{Z}$ is nonzero. -/
theorem span_singleton_six_int_ne_bot : span ℤ {(6 : ℤ)} ≠ ⊥ :=
  span_singleton_int_ne_bot (by decide)

/-- The submodule $6\mathbb{Z} \le \mathbb{Z}$ is proper. -/
theorem span_singleton_six_int_ne_top : span ℤ {(6 : ℤ)} ≠ ⊤ :=
  span_singleton_int_ne_top (by decide)

/-- The submodule $6\mathbb{Z} \le \mathbb{Z}$ is semiprime. -/
theorem isSemiprime_span_singleton_six_int : (span ℤ {(6 : ℤ)}).IsSemiprime := by
  have h3 : (span ℤ {(3 : ℤ)}).IsSemiprime :=
    IsSemiprime.of_isCoatom
      (Ideal.isMaximal_def.mp
        (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible))
  have heq : span ℤ {(6 : ℤ)} = span ℤ {(2 : ℤ)} ⊓ span ℤ {(3 : ℤ)} := by
    ext x
    simp only [mem_inf, Ideal.mem_span_singleton]
    omega
  exact heq ▸ isSemiprime_span_singleton_two_int.inf h3

/-- The semiprime submodule $6\mathbb{Z} \le \mathbb{Z}$ is not weakly primary. -/
theorem not_isWeaklyPrimary_span_singleton_six_int : ¬ (span ℤ {(6 : ℤ)}).IsWeaklyPrimary := by
  intro h
  have h6 : (2 : ℤ) • (3 : ℤ) ∈ span ℤ {(6 : ℤ)} := mem_span_singleton_self 6
  rcases h.mem_or_mem (by decide) h6 with h3 | h2
  · exact absurd (Ideal.mem_span_singleton.mp h3) (by decide)
  · rw [isSemiprime_span_singleton_six_int.isRadical_colon_univ.radical, colon_univ] at h2
    exact absurd (Ideal.mem_span_singleton.mp h2) (by decide)

/-- The semiprime submodule $6\mathbb{Z} \le \mathbb{Z}$ is not primary. -/
theorem not_isPrimary_span_singleton_six_int : ¬ (span ℤ {(6 : ℤ)}).IsPrimary :=
  fun h ↦ not_isWeaklyPrimary_span_singleton_six_int h.isWeaklyPrimary

/-- The semiprime submodule $6\mathbb{Z} \le \mathbb{Z}$ is not prime. -/
theorem not_isPrime_span_singleton_six_int : ¬ (span ℤ {(6 : ℤ)}).IsPrime :=
  fun h ↦ not_isPrimary_span_singleton_six_int h.isPrimary

/-- The submodule $6\mathbb{Z} \le \mathbb{Z}$ is not maximal. -/
theorem not_isCoatom_span_singleton_six_int : ¬ IsCoatom (span ℤ {(6 : ℤ)}) :=
  fun h ↦ not_isPrime_span_singleton_six_int (IsPrime.of_isCoatom h)

/-! #### (5) Zero submodules of `ℤ ⧸ Ideal.span {6}` and `ℤ ⧸ Ideal.span {12}` -/

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 6\mathbb{Z}$ is proper. -/
theorem bot_quotient_span_six_int_ne_top :
    (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})) ≠ ⊤ :=
  bot_quotient_ne_top_of_ne_top span_singleton_six_int_ne_top

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 6\mathbb{Z}$ is weakly primary. -/
theorem isWeaklyPrimary_bot_quotient_span_six_int :
    (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})).IsWeaklyPrimary := by
  have : Nontrivial (ℤ ⧸ Ideal.span {(6 : ℤ)}) :=
    Submodule.Quotient.nontrivial_iff.mpr span_singleton_six_int_ne_top
  exact isWeaklyPrimary_bot

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 6\mathbb{Z}$ is semiprime. -/
theorem isSemiprime_bot_quotient_span_six_int :
    (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})).IsSemiprime :=
  isSemiprime_bot_quotient_iff.mpr isSemiprime_span_singleton_six_int

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 6\mathbb{Z}$ is not primary, even though it is
both weakly primary and semiprime. -/
theorem not_isPrimary_bot_quotient_span_six_int :
    ¬ (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})).IsPrimary :=
  fun h ↦ not_isPrimary_span_singleton_six_int (isPrimary_bot_quotient_iff.mp h)

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 6\mathbb{Z}$ is not prime. -/
theorem not_isPrime_bot_quotient_span_six_int :
    ¬ (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})).IsPrime :=
  fun h ↦ not_isPrimary_bot_quotient_span_six_int h.isPrimary

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 6\mathbb{Z}$ is not maximal. -/
theorem not_isCoatom_bot_quotient_span_six_int :
    ¬ IsCoatom (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})) :=
  fun h ↦ not_isPrime_bot_quotient_span_six_int (IsPrime.of_isCoatom h)

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 12\mathbb{Z}$ is proper. -/
theorem bot_quotient_span_twelve_int_ne_top :
    (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)})) ≠ ⊤ :=
  bot_quotient_ne_top_of_ne_top (span_singleton_int_ne_top (by decide))

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 12\mathbb{Z}$ is weakly primary. -/
theorem isWeaklyPrimary_bot_quotient_span_twelve_int :
    (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)})).IsWeaklyPrimary := by
  have : Nontrivial (ℤ ⧸ Ideal.span {(12 : ℤ)}) :=
    Submodule.Quotient.nontrivial_iff.mpr (span_singleton_int_ne_top (by decide))
  exact isWeaklyPrimary_bot

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 12\mathbb{Z}$ is not primary. -/
theorem not_isPrimary_bot_quotient_span_twelve_int :
    ¬ (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)})).IsPrimary := by
  rw [isPrimary_bot_quotient_iff]
  intro h
  have h12 : (3 : ℤ) • (4 : ℤ) ∈ Ideal.span {(12 : ℤ)} := mem_span_singleton_self 12
  rcases h.mem_or_mem h12 with h4 | h3
  · exact absurd (Ideal.mem_span_singleton.mp h4) (by decide)
  · rw [colon_univ] at h3
    obtain ⟨n, hn⟩ := h3
    have hdvd2 : (2 : ℤ) ∣ (3 : ℤ) ^ n :=
      dvd_trans (by decide : (2 : ℤ) ∣ 12) (Ideal.mem_span_singleton.mp hn)
    exact absurd (Int.prime_two.dvd_of_dvd_pow hdvd2) (by decide)

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 12\mathbb{Z}$ is not semiprime. -/
theorem not_isSemiprime_bot_quotient_span_twelve_int :
    ¬ (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)})).IsSemiprime := by
  rw [isSemiprime_bot_quotient_iff]
  intro h
  have h12 : ((2 : ℤ) ^ 2) • (3 : ℤ) ∈ Ideal.span {(12 : ℤ)} := mem_span_singleton_self 12
  have h6 : (2 : ℤ) • (3 : ℤ) ∈ Ideal.span {(12 : ℤ)} := h.smul_mem_of_sq_smul_mem h12
  exact absurd (Ideal.mem_span_singleton.mp h6) (by decide)

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 12\mathbb{Z}$ is not prime. -/
theorem not_isPrime_bot_quotient_span_twelve_int :
    ¬ (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)})).IsPrime :=
  fun h ↦ not_isPrimary_bot_quotient_span_twelve_int h.isPrimary

/-- The zero $\mathbb{Z}$-submodule of $\mathbb{Z} / 12\mathbb{Z}$ is not maximal. -/
theorem not_isCoatom_bot_quotient_span_twelve_int :
    ¬ IsCoatom (⊥ : Submodule ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)})) :=
  fun h ↦ not_isPrime_bot_quotient_span_twelve_int (IsPrime.of_isCoatom h)

end SeparatingIntWitnesses

end Submodule
