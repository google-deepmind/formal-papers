module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Homogeneous Prime Filtrations for Graded Modules

This module develops homogeneous prime filtrations for finitely generated graded modules over
graded Noetherian commutative rings whose grading monoid is a linearly ordered cancellative
additive commutative monoid (covering $\mathbb{N}$, $\mathbb{Z}$, and lexicographically ordered
products such as $\mathbb{N}^r$).

## Main results

* `Ideal.IsHomogeneous.isPrime_of_homogeneous`: a proper homogeneous ideal is prime if and only if
  it satisfies the primality condition on pairs of homogeneous elements.
* `Submodule.IsHomogeneous.colon_singleton`: the colon ideal $(N :_R \{x\})$ of a homogeneous
  submodule $N$ by a homogeneous element $x$ is homogeneous when the grading monoid is
  right-cancellative.
* `Submodule.IsHomogeneous.sup_span_singleton`: adjoining a homogeneous element to a homogeneous
  submodule yields a homogeneous submodule.
* `Submodule.IsHomogeneous.exists_homogeneous_colon_isPrime`: every proper homogeneous submodule
  of a graded module over a graded Noetherian commutative ring admits a homogeneous element whose
  colon ideal is a homogeneous prime ideal.
* `Submodule.exists_homogeneous_prime_filtration`: every finitely generated graded module over a
  graded Noetherian commutative ring admits a finite homogeneous prime filtration
  $0 = N_0 \subset N_1 \subset \dots \subset N_k = M$ with each quotient $N_{j+1}/N_j$ generated
  by a homogeneous element $x_j$ of annihilator $P_j = (N_j :_R \{x_j\})$ homogeneous prime.
* `Submodule.exists_ne_zero_in_grade_iff_of_filtration`: characterizes nonvanishing of a graded
  piece $\mathcal{M}_n$ in terms of the homogeneous prime filtration.
* `Submodule.associatedPrimes_grade_subset_of_filtration`: every associated prime of a graded piece
  $\mathcal{M}_n$ over a base ring $R_0$ is the contraction of one of the filtration primes $P_j$.
* `Submodule.finite_iUnion_associatedPrimes_grade`: the union of associated primes over all graded
  pieces $\mathcal{M}_n$ is finite.

All proofs rely only on standard Lean axioms.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Section 1.5, Proposition 1.5.6 and
  Corollary 1.5.7.
* H. Matsumura, *Commutative Ring Theory*, Section 6.
* Aldo Conca, *A note on the 𝑉-invariant*, arXiv:2401.00022 (2024) (source licensed under CC BY
  4.0).
-/

public section

open DirectSum

private theorem coe_decompose_of_mem_eq_ite {ι σ M : Type*} [DecidableEq ι] [AddCommMonoid M]
    [SetLike σ M] [AddSubmonoidClass σ M] (ℳ : ι → σ) [DirectSum.Decomposition ℳ]
    {i k : ι} {x : M} (hx : x ∈ ℳ i) :
    (DirectSum.decompose ℳ x k : M) = if i = k then x else 0 := by
  rw [DirectSum.decompose_of_mem ℳ hx]
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik, DirectSum.of_eq_of_ne i k _ (Ne.symm hik)]

private theorem coe_decompose_sum {ι κ σ M : Type*} [DecidableEq ι] [AddCommMonoid M]
    [SetLike σ M] [AddSubmonoidClass σ M] (ℳ : ι → σ) [DirectSum.Decomposition ℳ]
    (s : Finset κ) (f : κ → M) (k : ι) :
    (DirectSum.decompose ℳ (∑ i ∈ s, f i) k : M) = ∑ i ∈ s, (DirectSum.decompose ℳ (f i) k : M) :=
  map_sum (AddMonoidHom.mk ⟨fun x : M ↦ (DirectSum.decompose ℳ x k : M), by simp⟩
    fun _ _ ↦ by simp) f s

private theorem coe_decompose_smul_eq_sum {ι σA σM R M : Type*} [DecidableEq ι] [AddMonoid ι]
    [Semiring R] [AddCommMonoid M] [Module R M]
    [SetLike σA R] [AddSubmonoidClass σA R] [SetLike σM M] [AddSubmonoidClass σM M]
    (𝒜 : ι → σA) (ℳ : ι → σM) [GradedRing 𝒜] [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] [∀ i (x : 𝒜 i), Decidable (x ≠ 0)]
    {d : ι} {x : M} (hx : x ∈ ℳ d) (r : R) (k : ι) :
    (DirectSum.decompose ℳ (r • x) k : M) =
      ∑ i ∈ (DirectSum.decompose 𝒜 r).support,
        if i + d = k then (DirectSum.decompose 𝒜 r i : R) • x else 0 := by
  have hr : r = ∑ i ∈ (DirectSum.decompose 𝒜 r).support, (DirectSum.decompose 𝒜 r i : R) := by
    simpa [DFinsupp.sum] using (DirectSum.sum_support_decompose 𝒜 r).symm
  conv_lhs => rw [hr, Finset.sum_smul]
  rw [coe_decompose_sum]
  refine Finset.sum_congr rfl fun i _ ↦
    coe_decompose_of_mem_eq_ite ℳ (SetLike.GradedSMul.smul_mem
      (DirectSum.decompose 𝒜 r i).property hx)

namespace Ideal.IsHomogeneous

/-- A proper homogeneous ideal in a commutative ring graded by a linearly ordered cancellative
additive commutative monoid is prime if and only if it satisfies the primality test on pairs of
homogeneous elements. -/
theorem isPrime_of_homogeneous {ι σ R : Type*} [AddCommMonoid ι] [LinearOrder ι]
    [IsOrderedCancelAddMonoid ι] [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R]
    {𝒜 : ι → σ} [GradedRing 𝒜] {P : Ideal R} (hP : P.IsHomogeneous 𝒜) (hP_ne : P ≠ ⊤) :
    P.IsPrime ↔ ∀ ⦃i j : ι⦄ ⦃a b : R⦄, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ P → a ∈ P ∨ b ∈ P := by
  refine ⟨fun hprime _ _ _ _ _ _ hab ↦ hprime.mem_or_mem hab,
    fun hhom ↦ ⟨hP_ne, fun {x y} hxy ↦ ?_⟩⟩
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hx, hy⟩
  have hsum : ∀ z : R, z = ∑ i ∈ (DirectSum.decompose 𝒜 z).support,
      (DirectSum.decompose 𝒜 z i : R) := fun z ↦ by
    simpa [DFinsupp.sum] using (DirectSum.sum_support_decompose 𝒜 z).symm
  have hmax : ∀ z : R, z ∉ P → ∃ i₀ ∈ (DirectSum.decompose 𝒜 z).support,
      (DirectSum.decompose 𝒜 z i₀ : R) ∉ P ∧
      ∀ i : ι, i₀ < i → (DirectSum.decompose 𝒜 z i : R) ∈ P := by
    intro z hz
    let S : Finset ι := (DirectSum.decompose 𝒜 z).support.filter
      fun i ↦ (DirectSum.decompose 𝒜 z i : R) ∉ P
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hz; rw [hsum z]
      refine Ideal.sum_mem P fun i hi ↦ ?_
      by_contra hni
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hni⟩
      simp [hempty] at this
    refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).1,
      (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun i hi ↦ ?_⟩
    by_cases hsupp : i ∈ (DirectSum.decompose 𝒜 z).support
    · by_contra hni
      exact not_lt_of_ge (Finset.le_max' S i (Finset.mem_filter.mpr ⟨hsupp, hni⟩)) hi
    · have hzero : DirectSum.decompose 𝒜 z i = 0 := by simpa [DFinsupp.mem_support_iff] using hsupp
      simp [hzero]
  obtain ⟨i₀, hi₀_supp, hi₀_not, hx_gt⟩ := hmax x hx
  obtain ⟨j₀, hj₀_supp, hj₀_not, hy_gt⟩ := hmax y hy
  have hx_sum := hsum x
  have hy_sum := hsum y
  have hcomp_mem : (DirectSum.decompose 𝒜 (x * y) (i₀ + j₀) : R) ∈ P :=
    (hP.mem_iff.mp hxy) (i₀ + j₀)
  let Sprod := (DirectSum.decompose 𝒜 x).support ×ˢ (DirectSum.decompose 𝒜 y).support
  have hcomp_eq : (DirectSum.decompose 𝒜 (x * y) (i₀ + j₀) : R) =
      ∑ p ∈ Sprod, if p.1 + p.2 = i₀ + j₀ then
        (DirectSum.decompose 𝒜 x p.1 : R) * (DirectSum.decompose 𝒜 y p.2 : R) else 0 := by
    conv_lhs => rw [hx_sum, hy_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [coe_decompose_sum]
    refine Finset.sum_congr rfl fun p _ ↦ coe_decompose_of_mem_eq_ite 𝒜
      (SetLike.GradedMul.mul_mem (DirectSum.decompose 𝒜 x p.1).property
        (DirectSum.decompose 𝒜 y p.2).property)
  have hsplit : (DirectSum.decompose 𝒜 (x * y) (i₀ + j₀) : R) =
      (DirectSum.decompose 𝒜 x i₀ : R) * (DirectSum.decompose 𝒜 y j₀ : R) +
      ∑ p ∈ Sprod.erase (i₀, j₀), if p.1 + p.2 = i₀ + j₀ then
        (DirectSum.decompose 𝒜 x p.1 : R) * (DirectSum.decompose 𝒜 y p.2 : R) else 0 := by
    rw [hcomp_eq, ← Finset.add_sum_erase _ _ (Finset.mk_mem_product hi₀_supp hj₀_supp)]
    simp [Sprod]
  have hrest_mem :
      (∑ p ∈ Sprod.erase (i₀, j₀), if p.1 + p.2 = i₀ + j₀ then
        (DirectSum.decompose 𝒜 x p.1 : R) * (DirectSum.decompose 𝒜 y p.2 : R) else 0) ∈ P := by
    refine Ideal.sum_mem P fun p hp ↦ ?_
    split_ifs with hsum
    · have hp_ne : p ≠ (i₀, j₀) := (Finset.mem_erase.mp hp).1
      rcases lt_or_ge i₀ p.1 with hi | hi
      · exact P.mul_mem_right _ (hx_gt p.1 hi)
      · rcases lt_or_ge j₀ p.2 with hj | hj
        · exact P.mul_mem_left _ (hy_gt p.2 hj)
        · exfalso
          rcases eq_or_lt_of_le hi with hi_eq | hi_lt
          · rcases eq_or_lt_of_le hj with hj_eq | hj_lt
            · exact hp_ne (Prod.ext hi_eq hj_eq)
            · exact ne_of_lt (by rw [hi_eq]; exact add_lt_add_of_le_of_lt le_rfl hj_lt) hsum
          · exact ne_of_lt (add_lt_add_of_lt_of_le hi_lt hj) hsum
    · exact P.zero_mem
  have hprod_mem :
      (DirectSum.decompose 𝒜 x i₀ : R) * (DirectSum.decompose 𝒜 y j₀ : R) ∈ P := by
    have hsub := P.sub_mem hcomp_mem hrest_mem
    rw [hsplit, add_sub_cancel_right] at hsub
    exact hsub
  rcases hhom (DirectSum.decompose 𝒜 x i₀).property
    (DirectSum.decompose 𝒜 y j₀).property hprod_mem with h1 | h2
  · exact hi₀_not h1
  · exact hj₀_not h2

end Ideal.IsHomogeneous

namespace Submodule.IsHomogeneous

/-- The colon ideal of a homogeneous submodule by a homogeneous element is homogeneous when the
grading monoid is right-cancellative. -/
theorem colon_singleton {ι σA σM R M : Type*} [DecidableEq ι] [AddMonoid ι] [IsRightCancelAdd ι]
    [CommSemiring R] [AddCommMonoid M] [Module R M]
    [SetLike σA R] [AddSubmonoidClass σA R] [SetLike σM M] [AddSubmonoidClass σM M]
    {𝒜 : ι → σA} {ℳ : ι → σM} [GradedRing 𝒜] [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] {N : Submodule R M} (hN : N.IsHomogeneous ℳ)
    {d : ι} {x : M} (hx : x ∈ ℳ d) :
    (N.colon {x} : Ideal R).IsHomogeneous 𝒜 := by
  classical
  intro i r hr
  rw [Submodule.mem_colon_singleton] at hr ⊢
  have hcomp : (DirectSum.decompose ℳ (r • x) (i + d) : M) =
      (DirectSum.decompose 𝒜 r i : R) • x := by
    rw [coe_decompose_smul_eq_sum 𝒜 ℳ hx r (i + d)]
    have hsimp :
        (∑ k ∈ (DirectSum.decompose 𝒜 r).support,
          if k + d = i + d then (DirectSum.decompose 𝒜 r k : R) • x else 0) =
        ∑ k ∈ (DirectSum.decompose 𝒜 r).support,
          if k = i then (DirectSum.decompose 𝒜 r k : R) • x else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [add_left_inj]
    rw [hsimp, Finset.sum_ite_eq']
    split_ifs with hsupp
    · rfl
    · have hzero : DirectSum.decompose 𝒜 r i = 0 := by simpa [DFinsupp.mem_support_iff] using hsupp
      simp [hzero]
  rw [← hcomp]
  exact hN (i + d) hr

/-- Adjoining a homogeneous element to a homogeneous submodule produces a homogeneous submodule. -/
theorem sup_span_singleton {ι σA σM R M : Type*} [DecidableEq ι] [AddMonoid ι]
    [Semiring R] [AddCommMonoid M] [Module R M]
    [SetLike σA R] [AddSubmonoidClass σA R] [SetLike σM M] [AddSubmonoidClass σM M]
    {𝒜 : ι → σA} {ℳ : ι → σM} [GradedRing 𝒜] [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] {N : Submodule R M} (hN : N.IsHomogeneous ℳ)
    {d : ι} {x : M} (hx : x ∈ ℳ d) :
    (N ⊔ Submodule.span R {x}).IsHomogeneous ℳ := by
  classical
  intro k y hy
  rw [Submodule.mem_sup] at hy
  rcases hy with ⟨z, hz, w, hw, rfl⟩
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨r, rfl⟩
  have hadd : (DirectSum.decompose ℳ (z + r • x) k : M) =
      (DirectSum.decompose ℳ z k : M) + (DirectSum.decompose ℳ (r • x) k : M) := by
    simp
  rw [hadd]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (hN k hz)) ?_
  rw [coe_decompose_smul_eq_sum 𝒜 ℳ hx r k]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  split_ifs
  · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · exact Submodule.zero_mem _

/-- Every proper homogeneous submodule of a graded module over a graded Noetherian commutative ring
admits a homogeneous element whose colon ideal is a homogeneous prime ideal. -/
theorem exists_homogeneous_colon_isPrime {ι σA σM R M : Type*} [AddCommMonoid ι] [LinearOrder ι]
    [IsOrderedCancelAddMonoid ι] [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [SetLike σA R] [AddSubmonoidClass σA R] [SetLike σM M] [AddSubmonoidClass σM M]
    {𝒜 : ι → σA} {ℳ : ι → σM} [GradedRing 𝒜] [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] {N : Submodule R M} (hN : N.IsHomogeneous ℳ) (hN_ne : N ≠ ⊤) :
    ∃ d : ι, ∃ x ∈ ℳ d, x ∉ N ∧ (N.colon {x}).IsPrime ∧ (N.colon {x}).IsHomogeneous 𝒜 := by
  classical
  have hx₀ : ∃ d : ι, ∃ x ∈ ℳ d, x ∉ N := by
    have hnot_all : ∃ y : M, y ∉ N := by
      by_contra hall
      push Not at hall
      apply hN_ne; ext y; simp [hall y]
    rcases hnot_all with ⟨y, hy⟩
    by_contra hall_hom
    push Not at hall_hom
    apply hy
    have hy_sum : y = ∑ d ∈ (DirectSum.decompose ℳ y).support, (DirectSum.decompose ℳ y d : M) := by
      simpa [DFinsupp.sum] using (DirectSum.sum_support_decompose ℳ y).symm
    rw [hy_sum]
    exact Submodule.sum_mem N fun d _ ↦ hall_hom d (DirectSum.decompose ℳ y d : M)
      (DirectSum.decompose ℳ y d).property
  let S : Set (Ideal R) := {I | ∃ d : ι, ∃ x ∈ ℳ d, x ∉ N ∧ I = N.colon {x}}
  have hS_ne : S.Nonempty := by
    rcases hx₀ with ⟨d, x, hxd, hxN⟩
    exact ⟨N.colon {x}, d, x, hxd, hxN, rfl⟩
  obtain ⟨P, hPS, hPmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S hS_ne
  rcases hPS with ⟨d, x, hxd, hxN, rfl⟩
  have hPhom : (N.colon {x}).IsHomogeneous 𝒜 := hN.colon_singleton hxd
  have hPne : N.colon {x} ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ N.colon {x} := by simp [htop]
    rw [Submodule.mem_colon_singleton, one_smul] at h1
    exact hxN h1
  refine ⟨d, x, hxd, hxN, ?_, hPhom⟩
  rw [hPhom.isPrime_of_homogeneous hPne]
  intro i j a b ha hb hab
  by_cases hbP : b ∈ N.colon {x}
  · exact Or.inr hbP
  · left
    have hbx_not : b • x ∉ N := by simpa [Submodule.mem_colon_singleton] using hbP
    have hcolon_mem : N.colon {b • x} ∈ S :=
      ⟨j + d, b • x, SetLike.GradedSMul.smul_mem hb hxd, hbx_not, rfl⟩
    have hle : N.colon {x} ≤ N.colon {b • x} := by
      intro r hr
      rw [Submodule.mem_colon_singleton] at hr ⊢
      rw [smul_comm]
      exact N.smul_mem b hr
    have heq : N.colon {x} = N.colon {b • x} :=
      eq_of_le_of_not_lt hle (hPmax (N.colon {b • x}) hcolon_mem)
    rw [heq, Submodule.mem_colon_singleton, ← mul_smul]
    exact Submodule.mem_colon_singleton.mp hab

end Submodule.IsHomogeneous

namespace Submodule

private theorem isHomogeneous_bot {ι σM R M : Type*} [DecidableEq ι]
    [Semiring R] [AddCommMonoid M] [Module R M]
    [SetLike σM M] [AddSubmonoidClass σM M] (ℳ : ι → σM) [DirectSum.Decomposition ℳ] :
    (⊥ : Submodule R M).IsHomogeneous ℳ := by
  intro i x hx
  rw [Submodule.mem_bot] at hx ⊢
  subst hx
  simp

private theorem exists_homogeneous_prime_filtration_from {ι σA σM R M : Type*}
    [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
    [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [SetLike σA R] [AddSubmonoidClass σA R] [SetLike σM M] [AddSubmonoidClass σM M]
    {𝒜 : ι → σA} {ℳ : ι → σM} [GradedRing 𝒜] [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] (N₀ : Submodule R M) (hN₀ : N₀.IsHomogeneous ℳ) :
    ∃ (k : ℕ) (N : Fin (k + 1) → Submodule R M) (d : Fin k → ι) (x : Fin k → M)
      (P : Fin k → Ideal R),
      N 0 = N₀ ∧
      N (Fin.last k) = ⊤ ∧
      (∀ j : Fin (k + 1), (N j).IsHomogeneous ℳ) ∧
      (∀ j : Fin k, x j ∈ ℳ (d j)) ∧
      (∀ j : Fin k, P j = (N j.castSucc).colon {x j}) ∧
      (∀ j : Fin k, (P j).IsPrime ∧ (P j).IsHomogeneous 𝒜) ∧
      (∀ j : Fin k, N j.succ = N j.castSucc ⊔ Submodule.span R {x j}) := by
  revert hN₀
  induction N₀ using IsNoetherian.induction with
  | hgt N₀ ih =>
    intro hN₀
    by_cases htop : N₀ = ⊤
    · refine ⟨0, fun _ ↦ ⊤, Fin.elim0, Fin.elim0, Fin.elim0, htop.symm, rfl,
        fun _ ↦ htop ▸ hN₀, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    · obtain ⟨d₀, x₀, hx₀_mem, hx₀_not, hP₀_prime, hP₀_hom⟩ :=
        hN₀.exists_homogeneous_colon_isPrime (𝒜 := 𝒜) htop
      let N₁ : Submodule R M := N₀ ⊔ Submodule.span R {x₀}
      have hlt : N₀ < N₁ := lt_of_le_of_ne le_sup_left fun heq ↦
        hx₀_not (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
      obtain ⟨k', N', d', x', P', hN'0, hN'top, hN'hom, hx', hP', hP'prop, hstep'⟩ :=
        ih N₁ hlt (hN₀.sup_span_singleton (𝒜 := 𝒜) hx₀_mem)
      refine ⟨k' + 1, Fin.cons N₀ N', Fin.cons d₀ d', Fin.cons x₀ x',
        Fin.cons (N₀.colon {x₀}) P', by simp, ?_, Fin.cases hN₀ hN'hom,
        Fin.cases hx₀_mem hx',
        Fin.cases (by simp) fun j' ↦ by simpa [Fin.castSucc_succ] using hP' j',
        Fin.cases ⟨hP₀_prime, hP₀_hom⟩ hP'prop,
        Fin.cases (by simpa [N₁] using hN'0) fun j' ↦ by
          simpa [Fin.castSucc_succ] using hstep' j'⟩
      rw [← Fin.succ_last, Fin.cons_succ, hN'top]

/-- Every finitely generated graded module over a commutative Noetherian ring graded by a linearly
ordered cancellative additive commutative monoid admits a finite homogeneous prime filtration. -/
theorem exists_homogeneous_prime_filtration {ι σA σM R M : Type*}
    [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
    [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [SetLike σA R] [AddSubmonoidClass σA R] [SetLike σM M] [AddSubmonoidClass σM M]
    (𝒜 : ι → σA) (ℳ : ι → σM) [GradedRing 𝒜] [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] :
    ∃ (k : ℕ) (N : Fin (k + 1) → Submodule R M) (d : Fin k → ι) (x : Fin k → M)
      (P : Fin k → Ideal R),
      N 0 = ⊥ ∧
      N (Fin.last k) = ⊤ ∧
      (∀ j : Fin (k + 1), (N j).IsHomogeneous ℳ) ∧
      (∀ j : Fin k, x j ∈ ℳ (d j)) ∧
      (∀ j : Fin k, P j = (N j.castSucc).colon {x j}) ∧
      (∀ j : Fin k, (P j).IsPrime ∧ (P j).IsHomogeneous 𝒜) ∧
      (∀ j : Fin k, N j.succ = N j.castSucc ⊔ Submodule.span R {x j}) :=
  exists_homogeneous_prime_filtration_from (𝒜 := 𝒜) (ℳ := ℳ) ⊥ (isHomogeneous_bot ℳ)

private theorem exists_filtration_step {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {k : ℕ} {N : Fin (k + 1) → Submodule R M} {y : M}
    (h0 : y ∉ N 0) (htop : y ∈ N (Fin.last k)) :
    ∃ j : Fin k, y ∉ N j.castSucc ∧ y ∈ N j.succ := by
  induction k with
  | zero => exact absurd htop h0
  | succ k ih =>
    by_cases hlast : y ∈ N (Fin.last k).castSucc
    · obtain ⟨j, hj0, hj1⟩ := ih (N := fun i ↦ N i.castSucc) h0 hlast
      exact ⟨j.castSucc, hj0, hj1⟩
    · exact ⟨Fin.last k, hlast, htop⟩

/-- Characterization of the nonvanishing of a graded piece $\mathcal{M}_n$ in terms of a
homogeneous filtration of $M$. -/
theorem exists_ne_zero_in_grade_iff_of_filtration {ι σA σM R M : Type*}
    [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [AddCommMonoid M] [Module R M]
    [SetLike σA R] [AddSubmonoidClass σA R] [SetLike σM M] [AddSubmonoidClass σM M]
    {𝒜 : ι → σA} {ℳ : ι → σM} [GradedRing 𝒜] [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ]
    {k : ℕ} {N : Fin (k + 1) → Submodule R M} {d : Fin k → ι} {x : Fin k → M}
    {P : Fin k → Ideal R}
    (hN0 : N 0 = ⊥) (hNtop : N (Fin.last k) = ⊤)
    (hNhom : ∀ j : Fin (k + 1), (N j).IsHomogeneous ℳ)
    (hx : ∀ j : Fin k, x j ∈ ℳ (d j))
    (hP : ∀ j : Fin k, P j = (N j.castSucc).colon {x j})
    (hstep : ∀ j : Fin k, N j.succ = N j.castSucc ⊔ Submodule.span R {x j})
    (n : ι) :
    (∃ y ∈ ℳ n, y ≠ 0) ↔
      ∃ j : Fin k, ∃ m : ι, m + d j = n ∧ ∃ r ∈ 𝒜 m, r ∉ P j := by
  classical
  constructor
  · rintro ⟨y, hyn, hy0⟩
    have hy_not0 : y ∉ N 0 := by simpa [hN0] using hy0
    have hy_top : y ∈ N (Fin.last k) := by simp [hNtop]
    obtain ⟨j, hj_not, hj_mem⟩ := exists_filtration_step hy_not0 hy_top
    rw [hstep j, Submodule.mem_sup] at hj_mem
    rcases hj_mem with ⟨z, hz, w, hw, rfl⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨s, rfl⟩
    have hcomp_y : (DirectSum.decompose ℳ (z + s • x j) n : M) = z + s • x j := by
      simpa using coe_decompose_of_mem_eq_ite ℳ (k := n) hyn
    have hcomp_add : (DirectSum.decompose ℳ (z + s • x j) n : M) =
        (DirectSum.decompose ℳ z n : M) + (DirectSum.decompose ℳ (s • x j) n : M) := by
      simp
    have hzs_not : (DirectSum.decompose ℳ (s • x j) n : M) ∉ N j.castSucc := by
      intro hmem
      apply hj_not
      rw [← hcomp_y, hcomp_add]
      exact Submodule.add_mem _ (hNhom j.castSucc n hz) hmem
    rw [coe_decompose_smul_eq_sum 𝒜 ℳ (hx j) s n] at hzs_not
    have hex : ∃ m ∈ (DirectSum.decompose 𝒜 s).support,
        (if m + d j = n then (DirectSum.decompose 𝒜 s m : R) • x j else 0) ∉ N j.castSucc := by
      by_contra hall
      push Not at hall
      exact hzs_not (Submodule.sum_mem _ hall)
    rcases hex with ⟨m, _, hm_not⟩
    by_cases hmd : m + d j = n
    · simp only [hmd, ↓reduceIte] at hm_not
      refine ⟨j, m, hmd, (DirectSum.decompose 𝒜 s m : R), (DirectSum.decompose 𝒜 s m).property, ?_⟩
      rw [hP j, Submodule.mem_colon_singleton]
      exact hm_not
    · simp [hmd] at hm_not
  · rintro ⟨j, m, hmd, r, hrm, hrP⟩
    refine ⟨r • x j, hmd ▸ SetLike.GradedSMul.smul_mem hrm (hx j), fun hzero ↦ hrP ?_⟩
    rw [hP j, Submodule.mem_colon_singleton, hzero]
    exact Submodule.zero_mem _

private theorem associatedPrimes_quotient_step_subset {R₀ R M : Type*}
    [CommRing R₀] [CommRing R] [Algebra R₀ R] [AddCommGroup M] [Module R₀ M] [Module R M]
    [IsScalarTower R₀ R M] {W : Submodule R₀ M} {N₁ N₂ : Submodule R M} {x : M} {P : Ideal R}
    (hP : P = N₁.colon {x}) (hPprime : P.IsPrime)
    (hstep : N₂ = N₁ ⊔ Submodule.span R {x}) :
    let L₁ : Submodule R₀ W := (N₁.restrictScalars R₀).comap W.subtype
    let L₂ : Submodule R₀ W := (N₂.restrictScalars R₀).comap W.subtype
    associatedPrimes R₀ (L₂ ⧸ L₁.comap L₂.subtype) ⊆ {P.comap (algebraMap R₀ R)} := by
  intro L₁ L₂ q hq
  rw [Set.mem_singleton_iff]
  rw [AssociatedPrimes.mem_iff] at hq
  rcases Submodule.isAssociatedPrime_def.mp hq with ⟨hq_prime, u, rfl⟩
  have hu_ne : u ≠ 0 := by
    intro hzero
    subst hzero
    rw [Submodule.colon_singleton_zero, Ideal.radical_top] at hq_prime
    exact hq_prime.ne_top rfl
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hv_not : (v.val : M) ∉ N₁ := fun hv1 ↦ hu_ne ((Submodule.Quotient.mk_eq_zero _).mpr hv1)
  have hv2 : (v.val : M) ∈ N₂ := v.property
  rw [hstep, Submodule.mem_sup] at hv2
  rcases hv2 with ⟨z, hz, w, hw, hvw⟩
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨s, rfl⟩
  have hs_not : s ∉ P := by
    rw [hP, Submodule.mem_colon_singleton]
    exact fun hsx ↦ hv_not (hvw ▸ Submodule.add_mem _ hz hsx)
  have hcolon_eq :
      (⊥ : Submodule R₀ (L₂ ⧸ L₁.comap L₂.subtype)).colon {Submodule.Quotient.mk v} =
        P.comap (algebraMap R₀ R) := by
    ext a
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_comap]
    change a • (v.val : M) ∈ N₁ ↔ algebraMap R₀ R a ∈ P
    rw [← hvw, smul_add, ← algebraMap_smul R a z, ← algebraMap_smul R a (s • x), ← mul_smul]
    rw [N₁.add_mem_iff_right (N₁.smul_mem _ hz), ← Submodule.mem_colon_singleton, ← hP]
    exact ⟨fun h ↦ (hPprime.mem_or_mem h).resolve_right hs_not, fun h ↦ P.mul_mem_right s h⟩
  rw [hcolon_eq]
  exact (hPprime.comap (algebraMap R₀ R)).radical

/-- Every associated prime of a graded piece $\mathcal{M}_n$ over a commutative base ring $R_0$ is
the contraction to $R_0$ of one of the prime ideals occurring in a prime filtration of $M$. -/
theorem associatedPrimes_grade_subset_of_filtration {ι R₀ R M : Type*}
    [CommRing R₀] [CommRing R] [Algebra R₀ R] [AddCommGroup M] [Module R₀ M] [Module R M]
    [IsScalarTower R₀ R M] (ℳ : ι → Submodule R₀ M)
    {k : ℕ} {N : Fin (k + 1) → Submodule R M} {x : Fin k → M} {P : Fin k → Ideal R}
    (hN0 : N 0 = ⊥) (hNtop : N (Fin.last k) = ⊤)
    (hP : ∀ j : Fin k, P j = (N j.castSucc).colon {x j})
    (hPprime : ∀ j : Fin k, (P j).IsPrime)
    (hstep : ∀ j : Fin k, N j.succ = N j.castSucc ⊔ Submodule.span R {x j})
    (n : ι) :
    associatedPrimes R₀ (ℳ n) ⊆ Set.range (fun j : Fin k ↦ (P j).comap (algebraMap R₀ R)) := by
  let L : Fin (k + 1) → Submodule R₀ (ℳ n) :=
    fun j ↦ ((N j).restrictScalars R₀).comap (ℳ n).subtype
  have hmono : ∀ j : Fin k, L j.castSucc ≤ L j.succ := fun j u hu ↦ by
    change (u : M) ∈ N j.succ
    rw [hstep j]
    exact Submodule.mem_sup_left hu
  have hbound : ∀ m : ℕ, (hm : m ≤ k) →
      associatedPrimes R₀ (L ⟨m, Nat.lt_succ_of_le hm⟩) ⊆
        {q | ∃ j : Fin k, j.val < m ∧ q = (P j).comap (algebraMap R₀ R)} := by
    intro m
    induction m with
    | zero =>
      intro _ q hq
      have hL0 : L 0 = ⊥ := by ext u; simp [L, hN0]
      have : Subsingleton (L ⟨0, Nat.zero_lt_succ k⟩) := by
        change Subsingleton (L 0); rw [hL0]; infer_instance
      rw [associatedPrimes.eq_empty_of_subsingleton] at hq
      exact hq.elim
    | succ m ih =>
      intro hm
      let j : Fin k := ⟨m, hm⟩
      have hsucc : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = j.succ := rfl
      have hcast : (⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩ : Fin (k + 1)) = j.castSucc := rfl
      rw [hsucc]
      let f : L j.castSucc →ₗ[R₀] L j.succ := Submodule.inclusion (hmono j)
      let g : L j.succ →ₗ[R₀] (L j.succ ⧸ (L j.castSucc).comap (L j.succ).subtype) :=
        Submodule.mkQ _
      have hf : Function.Injective f := Submodule.inclusion_injective (hmono j)
      have hfg : Function.Exact f g := by
        rw [LinearMap.exact_iff]
        ext v
        simp only [f, g, Submodule.ker_mkQ, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_range]
        exact ⟨fun hv ↦ ⟨⟨v.val, hv⟩, rfl⟩, by rintro ⟨u, rfl⟩; exact u.property⟩
      intro q hq
      rcases associatedPrimes.subset_union_of_exact hf hfg hq with hleft | hright
      · rw [← hcast] at hleft
        rcases ih (Nat.le_of_lt hm) hleft with ⟨j', hj'lt, rfl⟩
        exact ⟨j', Nat.lt_succ_of_lt hj'lt, rfl⟩
      · have hq_eq : q = (P j).comap (algebraMap R₀ R) :=
          Set.mem_singleton_iff.mp
            (associatedPrimes_quotient_step_subset (hP j) (hPprime j) (hstep j) hright)
        exact ⟨j, Nat.lt_succ_self m, hq_eq⟩
  have hLtop : L (Fin.last k) = ⊤ := by ext u; simp [L, hNtop]
  have heq_assoc : associatedPrimes R₀ (ℳ n) = associatedPrimes R₀ (L (Fin.last k)) := by
    rw [hLtop]
    exact LinearEquiv.AssociatedPrimes.eq Submodule.topEquiv.symm
  rw [heq_assoc]
  intro q hq
  rcases hbound k le_rfl hq with ⟨j, _, rfl⟩
  exact ⟨j, rfl⟩

/-- For a finitely generated graded module over a commutative Noetherian ring graded by a linearly
ordered cancellative additive commutative monoid, the union of the associated primes of all graded
pieces over a commutative base ring $R_0$ is finite. -/
theorem finite_iUnion_associatedPrimes_grade {ι σA R₀ R M : Type*}
    [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
    [CommRing R₀] [CommRing R] [Algebra R₀ R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M] [Module.Finite R M]
    [SetLike σA R] [AddSubmonoidClass σA R]
    (𝒜 : ι → σA) (ℳ : ι → Submodule R₀ M) [GradedRing 𝒜] [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] :
    (⋃ n : ι, associatedPrimes R₀ (ℳ n)).Finite := by
  obtain ⟨k, N, d, x, P, hN0, hNtop, _, _, hP, hPprop, hstep⟩ :=
    exists_homogeneous_prime_filtration 𝒜 ℳ
  refine (Set.finite_range fun j : Fin k ↦ (P j).comap (algebraMap R₀ R)).subset ?_
  intro q hq
  rcases Set.mem_iUnion.mp hq with ⟨n, hqn⟩
  exact associatedPrimes_grade_subset_of_filtration ℳ hN0 hNtop hP
    (fun j ↦ (hPprop j).1) hstep n hqn

section Example

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Non-vacuity check: the polynomial ring $\mathbb{Z}[X_0, X_1]$, regarded as an
$\mathbb{N}$-graded module over itself, admits a homogeneous prime filtration and has only finitely
many associated primes across all homogeneous components over $\mathbb{Z}$. -/
theorem exists_homogeneous_prime_filtration_mvPolynomial :
    (∃ (k : ℕ) (N : Fin (k + 1) → Submodule (MvPolynomial (Fin 2) ℤ) (MvPolynomial (Fin 2) ℤ))
      (d : Fin k → ℕ) (x : Fin k → MvPolynomial (Fin 2) ℤ)
      (P : Fin k → Ideal (MvPolynomial (Fin 2) ℤ)),
      N 0 = ⊥ ∧
      N (Fin.last k) = ⊤ ∧
      (∀ j : Fin (k + 1), (N j).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)) ∧
      (∀ j : Fin k, x j ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℤ (d j)) ∧
      (∀ j : Fin k, P j = (N j.castSucc).colon {x j}) ∧
      (∀ j : Fin k, (P j).IsPrime ∧
        (P j).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)) ∧
      (∀ j : Fin k, N j.succ = N j.castSucc ⊔ Submodule.span (MvPolynomial (Fin 2) ℤ) {x j})) ∧
    (⋃ n : ℕ, associatedPrimes ℤ (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ n)).Finite :=
  ⟨exists_homogeneous_prime_filtration
    (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
    (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ),
    finite_iUnion_associatedPrimes_grade
    (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
    (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)⟩

end Example

end Submodule

end
