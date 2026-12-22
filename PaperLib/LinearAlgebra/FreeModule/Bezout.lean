/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import PaperLib.LinearAlgebra.Submodule.Saturation

import Mathlib.Algebra.Polynomial.Coeff
import PaperLib.RingTheory.Bezout.Basic
import TauCeti.Algebra.Module.Primitive.Basic
import TauCeti.Algebra.Module.Primitive.Matrix
import TauCeti.Algebra.Module.Primitive.Rational
import TauCeti.Algebra.Module.Primitive.SingleRelation
import TauCeti.Algebra.Module.Primitive.Submodule
import TauCeti.Algebra.Module.Primitive.TensorProduct
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Freeness of Finitely Generated Submodules and Torsion-Free Modules over Bézout Rings

Over an associative unital ring `R` without zero divisors in which every finitely generated left
ideal is principal (`[Ring R] [NoZeroDivisors R] [IsBezout R]`), coordinate projection and
retraction of principal coordinate images prove by induction on `m` that every finitely generated
left `R`-submodule `N` of `Fin m → R` admits a finite left `R`-basis of size `r ≤ m`. Taking finite
coordinate supports lifts this result to finitely generated submodules of arbitrary (possibly
infinite-rank) free and projective left `R`-modules, shows that every finitely generated projective
left `R`-module (and every finitely generated module injecting into a projective module) is free,
and deduces `StrongRankCondition R` whenever `R` has `InvariantBasisNumber R`.

When `R` is a commutative Bézout integral domain (`[CommRing R] [IsDomain R] [IsBezout R]`), any
finitely generated torsion-free `R`-module embeds via scalar multiplication by a nonzero element
into the span of a maximal linearly independent subfamily of generators, yielding the four-way
Kaplansky--Bourbaki characterization (`Module.finite_bezout_tfae`) equating freeness, projectivity,
torsion-freeness, and linear embeddability into `Fin n → R`. Applying this characterization to
quotients `M ⧸ N` shows that a submodule `N` of a torsion-free `R`-module `M` with finitely
generated quotient is saturated if and only if `M ⧸ N` is free, if and only if `N` is a direct
summand of `M`. Finally, `ℚ` over `ℤ` and `(2, X)` over `Polynomial ℤ` witness the strict
necessity of finite generation and of the Bézout hypothesis, respectively. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `Submodule.FG.basisPiOfIsBezout`: chosen `Fin r`-basis (with `r ≤ m`) for any finitely
  generated submodule of `Fin m → R` over `[Ring R] [NoZeroDivisors R] [IsBezout R]`.
* `Submodule.FG.basisOfIsBezout`: chosen finite `Fin r`-basis of a finitely generated submodule of
  an arbitrary-rank free left `R`-module.
* `Module.basisOfFiniteOfIsTorsionFreeOfIsBezout`: chosen `Fin n`-basis of a finitely generated
  torsion-free module over a commutative Bézout integral domain.

## Main results

* `Submodule.FG.exists_fin_basis_pi_of_isBezout`, `Submodule.FG.basisPiOfIsBezout_def`,
  `Submodule.FG.basisPiOfIsBezout_fst_le`, `Submodule.FG.basisPiOfIsBezout_bot`: finite
  `Fin r`-basis with `r ≤ m` for any finitely generated submodule of `Fin m → R`.
* `Submodule.FG.exists_fin_basis_of_basis_of_isBezout`,
  `Submodule.FG.exists_fin_basis_of_isBezout`, `Submodule.FG.basisOfIsBezout_def`,
  `Submodule.FG.basisOfIsBezout_bot`, `Submodule.FG.free_of_isBezout`: finite basis and freeness
  for finitely generated submodules of arbitrary-rank free left `R`-modules.
* `Submodule.FG.exists_fin_basis_of_projective_of_isBezout`,
  `Submodule.FG.free_of_projective_of_isBezout`,
  `Module.Free.exists_fin_basis_of_finite_of_projective_of_isBezout`,
  `Module.Free.of_finite_of_projective_of_isBezout`, `Module.free_iff_projective_of_isBezout`,
  `Module.Free.of_injective_of_finite_of_projective_of_isBezout`: freeness of finitely generated
  submodules of projective modules, of finitely generated projective modules, and of finitely
  generated modules injecting into projective modules over noncommutative left Bézout domains.
* `IsBezout.strongRankCondition`: `[Ring R] [NoZeroDivisors R] [IsBezout R]
  [InvariantBasisNumber R]` implies `StrongRankCondition R`.
* `Module.exists_fin_basis_of_finite_of_isTorsionFree_of_isBezout`,
  `Module.basisOfFiniteOfIsTorsionFreeOfIsBezout_def`,
  `Module.basisOfFiniteOfIsTorsionFreeOfIsBezout_subsingleton`,
  `Module.free_of_finite_of_isTorsionFree_of_isBezout`: Kaplansky--Bourbaki freeness of finitely
  generated torsion-free modules over commutative Bézout domains.
* `Module.finite_bezout_tfae`, `Module.free_iff_isTorsionFree_of_isBezout`,
  `Module.projective_iff_isTorsionFree_of_isBezout`,
  `Module.free_iff_exists_injective_pi_of_isBezout`: 4-way `List.TFAE` and pairwise equivalences
  among freeness, projectivity, torsion-freeness, and linear injection into `Fin n → R`.
* `Submodule.isSaturated_tfae_of_finite_quotient_of_isBezout`,
  `Submodule.isSaturated_iff_free_quotient_of_isBezout`,
  `Submodule.isSaturated_iff_exists_isCompl_of_isBezout`,
  `Module.free_quotient_iff_exists_isCompl_of_isBezout`: splitting characterization of saturated
  submodules with finitely generated quotients over commutative Bézout domains.
* `Rat.isTorsionFree_and_not_finite_and_not_free_and_not_projective_int`: necessity of finite
  generation witnessed by `ℚ` over `ℤ`.
* `Polynomial.fg_span_two_X_int`, `Polynomial.finite_span_two_X_int`,
  `Polynomial.isTorsionFree_span_two_X_int`, `Polynomial.not_projective_span_two_X_int`,
  `Polynomial.not_free_span_two_X_int`,
  `Polynomial.not_isBezout_and_finite_isTorsionFree_not_projective_not_free_span_two_X_int`,
  `Int.exists_fg_submodule_free_and_isSaturated_isCompl_fin_two`: necessity of the Bézout
  hypothesis witnessed by `Ideal.span {2, X}` over `Polynomial ℤ` and positive witnesses over `ℤ`.

## References

* I. Kaplansky, *Elementary Divisors and Modules*, Trans. Amer. Math. Soc. 66 (1949), 464–491,
  doi:10.1090/s0002-9947-1949-0031470-3.
* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Springer-Verlag, Berlin, Ch. VII,
  §4, ISBN 3-540-19375-8, MR1080964.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics 189,
  Springer New York, NY, doi:10.1007/978-1-4612-0525-8.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer,
  doi:10.1007/978-0-85729-428-9, ISBN 1-85233-587-4.
* V. Bovdi, V. Shchedryk, *Adequacy of nonsingular matrices over commutative principal ideal
  domains*, arXiv:2209.01408 (2022) (source licensed under CC0 1.0).

## Tags

Bezout ring, free module, projective module, torsion-free module, Kaplansky-Bourbaki theorem,
strong rank condition, saturated submodule, direct summand
-/

public section

private lemma sigma_finBasis_eq_empty_of_subsingleton {R M : Type*} [Semiring R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] [Subsingleton M]
    (p : Σ r : ℕ, Module.Basis (Fin r) R M) :
    p = ⟨0, Module.Basis.empty _⟩ := by
  obtain ⟨r, b⟩ := p
  have hr : r = 0 := by
    by_contra hr0
    exact b.ne_zero ⟨0, Nat.pos_of_ne_zero hr0⟩ (Subsingleton.elim _ _)
  subst hr
  exact Sigma.eq rfl (Module.Basis.eq_of_apply_eq finZeroElim)

/-! ### Noncommutative Left Bézout Rings Without Zero Divisors -/

section NoncommBezout

/-- Left `R`-linear isomorphism between the kernel of the last-coordinate projection
`LinearMap.proj (Fin.last m) : (Fin (m + 1) → R) →ₗ[R] R` and `Fin m → R`. -/
private def kerProjLastEquiv (R : Type*) [Ring R] (m : ℕ) :
    ↥(LinearMap.ker (LinearMap.proj (R := R) (φ := fun _ : Fin (m + 1) ↦ R) (Fin.last m))) ≃ₗ[R]
      (Fin m → R) where
  toFun z i := z.val i.castSucc
  invFun f := ⟨Fin.snoc f 0, by simp [LinearMap.mem_ker]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hz : z.val (Fin.last m) = 0 := z.property
      simp [hz]
    · simp
  right_inv f := by
    ext j
    simp

private lemma exists_fin_basis_of_le_ker_projLast {R : Type*} [Ring R] {m : ℕ}
    (ih : ∀ {N : Submodule R (Fin m → R)}, N.FG → ∃ r ≤ m, Nonempty (Module.Basis (Fin r) R N))
    {S : Submodule R (Fin (m + 1) → R)} [Module.Finite R S]
    (hS : S ≤ LinearMap.ker (LinearMap.proj (Fin.last m))) :
    ∃ r ≤ m, Nonempty (Module.Basis (Fin r) R S) := by
  let π : (Fin (m + 1) → R) →ₗ[R] R := LinearMap.proj (Fin.last m)
  let eKer := kerProjLastEquiv R m
  let S' : Submodule R (Fin m → R) :=
    (S.comap (LinearMap.ker π).subtype).map eKer.toLinearMap
  let eS : S ≃ₗ[R] S' :=
    (Submodule.comapSubtypeEquivOfLe hS).symm.trans
      ((S.comap (LinearMap.ker π).subtype).equivMapOfInjective eKer.toLinearMap eKer.injective)
  have hS'_fin : Module.Finite R S' := Module.Finite.equiv eS
  obtain ⟨r, hrm, ⟨b'⟩⟩ := ih (Module.Finite.iff_fg.mp hS'_fin)
  exact ⟨r, hrm, ⟨b'.map eS.symm⟩⟩

namespace Submodule.FG

section PiCoordinate

variable {R : Type*} [Ring R] [NoZeroDivisors R] [IsBezout R]

/-- Over an associative unital ring `R` without zero divisors in which every finitely generated
left ideal is principal, every finitely generated left `R`-submodule `N` of `Fin m → R` admits a
left `R`-basis indexed by `Fin r` for some `r ≤ m`. -/
theorem exists_fin_basis_pi_of_isBezout {m : ℕ} {N : Submodule R (Fin m → R)} (hN : N.FG) :
    ∃ r ≤ m, Nonempty (Module.Basis (Fin r) R N) := by
  induction m with
  | zero =>
    have hbot : N = ⊥ := Subsingleton.elim N ⊥
    subst hbot
    exact ⟨0, le_rfl, ⟨Module.Basis.empty _⟩⟩
  | succ m ih =>
    let π : (Fin (m + 1) → R) →ₗ[R] R := LinearMap.proj (Fin.last m)
    let I : Ideal R := N.map π
    have hI_fg : I.FG := hN.map π
    have hI_prin : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hI_fg
    let g : R := Submodule.IsPrincipal.generator I
    by_cases hg0 : g = 0
    · have hI_bot : I = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr hg0
      have hN_le : N ≤ LinearMap.ker π := by
        intro z hz
        have hπz : π z ∈ I := Submodule.mem_map_of_mem hz
        rw [hI_bot, Submodule.mem_bot] at hπz
        exact hπz
      have hN_fin : Module.Finite R N := Module.Finite.iff_fg.mpr hN
      obtain ⟨r, hrm, ⟨b⟩⟩ := exists_fin_basis_of_le_ker_projLast ih hN_le
      exact ⟨r, hrm.trans (Nat.le_succ m), ⟨b⟩⟩
    · have hg_mem : g ∈ I := Submodule.IsPrincipal.generator_mem I
      obtain ⟨y, hyN, hπy⟩ := Submodule.mem_map.mp hg_mem
      have hdiv : ∀ x ∈ I, ∃ c : R, x = c * g := fun x hx ↦ by
        simpa [smul_eq_mul, g] using (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
      choose divG hdivG using hdiv
      have hdivG_unique {x : R} (hx : x ∈ I) {c : R} (hc : x = c * g) : divG x hx = c := by
        have heq : (divG x hx - c) * g = 0 := by
          rw [sub_mul, ← hdivG x hx, ← hc, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hg0)
      let K : Submodule R (Fin (m + 1) → R) := N ⊓ LinearMap.ker π
      let ρ_fun : N → K := fun z ↦
        ⟨z.val - divG (π z.val) (Submodule.mem_map_of_mem z.property) • y,
          ⟨N.sub_mem z.property (N.smul_mem _ hyN), by
            change π (z.val - divG (π z.val) (Submodule.mem_map_of_mem z.property) • y) = 0
            rw [map_sub, map_smul, hπy, smul_eq_mul,
              ← hdivG (π z.val) (Submodule.mem_map_of_mem z.property), sub_self]⟩⟩
      let ρ : N →ₗ[R] K :=
        { toFun := ρ_fun
          map_add' := fun z₁ z₂ ↦ by
            ext1
            have hc :
                divG (π (z₁.val +
                    z₂.val)) (Submodule.mem_map_of_mem (N.add_mem z₁.property z₂.property)) =
                  divG (π z₁.val) (Submodule.mem_map_of_mem z₁.property) +
                    divG (π z₂.val) (Submodule.mem_map_of_mem z₂.property) := by
              apply hdivG_unique
              rw [map_add, add_mul, ← hdivG (π z₁.val) (Submodule.mem_map_of_mem z₁.property),
                ← hdivG (π z₂.val) (Submodule.mem_map_of_mem z₂.property)]
            simp only [ρ_fun, Submodule.coe_add, hc, add_smul]
            abel
          map_smul' := fun r z ↦ by
            ext1
            have hc :
                divG (π (r • z.val)) (Submodule.mem_map_of_mem (N.smul_mem r z.property)) =
                  r * divG (π z.val) (Submodule.mem_map_of_mem z.property) := by
              apply hdivG_unique
              rw [map_smul, smul_eq_mul, mul_assoc,
                ← hdivG (π z.val) (Submodule.mem_map_of_mem z.property)]
            simp only [ρ_fun, RingHom.id_apply, Submodule.coe_smul, hc, mul_smul, smul_sub] }
      have hρ_surj : Function.Surjective ρ := fun w ↦ by
        refine ⟨⟨w.val, w.property.1⟩, ?_⟩
        ext1
        have hc0 : divG (π w.val) (Submodule.mem_map_of_mem w.property.1) = 0 := by
          apply hdivG_unique
          have hw0 : π w.val = 0 := w.property.2
          rw [hw0, zero_mul]
        simp [ρ, ρ_fun, hc0]
      have hN_fin : Module.Finite R N := Module.Finite.iff_fg.mpr hN
      have hK_fin : Module.Finite R K := Module.Finite.of_surjective ρ hρ_surj
      obtain ⟨r', hr'm, ⟨bK⟩⟩ :=
        exists_fin_basis_of_le_ker_projLast ih (S := K) inf_le_right
      let bN : Module.Basis (Fin (r' + 1)) R N :=
        Module.Basis.mkFinConsOfLE y hyN bK inf_le_left
          (fun c x hx hcx ↦ by
            have hπx : π x = 0 := hx.2
            have hπ0 : π (c • y + x) = 0 := by rw [hcx, map_zero]
            rw [map_add, map_smul, hπy, hπx, add_zero, smul_eq_mul] at hπ0
            exact (mul_eq_zero.mp hπ0).resolve_right hg0)
          (fun z hz ↦ by
            refine ⟨-divG (π z) (Submodule.mem_map_of_mem hz), ?_⟩
            rw [neg_smul, ← sub_eq_add_neg]
            exact (ρ ⟨z, hz⟩).property)
      exact ⟨r' + 1, Nat.succ_le_succ hr'm, ⟨bN⟩⟩

/-- Chosen `Fin`-indexed left `R`-basis (bundled with its finite rank `r : ℕ`) of a finitely
generated left `R`-submodule `N` of `Fin m → R` over a ring without zero divisors satisfying
`IsBezout R`. -/
noncomputable def basisPiOfIsBezout {m : ℕ} {N : Submodule R (Fin m → R)} (hN : N.FG) :
    Σ r : ℕ, Module.Basis (Fin r) R N :=
  ⟨hN.exists_fin_basis_pi_of_isBezout.choose,
    hN.exists_fin_basis_pi_of_isBezout.choose_spec.2.some⟩

/-- Definitional unfolding of `Submodule.FG.basisPiOfIsBezout`. -/
theorem basisPiOfIsBezout_def {m : ℕ} {N : Submodule R (Fin m → R)} (hN : N.FG) :
    hN.basisPiOfIsBezout =
      ⟨hN.exists_fin_basis_pi_of_isBezout.choose,
        hN.exists_fin_basis_pi_of_isBezout.choose_spec.2.some⟩ := by
  rfl

/-- The cardinality `hN.basisPiOfIsBezout.1` of the chosen basis of a finitely generated submodule
`N ≤ (Fin m → R)` is bounded above by `m`. -/
theorem basisPiOfIsBezout_fst_le {m : ℕ} {N : Submodule R (Fin m → R)} (hN : N.FG) :
    hN.basisPiOfIsBezout.1 ≤ m :=
  hN.exists_fin_basis_pi_of_isBezout.choose_spec.1

/-- On the bottom submodule `⊥` over a nontrivial left Bézout ring without zero divisors,
`Submodule.FG.basisPiOfIsBezout` produces the empty `Fin 0`-basis. -/
@[simp, grind =]
theorem basisPiOfIsBezout_bot [Nontrivial R] (m : ℕ)
    (hbot : (⊥ : Submodule R (Fin m → R)).FG) :
    hbot.basisPiOfIsBezout = ⟨0, Module.Basis.empty _⟩ :=
  sigma_finBasis_eq_empty_of_subsingleton hbot.basisPiOfIsBezout

end PiCoordinate

section FreeAndProjectiveAmbient

variable {R : Type*} [Ring R] [NoZeroDivisors R] [IsBezout R]

/-- Every finitely generated left `R`-submodule `N` of a module `M` admitting an arbitrary
(possibly infinite) left `R`-basis `b` over a left Bézout ring without zero divisors admits a
finite left `R`-basis indexed by `Fin r`. -/
theorem exists_fin_basis_of_basis_of_isBezout {ι M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) {N : Submodule R M} (hN : N.FG) :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) R N) := by
  classical
  have hN_fin : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  obtain ⟨S, hS⟩ := hN
  let J : Finset ι := S.biUnion fun s ↦ (b.repr s).support
  have hN_supp : ∀ x ∈ N, (b.repr x).support ⊆ J := by
    intro x hx
    rw [← hS] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro s hs
      exact Finset.subset_biUnion_of_mem (fun t ↦ (b.repr t).support) hs
    · simp
    · intro u v _ _ hu hv
      rw [map_add]
      exact Finsupp.support_add.trans (Finset.union_subset hu hv)
    · intro c u _ hu
      rw [map_smul]
      exact Finsupp.support_smul.trans hu
  let resJ : M →ₗ[R] (J → R) :=
    { toFun := fun x j ↦ b.repr x j.val
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
  let resN : N →ₗ[R] (J → R) := resJ.comp N.subtype
  have hresN_inj : Function.Injective resN := by
    intro x y hxy
    apply Subtype.ext
    apply b.repr.injective
    ext i
    by_cases hi : i ∈ J
    · exact congrFun hxy ⟨i, hi⟩
    · have hx0 : b.repr x.val i = 0 :=
        Finsupp.notMem_support_iff.mp fun hmem ↦ hi (hN_supp x.val x.property hmem)
      have hy0 : b.repr y.val i = 0 :=
        Finsupp.notMem_support_iff.mp fun hmem ↦ hi (hN_supp y.val y.property hmem)
      rw [hx0, hy0]
  let eFin : (J → R) ≃ₗ[R] (Fin J.card → R) :=
    LinearEquiv.funCongrLeft R R J.equivFin.symm
  let f : N →ₗ[R] (Fin J.card → R) := eFin.toLinearMap.comp resN
  have hf_inj : Function.Injective f := eFin.injective.comp hresN_inj
  have hrange_fg : (LinearMap.range f).FG := by
    rw [← Submodule.map_top]
    exact (Module.Finite.fg_top (R := R) (M := N)).map f
  obtain ⟨r, _, ⟨br⟩⟩ := hrange_fg.exists_fin_basis_pi_of_isBezout
  exact ⟨r, ⟨br.map (LinearEquiv.ofInjective f hf_inj).symm⟩⟩

/-- Every finitely generated left `R`-submodule `N` of an arbitrary (possibly infinitely generated)
free left `R`-module `M` over a left Bézout ring without zero divisors admits a finite left
`R`-basis indexed by `Fin r`. -/
theorem exists_fin_basis_of_isBezout {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    {N : Submodule R M} (hN : N.FG) :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) R N) :=
  hN.exists_fin_basis_of_basis_of_isBezout (Module.Free.chooseBasis R M)

/-- Chosen finite `Fin r`-indexed left `R`-basis of a finitely generated submodule `N` of an
arbitrary free left `R`-module `M` over a left Bézout ring without zero divisors. -/
noncomputable def basisOfIsBezout {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    {N : Submodule R M} (hN : N.FG) :
    Σ r : ℕ, Module.Basis (Fin r) R N :=
  ⟨hN.exists_fin_basis_of_isBezout.choose, hN.exists_fin_basis_of_isBezout.choose_spec.some⟩

/-- Definitional unfolding of `Submodule.FG.basisOfIsBezout`. -/
theorem basisOfIsBezout_def {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    {N : Submodule R M} (hN : N.FG) :
    hN.basisOfIsBezout =
      ⟨hN.exists_fin_basis_of_isBezout.choose,
        hN.exists_fin_basis_of_isBezout.choose_spec.some⟩ := by
  rfl

/-- On the bottom submodule `⊥` of a free module over a nontrivial left Bézout ring without zero
divisors, `Submodule.FG.basisOfIsBezout` yields the empty `Fin 0`-basis. -/
@[simp, grind =]
theorem basisOfIsBezout_bot [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] (hbot : (⊥ : Submodule R M).FG) :
    hbot.basisOfIsBezout = ⟨0, Module.Basis.empty _⟩ :=
  sigma_finBasis_eq_empty_of_subsingleton hbot.basisOfIsBezout

/-- Every finitely generated left `R`-submodule of an arbitrary free left `R`-module over a left
Bézout ring without zero divisors is free. -/
theorem free_of_isBezout {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    {N : Submodule R M} (hN : N.FG) : Module.Free R N :=
  Module.Free.of_basis hN.basisOfIsBezout.2

/-- Every finitely generated left `R`-submodule `N` of a projective left `R`-module `P` over a
left Bézout ring without zero divisors admits a finite left `R`-basis indexed by `Fin r`. -/
theorem exists_fin_basis_of_projective_of_isBezout {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Projective R P] {N : Submodule R P} (hN : N.FG) :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) R N) := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
  obtain ⟨r, ⟨b⟩⟩ := (hN.map s).exists_fin_basis_of_isBezout
  exact ⟨r, ⟨b.map (N.equivMapOfInjective s hs.injective).symm⟩⟩

/-- Every finitely generated left `R`-submodule of a projective left `R`-module over a left Bézout
ring without zero divisors is free. -/
theorem free_of_projective_of_isBezout {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Projective R P] {N : Submodule R P} (hN : N.FG) : Module.Free R N := by
  obtain ⟨_, ⟨b⟩⟩ := hN.exists_fin_basis_of_projective_of_isBezout
  exact Module.Free.of_basis b

end FreeAndProjectiveAmbient

end Submodule.FG

namespace Module.Free

variable {R M P : Type*} [Ring R] [NoZeroDivisors R] [IsBezout R]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

/-- Every finitely generated projective left `R`-module `P` over a left Bézout ring without zero
divisors admits a finite left `R`-basis indexed by `Fin r`. -/
theorem exists_fin_basis_of_finite_of_projective_of_isBezout [Module.Finite R P]
    [Module.Projective R P] :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) R P) := by
  have htop : (⊤ : Submodule R P).FG := Module.Finite.fg_top
  obtain ⟨r, ⟨b⟩⟩ := htop.exists_fin_basis_of_projective_of_isBezout
  exact ⟨r, ⟨b.map (LinearEquiv.ofTop ⊤ rfl)⟩⟩

/-- Every finitely generated projective left `R`-module over a left Bézout ring without zero
divisors is free. -/
theorem of_finite_of_projective_of_isBezout [Module.Finite R P] [Module.Projective R P] :
    Module.Free R P := by
  obtain ⟨_, ⟨b⟩⟩ := exists_fin_basis_of_finite_of_projective_of_isBezout (R := R) (P := P)
  exact Module.Free.of_basis b

/-- Any finitely generated left `R`-module `M` admitting an injective `R`-linear homomorphism into
a projective left `R`-module `P` over a left Bézout ring without zero divisors is free. -/
theorem of_injective_of_finite_of_projective_of_isBezout [Module.Finite R M]
    [Module.Projective R P] (f : M →ₗ[R] P) (hf : Function.Injective f) :
    Module.Free R M := by
  have hfg : (LinearMap.range f).FG := by
    rw [← Submodule.map_top]
    exact (Module.Finite.fg_top (R := R) (M := M)).map f
  have : Module.Free R (LinearMap.range f) := hfg.free_of_projective_of_isBezout
  exact Module.Free.of_equiv (LinearEquiv.ofInjective f hf).symm

end Module.Free

namespace Module

variable {R P : Type*} [Ring R] [NoZeroDivisors R] [IsBezout R]
  [AddCommGroup P] [Module R P] [Module.Finite R P]

/-- Over a left Bézout ring without zero divisors, a finitely generated left `R`-module is free if
and only if it is projective. -/
theorem free_iff_projective_of_isBezout : Module.Free R P ↔ Module.Projective R P :=
  ⟨fun _ ↦ Module.Projective.of_free, fun _ ↦ Module.Free.of_finite_of_projective_of_isBezout⟩

end Module

namespace IsBezout

/-- Every left Bézout ring without zero divisors that has invariant basis number satisfies the
strong rank condition (`StrongRankCondition R`). -/
theorem strongRankCondition {R : Type*} [Ring R] [NoZeroDivisors R] [IsBezout R]
    [InvariantBasisNumber R] : StrongRankCondition R := by
  refine (strongRankCondition_iff_succ R).mpr fun m f hf ↦ ?_
  have hfg : (LinearMap.range f).FG := by
    rw [← Submodule.map_top]
    exact (Module.Finite.fg_top (R := R) (M := Fin (m + 1) → R)).map f
  obtain ⟨r, hrm, ⟨br⟩⟩ := hfg.exists_fin_basis_pi_of_isBezout
  let b1 : Module.Basis (Fin (m + 1)) R (LinearMap.range f) :=
    (Pi.basisFun R (Fin (m + 1))).map (LinearEquiv.ofInjective f hf)
  have hcard : Cardinal.lift (Cardinal.mk (Fin (m + 1))) = Cardinal.lift (Cardinal.mk (Fin r)) :=
    mk_eq_mk_of_basis b1 br
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Nat.cast_inj] at hcard
  omega

end IsBezout

end NoncommBezout

/-! ### Kaplansky--Bourbaki Theorem and Saturated Splitting over Commutative Bézout Domains -/

section CommBezoutDomain

namespace Module

variable {R M : Type*} [CommRing R] [IsDomain R] [IsBezout R]
  [AddCommGroup M] [Module R M]

/-- **Kaplansky--Bourbaki theorem (finite basis form)**: over a commutative Bézout integral domain
`R`, every finitely generated torsion-free `R`-module `M` admits an `R`-basis indexed by `Fin n`
for some `n : ℕ`. -/
theorem exists_fin_basis_of_finite_of_isTorsionFree_of_isBezout [Module.Finite R M]
    [Module.IsTorsionFree R M] :
    ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R M) := by
  classical
  obtain ⟨_, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨I, hI_indep, a, ha0, ha_mem⟩ := exists_linearIndepOn_smul_mem_span hs
  let F : Submodule R M := Submodule.span R (Set.range (s ∘ Subtype.val : I → M))
  let bF : Module.Basis I R F := Module.Basis.span hI_indep
  have : Module.Free R F := Module.Free.of_basis bF
  let φ : M →ₗ[R] M := LinearMap.lsmul R M a
  have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp (LinearMap.ker_lsmul ha0)
  have hrange_le : LinearMap.range φ ≤ F := by
    rintro _ ⟨m, rfl⟩
    exact Submodule.span_mono (Set.image_eq_range s I).subset (ha_mem m)
  let L : Submodule R F := (LinearMap.range φ).comap F.subtype
  let eML : M ≃ₗ[R] L :=
    (LinearEquiv.ofInjective φ hφ_inj).trans (Submodule.comapSubtypeEquivOfLe hrange_le).symm
  have hL_fin : Module.Finite R L := Module.Finite.equiv eML
  obtain ⟨n, ⟨bL⟩⟩ := (Module.Finite.iff_fg.mp hL_fin).exists_fin_basis_of_isBezout
  exact ⟨n, ⟨bL.map eML.symm⟩⟩

/-- Chosen `Fin n`-indexed `R`-basis of a finitely generated torsion-free module `M` over a
commutative Bézout integral domain `R`. -/
noncomputable def basisOfFiniteOfIsTorsionFreeOfIsBezout [Module.Finite R M]
    [Module.IsTorsionFree R M] :
    Σ n : ℕ, Module.Basis (Fin n) R M :=
  ⟨(exists_fin_basis_of_finite_of_isTorsionFree_of_isBezout (R := R) (M := M)).choose,
    (exists_fin_basis_of_finite_of_isTorsionFree_of_isBezout (R := R) (M := M)).choose_spec.some⟩

/-- Definitional unfolding of `Module.basisOfFiniteOfIsTorsionFreeOfIsBezout`. -/
theorem basisOfFiniteOfIsTorsionFreeOfIsBezout_def [Module.Finite R M]
    [Module.IsTorsionFree R M] :
    basisOfFiniteOfIsTorsionFreeOfIsBezout (R := R) (M := M) =
      ⟨(exists_fin_basis_of_finite_of_isTorsionFree_of_isBezout (R := R) (M := M)).choose,
        (exists_fin_basis_of_finite_of_isTorsionFree_of_isBezout
          (R := R) (M := M)).choose_spec.some⟩ := by
  rfl

/-- On a subsingleton module `M` over a commutative Bézout integral domain `R`,
`Module.basisOfFiniteOfIsTorsionFreeOfIsBezout` returns the empty `Fin 0`-basis. -/
@[simp, grind =]
theorem basisOfFiniteOfIsTorsionFreeOfIsBezout_subsingleton [Subsingleton M] [Module.Finite R M]
    [Module.IsTorsionFree R M] :
    basisOfFiniteOfIsTorsionFreeOfIsBezout (R := R) (M := M) = ⟨0, Module.Basis.empty _⟩ :=
  sigma_finBasis_eq_empty_of_subsingleton _

/-- **Kaplansky--Bourbaki theorem**: over a commutative Bézout integral domain `R`, every finitely
generated torsion-free `R`-module is free. -/
theorem free_of_finite_of_isTorsionFree_of_isBezout [Module.Finite R M]
    [Module.IsTorsionFree R M] : Module.Free R M :=
  Module.Free.of_basis (basisOfFiniteOfIsTorsionFreeOfIsBezout (R := R) (M := M)).2

/-- **Four-way Kaplansky--Bourbaki characterization**: for a finitely generated module `M` over a
commutative Bézout integral domain `R`, the following four conditions are equivalent:
1. `Module.Free R M`;
2. `Module.Projective R M`;
3. `Module.IsTorsionFree R M`;
4. there exist `n : ℕ` and an injective `R`-linear homomorphism `M →ₗ[R] (Fin n → R)`. -/
theorem finite_bezout_tfae [Module.Finite R M] :
    List.TFAE
      [Module.Free R M,
       Module.Projective R M,
       Module.IsTorsionFree R M,
       ∃ (n : ℕ) (f : M →ₗ[R] (Fin n → R)), Function.Injective f] := by
  tfae_have 1 → 2 := fun _ ↦ Module.Projective.of_free
  tfae_have 2 → 4 := fun _ ↦ by
    obtain ⟨n, ⟨b⟩⟩ :=
      Module.Free.exists_fin_basis_of_finite_of_projective_of_isBezout (R := R) (P := M)
    exact ⟨n, b.equivFun.toLinearMap, b.equivFun.injective⟩
  tfae_have 4 → 3 := fun ⟨_, f, hf⟩ ↦
    hf.moduleIsTorsionFree f (fun _ _ ↦ map_smul f _ _)
  tfae_have 3 → 1 := fun _ ↦ free_of_finite_of_isTorsionFree_of_isBezout
  tfae_finish

/-- Over a commutative Bézout integral domain `R`, a finitely generated `R`-module `M` is free if
and only if it is torsion-free. -/
theorem free_iff_isTorsionFree_of_isBezout [Module.Finite R M] :
    Module.Free R M ↔ Module.IsTorsionFree R M :=
  (finite_bezout_tfae (R := R) (M := M)).out 1 3

/-- Over a commutative Bézout integral domain `R`, a finitely generated `R`-module `M` is
projective if and only if it is torsion-free. -/
theorem projective_iff_isTorsionFree_of_isBezout [Module.Finite R M] :
    Module.Projective R M ↔ Module.IsTorsionFree R M :=
  (finite_bezout_tfae (R := R) (M := M)).out 2 3

/-- Over a commutative Bézout integral domain `R`, a finitely generated `R`-module `M` is free if
and only if `M` embeds `R`-linearly into `Fin n → R` for some `n : ℕ`. -/
theorem free_iff_exists_injective_pi_of_isBezout [Module.Finite R M] :
    Module.Free R M ↔ ∃ (n : ℕ) (f : M →ₗ[R] (Fin n → R)), Function.Injective f :=
  (finite_bezout_tfae (R := R) (M := M)).out 1 4

end Module

namespace Submodule

variable {R M : Type*} [CommRing R] [IsDomain R] [IsBezout R]
  [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]

/-- **Splitting of saturated submodules with finitely generated quotients**: for a submodule `N` of
a torsion-free module `M` over a commutative Bézout integral domain `R` such that `M ⧸ N` is
finitely generated over `R`, the following three conditions are equivalent:
1. `N.IsSaturated`;
2. `Module.Free R (M ⧸ N)`;
3. `N` admits a direct-summand complement `K` (`∃ K : Submodule R M, IsCompl N K`). -/
theorem isSaturated_tfae_of_finite_quotient_of_isBezout (N : Submodule R M)
    [Module.Finite R (M ⧸ N)] :
    List.TFAE [N.IsSaturated, Module.Free R (M ⧸ N), ∃ K : Submodule R M, IsCompl N K] := by
  tfae_have 1 → 2 := fun hsat ↦ by
    have : Module.IsTorsionFree R (M ⧸ N) := isSaturated_iff_isTorsionFree_quotient.mp hsat
    exact Module.free_of_finite_of_isTorsionFree_of_isBezout
  tfae_have 2 → 3 := fun _ ↦ by
    obtain ⟨g, hg⟩ := N.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr N.mkQ_surjective)
    refine ⟨LinearMap.ker (LinearMap.id - g.comp N.mkQ),
      LinearMap.IsProj.isCompl (f := LinearMap.id - g.comp N.mkQ) ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩⟩
    · apply (Submodule.Quotient.mk_eq_zero N).mp
      simpa [← Submodule.mkQ_apply] using sub_eq_zero.mpr (LinearMap.congr_fun hg (N.mkQ x)).symm
    · simp [(Submodule.Quotient.mk_eq_zero N).mpr hx]
  tfae_have 3 → 1 := fun ⟨K, hK⟩ ↦ by
    have : Module.IsTorsionFree R K :=
      K.subtype_injective.moduleIsTorsionFree K.subtype (fun _ _ ↦ map_smul K.subtype _ _)
    have : Module.IsTorsionFree R (M ⧸ N) :=
      (N.quotientEquivOfIsCompl K hK).injective.moduleIsTorsionFree
        (N.quotientEquivOfIsCompl K hK).toLinearMap (fun _ _ ↦ map_smul _ _ _)
    exact isSaturated_iff_isTorsionFree_quotient.mpr ‹_›
  tfae_finish

/-- Over a commutative Bézout integral domain `R`, a submodule `N` of a torsion-free module `M`
with finitely generated quotient `M ⧸ N` is saturated if and only if `M ⧸ N` is free over `R`. -/
theorem isSaturated_iff_free_quotient_of_isBezout (N : Submodule R M) [Module.Finite R (M ⧸ N)] :
    N.IsSaturated ↔ Module.Free R (M ⧸ N) :=
  (isSaturated_tfae_of_finite_quotient_of_isBezout N).out 1 2

/-- Over a commutative Bézout integral domain `R`, a submodule `N` of a torsion-free module `M`
with finitely generated quotient `M ⧸ N` is saturated if and only if `N` admits a direct-summand
complement `K` in `M`. -/
theorem isSaturated_iff_exists_isCompl_of_isBezout (N : Submodule R M) [Module.Finite R (M ⧸ N)] :
    N.IsSaturated ↔ ∃ K : Submodule R M, IsCompl N K :=
  (isSaturated_tfae_of_finite_quotient_of_isBezout N).out 1 3

end Submodule

namespace Module

variable {R M : Type*} [CommRing R] [IsDomain R] [IsBezout R]
  [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]

/-- Over a commutative Bézout integral domain `R`, the finitely generated quotient `M ⧸ N` of a
torsion-free module `M` by a submodule `N` is free if and only if `N` admits a direct-summand
complement `K` in `M`. -/
theorem free_quotient_iff_exists_isCompl_of_isBezout (N : Submodule R M)
    [Module.Finite R (M ⧸ N)] :
    Module.Free R (M ⧸ N) ↔ ∃ K : Submodule R M, IsCompl N K :=
  (Submodule.isSaturated_tfae_of_finite_quotient_of_isBezout N).out 2 3

end Module

end CommBezoutDomain

/-! ### Necessity Witnesses and Non-Vacuity Examples -/

section NecessityWitnesses

namespace Rat

/-- **Necessity of finite generation in Kaplansky--Bourbaki**: over the Bézout domain `ℤ`, `ℚ` is
torsion-free, yet neither finitely generated, nor free, nor projective over `ℤ`. -/
theorem isTorsionFree_and_not_finite_and_not_free_and_not_projective_int :
    Module.IsTorsionFree ℤ ℚ ∧ ¬ Module.Finite ℤ ℚ ∧ ¬ Module.Free ℤ ℚ ∧
      ¬ Module.Projective ℤ ℚ := by
  have hnotFree : ¬ Module.Free ℤ ℚ := by
    intro hfree
    let b := Module.Free.chooseBasis ℤ ℚ
    have hrepr : b.repr 1 ≠ 0 :=
      fun h ↦ one_ne_zero (b.repr.injective (h.trans (map_zero _).symm))
    obtain ⟨i, _⟩ := Finsupp.support_nonempty_iff.mpr hrepr
    have hdiv : b i = (2 : ℕ) • (b i / 2) := by
      rw [two_nsmul]
      ring
    have h21 : (2 : ℕ) = 1 := (b.isPrimitive i).eq_one_of_eq_nsmul hdiv
    omega
  refine ⟨inferInstance, fun _ ↦ hnotFree Module.free_of_finite_of_isTorsionFree_of_isBezout,
    hnotFree, fun _ ↦ hnotFree
      (Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
        (LinearMap.id : ℚ →ₗ[ℤ] ℚ) Function.injective_id)⟩

end Rat

namespace Polynomial

/-- In `Polynomial ℤ`, the ideal `(2, X)` is finitely generated as an ideal (`Submodule.FG`). -/
theorem fg_span_two_X_int :
    (Ideal.span {(2 : Polynomial ℤ), Polynomial.X} : Ideal (Polynomial ℤ)).FG :=
  ⟨{2, Polynomial.X}, by simp⟩

/-- Viewed as a `Polynomial ℤ`-module, `(2, X)` is finitely generated (`Module.Finite`). -/
theorem finite_span_two_X_int :
    Module.Finite (Polynomial ℤ) (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}) :=
  Module.Finite.iff_fg.mpr fg_span_two_X_int

/-- Viewed as a `Polynomial ℤ`-module, `(2, X)` is torsion-free (`Module.IsTorsionFree`). -/
theorem isTorsionFree_span_two_X_int :
    Module.IsTorsionFree (Polynomial ℤ) (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}) :=
  (Submodule.subtype_injective _).moduleIsTorsionFree (Submodule.subtype _)
    (fun _ _ ↦ map_smul _ _ _)

/-- Over the non-Bézout Noetherian UFD `Polynomial ℤ`, the finitely generated torsion-free ideal
`(2, X)` is not projective as a `Polynomial ℤ`-module. -/
theorem not_projective_span_two_X_int :
    ¬ Module.Projective (Polynomial ℤ) (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}) := by
  intro hproj
  let m : Ideal (Polynomial ℤ) := Ideal.span {(2 : Polynomial ℤ), Polynomial.X}
  have : Module.Projective (Polynomial ℤ) m := hproj
  let u2 : m := ⟨2, Ideal.subset_span (by simp)⟩
  let uX : m := ⟨Polynomial.X, Ideal.subset_span (by simp)⟩
  let π : (Polynomial ℤ × Polynomial ℤ) →ₗ[Polynomial ℤ] m :=
    (LinearMap.toSpanSingleton (Polynomial ℤ) m u2).coprod
      (LinearMap.toSpanSingleton (Polynomial ℤ) m uX)
  have hπ : Function.Surjective π := by
    rintro ⟨p, hp⟩
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hp
    refine ⟨(a, b), Subtype.ext ?_⟩
    simpa [π, u2, uX, smul_eq_mul, mul_comm] using hab
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hrel : (Polynomial.X : Polynomial ℤ) • u2 = (2 : Polynomial ℤ) • uX :=
    Subtype.ext (by simp [u2, uX, smul_eq_mul, mul_comm])
  have hs_rel : Polynomial.X * (s u2).1 = 2 * (s uX).1 := by
    have h1 := congrArg (fun p : Polynomial ℤ × Polynomial ℤ ↦ p.1) (congrArg s hrel)
    simpa [map_smul, smul_eq_mul] using h1
  have hs_u2 : 2 * (s u2).1 + (s u2).2 * Polynomial.X = 2 := by
    have h := congrArg Subtype.val (DFunLike.congr_fun hs u2)
    simpa [π, u2, uX, smul_eq_mul, mul_comm (s u2).1 2] using h
  have hc1 : ((s u2).1).coeff 0 = 2 * ((s uX).1).coeff 1 := by
    have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hs_rel
    simpa [coeff_X_mul, coeff_ofNat_mul] using h
  have hc0 : 2 * ((s u2).1).coeff 0 = 2 := by
    have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hs_u2
    simpa [coeff_add, coeff_ofNat_mul, coeff_mul_X_zero] using h
  omega

/-- Over `Polynomial ℤ`, the finitely generated torsion-free ideal `(2, X)` is not a free
`Polynomial ℤ`-module. -/
theorem not_free_span_two_X_int :
    ¬ Module.Free (Polynomial ℤ) (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}) := fun _ ↦
  not_projective_span_two_X_int Module.Projective.of_free

/-- **Necessity of the Bézout condition in Kaplansky--Bourbaki and submodule freeness**: over the
Noetherian unique factorization domain `Polynomial ℤ` (`¬ IsBezout (Polynomial ℤ)`), the ideal
`Ideal.span {2, X}` is a finitely generated torsion-free submodule of the rank-one free module
`Polynomial ℤ`, yet is neither projective nor free over `Polynomial ℤ`. -/
theorem not_isBezout_and_finite_isTorsionFree_not_projective_not_free_span_two_X_int :
    ¬ IsBezout (Polynomial ℤ) ∧
      Module.Finite (Polynomial ℤ) (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}) ∧
      Module.IsTorsionFree (Polynomial ℤ) (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}) ∧
      ¬ Module.Projective (Polynomial ℤ) (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}) ∧
      ¬ Module.Free (Polynomial ℤ) (Ideal.span {(2 : Polynomial ℤ), Polynomial.X}) :=
  ⟨PaperLib.Polynomial.not_isBezout_int, finite_span_two_X_int, isTorsionFree_span_two_X_int,
    not_projective_span_two_X_int, not_free_span_two_X_int⟩

end Polynomial

section PositiveWitnesses

/-- Non-vacuous positive witness on the nontrivial Bézout domain `ℤ`: the `2`-generated submodule
of `Fin 2 → ℤ` spanned by `![2, 4]` and `![3, 6]` has a `Fin r`-basis with `r ≤ 2` and is free,
while the saturated line `Submodule.span ℤ {![1, 2]}` in `Fin 2 → ℤ` has free quotient and splits
as a direct summand. -/
theorem Int.exists_fg_submodule_free_and_isSaturated_isCompl_fin_two :
    (∃ N : Submodule ℤ (Fin 2 → ℤ),
      N ≠ ⊥ ∧ N.FG ∧ (∃ r ≤ 2, Nonempty (Module.Basis (Fin r) ℤ N)) ∧ Module.Free ℤ N) ∧
    (∃ L : Submodule ℤ (Fin 2 → ℤ),
      L ≠ ⊥ ∧ L ≠ ⊤ ∧ L.IsSaturated ∧ Module.Free ℤ ((Fin 2 → ℤ) ⧸ L) ∧
        ∃ K : Submodule ℤ (Fin 2 → ℤ), IsCompl L K) := by
  refine ⟨?_, ?_⟩
  · let v : Fin 2 → ℤ := ![2, 4]
    let w : Fin 2 → ℤ := ![3, 6]
    let N : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ {v, w}
    have hN_fg : N.FG := ⟨{v, w}, by simp [N]⟩
    have hN_ne : N ≠ ⊥ := by
      intro hbot
      have hv : v ∈ N := Submodule.subset_span (by simp)
      rw [hbot, Submodule.mem_bot] at hv
      have h0 : v 0 = 0 := congrFun hv 0
      simp [v] at h0
    exact ⟨N, hN_ne, hN_fg, hN_fg.exists_fin_basis_pi_of_isBezout, hN_fg.free_of_isBezout⟩
  · let u : Fin 2 → ℤ := ![1, 2]
    let L : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ {u}
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have hu : u ∈ L := Submodule.mem_span_singleton_self u
      rw [hbot, Submodule.mem_bot] at hu
      have h0 : u 0 = 0 := congrFun hu 0
      simp [u] at h0
    have hL_ne_top : L ≠ ⊤ := by
      intro htop
      have he : (![0, 1] : Fin 2 → ℤ) ∈ L := htop ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he
      have hc0 : c = 0 := by simpa [u] using congrFun hc 0
      have hc1 : c * 2 = 1 := by simpa [u] using congrFun hc 1
      omega
    have hL_sat : L.IsSaturated := by
      rw [Submodule.isSaturated_iff_forall_ne_zero]
      intro c hc m hcm
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hcm
      have hk0 : k = c * m 0 := by
        have h0 := congrFun hk 0
        simpa [u] using h0
      have hm1 : m 1 = 2 * m 0 := by
        have h1 := congrFun hk 1
        simp only [u, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        rw [hk0] at h1
        have hmul : c * (m 1 - 2 * m 0) = 0 := by ring_nf at h1 ⊢; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc)
      refine Submodule.mem_span_singleton.mpr ⟨m 0, ?_⟩
      ext i
      fin_cases i <;> simp [u, hm1, mul_comm]
    exact ⟨L, hL_ne_bot, hL_ne_top, hL_sat,
      (Submodule.isSaturated_iff_free_quotient_of_isBezout L).mp hL_sat,
      (Submodule.isSaturated_iff_exists_isCompl_of_isBezout L).mp hL_sat⟩

end PositiveWitnesses

end NecessityWitnesses

end
