module

public import PaperLib.RingTheory.LocallyFiniteDerivation.Basic

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneRentschler
import PaperLib.RingTheory.LocallyFiniteDerivation.Jordan
import PaperLib.RingTheory.LocallyFiniteDerivation.NontrivialIsotropy
import PaperLib.RingTheory.LocallyFiniteDerivation.PlaneAut
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Classification of Locally Finite Plane Derivations

Over an algebraically closed field `K` of characteristic zero, this module establishes van den
Essen's classification of nonzero locally finite `K`-derivations on `K[X_0, X_1]`
(`Derivation.isLocallyFinite_plane_classification`) alongside diagonalization of semisimple plane
derivations (`Derivation.IsSemisimple.exists_conjAlgEquiv_diag`):

1. **Diagonalization of semisimple derivations**: using an injective prime character `χ : M → Kˣ`
   on the finitely generated torsion-free `ℤ`-module `M ⊂ K` spanned by eigenvalues on generators,
   the scaling automorphism `D.eigenspaceScaleAlgEquiv` is semisimple, linearizes via
   `AlgEquiv.IsSemisimple.exists_conj_eq_diag`, and forces the conjugate derivation to map
   `X_0 ↦ α X_0` and `X_1 ↦ β X_1`.
2. **Monomial weight analysis for commuting locally nilpotent parts**: decomposing `D = D_s + D_n`
   and linearizing `D_s = α X_0 ∂_0 + β X_1 ∂_1` forces `[D_s, D_n] = 0`, constraining all
   monomials in `D_n(X_0)` and `D_n(X_1)` by `i α + j β = α` and `i α + j β = β`. Analyzing
   degenerate (`α = 0`/`β = 0`), negative-rational (`p α + q β = 0`), scalar (`α = β`), and
   positive-integer resonant (`β = m α`, `m ≥ 2`) cases yields the four normal forms.

## Main declarations

- `Derivation.IsSemisimple.exists_conjAlgEquiv_diag`.
- `Derivation.isLocallyFinite_plane_classification`.

## References

* Luis Cid, Marcelo Veloso, *On isotropy group of locally finite derivations on
  $\mathbb{K}[X,Y]$*, arXiv:2603.23709 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial DirectSum

namespace Derivation

open MvPolynomial

/-! ### 1. Diagonalization of semisimple plane derivations -/

section SemisimplePlaneDiag

private lemma prod_prime_zpow_eq_one_iff {K : Type*} [Field K] [CharZero K] (r : ℕ)
    (c : Fin r → ℤ) :
    (∏ i : Fin r, (Nat.nth Nat.Prime i : K) ^ (c i)) = 1 → c = 0 := by
  intro hprod
  let p : Fin r → ℕ := fun i ↦ Nat.nth Nat.Prime i
  have hp_prime : ∀ i : Fin r, Nat.Prime (p i) := fun i ↦
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hp_inj : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp Fin.val_injective
  have hp_ne : ∀ i : Fin r, (p i : K) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (hp_prime i).ne_zero
  let a : Fin r → ℕ := fun i ↦ (c i).toNat
  let b : Fin r → ℕ := fun i ↦ (-c i).toNat
  have hmul_eq : (∏ i : Fin r, (p i : K) ^ (b i)) = ∏ i : Fin r, (p i : K) ^ (a i) := by
    have hstep : ∀ i : Fin r, (p i : K) ^ (c i) * (p i : K) ^ (b i) = (p i : K) ^ (a i) :=
      fun i ↦ by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hp_ne i)]
        congr 1
        rcases le_total 0 (c i) with hi | hi
        · have ha : (a i : ℤ) = c i := Int.toNat_of_nonneg hi
          have hb : b i = 0 := Int.toNat_of_nonpos (neg_nonpos.mpr hi)
          omega
        · have ha : a i = 0 := Int.toNat_of_nonpos hi
          have hb : (b i : ℤ) = -c i := Int.toNat_of_nonneg (neg_nonneg.mpr hi)
          omega
    have hprod2 : (∏ i : Fin r, (p i : K) ^ (c i)) * (∏ i : Fin r, (p i : K) ^ (b i)) =
        ∏ i : Fin r, (p i : K) ^ (a i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ hstep i
    rwa [hprod, one_mul] at hprod2
  have hnat_eq : (∏ i : Fin r, p i ^ (b i)) = ∏ i : Fin r, p i ^ (a i) :=
    Nat.cast_injective (R := K) (by simpa only [Nat.cast_prod, Nat.cast_pow] using hmul_eq)
  ext j
  have hfac := congrArg (fun n : ℕ ↦ n.factorization (p j)) hnat_eq
  have hfac_eval : ∀ e : Fin r → ℕ,
      (∏ i : Fin r, p i ^ (e i)).factorization (p j) = e j := fun e ↦ by
    rw [Nat.factorization_prod (fun i _ ↦ pow_ne_zero (e i) (hp_prime i).ne_zero),
      sum_apply]
    have hterm : ∀ i : Fin r, (p i ^ (e i)).factorization (p j) = if i = j then e j else 0 :=
      fun i ↦ by
        rw [(hp_prime i).factorization_pow, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : p j ≠ p i := fun h ↦ hij (hp_inj h.symm)
          simp [hij, hne]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp
  rw [hfac_eval b, hfac_eval a] at hfac
  change c j = 0
  rcases le_total 0 (c j) with hj | hj
  · have ha : (a j : ℤ) = c j := Int.toNat_of_nonneg hj
    have hb : b j = 0 := Int.toNat_of_nonpos (neg_nonpos.mpr hj)
    omega
  · have ha : a j = 0 := Int.toNat_of_nonpos hj
    have hb : (b j : ℤ) = -c j := Int.toNat_of_nonneg (neg_nonneg.mpr hj)
    omega

private lemma exists_eigenvalue_of_diag_conj {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (M : AddSubgroup K) (hM : ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) = ⊤)
    (χ : M → Kˣ) (h0 : χ 0 = 1) (hadd : ∀ μ ν : M, χ (μ + ν) = χ μ * χ ν)
    (hχ_inj : Function.Injective χ)
    (φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {z : MvPolynomial (Fin 2) K} (hz0 : z ≠ 0) {μz : Kˣ}
    (hconj : (φ * D.eigenspaceScaleAlgEquiv M hM χ h0 hadd * φ⁻¹) z = (μz : K) • z) :
    ∃ α : K, (D.conjAlgEquiv φ) z = α • z := by
  classical
  let ED : M → Submodule K (MvPolynomial (Fin 2) K) :=
    fun μ ↦ Module.End.eigenspace D.toLinearMap (μ : K)
  have hind : iSupIndep ED :=
    (Module.End.eigenspaces_iSupIndep D.toLinearMap).comp Subtype.val_injective
  have hInt : DirectSum.IsInternal ED :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hM
  let e : (⨁ μ : M, ED μ) ≃ₗ[K] MvPolynomial (Fin 2) K :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap ED) hInt
  let y := φ.symm z
  let d := e.symm y
  have hy_sum : ∑ μ ∈ d.support, (d μ : MvPolynomial (Fin 2) K) = y := by
    have h1 : e d = y := e.apply_symm_apply y
    change DirectSum.coeLinearMap ED d = y at h1
    rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at h1
    exact h1
  have hy0 : y ≠ 0 := fun h ↦ hz0 (φ.symm.injective (by simpa [y] using h))
  have hd_ne : d ≠ 0 := fun h ↦ hy0 (by rw [← hy_sum, h, DFinsupp.support_zero, Finset.sum_empty])
  obtain ⟨α₀, hα₀⟩ := Finset.ne_empty_iff_nonempty.mp (mt DFinsupp.support_eq_empty.mp hd_ne)
  let σ := D.eigenspaceScaleAlgEquiv M hM χ h0 hadd
  have hσ_y : σ y = (μz : K) • y := by
    apply φ.injective
    change (φ * σ * φ⁻¹) z = _
    rw [hconj, _root_.map_smul, show φ y = z from φ.apply_symm_apply z]
  have hLHS : σ y = ∑ ν ∈ d.support, (χ ν : K) • (d ν : MvPolynomial (Fin 2) K) := by
    conv_lhs => rw [← hy_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    exact D.eigenspaceScaleAlgEquiv_apply_of_mem M hM χ h0 hadd ν (d ν).property
  have hRHS : (μz : K) • y = ∑ ν ∈ d.support, (μz : K) • (d ν : MvPolynomial (Fin 2) K) := by
    rw [← hy_sum, Finset.smul_sum]
  have hcomp_eq : e (∑ ν ∈ d.support, DirectSum.lof K M (fun κ ↦ ED κ) ν
      ⟨(χ ν : K) • (d ν : MvPolynomial (Fin 2) K), Submodule.smul_mem _ _ (d ν).property⟩) =
      e (∑ ν ∈ d.support, DirectSum.lof K M (fun κ ↦ ED κ) ν
      ⟨(μz : K) • (d ν : MvPolynomial (Fin 2) K), Submodule.smul_mem _ _ (d ν).property⟩) := by
    have hcoe_lof : ∀ (ν : M) (x : ED ν),
        e (DirectSum.lof K M (fun κ ↦ ED κ) ν x) = (x : MvPolynomial (Fin 2) K) := fun ν x ↦ by
      change DirectSum.coeLinearMap ED (DirectSum.lof K M (fun κ ↦ ED κ) ν x) = _
      simp
    rw [map_sum, map_sum]
    simp only [hcoe_lof]
    exact hLHS.symm.trans (hσ_y.trans hRHS)
  have hval : ∀ ν ∈ d.support, (χ ν : K) = (μz : K) := fun ν hν ↦ by
    have hsum_inj := e.injective hcomp_eq
    have hcoeff := congrArg (fun w : ⨁ κ : M, ED κ ↦ (w ν : MvPolynomial (Fin 2) K)) hsum_inj
    simp only [DirectSum.sum_apply, DirectSum.lof_eq_of, Submodule.coe_sum] at hcoeff
    have hfin : ∀ g : M → K,
        (∑ x ∈ d.support, ((DirectSum.of (fun κ ↦ ↥(ED κ)) x)
          ⟨g x • (d x : MvPolynomial (Fin 2) K), Submodule.smul_mem _ _ (d x).property⟩ ν :
            MvPolynomial (Fin 2) K)) =
        g ν • (d ν : MvPolynomial (Fin 2) K) := fun g ↦ by
      rw [Finset.sum_eq_single ν]
      · simp
      · intro κ _ hκ; simp [DirectSum.of_apply, hκ]
      · intro hnot; exact absurd hν hnot
    have hsmul : (χ ν : K) • (d ν : MvPolynomial (Fin 2) K) =
        (μz : K) • (d ν : MvPolynomial (Fin 2) K) := by
      rw [← hfin (fun κ ↦ (χ κ : K)), ← hfin (fun _ ↦ (μz : K))]
      exact hcoeff
    have hdiff0 : ((χ ν : K) - (μz : K)) • (d ν : MvPolynomial (Fin 2) K) = 0 := by
      rw [sub_smul, hsmul, sub_self]
    have hd_nu : (d ν : MvPolynomial (Fin 2) K) ≠ 0 := fun h0' ↦
      DFinsupp.mem_support_iff.mp hν (Subtype.ext h0')
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff0).resolve_right hd_nu)
  have hterm_eq : ∀ ν ∈ d.support, ν = α₀ := fun ν hν ↦
    hχ_inj (Units.ext ((hval ν hν).trans (hval α₀ hα₀).symm))
  have hy_eq : y = (d α₀ : MvPolynomial (Fin 2) K) := by
    rw [← hy_sum, Finset.sum_eq_single α₀]
    · intro ν hν hne; exact absurd (hterm_eq ν hν) hne
    · intro hnot; exact absurd hα₀ hnot
  have hy_eig : D y = (α₀ : K) • y := by
    rw [hy_eq]
    exact Module.End.mem_eigenspace_iff.mp (d α₀).property
  refine ⟨(α₀ : K), ?_⟩
  rw [conjAlgEquiv_apply]
  change φ (D y) = _
  rw [hy_eig, _root_.map_smul, show φ y = z from φ.apply_symm_apply z]

/-- **Diagonalization of Semisimple Plane Derivations**: over an algebraically closed field `K`
of characteristic zero, every semisimple `K`-derivation on `K[X_0, X_1]` is conjugate to
`α X_0 ∂_0 + β X_1 ∂_1` for some scalars `α, β ∈ K`. -/
theorem IsSemisimple.exists_conjAlgEquiv_diag {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hD : D.IsSemisimple) :
    ∃ (φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (α β : K),
      D.conjAlgEquiv φ =
        (C α * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
          (C β * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2) := by
  classical
  have hfin : ∀ i : Fin 2, ∃ s : Finset K,
      (X i : MvPolynomial (Fin 2) K) ∈ ⨆ μ ∈ s, Module.End.eigenspace D.toLinearMap μ := by
    intro i
    have hx : (X i : MvPolynomial (Fin 2) K) ∈
        ⨆ μ : K, Module.End.eigenspace D.toLinearMap μ := by
      rw [(Derivation.isSemisimple_iff D).mp hD]; exact Submodule.mem_top
    refine Submodule.iSup_induction (p := fun μ : K ↦ Module.End.eigenspace D.toLinearMap μ)
      (motive := fun y ↦ ∃ s : Finset K, y ∈ ⨆ μ ∈ s, Module.End.eigenspace D.toLinearMap μ)
      hx (fun μ z hz ↦ ⟨{μ}, Submodule.mem_iSup_of_mem μ
        (Submodule.mem_iSup_of_mem (Finset.mem_singleton_self μ) hz)⟩)
      ⟨∅, Submodule.zero_mem _⟩ ?_
    rintro _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    have hle₁ : (⨆ μ ∈ s₁, Module.End.eigenspace D.toLinearMap μ) ≤
        ⨆ μ ∈ s₁ ∪ s₂, Module.End.eigenspace D.toLinearMap μ :=
      iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_left s₂ hμ) le_rfl
    have hle₂ : (⨆ μ ∈ s₂, Module.End.eigenspace D.toLinearMap μ) ≤
        ⨆ μ ∈ s₁ ∪ s₂, Module.End.eigenspace D.toLinearMap μ :=
      iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_right s₁ hμ) le_rfl
    exact ⟨s₁ ∪ s₂, Submodule.add_mem _ (hle₁ hs₁) (hle₂ hs₂)⟩
  choose s_of hs_of using hfin
  let Λ₀ : Finset K := s_of 0 ∪ s_of 1
  let Msub : Submodule ℤ K := Submodule.span ℤ (Λ₀ : Set K)
  let M : AddSubgroup K := Msub.toAddSubgroup
  have hM_span : ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) = ⊤ := by
    let Alg : Subalgebra K (MvPolynomial (Fin 2) K) :=
      { carrier := (⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) :
          Submodule K (MvPolynomial (Fin 2) K))
        mul_mem' := fun {a b} ha hb ↦ by
          refine Submodule.iSup_induction
            (p := fun μ : M ↦ Module.End.eigenspace D.toLinearMap (μ : K))
            (motive := fun x ↦ x * b ∈ ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K))
            ha (fun μ u hu ↦ ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
            (fun _ _ h1 h2 ↦ by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
          refine Submodule.iSup_induction
            (p := fun ν : M ↦ Module.End.eigenspace D.toLinearMap (ν : K))
            (motive := fun y ↦ u * y ∈ ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K))
            hb (fun ν v hv ↦ Submodule.mem_iSup_of_mem (μ + ν) ?_)
            (by rw [mul_zero]; exact Submodule.zero_mem _)
            (fun _ _ h1 h2 ↦ by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
          rw [Module.End.mem_eigenspace_iff] at hu hv ⊢
          have hu' : D u = (μ : K) • u := hu
          have hv' : D v = (ν : K) • v := hv
          change D (u * v) = ((μ + ν : M) : K) • (u * v)
          rw [AddSubgroup.coe_add, D.leibniz, hu', hv', smul_eq_mul, smul_eq_mul,
            Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_add]
          ring
        one_mem' := Submodule.mem_iSup_of_mem (0 : M) (by
          rw [Module.End.mem_eigenspace_iff]
          change D 1 = ((0 : M) : K) • 1
          rw [AddSubgroup.coe_zero, D.map_one_eq_zero, zero_smul])
        add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        algebraMap_mem' := fun r ↦ Submodule.mem_iSup_of_mem (0 : M) (by
          rw [Module.End.mem_eigenspace_iff]
          change D (algebraMap K (MvPolynomial (Fin 2) K) r) =
            ((0 : M) : K) • algebraMap K (MvPolynomial (Fin 2) K) r
          rw [AddSubgroup.coe_zero, D.map_algebraMap, zero_smul]) }
    rw [eq_top_iff]
    have hle : (⊤ : Subalgebra K (MvPolynomial (Fin 2) K)) ≤ Alg := by
      rw [← MvPolynomial.adjoin_range_X (R := K) (σ := Fin 2), Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change X i ∈ ⨆ ν : M, Module.End.eigenspace D.toLinearMap (ν : K)
      have hsub : (⨆ μ ∈ s_of i, Module.End.eigenspace D.toLinearMap μ) ≤
          ⨆ ν : M, Module.End.eigenspace D.toLinearMap (ν : K) := by
        refine iSup₂_le fun μ hμ ↦ ?_
        have hμΛ : μ ∈ Λ₀ := by
          fin_cases i
          · exact Finset.mem_union_left _ hμ
          · exact Finset.mem_union_right _ hμ
        have hμM : μ ∈ M := Submodule.subset_span (Finset.mem_coe.mpr hμΛ)
        exact le_iSup (fun ν : M ↦ Module.End.eigenspace D.toLinearMap (ν : K)) ⟨μ, hμM⟩
      exact hsub (hs_of i)
    exact fun _ _ ↦ hle Algebra.mem_top
  have : Module.Finite ℤ Msub := Module.Finite.span_of_finite ℤ (Finset.finite_toSet Λ₀)
  obtain ⟨r, b⟩ : Σ r : ℕ, Module.Basis (Fin r) ℤ Msub := Module.basisOfFiniteTypeTorsionFree'
  let p_unit : Fin r → Kˣ := fun i ↦
    Units.mk0 (Nat.nth Nat.Prime i : K)
      (Nat.cast_ne_zero.mpr (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).ne_zero)
  let χ : M → Kˣ := fun μ ↦ ∏ i : Fin r, (p_unit i) ^ (b.repr ⟨μ.val, μ.property⟩ i)
  have hχ0 : χ 0 = 1 := by simp [χ]
  have hχadd : ∀ μ ν : M, χ (μ + ν) = χ μ * χ ν := fun μ ν ↦ by
    simp only [χ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hadd' : (⟨(μ + ν : M).val, (μ + ν).property⟩ : Msub) =
        ⟨μ.val, μ.property⟩ + ⟨ν.val, ν.property⟩ := rfl
    rw [hadd', map_add, add_apply, zpow_add]
  have hχ_inj : Function.Injective χ := by
    intro μ ν hμν
    have hdiv : χ (μ - ν) = 1 := by
      have hadd_sub := hχadd (μ - ν) ν
      rw [sub_add_cancel] at hadd_sub
      exact mul_right_cancel (hadd_sub.symm.trans (hμν ▸ (one_mul (χ ν)).symm))
    have hval1 : (∏ i : Fin r, (Nat.nth Nat.Prime i : K) ^ (b.repr ⟨(μ - ν).val, (μ -
        ν).property⟩ i)) =
        1 := by
      have hcoe := congrArg (Units.coeHom K) hdiv
      simpa only [χ, map_prod, map_zpow, Units.coeHom_apply, Units.val_mk0, p_unit,
        map_one] using hcoe
    have hc0 := prod_prime_zpow_eq_one_iff r (fun i ↦ b.repr ⟨(μ - ν).val, (μ -
        ν).property⟩ i) hval1
    have hsub0 : (⟨(μ - ν).val, (μ - ν).property⟩ : Msub) = 0 :=
      b.repr.injective (by ext i; simpa using congrFun hc0 i)
    exact sub_eq_zero.mp (Subtype.ext (congrArg Subtype.val hsub0))
  let σ := D.eigenspaceScaleAlgEquiv M hM_span χ hχ0 hχadd
  have hσ_ss : σ.IsSemisimple := by
    rw [AlgEquiv.isSemisimple_iff, eq_top_iff]
    intro a _
    have ha : a ∈ ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) := by
      rw [hM_span]; exact Submodule.mem_top
    refine Submodule.iSup_induction
      (p := fun μ : M ↦ Module.End.eigenspace D.toLinearMap (μ : K))
      (motive := fun x ↦ x ∈ ⨆ c : K, Module.End.eigenspace σ.toLinearMap c)
      ha (fun μ v hv ↦ Submodule.mem_iSup_of_mem (χ μ : K) ?_) (Submodule.zero_mem _)
      (fun _ _ hu hw ↦ Submodule.add_mem _ hu hw)
    rw [Module.End.mem_eigenspace_iff]
    exact D.eigenspaceScaleAlgEquiv_apply_of_mem M hM_span χ hχ0 hχadd μ hv
  obtain ⟨φ, μ₁, μ₂, hdiag⟩ := hσ_ss.exists_conj_eq_diag
  have hdiag0 : (φ * σ * φ⁻¹) (X 0) = (μ₁ : K) • X 0 := by
    simp [hdiag, rescaleEquiv_apply, rescale_X, smul_eq_C_mul]
  have hdiag1 : (φ * σ * φ⁻¹) (X 1) = (μ₂ : K) • X 1 := by
    simp [hdiag, rescaleEquiv_apply, rescale_X, smul_eq_C_mul]
  obtain ⟨α, hα⟩ :=
    exists_eigenvalue_of_diag_conj D M hM_span χ hχ0 hχadd hχ_inj φ (X_ne_zero 0) hdiag0
  obtain ⟨β, hβ⟩ :=
    exists_eigenvalue_of_diag_conj D M hM_span χ hχ0 hχadd hχ_inj φ (X_ne_zero 1) hdiag1
  refine ⟨φ, α, β, MvPolynomial.derivation_ext fun i ↦ ?_⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [hα, add_apply, smul_apply, smul_apply, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, add_zero, smul_eq_mul, mul_one,
      smul_eq_C_mul]
  · rw [hβ, add_apply, smul_apply, smul_apply, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      pderiv_X_self, smul_zero, zero_add, smul_eq_mul, mul_one, smul_eq_C_mul]

end SemisimplePlaneDiag

/-! ### 2. Weight equations and van den Essen's plane LFD classification -/

section PlaneLFDClassification

private lemma algEquiv_C {K : Type*} [Field K]
    (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (r : K) :
    σ (C r) = C r := by
  rw [← algebraMap_eq, σ.commutes, algebraMap_eq]

private lemma derivation_C_mul {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (c : K) (p : MvPolynomial (Fin 2) K) :
    D (C c * p) = C c * D p := by
  rw [← smul_eq_C_mul, D.map_smul, smul_eq_C_mul]

private lemma conjAlgEquiv_zero {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (σ : A ≃ₐ[K] A) :
    (0 : Derivation K A A).conjAlgEquiv σ = 0 := by
  ext a; simp

private lemma conjAlgEquiv_add {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D₁ D₂ : Derivation K A A) (σ : A ≃ₐ[K] A) :
    (D₁ + D₂).conjAlgEquiv σ = D₁.conjAlgEquiv σ + D₂.conjAlgEquiv σ := by
  ext a; simp [map_add]

private lemma conjAlgEquiv_lie {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D₁ D₂ : Derivation K A A) (σ : A ≃ₐ[K] A) :
    ⁅D₁, D₂⁆.conjAlgEquiv σ = ⁅D₁.conjAlgEquiv σ, D₂.conjAlgEquiv σ⁆ := by
  ext a
  simp [commutator_apply]

private noncomputable def diagDeriv {K : Type*} [Field K] (α β : K) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (C α * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
    (C β * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)

private lemma coeff_diagDeriv {K : Type*} [Field K] (α β : K) (p : MvPolynomial (Fin 2) K)
    (d : Fin 2 →₀ ℕ) :
    (diagDeriv α β p).coeff d = ((d 0 : K) * α + (d 1 : K) * β) * p.coeff d := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C r =>
    simp only [derivation_C, AddMonoidAlgebra.coeff_zero, zero_apply, coeff_C]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · simp [hd0]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]
    ring
  | mul_X p i hp =>
    have hdx : (diagDeriv α β) (X i) = (if i = 0 then α else β) • X i := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;> simp [diagDeriv, smul_eq_C_mul]
    rw [Derivation.leibniz, hdx, smul_eq_mul, smul_eq_mul, mul_smul_comm,
      AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_smul,
      smul_apply, smul_eq_mul]
    have hX : ∀ (f : MvPolynomial (Fin 2) K) (j : Fin 2),
        (f * X j).coeff d = if d j = 0 then 0 else f.coeff (d - Finsupp.single j 1) := by
      intro f j
      rw [mul_comm, coeff_X_mul']
      simp [Finsupp.mem_support_iff]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [mul_comm (X (0 : Fin 2)), hX (diagDeriv α β p) 0, hX p 0, hp (d - Finsupp.single 0 1)]
      simp only [↓reduceIte]
      by_cases hd0 : d 0 = 0
      · simp [hd0]
      · simp only [hd0, ↓reduceIte, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.sub_zero]
        have hcast : ((d 0 - 1 : ℕ) : K) = (d 0 : K) - 1 := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hd0), Nat.cast_one]
        rw [hcast]
        ring
    · rw [mul_comm (X (1 : Fin 2)), hX (diagDeriv α β p) 1, hX p 1, hp (d - Finsupp.single 1 1)]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      by_cases hd1 : d 1 = 0
      · simp [hd1]
      · simp only [hd1, ↓reduceIte, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero]
        have hcast : ((d 1 - 1 : ℕ) : K) = (d 1 : K) - 1 := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hd1), Nat.cast_one]
        rw [hcast]
        ring

private lemma weight_eq_of_commute_diagDeriv {K : Type*} [Field K] {α β : K}
    {N : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hcomm : ⁅diagDeriv α β, N⁆ = 0) :
    (∀ d ∈ (N (X 0)).support, ((d 0 : K) - 1) * α + (d 1 : K) * β = 0) ∧
    (∀ d ∈ (N (X 1)).support, (d 0 : K) * α + ((d 1 : K) - 1) * β = 0) := by
  have hcomm_fun : ∀ x : MvPolynomial (Fin 2) K, diagDeriv α β (N x) = N (diagDeriv α β x) :=
    fun x ↦ by
      have h := congrFun (congrArg DFunLike.coe hcomm) x
      rw [commutator_apply, zero_apply, sub_eq_zero] at h
      exact h
  constructor
  · intro d hd
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff d) (hcomm_fun (X 0))
    have hdx0 : diagDeriv α β (X 0) = α • X 0 := by
      simp [diagDeriv, smul_eq_C_mul]
    rw [coeff_diagDeriv, hdx0, N.map_smul, AddMonoidAlgebra.coeff_smul, smul_apply,
      smul_eq_mul] at h0
    have hne : (N (X 0)).coeff d ≠ 0 := mem_support_iff.mp hd
    have hdiff : (((d 0 : K) - 1) * α + (d 1 : K) * β) * (N (X 0)).coeff d = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp hdiff).resolve_right hne
  · intro d hd
    have h1 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff d) (hcomm_fun (X 1))
    have hdx1 : diagDeriv α β (X 1) = β • X 1 := by
      simp [diagDeriv, smul_eq_C_mul]
    rw [coeff_diagDeriv, hdx1, N.map_smul, AddMonoidAlgebra.coeff_smul, smul_apply,
      smul_eq_mul] at h1
    have hne : (N (X 1)).coeff d ≠ 0 := mem_support_iff.mp hd
    have hdiff : ((d 0 : K) * α + ((d 1 : K) - 1) * β) * (N (X 1)).coeff d = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp hdiff).resolve_right hne

private lemma aeval_X_zero_injective {K : Type*} [Field K] :
    Function.Injective
      (Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K)) := by
  intro P Q hPQ
  let ev : MvPolynomial (Fin 2) K →ₐ[K] K[X] := aeval (R := K) ![Polynomial.X, (0 : K[X])]
  have hev : ∀ R : K[X],
      ev (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) R) = R := fun R ↦ by
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [ev, Polynomial.algebraMap_eq]
  have h := congrArg ev hPQ
  rwa [hev, hev] at h

private lemma aeval_monomial_u_injective {K : Type*} [Field K] {p q : ℕ} (hp : 1 ≤ p) :
    Function.Injective
      (Polynomial.aeval (R := K) (X (0 : Fin 2) ^ p * X 1 ^ q : MvPolynomial (Fin 2) K)) := by
  intro P Q hPQ
  let ev : MvPolynomial (Fin 2) K →ₐ[K] K[X] := aeval (R := K) ![Polynomial.X, (1 : K[X])]
  have hev_u : ev (X (0 : Fin 2) ^ p * X 1 ^ q) = Polynomial.X ^ p := by
    simp [ev]
  have hev : ∀ R : K[X],
      ev (Polynomial.aeval (X (0 : Fin 2) ^ p * X 1 ^ q : MvPolynomial (Fin 2) K) R) =
        R.comp (Polynomial.X ^ p) := fun R ↦ by
    rw [← Polynomial.aeval_algHom_apply ev, hev_u]
    induction R using Polynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [Polynomial.algebraMap_eq]
  have hcomp : P.comp (Polynomial.X ^ p) = Q.comp (Polynomial.X ^ p) := by
    have h := congrArg ev hPQ
    rwa [hev, hev] at h
  have hsub : (P - Q).comp (Polynomial.X ^ p) = 0 := by
    rw [Polynomial.sub_comp, hcomp, sub_self]
  rcases Polynomial.comp_eq_zero_iff.mp hsub with h0 | ⟨_, hC⟩
  · exact sub_eq_zero.mp h0
  · exfalso
    have hdeg := congrArg Polynomial.natDegree hC
    rw [Polynomial.natDegree_X_pow (R := K), Polynomial.natDegree_C] at hdeg
    omega

private lemma lnd_eq_zero_of_neg_ratio {K : Type*} [Field K] [CharZero K]
    {N : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hN : N.IsLocallyNilpotent) {α β : K}
    (hw : (∀ d ∈ (N (X 0)).support, ((d 0 : K) - 1) * α + (d 1 : K) * β = 0) ∧
          (∀ d ∈ (N (X 1)).support, (d 0 : K) * α + ((d 1 : K) - 1) * β = 0))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hrat : (p : K) * α + (q : K) * β = 0) (hα : α ≠ 0) :
    N = 0 := by
  classical
  have hratio0 : ∀ d ∈ (N (X 0)).support, 1 ≤ d 0 ∧ p ∣ d 0 - 1 ∧ q ∣ d 1 ∧
      (d 0 - 1) / p = d 1 / q := fun d hd ↦ by
    have heq : ((d 0 : K) - 1) * α + (d 1 : K) * β = 0 := hw.1 d hd
    have hmul : (((((d 0 : ℤ) - 1) * (q : ℤ) - (d 1 : ℤ) * (p : ℤ)) : ℤ) : K) * α = 0 := by
      have hqβ : (q : K) * β = -((p : K) * α) := eq_neg_of_add_eq_zero_right hrat
      push_cast
      calc (((d 0 : K) - 1) * (q : K) - (d 1 : K) * (p : K)) * α =
            (q : K) * (((d 0 : K) - 1) * α) - (d 1 : K) * ((p : K) * α) := by ring
        _ = (q : K) * (((d 0 : K) - 1) * α + (d 1 : K) * β) := by
              rw [← neg_eq_iff_eq_neg.mpr hqβ]; ring
        _ = 0 := by rw [heq, mul_zero]
    have hint : ((d 0 : ℤ) - 1) * (q : ℤ) = (d 1 : ℤ) * (p : ℤ) := by
      have h0 : (((((d 0 : ℤ) - 1) * (q : ℤ) - (d 1 : ℤ) * (p : ℤ)) : ℤ) : K) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right hα
      exact sub_eq_zero.mp (Int.cast_injective (h0.trans Int.cast_zero.symm))
    have hd0 : 1 ≤ d 0 := by
      by_contra hlt
      have h0 : d 0 = 0 := by omega
      rw [h0] at hint
      have : -(q : ℤ) ≥ 0 := by
        have hdp : (0 : ℤ) ≤ (d 1 : ℤ) * (p : ℤ) :=
          mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        omega
      omega
    have hnat : (d 0 - 1) * q = d 1 * p := by
      zify [hd0]
      exact hint
    have hpd : p ∣ d 0 - 1 := hcop.dvd_of_dvd_mul_right ⟨d 1, hnat.trans (mul_comm _ _)⟩
    have hqd : q ∣ d 1 := hcop.symm.dvd_of_dvd_mul_right ⟨d 0 - 1, hnat.symm.trans (mul_comm _ _)⟩
    have hdiv : (d 0 - 1) / p = d 1 / q := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hq)
      calc p * q * ((d 0 - 1) / p) = q * (p * ((d 0 - 1) / p)) := by ring
        _ = q * (d 0 - 1) := by rw [Nat.mul_div_cancel' hpd]
        _ = (d 0 - 1) * q := by ring
        _ = d 1 * p := hnat
        _ = p * (q * (d 1 / q)) := by rw [Nat.mul_div_cancel' hqd, mul_comm]
        _ = p * q * (d 1 / q) := by ring
    exact ⟨hd0, hpd, hqd, hdiv⟩
  have hratio1 : ∀ d ∈ (N (X 1)).support, 1 ≤ d 1 ∧ p ∣ d 0 ∧ q ∣ d 1 - 1 ∧
      d 0 / p = (d 1 - 1) / q := fun d hd ↦ by
    have heq : (d 0 : K) * α + ((d 1 : K) - 1) * β = 0 := hw.2 d hd
    have hmul : ((((d 0 : ℤ) * (q : ℤ) - ((d 1 : ℤ) - 1) * (p : ℤ)) : ℤ) : K) * α = 0 := by
      have hqβ : (q : K) * β = -((p : K) * α) := eq_neg_of_add_eq_zero_right hrat
      push_cast
      calc ((d 0 : K) * (q : K) - ((d 1 : K) - 1) * (p : K)) * α =
            (q : K) * ((d 0 : K) * α) - ((d 1 : K) - 1) * ((p : K) * α) := by ring
        _ = (q : K) * ((d 0 : K) * α + ((d 1 : K) - 1) * β) := by
              rw [← neg_eq_iff_eq_neg.mpr hqβ]; ring
        _ = 0 := by rw [heq, mul_zero]
    have hint : (d 0 : ℤ) * (q : ℤ) = ((d 1 : ℤ) - 1) * (p : ℤ) := by
      have h0 : ((((d 0 : ℤ) * (q : ℤ) - ((d 1 : ℤ) - 1) * (p : ℤ)) : ℤ) : K) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right hα
      exact sub_eq_zero.mp (Int.cast_injective (h0.trans Int.cast_zero.symm))
    have hd1 : 1 ≤ d 1 := by
      by_contra hlt
      have h0 : d 1 = 0 := by omega
      rw [h0] at hint
      have : -(p : ℤ) ≥ 0 := by
        have hdp : (0 : ℤ) ≤ (d 0 : ℤ) * (q : ℤ) :=
          mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        omega
      omega
    have hnat : d 0 * q = (d 1 - 1) * p := by
      zify [hd1]
      exact hint
    have hpd : p ∣ d 0 := hcop.dvd_of_dvd_mul_right ⟨d 1 - 1, hnat.trans (mul_comm _ _)⟩
    have hqd : q ∣ d 1 - 1 := hcop.symm.dvd_of_dvd_mul_right ⟨d 0, hnat.symm.trans (mul_comm _ _)⟩
    have hdiv : d 0 / p = (d 1 - 1) / q := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hq)
      calc p * q * (d 0 / p) = q * (p * (d 0 / p)) := by ring
        _ = q * d 0 := by rw [Nat.mul_div_cancel' hpd]
        _ = d 0 * q := by ring
        _ = (d 1 - 1) * p := hnat
        _ = p * (q * ((d 1 - 1) / q)) := by rw [Nat.mul_div_cancel' hqd, mul_comm]
        _ = p * q * ((d 1 - 1) / q) := by ring
    exact ⟨hd1, hpd, hqd, hdiv⟩
  let u : MvPolynomial (Fin 2) K := X 0 ^ p * X 1 ^ q
  let A : K[X] :=
    ∑ d ∈ (N (X 0)).support, Polynomial.C ((N (X 0)).coeff d) * Polynomial.X ^ (d 1 / q)
  let B : K[X] :=
    ∑ d ∈ (N (X 1)).support, Polynomial.C ((N (X 1)).coeff d) * Polynomial.X ^ (d 0 / p)
  have hN0 : N (X 0) = X 0 * Polynomial.aeval u A := by
    conv_lhs => rw [(N (X 0)).as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hd0, hpd, hqd, hdiv⟩ := hratio0 d hd
    have hmon : monomial d ((N (X 0)).coeff d) =
        C ((N (X 0)).coeff d) * X 0 ^ d 0 * X 1 ^ d 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
        mul_assoc]
    have hd0_eq : d 0 = 1 + p * (d 1 / q) := by
      rw [← hdiv, Nat.mul_div_cancel' hpd]; omega
    have hd1_eq : d 1 = q * (d 1 / q) := (Nat.mul_div_cancel' hqd).symm
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
    rw [hmon]
    conv_lhs => rw [hd0_eq, hd1_eq]
    rw [pow_add, pow_one, show u = X (0 : Fin 2) ^ p * X 1 ^ q from rfl, mul_pow, ← pow_mul,
      ← pow_mul, Nat.mul_div_cancel_left _ hq]
    ring
  have hN1 : N (X 1) = X 1 * Polynomial.aeval u B := by
    conv_lhs => rw [(N (X 1)).as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hd1, hpd, hqd, hdiv⟩ := hratio1 d hd
    have hmon : monomial d ((N (X 1)).coeff d) =
        C ((N (X 1)).coeff d) * X 0 ^ d 0 * X 1 ^ d 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
        mul_assoc]
    have hd0_eq : d 0 = p * (d 0 / p) := (Nat.mul_div_cancel' hpd).symm
    have hd1_eq : d 1 = 1 + q * (d 0 / p) := by
      rw [hdiv, Nat.mul_div_cancel' hqd]; omega
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
    rw [hmon]
    conv_lhs => rw [hd1_eq, hd0_eq]
    rw [pow_add, pow_one, show u = X (0 : Fin 2) ^ p * X 1 ^ q from rfl, mul_pow, ← pow_mul,
      ← pow_mul, Nat.mul_div_cancel_left _ hp]
    ring
  let F : K[X] := Polynomial.C (p : K) * A + Polynomial.C (q : K) * B
  have hNu : N u = Polynomial.aeval u (F * Polynomial.X) := by
    have hp_sub : p - 1 + 1 = p := by omega
    have hq_sub : q - 1 + 1 = q := by omega
    calc N u = X (0 : Fin 2) ^ p * N (X 1 ^ q) + X 1 ^ q * N (X 0 ^ p) := by
          rw [show u = X (0 : Fin 2) ^ p * X 1 ^ q from rfl, Derivation.leibniz,
            smul_eq_mul, smul_eq_mul]
      _ = X 0 ^ p * (q • (X 1 ^ (q - 1) * N (X 1))) +
            X 1 ^ q * (p • (X 0 ^ (p - 1) * N (X 0))) := by
          rw [Derivation.leibniz_pow, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul]
      _ = (C (p : K) * Polynomial.aeval u A + C (q : K) * Polynomial.aeval u B) * u := by
          rw [hN0, hN1, nsmul_eq_mul, nsmul_eq_mul, ← C_eq_natCast, ← C_eq_natCast]
          have hxp : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (p - 1) * X 0 = X 0 ^ p := by
            rw [← pow_succ, hp_sub]
          have hxq : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (q - 1) * X 1 = X 1 ^ q := by
            rw [← pow_succ, hq_sub]
          calc X (0 : Fin 2) ^ p * (C (q : K) *
                  (X 1 ^ (q - 1) * (X 1 * Polynomial.aeval u B))) +
                X 1 ^ q * (C (p : K) *
                  (X 0 ^ (p - 1) * (X 0 * Polynomial.aeval u A)))
              = C (q : K) * (X 0 ^ p * (X 1 ^ (q - 1) * X 1)) * Polynomial.aeval u B +
                  C (p : K) * ((X 0 ^ (p - 1) * X 0) * X 1 ^ q) * Polynomial.aeval u A := by ring
            _ = (C (p : K) * Polynomial.aeval u A + C (q : K) * Polynomial.aeval u B) * u := by
                  rw [hxp, hxq, show u = X (0 : Fin 2) ^ p * X 1 ^ q from rfl]; ring
      _ = Polynomial.aeval u (F * Polynomial.X) := by
          simp only [F, map_mul, map_add, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  have hN_aeval : ∀ P : K[X], N (Polynomial.aeval u P) =
      Polynomial.aeval u (F * Polynomial.X * P.derivative) := fun P ↦ by
    rw [Derivation.map_aeval, hNu, smul_eq_mul, mul_comm (Polynomial.aeval u P.derivative)]
    simp only [map_mul, mul_assoc]
  have hF0 : F = 0 := by
    by_contra hFne
    have hiter : ∀ k : ℕ, ∃ P : K[X], P ≠ 0 ∧ 1 ≤ P.natDegree ∧
        (⇑N)^[k] u = Polynomial.aeval u P := fun k ↦ by
      induction k with
      | zero => exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp, by simp⟩
      | succ k ih =>
        obtain ⟨P, hP0, hPdeg, hk⟩ := ih
        have hP'0 : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
        have hP'deg : P.derivative.natDegree = P.natDegree - 1 :=
          Polynomial.natDegree_derivative P
        refine ⟨F * Polynomial.X * P.derivative,
          mul_ne_zero (mul_ne_zero hFne Polynomial.X_ne_zero) hP'0, ?_, ?_⟩
        · rw [mul_assoc, Polynomial.natDegree_mul hFne (mul_ne_zero Polynomial.X_ne_zero hP'0),
            Polynomial.natDegree_X_mul hP'0, hP'deg]
          omega
        · rw [Function.iterate_succ_apply', hk, hN_aeval]
    obtain ⟨m, hm⟩ := hN u
    obtain ⟨P, hP0, _, hmP⟩ := hiter m
    rw [hm] at hmP
    exact hP0 (aeval_monomial_u_injective hp (hmP.symm.trans (map_zero _).symm))
  have hA0 : A = 0 := by
    have hiter : ∀ k : ℕ, (⇑N)^[k] (X 0) = X 0 * Polynomial.aeval u (A ^ k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hN0, hN_aeval, hF0, zero_mul,
          zero_mul, map_zero, smul_zero, zero_add, smul_eq_mul, pow_succ, map_mul]
        ring
    obtain ⟨m, hm⟩ := hN (X 0)
    rw [hiter m] at hm
    have hpow0 : Polynomial.aeval u (A ^ m) = 0 :=
      (mul_eq_zero.mp hm).resolve_left (X_ne_zero 0)
    have hAm : A ^ m = 0 := aeval_monomial_u_injective hp (hpow0.trans (map_zero _).symm)
    exact eq_zero_of_pow_eq_zero hAm
  have hB0 : B = 0 := by
    have hqB : Polynomial.C (q : K) * B = 0 := by
      simpa only [F, hA0, mul_zero, zero_add] using hF0
    have hq_ne : Polynomial.C (q : K) ≠ 0 := by
      simpa using (Nat.cast_ne_zero (R := K).mpr (by omega))
    exact (mul_eq_zero.mp hqB).resolve_left hq_ne
  refine MvPolynomial.derivation_ext fun i ↦ ?_
  fin_cases i
  · change N (X 0) = 0; rw [hN0, hA0, map_zero, mul_zero]
  · change N (X 1) = 0; rw [hN1, hB0, map_zero, mul_zero]

private lemma lnd_case_alpha_zero {K : Type*} [Field K] [CharZero K]
    {N : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hN : N.IsLocallyNilpotent) (hN0 : N ≠ 0) {β : K} (hβ : β ≠ 0)
    (hw : (∀ d ∈ (N (X 0)).support, ((d 0 : K) - 1) * 0 + (d 1 : K) * β = 0) ∧
          (∀ d ∈ (N (X 1)).support, (d 0 : K) * 0 + ((d 1 : K) - 1) * β = 0)) :
    ∃ c₀ : K, c₀ ≠ 0 ∧ N (X 0) = C c₀ ∧ N (X 1) = 0 := by
  classical
  have hd0_zero : ∀ d ∈ (N (X 0)).support, d 1 = 0 := fun d hd ↦ by
    have h := hw.1 d hd
    rw [mul_zero, zero_add] at h
    exact_mod_cast (mul_eq_zero.mp h).resolve_right hβ
  have hd1_one : ∀ d ∈ (N (X 1)).support, d 1 = 1 := fun d hd ↦ by
    have h := hw.2 d hd
    rw [mul_zero, zero_add] at h
    have h1 : (d 1 : K) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hβ)
    exact_mod_cast h1
  let P : K[X] := ∑ d ∈ (N (X 0)).support, Polynomial.C ((N (X 0)).coeff d) * Polynomial.X ^ d 0
  let Q : K[X] := ∑ d ∈ (N (X 1)).support, Polynomial.C ((N (X 1)).coeff d) * Polynomial.X ^ d 0
  have hNP : N (X 0) = Polynomial.aeval (X 0) P := by
    conv_lhs => rw [(N (X 0)).as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : d 1 = 0 := hd0_zero d hd
    have hmon : monomial d ((N (X 0)).coeff d) = C ((N (X 0)).coeff d) * X 0 ^ d 0 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, hd1,
        pow_zero, mul_one]
    simp [hmon]
  have hNQ : N (X 1) = Polynomial.aeval (X 0) Q * X 1 := by
    conv_lhs => rw [(N (X 1)).as_sum]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : d 1 = 1 := hd1_one d hd
    have hmon : monomial d ((N (X 1)).coeff d) = C ((N (X 1)).coeff d) * X 0 ^ d 0 * X 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, hd1,
        pow_one, mul_assoc]
    simp [hmon]
  have hN_x0 : ∀ R : K[X], N (Polynomial.aeval (X 0) R) =
      Polynomial.aeval (X 0) (P * R.derivative) := fun R ↦ by
    rw [Derivation.map_aeval, hNP, smul_eq_mul, map_mul]
    ring
  have hP_deg0 : P.natDegree = 0 := by
    by_contra hPdeg
    have hP0 : P ≠ 0 := fun h ↦ hPdeg (by simp [h])
    have hP1 : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hPdeg
    have hiter : ∀ k : ℕ, ∃ R : K[X], R ≠ 0 ∧ 1 ≤ R.natDegree ∧
        (⇑N)^[k] (X 0) = Polynomial.aeval (X 0) R := fun k ↦ by
      induction k with
      | zero => exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp, by simp⟩
      | succ k ih =>
        obtain ⟨R, hR0, hRdeg, hk⟩ := ih
        have hR'0 : R.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
        have hR'deg : R.derivative.natDegree = R.natDegree - 1 :=
          Polynomial.natDegree_derivative R
        refine ⟨P * R.derivative, mul_ne_zero hP0 hR'0, ?_, ?_⟩
        · rw [Polynomial.natDegree_mul hP0 hR'0, hR'deg]; omega
        · rw [Function.iterate_succ_apply', hk, hN_x0]
    obtain ⟨m, hm⟩ := hN (X 0)
    obtain ⟨R, hR0, _, hmR⟩ := hiter m
    rw [hm] at hmR
    exact hR0 (aeval_X_zero_injective (hmR.symm.trans (map_zero _).symm))
  obtain ⟨c₀, hc₀_eq⟩ := Polynomial.natDegree_eq_zero.mp hP_deg0
  have hNc0 : N (X 0) = C c₀ := by
    rw [hNP, ← hc₀_eq, Polynomial.aeval_C, algebraMap_eq]
  have hc0_ne : c₀ ≠ 0 := by
    intro hc0
    subst hc0
    have hN0' : N (X 0) = 0 := by rw [hNc0, C_0]
    have hN_x0_0 : ∀ R : K[X], N (Polynomial.aeval (X 0) R) = 0 := fun R ↦ by
      rw [Derivation.map_aeval, hN0', smul_zero]
    have hiter1 : ∀ k : ℕ, (⇑N)^[k] (X 1) = Polynomial.aeval (X 0) (Q ^ k) * X 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hN_x0_0, hNQ, smul_zero,
          add_zero, smul_eq_mul, pow_succ, map_mul]
        ring
    obtain ⟨m, hm⟩ := hN (X 1)
    rw [hiter1 m] at hm
    have hQ0 : Q = 0 := by
      by_contra hQne
      have h0 : (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (Q ^ m)) = 0 :=
        (mul_eq_zero.mp hm).resolve_right (X_ne_zero 1)
      have hQm : Q ^ m = 0 := aeval_X_zero_injective (h0.trans (map_zero _).symm)
      exact hQne (eq_zero_of_pow_eq_zero hQm)
    apply hN0
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i
    · exact hN0'
    · change N (X 1) = 0; rw [hNQ, hQ0, map_zero, zero_mul]
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hiter1 : ∀ k : ℕ, ∃ R : K[X], R ≠ 0 ∧
        (⇑N)^[k] (X 1) = Polynomial.aeval (X 0) R * X 1 := fun k ↦ by
      induction k with
      | zero => exact ⟨1, one_ne_zero, by simp⟩
      | succ k ih =>
        obtain ⟨R, hR0, hk⟩ := ih
        let R' := Polynomial.C c₀ * R.derivative + Q * R
        have hR'ne : R' ≠ 0 := by
          rw [show R' = Polynomial.C c₀ * R.derivative + Q * R from rfl]
          by_cases hRd : R.natDegree = 0
          · rw [Polynomial.derivative_eq_zero.mpr hRd, mul_zero, zero_add]
            exact mul_ne_zero hQne hR0
          · have hlt : (Polynomial.C c₀ * R.derivative).natDegree < (Q * R).natDegree := by
              have h1 : (Polynomial.C c₀ * R.derivative).natDegree ≤ R.natDegree - 1 :=
                le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_derivative_le R)
              have h2 : (Q * R).natDegree = Q.natDegree + R.natDegree :=
                Polynomial.natDegree_mul hQne hR0
              omega
            intro h0
            have heq : Polynomial.C c₀ * R.derivative = -(Q * R) := eq_neg_of_add_eq_zero_left h0
            have hdeg := congrArg Polynomial.natDegree heq
            rw [Polynomial.natDegree_neg] at hdeg
            omega
        refine ⟨R', hR'ne, ?_⟩
        rw [Function.iterate_succ_apply', hk, Derivation.leibniz, hNQ, hN_x0, ← hc₀_eq]
        simp only [R', map_add, map_mul, Polynomial.aeval_C, algebraMap_eq, smul_eq_mul]
        ring
    obtain ⟨m, hm⟩ := hN (X 1)
    obtain ⟨R, hR0, hmR⟩ := hiter1 m
    rw [hm] at hmR
    have h0 : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) R = 0 :=
      (mul_eq_zero.mp hmR.symm).resolve_right (X_ne_zero 1)
    exact hR0 (aeval_X_zero_injective (h0.trans (map_zero _).symm))
  exact ⟨c₀, hc0_ne, hNc0, by rw [hNQ, hQ0, map_zero, zero_mul]⟩

private lemma lnd_case_pos_ratio_aux {K : Type*} [Field K]
    {N : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hN : N.IsLocallyNilpotent) {m : ℕ} {c₀ d₀ c : K}
    (hN0 : N (X 0) = C c₀ * X 0)
    (hN1 : N (X 1) = C d₀ * X 1 + C c * X 0 ^ m) :
    N (X 0) = 0 ∧ N (X 1) = C c * X 0 ^ m := by
  have hc0 : c₀ = 0 := by
    have hiter0 : ∀ k : ℕ, (⇑N)^[k] (X 0) = C (c₀ ^ k) * X 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, ← smul_eq_C_mul, N.map_smul, hN0,
          smul_eq_C_mul, ← mul_assoc, ← C_mul, pow_succ]
    obtain ⟨k, hk⟩ := hN (X 0)
    rw [hiter0 k] at hk
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 0 1)) hk
    simp only [coeff_C_mul, coeff_X, ↓reduceIte, mul_one, AddMonoidAlgebra.coeff_zero,
      zero_apply] at hcoeff
    exact eq_zero_of_pow_eq_zero hcoeff
  have hN0_zero : N (X 0) = 0 := by rw [hN0, hc0, C_0, zero_mul]
  have hd0 : d₀ = 0 := by
    have hNx0m : N (X (0 : Fin 2) ^ m) = 0 := by
      rw [Derivation.leibniz_pow, hN0_zero, smul_zero, smul_zero]
    have hiter1 : ∀ k : ℕ, ∃ e : K, (⇑N)^[k] (X 1) = C (d₀ ^ k) * X 1 + C e * X 0 ^ m :=
      fun k ↦ by
        induction k with
        | zero => exact ⟨0, by simp⟩
        | succ k ih =>
          obtain ⟨e, hk⟩ := ih
          refine ⟨d₀ ^ k * c, ?_⟩
          rw [Function.iterate_succ_apply', hk, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul,
            N.map_smul, N.map_smul, hN1, hNx0m, smul_zero, add_zero, smul_eq_C_mul, mul_add,
            ← mul_assoc, ← C_mul, ← pow_succ, ← mul_assoc, ← C_mul]
    obtain ⟨k, hk⟩ := hN (X 1)
    obtain ⟨e, hk_eq⟩ := hiter1 k
    rw [hk_eq] at hk
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 1 1)) hk
    have hne_mon : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 m := fun h ↦ by
      have := DFunLike.congr_fun h 1
      simp at this
    have hx0m : C e * (X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) K) =
        monomial (Finsupp.single 0 m) e := by
      rw [X_pow_eq_monomial, ← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]
    rw [AddMonoidAlgebra.coeff_add, add_apply, hx0m, coeff_monomial] at hcoeff
    simp only [hne_mon, ↓reduceIte, add_zero, coeff_C_mul, coeff_X, mul_one,
      AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
    exact eq_zero_of_pow_eq_zero hcoeff
  exact ⟨hN0_zero, by rw [hN1, hd0, C_0, zero_mul, zero_add]⟩

private lemma plane_poly_of_support_two {K : Type*} [Field K] (p : MvPolynomial (Fin 2) K)
    {d₁ d₂ : Fin 2 →₀ ℕ} (hne : d₁ ≠ d₂) (hp : ∀ d ∈ p.support, d = d₁ ∨ d = d₂) :
    p = C (p.coeff d₁) * monomial d₁ 1 + C (p.coeff d₂) * monomial d₂ 1 := by
  ext d
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul, coeff_monomial,
    coeff_C_mul, coeff_monomial]
  by_cases h1 : d = d₁
  · subst h1; simp [hne]
  · by_cases h2 : d = d₂
    · subst h2; simp [hne.symm]
    · have hnot : d ∉ p.support := fun hm ↦ (hp d hm).elim h1 h2
      simp [notMem_support_iff.mp hnot, h1, h2]

private lemma single_zero_one_ne_single_one_one :
    Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
  have := DFunLike.congr_fun h 0
  simp at this

private lemma lnd_commute_diagDeriv_nonlin {K : Type*} [Field K] [CharZero K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (N : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hN : N.IsLocallyNilpotent) (hN0 : N ≠ 0)
    (hD_eq : D = diagDeriv α β + N) (hcomm : ⁅diagDeriv α β, N⁆ = 0) :
    ∃ φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      (∃ (a : K) (m : ℕ), a ≠ 0 ∧ 2 ≤ m ∧
        D.conjAlgEquiv φ =
          (C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
            (C (a * (m : K)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
              MvPolynomial.pderiv (1 : Fin 2)) ∨
      (∃ a b c d : K,
        D.conjAlgEquiv φ =
          (C a * X (0 : Fin 2) + C b * X (1 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
            (C c * X (0 : Fin 2) + C d * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)) := by
  have hw := weight_eq_of_commute_diagDeriv hcomm
  by_cases hαβ : α = β
  · subst hαβ
    have hsupp0 : ∀ d ∈ (N (X 0)).support,
        d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := fun d hd ↦ by
      have h := hw.1 d hd
      have hmul : (((((d 0 + d 1 : ℕ) : K) - 1)) * α) = 0 := by
        push_cast; linear_combination h
      have hsum : d 0 + d 1 = 1 := by
        have h1 : ((d 0 + d 1 : ℕ) : K) = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hα)
        exact Nat.cast_injective (by simpa using h1)
      have h01 : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
        have hd_cases : (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by omega
        rcases hd_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; ext i; fin_cases i <;> simp [h0, h1]
      exact h01
    have hsupp1 : ∀ d ∈ (N (X 1)).support,
        d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := fun d hd ↦ by
      have h := hw.2 d hd
      have hmul : (((((d 0 + d 1 : ℕ) : K) - 1)) * α) = 0 := by
        push_cast; linear_combination h
      have hsum : d 0 + d 1 = 1 := by
        have h1 : ((d 0 + d 1 : ℕ) : K) = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hα)
        exact Nat.cast_injective (by simpa using h1)
      have hd_cases : (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by omega
      rcases hd_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
    have hN0_lin := plane_poly_of_support_two (N (X 0)) single_zero_one_ne_single_one_one hsupp0
    have hN1_lin := plane_poly_of_support_two (N (X 1)) single_zero_one_ne_single_one_one hsupp1
    have hmon0 : monomial (Finsupp.single (0 : Fin 2) 1) (1 : K) = X 0 := by
      rw [← pow_one (X (0 : Fin 2) : MvPolynomial (Fin 2) K), X_pow_eq_monomial]
    have hmon1 : monomial (Finsupp.single (1 : Fin 2) 1) (1 : K) = X 1 := by
      rw [← pow_one (X (1 : Fin 2) : MvPolynomial (Fin 2) K), X_pow_eq_monomial]
    rw [hmon0, hmon1] at hN0_lin hN1_lin
    refine ⟨AlgEquiv.refl, Or.inr ⟨α + (N (X 0)).coeff (Finsupp.single 0 1),
      (N (X 0)).coeff (Finsupp.single 1 1), (N (X 1)).coeff (Finsupp.single 0 1),
      α + (N (X 1)).coeff (Finsupp.single 1 1), ?_⟩⟩
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    rw [conjAlgEquiv_refl, hD_eq, add_apply]
    fin_cases i
    · have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      rw [hi0]
      have hdx0 : diagDeriv α α (X 0) = C α * X 0 := by
        simp [diagDeriv]
      simp only [add_apply, smul_apply, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_eq_mul, mul_one, C_add]
      conv_lhs => rw [hdx0, hN0_lin]
      ring
    · have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      rw [hi1]
      have hdx1 : diagDeriv α α (X 1) = C α * X 1 := by
        simp [diagDeriv]
      simp only [add_apply, smul_apply, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_one, C_add]
      conv_lhs => rw [hdx1, hN1_lin]
      ring
  · have hno_neg : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → (u : K) * α + (v : K) * β ≠ 0 :=
      fun u v hu hv hrat ↦ by
        let g := Nat.gcd u v
        have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
        have hgu : g ∣ u := Nat.gcd_dvd_left u v
        have hgv : g ∣ v := Nat.gcd_dvd_right u v
        let p := u / g
        let q := v / g
        have hp : 1 ≤ p := Nat.div_pos (Nat.le_of_dvd hu hgu) hg
        have hq : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hv hgv) hg
        have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg
        have hmul : (g : K) * ((p : K) * α + (q : K) * β) = 0 := by
          have hpu : g * p = u := Nat.mul_div_cancel' hgu
          have hqv : g * q = v := Nat.mul_div_cancel' hgv
          calc (g : K) * ((p : K) * α + (q : K) * β)
              = ((g * p : ℕ) : K) * α + ((g * q : ℕ) : K) * β := by push_cast; ring
            _ = (u : K) * α + (v : K) * β := by rw [hpu, hqv]
            _ = 0 := hrat
        have hg0 : (g : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrat' : (p : K) * α + (q : K) * β = 0 := (mul_eq_zero.mp hmul).resolve_left hg0
        exact hN0 (lnd_eq_zero_of_neg_ratio hN hw hp hq hcop hrat' hα)
    have hclass0 : ∀ d ∈ (N (X 0)).support,
        d = Finsupp.single 0 1 ∨ (d 0 = 0 ∧ 2 ≤ d 1 ∧ α = (d 1 : K) * β) := fun d hd ↦ by
      have h := hw.1 d hd
      by_cases h0 : d 0 = 0
      · right
        have hα_eq : α = (d 1 : K) * β := by
          rw [h0, Nat.cast_zero, zero_sub] at h; linear_combination -h
        have hd1_ne0 : d 1 ≠ 0 := fun h1 ↦ hα (by rw [hα_eq, h1, Nat.cast_zero, zero_mul])
        have hd1_ne1 : d 1 ≠ 1 := fun h1 ↦ hαβ (by rw [hα_eq, h1, Nat.cast_one, one_mul])
        exact ⟨h0, by omega, hα_eq⟩
      · by_cases h1 : d 0 = 1
        · left
          have hb : (d 1 : K) * β = 0 := by
            rw [h1, Nat.cast_one, sub_self, zero_mul, zero_add] at h; exact h
          have hd1 : d 1 = 0 := by exact_mod_cast (mul_eq_zero.mp hb).resolve_right hβ
          ext i; fin_cases i <;> simp [h1, hd1]
        · exfalso
          have hd0_ge : 2 ≤ d 0 := by omega
          by_cases hd1 : d 1 = 0
          · have hmul : ((d 0 - 1 : ℕ) : K) * α = 0 := by
              rw [hd1, Nat.cast_zero, zero_mul, add_zero] at h
              rw [Nat.cast_sub (by omega), Nat.cast_one]; exact h
            have hzero := (mul_eq_zero.mp hmul).resolve_right hα
            have : d 0 - 1 = 0 := by exact_mod_cast hzero
            omega
          · refine hno_neg (d 0 - 1) (d 1) (by omega) (by omega) ?_
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            exact h
    have hclass1 : ∀ d ∈ (N (X 1)).support,
        d = Finsupp.single 1 1 ∨ (d 1 = 0 ∧ 2 ≤ d 0 ∧ β = (d 0 : K) * α) := fun d hd ↦ by
      have h := hw.2 d hd
      by_cases h0 : d 1 = 0
      · right
        have hβ_eq : β = (d 0 : K) * α := by
          rw [h0, Nat.cast_zero, zero_sub] at h; linear_combination -h
        have hd0_ne0 : d 0 ≠ 0 := fun h1 ↦ hβ (by rw [hβ_eq, h1, Nat.cast_zero, zero_mul])
        have hd0_ne1 : d 0 ≠ 1 := fun h1 ↦ hαβ (by rw [hβ_eq, h1, Nat.cast_one, one_mul])
        exact ⟨h0, by omega, hβ_eq⟩
      · by_cases h1 : d 1 = 1
        · left
          have ha : (d 0 : K) * α = 0 := by
            rw [h1, Nat.cast_one, sub_self, zero_mul, add_zero] at h; exact h
          have hd0 : d 0 = 0 := by exact_mod_cast (mul_eq_zero.mp ha).resolve_right hα
          ext i; fin_cases i <;> simp [hd0, h1]
        · exfalso
          have hd1_ge : 2 ≤ d 1 := by omega
          by_cases hd0 : d 0 = 0
          · have hmul : ((d 1 - 1 : ℕ) : K) * β = 0 := by
              rw [hd0, Nat.cast_zero, zero_mul, zero_add] at h
              rw [Nat.cast_sub (by omega), Nat.cast_one]; exact h
            have hzero := (mul_eq_zero.mp hmul).resolve_right hβ
            have : d 1 - 1 = 0 := by exact_mod_cast hzero
            omega
          · refine hno_neg (d 0) (d 1 - 1) (by omega) (by omega) ?_
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            exact h
    by_cases hex0 : ∃ d₀ ∈ (N (X 0)).support, d₀ 0 = 0
    · obtain ⟨d₀, hd₀, hd₀0⟩ := hex0
      obtain hsing | ⟨-, hm2, hα_eq⟩ := hclass0 d₀ hd₀
      · exfalso; have := DFunLike.congr_fun hsing 0; simp [hd₀0] at this
      set m := d₀ 1
      have hN1_diag : ∀ d ∈ (N (X 1)).support, d = Finsupp.single 1 1 := fun d hd ↦ by
        rcases hclass1 d hd with h1 | ⟨-, hn2, hβ_eq⟩
        · exact h1
        · exfalso
          have hmul : ((m * d 0 : ℕ) : K) * β = β := by
            push_cast
            calc (m : K) * (d 0 : K) * β = (d 0 : K) * ((m : K) * β) := by ring
              _ = (d 0 : K) * α := by rw [← hα_eq]
              _ = β := hβ_eq.symm
          have hm1 : ((m * d 0 : ℕ) : K) = 1 := by
            have hsub0 : (((m * d 0 : ℕ) : K) - 1) * β = 0 := by linear_combination hmul
            exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hβ)
          have : m * d 0 = 1 := by exact_mod_cast hm1
          nlinarith
      have hN0_res : ∀ d ∈ (N (X 0)).support,
          d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 m := fun d hd ↦ by
        rcases hclass0 d hd with h0 | ⟨hd0_0, -, hα_eq'⟩
        · exact Or.inl h0
        · right
          have hmul : ((d 1 : K) - (m : K)) * β = 0 := by linear_combination hα_eq - hα_eq'
          have hd1_eq : d 1 = m :=
            Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hβ))
          ext i; fin_cases i <;> simp [hd0_0, hd1_eq]
      have h01m : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 m := fun h ↦ by
        have := DFunLike.congr_fun h 0; simp at this
      have hN0_form := plane_poly_of_support_two (N (X 0)) h01m hN0_res
      have hmon0 : monomial (Finsupp.single (0 : Fin 2) 1) (1 : K) = X 0 := by
        rw [← pow_one (X (0 : Fin 2) : MvPolynomial (Fin 2) K), X_pow_eq_monomial]
      rw [hmon0, show monomial (Finsupp.single (1 : Fin 2) m) (1 : K) = X 1 ^ m by
        rw [X_pow_eq_monomial]] at hN0_form
      have hN1_form : N (X 1) = C ((N (X 1)).coeff (Finsupp.single 1 1)) * X 1 := by
        ext d
        rw [coeff_C_mul, coeff_X]
        by_cases hd : d = Finsupp.single 1 1
        · subst hd; simp
        · have hnot : d ∉ (N (X 1)).support := fun hm ↦ hd (hN1_diag d hm)
          simp [notMem_support_iff.mp hnot, hd]
      let sw := MvPolynomial.swapAut (R := K) (0 : Fin 2) 1
      let N' := N.conjAlgEquiv sw
      have hN' : N'.IsLocallyNilpotent := (N.isLocallyNilpotent_conjAlgEquiv_iff sw).mpr hN
      have hN'0_eq : N' (X 0) = C ((N (X 1)).coeff (Finsupp.single 1 1)) * X 0 := by
        conv_lhs => rw [conjAlgEquiv_apply, swapAut_symm, swapAut_X_left, hN1_form]
        rw [_root_.map_mul, algEquiv_C, swapAut_X_right]
      have hN'1_eq : N' (X 1) = C ((N (X 0)).coeff (Finsupp.single 0 1)) * X 1 +
          C ((N (X 0)).coeff (Finsupp.single 1 m)) * X 0 ^ m := by
        conv_lhs => rw [conjAlgEquiv_apply, swapAut_symm, swapAut_X_right, hN0_form]
        rw [_root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_pow, algEquiv_C, algEquiv_C,
          swapAut_X_left, swapAut_X_right]
      obtain ⟨hN'0, hN'1⟩ := lnd_case_pos_ratio_aux hN' hN'0_eq hN'1_eq
      set c := (N (X 0)).coeff (Finsupp.single 1 m)
      have hc : c ≠ 0 := by
        intro hc0
        apply hN0
        rw [← N.conjAlgEquiv_refl, ← sw.self_trans_symm, conjAlgEquiv_trans]
        have hN'0' : N' = 0 := MvPolynomial.derivation_ext fun i ↦ by
          fin_cases i
          · exact hN'0
          · change N' (X 1) = 0; rw [hN'1, hc0, C_0, zero_mul]
        change N'.conjAlgEquiv sw.symm = 0
        rw [hN'0', conjAlgEquiv_zero]
      let s := MvPolynomial.rescaleEquiv ![(1 : Kˣ), Units.mk0 c hc]
      have hs0 : s (X 0) = X 0 := by
        simp [s, rescaleEquiv_apply, rescale_X]
      have hs1 : s (X 1) = C c * X 1 := by
        simp [s, rescaleEquiv_apply, rescale_X]
      have hss0 : s.symm (X 0) = X 0 := by
        simp [s, rescaleEquiv_symm, rescaleEquiv_apply, rescale_X]
      have hss1 : s.symm (X 1) = C c⁻¹ * X 1 := by
        simp [s, rescaleEquiv_symm, rescaleEquiv_apply, rescale_X]
      refine ⟨sw.trans s, Or.inl ⟨β, m, hβ, hm2, ?_⟩⟩
      refine MvPolynomial.derivation_ext fun i ↦ ?_
      rw [conjAlgEquiv_trans]
      have hdiag_sw : (diagDeriv α β).conjAlgEquiv sw = diagDeriv β α := by
        refine MvPolynomial.derivation_ext fun j ↦ ?_
        have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        rcases hj with rfl | rfl <;> simp [diagDeriv, conjAlgEquiv_apply, sw, swapAut_symm]
      have hEs : D.conjAlgEquiv sw = diagDeriv β α + N' := by
        rw [hD_eq, conjAlgEquiv_add, hdiag_sw]
      change ((D.conjAlgEquiv sw).conjAlgEquiv s) (X i) = _
      rw [hEs, conjAlgEquiv_add, add_apply, conjAlgEquiv_apply, conjAlgEquiv_apply]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · have hdx0 : diagDeriv β α (X 0) = C β * X 0 := by
          simp [diagDeriv]
        rw [hss0, hdx0, hN'0, _root_.map_zero, add_zero, _root_.map_mul, algEquiv_C, hs0,
          add_apply, smul_apply, smul_apply, pderiv_X_self,
          pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, add_zero, smul_eq_mul, mul_one]
      · have hdx1 : diagDeriv β α (X 1) = C α * X 1 := by
          simp [diagDeriv]
        rw [hss1, derivation_C_mul, derivation_C_mul, hdx1, hN'1,
          _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_pow,
          algEquiv_C, algEquiv_C, algEquiv_C, hs1, hs0]
        have hcinvc : c⁻¹ * α * c = β * (m : K) := by
          field_simp [hc]
          rw [hα_eq]; ring
        simp only [← mul_assoc, ← C_mul]
        rw [hcinvc, inv_mul_cancel₀ hc, C_1, one_mul]
        simp [add_apply, smul_apply, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
    · have hN0_diag : ∀ d ∈ (N (X 0)).support, d = Finsupp.single 0 1 := fun d hd ↦ by
        rcases hclass0 d hd with h0 | ⟨hd0_0, -, -⟩
        · exact h0
        · exact absurd ⟨d, hd, hd0_0⟩ hex0
      have hN0_form : N (X 0) = C ((N (X 0)).coeff (Finsupp.single 0 1)) * X 0 := by
        ext d
        rw [coeff_C_mul, coeff_X]
        by_cases hd : d = Finsupp.single 0 1
        · subst hd; simp
        · have hnot : d ∉ (N (X 0)).support := fun hm ↦ hd (hN0_diag d hm)
          simp [notMem_support_iff.mp hnot, hd]
      by_cases hex1 : ∃ d₁ ∈ (N (X 1)).support, d₁ 1 = 0
      · obtain ⟨d₁, hd₁, hd₁1⟩ := hex1
        obtain hsing | ⟨-, hm2, hβ_eq⟩ := hclass1 d₁ hd₁
        · exfalso; have := DFunLike.congr_fun hsing 1; simp [hd₁1] at this
        set m := d₁ 0
        have hN1_res : ∀ d ∈ (N (X 1)).support,
            d = Finsupp.single 1 1 ∨ d = Finsupp.single 0 m := fun d hd ↦ by
          rcases hclass1 d hd with h1 | ⟨hd1_0, -, hβ_eq'⟩
          · exact Or.inl h1
          · right
            have hmul : ((d 0 : K) - (m : K)) * α = 0 := by linear_combination hβ_eq - hβ_eq'
            have hd0_eq : d 0 = m :=
              Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hα))
            ext i; fin_cases i <;> simp [hd1_0, hd0_eq]
        have h1m0 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 m := fun h ↦ by
          have := DFunLike.congr_fun h 1; simp at this
        have hN1_form := plane_poly_of_support_two (N (X 1)) h1m0 hN1_res
        have hmon1 : monomial (Finsupp.single (1 : Fin 2) 1) (1 : K) = X 1 := by
          rw [← pow_one (X (1 : Fin 2) : MvPolynomial (Fin 2) K), X_pow_eq_monomial]
        rw [hmon1, show monomial (Finsupp.single (0 : Fin 2) m) (1 : K) = X 0 ^ m by
          rw [X_pow_eq_monomial]] at hN1_form
        obtain ⟨hN0_z, hN1_z⟩ := lnd_case_pos_ratio_aux hN hN0_form hN1_form
        set c := (N (X 1)).coeff (Finsupp.single 0 m)
        have hc : c ≠ 0 := by
          intro hc0
          apply hN0
          refine MvPolynomial.derivation_ext fun i ↦ ?_
          fin_cases i
          · exact hN0_z
          · change N (X 1) = 0; rw [hN1_z, hc0, C_0, zero_mul]
        let s := MvPolynomial.rescaleEquiv ![(1 : Kˣ), Units.mk0 c hc]
        have hs0 : s (X 0) = X 0 := by
          simp [s, rescaleEquiv_apply, rescale_X]
        have hs1 : s (X 1) = C c * X 1 := by
          simp [s, rescaleEquiv_apply, rescale_X]
        have hss0 : s.symm (X 0) = X 0 := by
          simp [s, rescaleEquiv_symm, rescaleEquiv_apply, rescale_X]
        have hss1 : s.symm (X 1) = C c⁻¹ * X 1 := by
          simp [s, rescaleEquiv_symm, rescaleEquiv_apply, rescale_X]
        refine ⟨s, Or.inl ⟨α, m, hα, hm2, ?_⟩⟩
        refine MvPolynomial.derivation_ext fun i ↦ ?_
        rw [hD_eq, conjAlgEquiv_add, add_apply, conjAlgEquiv_apply, conjAlgEquiv_apply]
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · have hdx0 : diagDeriv α β (X 0) = C α * X 0 := by
            simp [diagDeriv]
          rw [hss0, hdx0, hN0_z, _root_.map_zero, add_zero, _root_.map_mul, algEquiv_C, hs0,
            add_apply, smul_apply, smul_apply, pderiv_X_self,
            pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, add_zero, smul_eq_mul,
            mul_one]
        · have hdx1 : diagDeriv α β (X 1) = C β * X 1 := by
            simp [diagDeriv]
          rw [hss1, derivation_C_mul, derivation_C_mul, hdx1, hN1_z,
            _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_pow,
            algEquiv_C, algEquiv_C, algEquiv_C, hs1, hs0]
          have hcinvc : c⁻¹ * β * c = α * (m : K) := by
            field_simp [hc]
            rw [hβ_eq]; ring
          simp only [← mul_assoc, ← C_mul]
          rw [hcinvc, inv_mul_cancel₀ hc, C_1, one_mul]
          simp [add_apply, smul_apply, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
      · have hN1_diag : ∀ d ∈ (N (X 1)).support, d = Finsupp.single 1 1 := fun d hd ↦ by
          rcases hclass1 d hd with h1 | ⟨hd1_0, -, -⟩
          · exact h1
          · exact absurd ⟨d, hd, hd1_0⟩ hex1
        have hN1_form : N (X 1) = C ((N (X 1)).coeff (Finsupp.single 1 1)) * X 1 := by
          ext d
          rw [coeff_C_mul, coeff_X]
          by_cases hd : d = Finsupp.single 1 1
          · subst hd; simp
          · have hnot : d ∉ (N (X 1)).support := fun hm ↦ hd (hN1_diag d hm)
            simp [notMem_support_iff.mp hnot, hd]
        refine ⟨AlgEquiv.refl, Or.inr ⟨α + (N (X 0)).coeff (Finsupp.single 0 1), 0, 0,
          β + (N (X 1)).coeff (Finsupp.single 1 1), ?_⟩⟩
        refine MvPolynomial.derivation_ext fun i ↦ ?_
        rw [conjAlgEquiv_refl, hD_eq, add_apply]
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · have hdx0 : diagDeriv α β (X 0) = C α * X 0 := by
            simp [diagDeriv]
          simp only [add_apply, smul_apply, C_0, zero_mul, add_zero, smul_eq_mul, C_add]
          conv_lhs => rw [hdx0, hN0_form]
          rw [pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          ring
        · have hdx1 : diagDeriv α β (X 1) = C β * X 1 := by
            simp [diagDeriv]
          simp only [add_apply, smul_apply, C_0, zero_mul, zero_add, smul_eq_mul, C_add]
          conv_lhs => rw [hdx1, hN1_form]
          rw [pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          ring

/-- **Van den Essen's Classification of Locally Finite Plane Derivations**: over an algebraically
closed field `K` of characteristic zero, every nonzero locally finite `K`-derivation on
`K[X_0, X_1]` is conjugate by an algebra automorphism to one of:
1. `f(X_0) ∂_1` for some nonzero `f : K[X]`,
2. `∂_0 + b X_1 ∂_1` for some `b ≠ 0`,
3. `a X_0 ∂_0 + (a m X_1 + X_0^m) ∂_1` for some `a ≠ 0` and `m ≥ 2`,
4. `(a X_0 + b X_1) ∂_0 + (c X_0 + d X_1) ∂_1` for some `a, b, c, d : K`. -/
theorem isLocallyFinite_plane_classification {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hD : D.IsLocallyFinite) (hD0 : D ≠ 0) :
    ∃ φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      let D' := D.conjAlgEquiv φ
      (∃ f : K[X], f ≠ 0 ∧
        D' = Polynomial.aeval (R := K) (MvPolynomial.X (R := K) (0 : Fin 2)) f •
          MvPolynomial.pderiv (1 : Fin 2)) ∨
      (∃ b : K, b ≠ 0 ∧
        D' = MvPolynomial.pderiv (0 : Fin 2) +
          (C b * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)) ∨
      (∃ (a : K) (m : ℕ), a ≠ 0 ∧ 2 ≤ m ∧
        D' = (C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
          (C (a * (m : K)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
            MvPolynomial.pderiv (1 : Fin 2)) ∨
      (∃ a b c d : K,
        D' = (C a * X (0 : Fin 2) + C b * X (1 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
          (C c * X (0 : Fin 2) + C d * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)) := by
  let Ds := D.lfSemisimplePart hD
  let Dn := D.lfNilpotentPart hD
  by_cases hDs : Ds = 0
  · have hD_ln : D.IsLocallyNilpotent := by
      have heq : D = Dn := by
        have h := D.lfSemisimplePart_add_lfNilpotentPart hD
        rw [show D.lfSemisimplePart hD = Ds from rfl, hDs, zero_add] at h
        exact h.symm
      rw [heq]
      exact D.isLocallyNilpotent_lfNilpotentPart hD
    obtain ⟨σ, f, hσ⟩ :=
      MvPolynomial.PlaneAutomorphism.exists_conjAlgEquiv_eq_aeval_smul_pderiv_zero D hD_ln
    let sw := MvPolynomial.swapAut (R := K) (0 : Fin 2) 1
    have hconj : D.conjAlgEquiv (σ.trans sw) =
        Polynomial.aeval (R := K) (MvPolynomial.X (R := K) (0 : Fin 2)) f •
          MvPolynomial.pderiv (1 : Fin 2) := by
      rw [conjAlgEquiv_trans, hσ]
      refine MvPolynomial.derivation_ext fun i ↦ ?_
      rw [conjAlgEquiv_apply]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp [sw, MvPolynomial.swapAut_symm, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      · have hsw1s : sw.symm (X (1 : Fin 2)) = X (0 : Fin 2) := by
          simp [sw, MvPolynomial.swapAut_symm]
        rw [hsw1s, smul_apply, pderiv_X_self, smul_eq_mul, mul_one]
        change sw.toAlgHom (Polynomial.aeval (X 1) f) = _
        rw [← Polynomial.aeval_algHom_apply]
        change Polynomial.aeval (sw (X 1)) f = _
        simp [sw]
    have hf0 : f ≠ 0 := by
      intro hf
      apply hD0
      have h0 : D.conjAlgEquiv (σ.trans sw) = 0 := by rw [hconj, hf, map_zero, zero_smul]
      rw [← D.conjAlgEquiv_refl, ← (σ.trans sw).self_trans_symm, conjAlgEquiv_trans, h0,
        conjAlgEquiv_zero]
    exact ⟨σ.trans sw, Or.inl ⟨f, hf0, hconj⟩⟩
  · have hDs_ss : Ds.IsSemisimple := D.isSemisimple_lfSemisimplePart_of_isAlgClosed hD
    obtain ⟨φ, α, β, hφ_diag⟩ := IsSemisimple.exists_conjAlgEquiv_diag Ds hDs_ss
    let E := D.conjAlgEquiv φ
    have hE : E.IsLocallyFinite := (D.isLocallyFinite_conjAlgEquiv_iff φ).mpr hD
    let Es := E.lfSemisimplePart hE
    let En := E.lfNilpotentPart hE
    have hEs_eq : Es = diagDeriv α β := by
      change (D.conjAlgEquiv φ).lfSemisimplePart (hD.conjAlgEquiv φ) = diagDeriv α β
      rw [D.lfSemisimplePart_conjAlgEquiv hD φ]
      exact hφ_diag
    have hE_eq : E = diagDeriv α β + En := by
      rw [← hEs_eq]
      exact (E.lfSemisimplePart_add_lfNilpotentPart hE).symm
    have hEn_nil : En.IsLocallyNilpotent := E.isLocallyNilpotent_lfNilpotentPart hE
    have hcomm : ⁅diagDeriv α β, En⁆ = 0 := by
      rw [← hEs_eq]
      exact E.lie_lfSemisimplePart_lfNilpotentPart hE
    have hαβ_ne : α ≠ 0 ∨ β ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hDs
      have hdiag0 : (C α * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
          (C β * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2) =
          (0 : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) := by
        simp [hboth.1, hboth.2]
      have hDs_conj0 : Ds.conjAlgEquiv φ = 0 := by rw [hφ_diag, hdiag0]
      rw [← Ds.conjAlgEquiv_refl, ← φ.self_trans_symm, conjAlgEquiv_trans, hDs_conj0,
        conjAlgEquiv_zero]
    by_cases hEn0 : En = 0
    · refine ⟨φ, Or.inr (Or.inr (Or.inr ⟨α, 0, 0, β, ?_⟩))⟩
      change E = _
      rw [hE_eq, hEn0, add_zero]
      simp [diagDeriv]
    · by_cases hα0 : α = 0
      · have hβ : β ≠ 0 := hαβ_ne.resolve_left (not_not.mpr hα0)
        have hw := weight_eq_of_commute_diagDeriv hcomm
        rw [hα0] at hw
        obtain ⟨c₀, hc₀, hEn0_eq, hEn1_eq⟩ := lnd_case_alpha_zero hEn_nil hEn0 hβ hw
        let s := MvPolynomial.rescaleEquiv ![Units.mk0 c₀ hc₀, (1 : Kˣ)]
        have hs1 : s (X 1) = X 1 := by
          simp [s, rescaleEquiv_apply, rescale_X]
        have hss0 : s.symm (X 0) = C c₀⁻¹ * X 0 := by
          simp [s, rescaleEquiv_symm, rescaleEquiv_apply, rescale_X]
        have hss1 : s.symm (X 1) = X 1 := by
          simp [s, rescaleEquiv_symm, rescaleEquiv_apply, rescale_X]
        refine ⟨φ.trans s, Or.inr (Or.inl ⟨β, hβ, ?_⟩)⟩
        rw [conjAlgEquiv_trans]
        change E.conjAlgEquiv s = _
        refine MvPolynomial.derivation_ext fun i ↦ ?_
        rw [hE_eq, hα0, conjAlgEquiv_add, add_apply, conjAlgEquiv_apply, conjAlgEquiv_apply]
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · have hdx0 : diagDeriv 0 β (X 0) = 0 := by
            simp [diagDeriv]
          rw [hss0, derivation_C_mul, derivation_C_mul, hdx0, hEn0_eq, mul_zero,
            _root_.map_zero, zero_add, _root_.map_mul, algEquiv_C, algEquiv_C, ← C_mul,
            inv_mul_cancel₀ hc₀, C_1]
          simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        · have hdx1 : diagDeriv 0 β (X 1) = C β * X 1 := by
            simp [diagDeriv]
          rw [hss1, hdx1, hEn1_eq, _root_.map_zero, add_zero, _root_.map_mul, algEquiv_C, hs1]
          simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
      · by_cases hβ0 : β = 0
        · let sw := MvPolynomial.swapAut (R := K) (0 : Fin 2) 1
          let E' := E.conjAlgEquiv sw
          let En' := En.conjAlgEquiv sw
          have hEn' : En'.IsLocallyNilpotent :=
            (En.isLocallyNilpotent_conjAlgEquiv_iff sw).mpr hEn_nil
          have hEn'0 : En' ≠ 0 := fun h ↦ hEn0 (by
            rw [← En.conjAlgEquiv_refl, ← sw.self_trans_symm, conjAlgEquiv_trans,
              show En.conjAlgEquiv sw = 0 from h, conjAlgEquiv_zero])
          have hdiag_sw : (diagDeriv α 0).conjAlgEquiv sw = diagDeriv 0 α := by
            refine MvPolynomial.derivation_ext fun j ↦ ?_
            have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
            rcases hj with rfl | rfl <;> simp [diagDeriv, conjAlgEquiv_apply, sw, swapAut_symm]
          have hE'_eq : E' = diagDeriv 0 α + En' := by
            rw [show E' = E.conjAlgEquiv sw from rfl, hE_eq, hβ0, conjAlgEquiv_add, hdiag_sw]
          have hcomm' : ⁅diagDeriv 0 α, En'⁆ = 0 := by
            rw [← hdiag_sw, show En' = En.conjAlgEquiv sw from rfl, ← conjAlgEquiv_lie]
            rw [hβ0] at hcomm
            rw [hcomm, conjAlgEquiv_zero]
          have hw' := weight_eq_of_commute_diagDeriv hcomm'
          obtain ⟨c₀, hc₀, hEn'0_eq, hEn'1_eq⟩ := lnd_case_alpha_zero hEn' hEn'0 hα0 hw'
          let s := MvPolynomial.rescaleEquiv ![Units.mk0 c₀ hc₀, (1 : Kˣ)]
          have hs1 : s (X 1) = X 1 := by
            simp [s, rescaleEquiv_apply, rescale_X]
          have hss0 : s.symm (X 0) = C c₀⁻¹ * X 0 := by
            simp [s, rescaleEquiv_symm, rescaleEquiv_apply, rescale_X]
          have hss1 : s.symm (X 1) = X 1 := by
            simp [s, rescaleEquiv_symm, rescaleEquiv_apply, rescale_X]
          refine ⟨(φ.trans sw).trans s, Or.inr (Or.inl ⟨α, hα0, ?_⟩)⟩
          rw [conjAlgEquiv_trans, conjAlgEquiv_trans]
          change E'.conjAlgEquiv s = _
          refine MvPolynomial.derivation_ext fun i ↦ ?_
          rw [hE'_eq, conjAlgEquiv_add, add_apply, conjAlgEquiv_apply, conjAlgEquiv_apply]
          have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          rcases hi with rfl | rfl
          · have hdx0 : diagDeriv 0 α (X 0) = 0 := by
              simp [diagDeriv]
            rw [hss0, derivation_C_mul, derivation_C_mul, hdx0, hEn'0_eq, mul_zero,
              _root_.map_zero, zero_add, _root_.map_mul, algEquiv_C, algEquiv_C, ← C_mul,
              inv_mul_cancel₀ hc₀, C_1]
            simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          · have hdx1 : diagDeriv 0 α (X 1) = C α * X 1 := by
              simp [diagDeriv]
            rw [hss1, hdx1, hEn'1_eq, _root_.map_zero, add_zero, _root_.map_mul, algEquiv_C, hs1]
            simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
        · obtain ⟨ψ, hψ⟩ :=
            lnd_commute_diagDeriv_nonlin E hα0 hβ0 En hEn_nil hEn0 hE_eq hcomm
          refine ⟨φ.trans ψ, ?_⟩
          rw [conjAlgEquiv_trans]
          rcases hψ with h3 | h4
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))

end PlaneLFDClassification

end Derivation
