module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Prime-Ideal Diagonal-Jacobian Branch Isolation

This file proves `Complex.prime_smooth_peel`: given any prime ideal `P ⊂ ℝ[X_0, …, X_{N-1}]`,
there exist a dependent coordinate subset `S_dep ⊆ Fin N`, defining polynomials `f j ∈ P`
(`j ∈ S_dep`) whose `S_dep × S_dep` Jacobian matrix is diagonal and invertible modulo `P`, and an
isolator `U ∉ P` with `U * P ⊆ Ideal.span (Set.range f)`.
-/

open Set
open scoped BigOperators

namespace Complex

public section

/-- A prime ideal in `MvPolynomial S F` over a field `F` that contains a nonzero univariate
polynomial in each variable `X j` is maximal. -/
private lemma isMaximal_of_mem_univariate {S : Type*} {F : Type*} [Field F]
    (m : Ideal (MvPolynomial S F)) [m.IsPrime]
    (p : S → Polynomial F) (hp_ne : ∀ j : S, p j ≠ 0)
    (hm_mem : ∀ j : S, Polynomial.aeval (MvPolynomial.X j : MvPolynomial S F) (p j) ∈ m) :
    m.IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hint_all : ∀ q : MvPolynomial S F, IsIntegral F (Ideal.Quotient.mk m q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk m (MvPolynomial.C a) =
          algebraMap F (MvPolynomial S F ⧸ m) a := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add f g hf hg =>
      rw [map_add]
      exact hf.add hg
    | mul_X f j hf =>
      rw [map_mul]
      refine hf.mul ?_
      let qj : Polynomial F := Polynomial.C (p j).leadingCoeff⁻¹ * p j
      refine ⟨qj, ?_, ?_⟩
      · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
          (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hp_ne j)))
      · have hev : Polynomial.eval₂ (algebraMap F (MvPolynomial S F ⧸ m))
            (Ideal.Quotient.mk m (MvPolynomial.X j)) (p j) =
            Ideal.Quotient.mk m (Polynomial.aeval (MvPolynomial.X j) (p j)) := by
          rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
          rfl
        have hzero : Ideal.Quotient.mk m (Polynomial.aeval (MvPolynomial.X j) (p j)) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (hm_mem j)
        rw [Polynomial.eval₂_mul, hev, hzero, mul_zero]
  refine
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx ↦ by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨u, hu⟩ := (hint_all q).isUnit hx
        exact ⟨(u⁻¹ : (MvPolynomial S F ⧸ m)ˣ), by rw [← hu]; exact u.mul_inv⟩ }

/-- Inductive step of branch isolation: given a residue field `L` with surjective `π : R' →+* L`
having kernel `m'`, lift a separable cofactor across `L[Y]` to produce a branch isolator outside
`m`. -/
private lemma branch_isolator_step {N : ℕ} {F : Type*} [Field F] [CharZero F]
    {j₀ : Fin N} {s' : Finset (Fin N)} (hj₀ : j₀ ∉ s')
    (p : Fin N → Polynomial F) (hp₀_irr : Irreducible (p j₀))
    (m : Ideal (MvPolynomial {j : Fin N // j ∈ insert j₀ s'} F)) [m.IsPrime]
    (hm₀ : Polynomial.aeval
      (MvPolynomial.X (⟨j₀, Finset.mem_insert_self j₀ s'⟩ : {j // j ∈ insert j₀ s'}))
      (p j₀) ∈ m)
    {m' : Ideal (MvPolynomial {j : Fin N // j ∈ s'} F)}
    (hm'_def : m' = m.comap
      (MvPolynomial.rename (fun x : {j : Fin N // j ∈ s'} ↦
        (⟨x.val, Finset.mem_insert_of_mem x.property⟩ : {j // j ∈ insert j₀ s'}))).toRingHom)
    (L : Type*) [Field L]
    (π : MvPolynomial {j : Fin N // j ∈ s'} F →+* L)
    (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ r', π r' = 0 ↔ r' ∈ m')
    {e' : MvPolynomial {j : Fin N // j ∈ s'} F} (he'_not : e' ∉ m')
    (he'_iso : ∀ q' ∈ m', e' * q' ∈ Ideal.span
      (Set.range fun j : {j : Fin N // j ∈ s'} ↦
        Polynomial.aeval (MvPolynomial.X j) (p j.val))) :
    ∃ e : MvPolynomial {j : Fin N // j ∈ insert j₀ s'} F, e ∉ m ∧
      ∀ q ∈ m, e * q ∈ Ideal.span
        (Set.range fun j : {j : Fin N // j ∈ insert j₀ s'} ↦
          Polynomial.aeval (MvPolynomial.X j) (p j.val)) := by
  classical
  let S := {j : Fin N // j ∈ insert j₀ s'}
  let S' := {j : Fin N // j ∈ s'}
  let R := MvPolynomial S F
  let R' := MvPolynomial S' F
  let inc : S' → S := fun x ↦ ⟨x.val, Finset.mem_insert_of_mem x.property⟩
  let ι : R' →ₐ[F] R := MvPolynomial.rename inc
  let eOpt : S ≃ Option S' :=
    { toFun := fun x ↦ if hx : x.val = j₀ then none
        else some ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩
      invFun := fun o ↦ o.elim ⟨j₀, Finset.mem_insert_self j₀ s'⟩ inc
      left_inv := fun x ↦ by
        by_cases hx : x.val = j₀
        · simp only [hx, ↓reduceDIte, Option.elim_none]
          exact Subtype.ext hx.symm
        · simp [hx, inc]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some y =>
          have hne : y.val ≠ j₀ := fun h ↦ hj₀ (h ▸ y.property)
          simp [inc, hne] }
  have heOpt_inc : ∀ y : S', eOpt (inc y) = some y := fun y ↦ by
    have hne : y.val ≠ j₀ := fun h ↦ hj₀ (h ▸ y.property)
    simp [eOpt, inc, hne]
  have heOpt_j₀ : eOpt ⟨j₀, Finset.mem_insert_self j₀ s'⟩ = none := by
    simp [eOpt]
  let φ : R ≃ₐ[F] Polynomial R' :=
    (MvPolynomial.renameEquiv F eOpt).trans (MvPolynomial.optionEquivLeft F S')
  have hφ_ι : ∀ r' : R', φ (ι r') = Polynomial.C r' := fun r' ↦ by
    induction r' using MvPolynomial.induction_on with
    | C a =>
      change MvPolynomial.optionEquivLeft F S'
          (MvPolynomial.rename eOpt (MvPolynomial.rename inc (MvPolynomial.C a))) = _
      rw [MvPolynomial.rename_C, MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a y ha =>
      rw [map_mul, map_mul, map_mul, ha]
      congr 1
      change MvPolynomial.optionEquivLeft F S'
          (MvPolynomial.rename eOpt (MvPolynomial.rename inc (MvPolynomial.X y))) = _
      rw [MvPolynomial.rename_X, MvPolynomial.rename_X, heOpt_inc y,
        MvPolynomial.optionEquivLeft_X_some]
  have hφ_X0 : φ (MvPolynomial.X ⟨j₀, Finset.mem_insert_self j₀ s'⟩) = Polynomial.X := by
    change MvPolynomial.optionEquivLeft F S'
        (MvPolynomial.rename eOpt (MvPolynomial.X ⟨j₀, Finset.mem_insert_self j₀ s'⟩)) = _
    rw [MvPolynomial.rename_X, heOpt_j₀, MvPolynomial.optionEquivLeft_X_none]
  have hφ_symm_poly : ∀ g : Polynomial R',
      φ.symm g = g.sum fun d a ↦
        ι a * (MvPolynomial.X ⟨j₀, Finset.mem_insert_self j₀ s'⟩) ^ d := by
    intro g
    apply φ.injective
    rw [φ.apply_symm_apply, Polynomial.sum_def, map_sum]
    conv_lhs => rw [g.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_mul, map_pow, hφ_ι, hφ_X0]
  let πY : Polynomial R' →+* Polynomial L := Polynomial.mapRingHom π
  let ψ : R →+* Polynomial L := πY.comp φ.toRingEquiv.toRingHom
  have hψ_apply : ∀ r : R, ψ r = (φ r).map π := fun _ ↦ rfl
  have hπY_surj : Function.Surjective πY := Polynomial.map_surjective π hπ_surj
  have hψ_surj : Function.Surjective ψ := hπY_surj.comp φ.surjective
  have hker_ψ : ∀ r : R, ψ r = 0 → r ∈ m := fun r hr ↦ by
    have hcoeff : ∀ d : ℕ, (φ r).coeff d ∈ m' := fun d ↦ by
      have hcd := congrArg (fun f : Polynomial L ↦ f.coeff d) hr
      rw [hψ_apply, Polynomial.coeff_map, Polynomial.coeff_zero] at hcd
      exact (hπ_ker _).mp hcd
    have hr_eq : r = (φ r).sum fun d a ↦
        ι a * (MvPolynomial.X ⟨j₀, Finset.mem_insert_self j₀ s'⟩) ^ d := by
      have := hφ_symm_poly (φ r)
      simpa using this
    rw [hr_eq, Polynomial.sum_def]
    refine Ideal.sum_mem m fun d _ ↦ ?_
    refine m.mul_mem_right _ ?_
    have hm'd := hcoeff d
    rw [hm'_def] at hm'd
    exact hm'd
  let M_L : Ideal (Polynomial L) := Ideal.map ψ m
  have hmem_ML : ∀ r : R, ψ r ∈ M_L ↔ r ∈ m := fun r ↦ by
    constructor
    · intro hmem
      rw [Ideal.mem_map_iff_of_surjective ψ hψ_surj] at hmem
      obtain ⟨r₀, hr₀, heq⟩ := hmem
      have hdiff : r - r₀ ∈ m := hker_ψ (r - r₀) (by rw [map_sub, heq, sub_self])
      simpa using m.add_mem hdiff hr₀
    · exact Ideal.mem_map_of_mem ψ
  have hML_ne_top : M_L ≠ ⊤ := by
    intro htop
    have h1 : ψ 1 ∈ M_L := by rw [map_one, htop]; trivial
    exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one m).mpr ((hmem_ML 1).mp h1))
  let q : Polynomial L := Submodule.IsPrincipal.generator M_L
  have hM_L_eq : M_L = Ideal.span {q} := (Submodule.IsPrincipal.span_singleton_generator M_L).symm
  let g₀ : R := Polynomial.aeval
    (MvPolynomial.X (⟨j₀, Finset.mem_insert_self j₀ s'⟩ : S)) (p j₀)
  let p₀_L : Polynomial L := (p j₀).map (π.comp (algebraMap F R'))
  have hψ_g₀ : ψ g₀ = p₀_L := by
    have hφ_g₀ : φ g₀ = (p j₀).map (algebraMap F R') := by
      dsimp only [g₀]
      induction p j₀ using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, Polynomial.map_add, ha, hb]
      | monomial n c =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow, hφ_X0, Polynomial.map_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial]
        congr 1
        have hC : algebraMap F R c = ι (algebraMap F R' c) := by
          change MvPolynomial.C c = MvPolynomial.rename inc (MvPolynomial.C c)
          rw [MvPolynomial.rename_C]
        rw [hC, hφ_ι]
    rw [hψ_apply, hφ_g₀, Polynomial.map_map]
  have hp₀_mem : p₀_L ∈ Ideal.span {q} := by
    rw [← hM_L_eq, ← hψ_g₀]
    exact (hmem_ML g₀).mpr hm₀
  obtain ⟨r_L, hr_L⟩ := Ideal.mem_span_singleton.mp hp₀_mem
  have hr_L_not : r_L ∉ M_L := by
    intro hr_in
    rw [hM_L_eq, Ideal.mem_span_singleton] at hr_in
    obtain ⟨t_L, ht_L⟩ := hr_in
    have hp₀_sep : p₀_L.Separable := hp₀_irr.separable.map
    rw [Polynomial.separable_def'] at hp₀_sep
    obtain ⟨a_L, b_L, hab⟩ := hp₀_sep
    have hq_dvd_p : q ∣ p₀_L := ⟨r_L, hr_L⟩
    have hq_dvd_der : q ∣ Polynomial.derivative p₀_L := by
      rw [hr_L, ht_L, Polynomial.derivative_mul, Polynomial.derivative_mul]
      refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_refl q) _)
      rw [← mul_assoc]
      exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
    have hq_dvd_one : q ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hq_dvd_p a_L) (dvd_mul_of_dvd_right hq_dvd_der b_L)
    have h1_mem : (1 : Polynomial L) ∈ M_L := by
      rw [hM_L_eq, Ideal.mem_span_singleton]
      exact hq_dvd_one
    exact hML_ne_top ((Ideal.eq_top_iff_one M_L).mpr h1_mem)
  obtain ⟨r_tilde, hr_tilde⟩ := hπY_surj r_L
  let r_R : R := φ.symm r_tilde
  have hψ_rR : ψ r_R = r_L := by
    rw [hψ_apply, φ.apply_symm_apply]
    exact hr_tilde
  have hr_R_not : r_R ∉ m := fun h ↦ hr_L_not (hψ_rR ▸ (hmem_ML r_R).mpr h)
  have he'_R_not : ι e' ∉ m := fun h ↦ he'_not (hm'_def.symm ▸ h)
  let J : Ideal R :=
    Ideal.span (Set.range fun j : S ↦ Polynomial.aeval (MvPolynomial.X j) (p j.val))
  have hg₀_J : g₀ ∈ J :=
    Ideal.subset_span ⟨⟨j₀, Finset.mem_insert_self j₀ s'⟩, rfl⟩
  have hι_J' : ∀ y ∈ Ideal.span (Set.range fun j : S' ↦
      Polynomial.aeval (MvPolynomial.X j) (p j.val)), ι y ∈ J := by
    intro y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact J.add_mem ha hb)
      (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul]; exact J.mul_mem_left _ hb) hy
    rintro _ ⟨j, rfl⟩
    have heq : ι (Polynomial.aeval (MvPolynomial.X j) (p j.val)) =
        Polynomial.aeval (MvPolynomial.X (inc j)) (p (inc j).val) := by
      rw [← Polynomial.aeval_algHom_apply]
      dsimp only [ι]
      rw [MvPolynomial.rename_X]
    rw [heq]
    exact Ideal.subset_span ⟨inc j, rfl⟩
  refine ⟨ι e' * r_R, Ideal.IsPrime.mul_notMem inferInstance he'_R_not hr_R_not,
    fun x hx ↦ ?_⟩
  have hx_ML : ψ x ∈ Ideal.span {q} := hM_L_eq ▸ (hmem_ML x).mpr hx
  obtain ⟨s_L, hs_L⟩ := Ideal.mem_span_singleton.mp hx_ML
  obtain ⟨s_tilde, hs_tilde⟩ := hπY_surj s_L
  let s_R : R := φ.symm s_tilde
  have hψ_sR : ψ s_R = s_L := by
    rw [hψ_apply, φ.apply_symm_apply]
    exact hs_tilde
  let diff : R := r_R * x - g₀ * s_R
  have hψ_diff : ψ diff = 0 := by
    simp only [diff, map_sub, map_mul, hψ_rR, hs_L, hψ_g₀, hψ_sR, hr_L]
    ring
  have hcoeff_diff : ∀ d : ℕ, (φ diff).coeff d ∈ m' := fun d ↦ by
    have hcd := congrArg (fun f : Polynomial L ↦ f.coeff d) hψ_diff
    rw [hψ_apply, Polynomial.coeff_map, Polynomial.coeff_zero] at hcd
    exact (hπ_ker _).mp hcd
  have hdiff_eq : diff = (φ diff).sum fun d a ↦
      ι a * (MvPolynomial.X ⟨j₀, Finset.mem_insert_self j₀ s'⟩) ^ d := by
    have := hφ_symm_poly (φ diff)
    simpa using this
  have hmul_diff : ι e' * diff ∈ J := by
    rw [hdiff_eq, Polynomial.sum_def, Finset.mul_sum]
    refine Ideal.sum_mem J fun d _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    exact J.mul_mem_right _ (hι_J' _ (he'_iso _ (hcoeff_diff d)))
  have hfinal : ι e' * r_R * x = ι e' * diff + (ι e' * s_R) * g₀ := by
    dsimp only [diff]; ring
  rw [hfinal]
  exact J.add_mem hmul_diff (J.mul_mem_left _ hg₀_J)

/-- Branch isolation over a characteristic-zero field: for any prime ideal `m ⊂ F[X_s]` containing
irreducible univariate polynomials `p j (X j)` (`j ∈ s`), there exists `e ∉ m` such that
`e * m ⊆ ⟨p j (X j) : j ∈ s⟩`. -/
private lemma exists_branch_isolator {N : ℕ} {F : Type*} [Field F] [CharZero F]
    (s : Finset (Fin N))
    (p : Fin N → Polynomial F)
    (hp_irr : ∀ j ∈ s, Irreducible (p j))
    (m : Ideal (MvPolynomial {j : Fin N // j ∈ s} F)) [m.IsPrime]
    (hm_mem : ∀ j (hj : j ∈ s),
      Polynomial.aeval (MvPolynomial.X (⟨j, hj⟩ : {j // j ∈ s})) (p j) ∈ m) :
    ∃ e : MvPolynomial {j : Fin N // j ∈ s} F, e ∉ m ∧
      ∀ q ∈ m, e * q ∈ Ideal.span
        (Set.range fun j : {j : Fin N // j ∈ s} ↦
          Polynomial.aeval (MvPolynomial.X j) (p j.val)) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨1, Ideal.IsPrime.ne_top inferInstance ∘ (Ideal.eq_top_iff_one m).mpr,
      fun q hq ↦ ?_⟩
    have hq0 : q = 0 := by
      have hconst : ∀ x : MvPolynomial {j : Fin N // j ∈ (∅ : Finset (Fin N))} F,
          x = MvPolynomial.C
            (MvPolynomial.eval (fun j ↦ False.elim (Finset.notMem_empty j.val j.property)) x) := by
        intro x
        induction x using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
        | mul_X a j _ => exact False.elim (Finset.notMem_empty j.val j.property)
      by_contra hne
      set a := MvPolynomial.eval (fun j ↦ False.elim (Finset.notMem_empty j.val j.property)) q
      have ha_ne : a ≠ 0 := fun ha0 ↦
        hne ((hconst q).trans ((congrArg MvPolynomial.C ha0).trans (map_zero _)))
      have h1 : (1 : MvPolynomial {j : Fin N // j ∈ (∅ : Finset (Fin N))} F) ∈ m := by
        have hmul : MvPolynomial.C a⁻¹ * q = 1 := by
          conv_lhs => rw [hconst q]
          rw [← map_mul, inv_mul_cancel₀ ha_ne, map_one]
        rw [← hmul]
        exact m.mul_mem_left _ hq
      exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one m).mpr h1)
    rw [hq0, mul_zero]
    exact Ideal.zero_mem _
  | @insert j₀ s' hj₀ ih =>
    let inc : {j : Fin N // j ∈ s'} → {j : Fin N // j ∈ insert j₀ s'} :=
      fun x ↦ ⟨x.val, Finset.mem_insert_of_mem x.property⟩
    let ι : MvPolynomial {j : Fin N // j ∈ s'} F →ₐ[F]
        MvPolynomial {j : Fin N // j ∈ insert j₀ s'} F :=
      MvPolynomial.rename inc
    let m' : Ideal (MvPolynomial {j : Fin N // j ∈ s'} F) := m.comap ι.toRingHom
    have hm'_prime : m'.IsPrime := Ideal.comap_isPrime m ι.toRingHom
    have hm'_mem : ∀ j (hj : j ∈ s'),
        Polynomial.aeval (MvPolynomial.X (⟨j, hj⟩ : {j // j ∈ s'})) (p j) ∈ m' := by
      intro j hj
      rw [Ideal.mem_comap]
      have h1 : ι (Polynomial.aeval (MvPolynomial.X (⟨j, hj⟩ : {j // j ∈ s'})) (p j)) =
          Polynomial.aeval (MvPolynomial.X (inc ⟨j, hj⟩)) (p j) := by
        rw [← Polynomial.aeval_algHom_apply]
        dsimp only [ι]
        rw [MvPolynomial.rename_X]
      change ι (Polynomial.aeval (MvPolynomial.X (⟨j, hj⟩ : {j // j ∈ s'})) (p j)) ∈ m
      rw [h1]
      exact hm_mem j (Finset.mem_insert_of_mem hj)
    have hm'_max : m'.IsMaximal :=
      @isMaximal_of_mem_univariate _ _ _ m' hm'_prime (fun j ↦ p j.val)
        (fun j ↦ (hp_irr j.val (Finset.mem_insert_of_mem j.property)).ne_zero)
        (fun j ↦ hm'_mem j.val j.property)
    obtain ⟨e', he'_not, he'_iso⟩ := @ih
      (fun j hj ↦ hp_irr j (Finset.mem_insert_of_mem hj)) m' hm'_prime hm'_mem
    exact @branch_isolator_step N F _ _ j₀ s' hj₀ p
      (hp_irr j₀ (Finset.mem_insert_self j₀ s')) m inferInstance
      (hm_mem j₀ (Finset.mem_insert_self j₀ s')) m' rfl
      (MvPolynomial {j : Fin N // j ∈ s'} F ⧸ m') (@Ideal.Quotient.field _ _ m' hm'_max)
      (Ideal.Quotient.mk m') Ideal.Quotient.mk_surjective
      (fun _ ↦ Ideal.Quotient.eq_zero_iff_mem) e' he'_not he'_iso

/-- Helper to clear the finitely many denominators of an element of
`MvPolynomial S (FractionRing R₀)` when `R₀` is an integral domain. -/
private lemma exists_denom_clear_mvPoly {S R₀ : Type*} [CommRing R₀] [IsDomain R₀]
    (α : MvPolynomial S (FractionRing R₀)) :
    ∃ (d : R₀) (q : MvPolynomial S R₀), d ≠ 0 ∧
      MvPolynomial.C (algebraMap R₀ (FractionRing R₀) d) * α =
        MvPolynomial.map (algebraMap R₀ (FractionRing R₀)) q := by
  classical
  have hterm : ∀ m ∈ α.support, ∃ (d : R₀) (a : R₀), d ≠ 0 ∧
      algebraMap R₀ (FractionRing R₀) d * α.coeff m =
        algebraMap R₀ (FractionRing R₀) a := by
    intro m _
    obtain ⟨⟨a, ⟨d, hd⟩⟩, hsec⟩ :=
      IsLocalization.surj (nonZeroDivisors R₀) (α.coeff m)
    refine ⟨d, a, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
    simpa [mul_comm] using hsec
  choose d_of a_of hd_ne ha_eq using hterm
  let D : R₀ := ∏ m ∈ α.support.attach, d_of m.val m.property
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hd_ne m.val m.property
  let q : MvPolynomial S R₀ := ∑ m ∈ α.support.attach,
    MvPolynomial.monomial m.val
      ((∏ m' ∈ α.support.attach.erase m, d_of m'.val m'.property) * a_of m.val m.property)
  refine ⟨D, q, hD_ne, ?_⟩
  conv_lhs => rw [α.as_sum]
  rw [Finset.mul_sum, map_sum]
  rw [← Finset.sum_attach α.support]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
  congr 1
  have hD_split : D =
    (∏ m' ∈ α.support.attach.erase m, d_of m'.val m'.property) * d_of m.val m.property := by
    rw [mul_comm]
    exact (Finset.mul_prod_erase α.support.attach (fun x ↦ d_of x.val x.property)
      (Finset.mem_attach _ m)).symm
  rw [hD_split, map_mul, map_mul, mul_assoc, ha_eq m.val m.property]

/-- Helper to clear denominators of a univariate polynomial over `FractionRing R₀`. -/
private lemma exists_denom_clear_poly {R₀ : Type*} [CommRing R₀] [IsDomain R₀]
    (p : Polynomial (FractionRing R₀)) :
    ∃ (d : R₀) (q : Polynomial R₀), d ≠ 0 ∧
      Polynomial.C (algebraMap R₀ (FractionRing R₀) d) * p =
        q.map (algebraMap R₀ (FractionRing R₀)) := by
  classical
  have hterm : ∀ k ∈ p.support, ∃ (d : R₀) (a : R₀), d ≠ 0 ∧
      algebraMap R₀ (FractionRing R₀) d * p.coeff k =
        algebraMap R₀ (FractionRing R₀) a := by
    intro k _
    obtain ⟨⟨a, ⟨d, hd⟩⟩, hsec⟩ :=
      IsLocalization.surj (nonZeroDivisors R₀) (p.coeff k)
    refine ⟨d, a, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
    simpa [mul_comm] using hsec
  choose d_of a_of hd_ne ha_eq using hterm
  let D : R₀ := ∏ k ∈ p.support.attach, d_of k.val k.property
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd_ne k.val k.property
  let q : Polynomial R₀ := ∑ k ∈ p.support.attach,
    Polynomial.monomial k.val
      ((∏ k' ∈ p.support.attach.erase k, d_of k'.val k'.property) * a_of k.val k.property)
  refine ⟨D, q, hD_ne, ?_⟩
  conv_lhs => rw [p.as_sum_support]
  rw [Finset.mul_sum, Polynomial.map_sum]
  rw [← Finset.sum_attach p.support]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
  congr 1
  have hD_split : D =
    (∏ k' ∈ p.support.attach.erase k, d_of k'.val k'.property) * d_of k.val k.property := by
    rw [mul_comm]
    exact (Finset.mul_prod_erase p.support.attach (fun x ↦ d_of x.val x.property)
      (Finset.mem_attach _ k)).symm
  rw [hD_split, map_mul, map_mul, mul_assoc, ha_eq k.val k.property]

/-- Prime-ideal diagonal-Jacobian branch-isolation theorem: for any prime ideal `P` in
`MvPolynomial (Fin N) ℝ`, there exists a dependent coordinate set `S_dep`, defining polynomials
`f j ∈ P` (`j ∈ S_dep`) with diagonal nonvanishing `S_dep × S_dep` Jacobian modulo `P`, and an
isolator `U ∉ P` with `U * P ⊆ Ideal.span (Set.range f)`. -/
theorem prime_smooth_peel {N : ℕ}
    (P : Ideal (MvPolynomial (Fin N) ℝ)) [P.IsPrime] :
    ∃ (S_dep : Finset (Fin N))
      (f : {j : Fin N // j ∈ S_dep} → MvPolynomial (Fin N) ℝ)
      (U : MvPolynomial (Fin N) ℝ),
      (∀ j, f j ∈ P) ∧
      (∀ j k : {j : Fin N // j ∈ S_dep}, j ≠ k → MvPolynomial.pderiv k.val (f j) = 0) ∧
      (∀ j : {j : Fin N // j ∈ S_dep}, MvPolynomial.pderiv j.val (f j) ∉ P) ∧
      U ∉ P ∧
      (∀ q ∈ P, U * q ∈ Ideal.span (Set.range f)) := by
  classical
  let R := MvPolynomial (Fin N) ℝ
  let S_indep : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powerset.filter fun T ↦
    Function.Injective
      ((Ideal.Quotient.mk P).comp
        (MvPolynomial.rename (Subtype.val : {i // i ∈ T} → Fin N)).toRingHom)
  have h0_indep : (∅ : Finset (Fin N)) ∈ S_indep := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, ?_⟩
    rw [injective_iff_map_eq_zero]
    have hconst : ∀ a : MvPolynomial {i : Fin N // i ∈ (∅ : Finset (Fin N))} ℝ,
        a = MvPolynomial.C
          (MvPolynomial.eval (fun i ↦ False.elim (Finset.notMem_empty i.val i.property)) a) := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C c => simp
      | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]
      | mul_X x i _ => exact False.elim (Finset.notMem_empty i.val i.property)
    intro a ha
    set c := MvPolynomial.eval (fun i ↦ False.elim (Finset.notMem_empty i.val i.property)) a
    rw [hconst a] at ha ⊢
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_C, Ideal.Quotient.eq_zero_iff_mem] at ha
    by_cases hc : c = 0
    · exact (congrArg MvPolynomial.C hc).trans (map_zero _)
    · exfalso
      have h1 : (1 : R) ∈ P := by
        have : MvPolynomial.C c⁻¹ * MvPolynomial.C c = (1 : R) := by
          rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        rw [← this]
        exact P.mul_mem_left _ ha
      exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one P).mpr h1)
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image S_indep Finset.card ⟨∅, h0_indep⟩
  have hT_inj : Function.Injective ((Ideal.Quotient.mk P).comp
      (MvPolynomial.rename (Subtype.val : {i // i ∈ T} → Fin N)).toRingHom) :=
    (Finset.mem_filter.mp hT_mem).2
  let S_dep : Finset (Fin N) := Tᶜ
  let R_T := MvPolynomial {i : Fin N // i ∈ T} ℝ
  let F := FractionRing R_T
  have hF_charZero : CharZero F := ⟨by
    have h1 : Function.Injective (fun n : ℕ ↦ (algebraMap R_T F) (MvPolynomial.C (n : ℝ))) :=
      (IsFractionRing.injective R_T F).comp
        (Function.Injective.comp (MvPolynomial.C_injective _ _) (Nat.cast_injective (R := ℝ)))
    convert h1 using 1
    ext n
    simp⟩
  let ιT : R_T →ₐ[ℝ] R := MvPolynomial.rename Subtype.val
  have hιT_not_P : ∀ d : R_T, d ≠ 0 → ιT d ∉ P := fun d hd hmem ↦ by
    have h0 : ((Ideal.Quotient.mk P).comp ιT.toRingHom) d = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact hd (hT_inj (h0.trans (map_zero _).symm))
  let eSplitIdx : Fin N ≃ {j : Fin N // j ∈ S_dep} ⊕ {i : Fin N // i ∈ T} :=
    { toFun := fun k ↦ if hk : k ∈ T then Sum.inr ⟨k, hk⟩
        else Sum.inl ⟨k, Finset.mem_compl.mpr hk⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun k ↦ by by_cases hk : k ∈ T <;> simp [hk]
      right_inv := fun x ↦ by
        cases x with
        | inl j =>
          have hnot : j.val ∉ T := Finset.mem_compl.mp j.property
          simp [hnot]
        | inr i => simp [i.property] }
  let eSplit : R ≃ₐ[ℝ] MvPolynomial {j : Fin N // j ∈ S_dep} R_T :=
    (MvPolynomial.renameEquiv ℝ eSplitIdx).trans (MvPolynomial.sumAlgEquiv ℝ _ _)
  have heSplit_X_dep : ∀ j : {j : Fin N // j ∈ S_dep},
      eSplit (MvPolynomial.X j.val) = MvPolynomial.X j := fun j ↦ by
    have hnot : j.val ∉ T := Finset.mem_compl.mp j.property
    change MvPolynomial.sumAlgEquiv ℝ _ _ (MvPolynomial.rename eSplitIdx (MvPolynomial.X j.val)) =
      MvPolynomial.X j
    rw [MvPolynomial.rename_X,
      show eSplitIdx j.val = Sum.inl j from by simp [eSplitIdx, hnot],
      MvPolynomial.sumAlgEquiv_X_inl]
  have heSplit_ιT : ∀ d : R_T, eSplit (ιT d) = MvPolynomial.C d := fun d ↦ by
    induction d using MvPolynomial.induction_on with
    | C a =>
      change MvPolynomial.sumAlgEquiv ℝ _ _
        (MvPolynomial.rename eSplitIdx (MvPolynomial.rename Subtype.val (MvPolynomial.C a))) =
        MvPolynomial.C (MvPolynomial.C a)
      rw [MvPolynomial.rename_C, MvPolynomial.rename_C, MvPolynomial.sumAlgEquiv_C_inl]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha]
      congr 1
      change MvPolynomial.sumAlgEquiv ℝ _ _
        (MvPolynomial.rename eSplitIdx (MvPolynomial.rename Subtype.val (MvPolynomial.X i))) =
        MvPolynomial.C (MvPolynomial.X i)
      rw [MvPolynomial.rename_X, MvPolynomial.rename_X,
        show eSplitIdx i.val = Sum.inr i from by simp [eSplitIdx, i.property],
        MvPolynomial.sumAlgEquiv_X_inr]
  let loc : R →+* MvPolynomial {j : Fin N // j ∈ S_dep} F :=
    (MvPolynomial.map (algebraMap R_T F)).comp eSplit.toRingHom
  have hloc_inj : Function.Injective loc :=
    (MvPolynomial.map_injective (algebraMap R_T F)
      (IsFractionRing.injective R_T F)).comp eSplit.injective
  have hloc_ιT : ∀ d : R_T, loc (ιT d) = MvPolynomial.C (algebraMap R_T F d) := fun d ↦ by
    simp [loc, heSplit_ιT]
  have hloc_X_dep : ∀ j : {j : Fin N // j ∈ S_dep},
      loc (MvPolynomial.X j.val) = MvPolynomial.X j := fun j ↦ by
    simp [loc, heSplit_X_dep]
  have hloc_clear : ∀ α : MvPolynomial {j : Fin N // j ∈ S_dep} F,
      ∃ (d : R_T) (r : R), d ≠ 0 ∧ MvPolynomial.C (algebraMap R_T F d) * α = loc r := by
    intro α
    obtain ⟨d, q, hd, hEq⟩ := exists_denom_clear_mvPoly α
    refine ⟨d, eSplit.symm q, hd, ?_⟩
    simpa [loc] using hEq
  let m : Ideal (MvPolynomial {j : Fin N // j ∈ S_dep} F) := Ideal.map loc P
  have hm_char : ∀ α, α ∈ m ↔
      ∃ (d : R_T) (r : R), d ≠ 0 ∧ r ∈ P ∧
        MvPolynomial.C (algebraMap R_T F d) * α = loc r := by
    intro α
    constructor
    · intro hα
      let M_set : Ideal (MvPolynomial {j : Fin N // j ∈ S_dep} F) :=
        { carrier := {β | ∃ (d : R_T) (r : R), d ≠ 0 ∧ r ∈ P ∧
            MvPolynomial.C (algebraMap R_T F d) * β = loc r}
          add_mem' := by
            rintro β₁ β₂ ⟨d₁, r₁, hd₁, hr₁, h₁⟩
            rintro ⟨d₂, r₂, hd₂, hr₂, h₂⟩
            refine ⟨d₁ * d₂, ιT d₂ * r₁ + ιT d₁ * r₂, mul_ne_zero hd₁ hd₂,
              P.add_mem (P.mul_mem_left _ hr₁) (P.mul_mem_left _ hr₂), ?_⟩
            conv_rhs => rw [map_add, map_mul, map_mul, hloc_ιT, hloc_ιT, ← h₁, ← h₂]
            rw [map_mul, map_mul]
            ring
          zero_mem' := ⟨1, 0, one_ne_zero, P.zero_mem, by simp⟩
          smul_mem' := by
            rintro c β ⟨d, r, hd, hr, hβ⟩
            obtain ⟨dc, rc, hdc, hc⟩ := hloc_clear c
            refine ⟨dc * d, rc * r, mul_ne_zero hdc hd, P.mul_mem_left _ hr, ?_⟩
            rw [smul_eq_mul, map_mul, map_mul, map_mul, ← hc, ← hβ]
            ring }
      have hm_le : m ≤ M_set := Ideal.map_le_iff_le_comap.mpr fun r hr ↦
        ⟨1, r, one_ne_zero, hr, by simp⟩
      exact hm_le hα
    · rintro ⟨d, r, hd, hr, heq⟩
      have hd_unit : algebraMap R_T F d ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R_T F)
          (mem_nonZeroDivisors_iff_ne_zero.mpr hd)
      have hα : α = MvPolynomial.C (algebraMap R_T F d)⁻¹ * loc r := by
        rw [← heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_unit, map_one, one_mul]
      rw [hα]
      exact m.mul_mem_left _ (Ideal.mem_map_of_mem loc hr)
  have hloc_mem_iff : ∀ r : R, loc r ∈ m ↔ r ∈ P := fun r ↦ by
    constructor
    · intro h
      obtain ⟨d, r', hd, hr', heq⟩ := (hm_char (loc r)).mp h
      rw [← hloc_ιT d, ← map_mul] at heq
      have hmul : ιT d * r = r' := hloc_inj heq
      have hmem : ιT d * r ∈ P := hmul ▸ hr'
      exact (Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left (hιT_not_P d hd)
    · exact Ideal.mem_map_of_mem loc
  have hm_prime : m.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : loc 1 ∈ m := by rw [map_one, htop]; trivial
      exact Ideal.IsPrime.ne_top inferInstance
        ((Ideal.eq_top_iff_one P).mpr ((hloc_mem_iff 1).mp h1))
    · intro α β hαβ
      obtain ⟨d₁, r₁, hd₁, h₁⟩ := hloc_clear α
      obtain ⟨d₂, r₂, hd₂, h₂⟩ := hloc_clear β
      have hprod : loc (r₁ * r₂) ∈ m := by
        rw [map_mul, ← h₁, ← h₂]
        have : MvPolynomial.C (algebraMap R_T F d₁) * α *
            (MvPolynomial.C (algebraMap R_T F d₂) * β) =
            (MvPolynomial.C (algebraMap R_T F d₁) * MvPolynomial.C (algebraMap R_T F d₂)) *
              (α * β) := by ring
        rw [this]
        exact m.mul_mem_left _ hαβ
      rcases Ideal.IsPrime.mem_or_mem inferInstance ((hloc_mem_iff _).mp hprod) with hr₁ | hr₂
      · exact Or.inl ((hm_char α).mpr ⟨d₁, r₁, hd₁, hr₁, h₁⟩)
      · exact Or.inr ((hm_char β).mpr ⟨d₂, r₂, hd₂, hr₂, h₂⟩)
  let evalR : Fin N → Polynomial R_T →+* R := fun j ↦
    Polynomial.eval₂RingHom ιT.toRingHom (MvPolynomial.X j)
  have hloc_evalR : ∀ (j : {j : Fin N // j ∈ S_dep}) (g : Polynomial R_T),
      loc (evalR j.val g) =
        Polynomial.aeval (MvPolynomial.X j : MvPolynomial {j : Fin N // j ∈ S_dep} F)
          (g.map (algebraMap R_T F)) := by
    intro j g
    dsimp only [evalR]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, Polynomial.aeval_def,
      Polynomial.eval₂_map, hloc_X_dep]
    congr 1
    apply RingHom.ext; intro d
    simp [hloc_ιT]
  have hex_poly : ∀ j : {j : Fin N // j ∈ S_dep},
      ∃ q : Polynomial F, q ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X j) q ∈ m := by
    intro j
    have hj_not : j.val ∉ T := Finset.mem_compl.mp j.property
    have hnot_indep : insert j.val T ∉ S_indep := by
      intro hmem
      have hle := hT_max (insert j.val T) hmem
      rw [Finset.card_insert_of_notMem hj_not] at hle
      omega
    have hnot_inj : ¬ Function.Injective ((Ideal.Quotient.mk P).comp
        (MvPolynomial.rename (Subtype.val : {i // i ∈ insert j.val T} → Fin N)).toRingHom) := by
      intro hinj
      exact hnot_indep
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hinj⟩)
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨q₀, hq₀_zero, hq₀_ne⟩ := hnot_inj
    let eIns : {i : Fin N // i ∈ insert j.val T} ≃ Option {i : Fin N // i ∈ T} :=
      { toFun := fun x ↦ if hx : x.val = j.val then none
          else some ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩
        invFun := fun o ↦ o.elim ⟨j.val, Finset.mem_insert_self j.val T⟩
          (fun y ↦ ⟨y.val, Finset.mem_insert_of_mem y.property⟩)
        left_inv := fun x ↦ by
          by_cases hx : x.val = j.val
          · simp only [hx, ↓reduceDIte, Option.elim_none]
            exact Subtype.ext hx.symm
          · simp [hx]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some y =>
            have hne : y.val ≠ j.val := fun h ↦ hj_not (h ▸ y.property)
            simp [hne] }
    let φIns : MvPolynomial {i : Fin N // i ∈ insert j.val T} ℝ ≃ₐ[ℝ] Polynomial R_T :=
      (MvPolynomial.renameEquiv ℝ eIns).trans (MvPolynomial.optionEquivLeft ℝ _)
    let g_poly : Polynomial R_T := φIns q₀
    have hg_ne : g_poly ≠ 0 := fun h0 ↦
      hq₀_ne (φIns.injective (h0.trans (map_zero φIns).symm))
    have hev_all : ∀ q : MvPolynomial {i : Fin N // i ∈ insert j.val T} ℝ,
        evalR j.val (φIns q) =
          MvPolynomial.rename (Subtype.val : {i // i ∈ insert j.val T} → Fin N) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        change evalR j.val (MvPolynomial.optionEquivLeft ℝ _
          (MvPolynomial.rename eIns (MvPolynomial.C a))) = MvPolynomial.rename _ (MvPolynomial.C a)
        rw [MvPolynomial.rename_C, MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
        simp only [evalR, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, ιT]
        exact MvPolynomial.rename_C _ _
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a x ha =>
        rw [map_mul, map_mul, map_mul, ha]
        congr 1
        change evalR j.val (MvPolynomial.optionEquivLeft ℝ _
          (MvPolynomial.rename eIns (MvPolynomial.X x))) = MvPolynomial.rename _ (MvPolynomial.X x)
        rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
        by_cases hx : x.val = j.val
        · rw [show eIns x = none from by simp [eIns, hx],
            MvPolynomial.optionEquivLeft_X_none, hx]
          simp [evalR]
        · rw [show eIns x = some ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩ from by
              simp [eIns, hx], MvPolynomial.optionEquivLeft_X_some]
          simp only [evalR, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ιT]
          exact MvPolynomial.rename_X _ _
    have hg_in_P : evalR j.val g_poly ∈ P := by
      rw [hev_all q₀]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq₀_zero
    let G_F : Polynomial F := g_poly.map (algebraMap R_T F)
    refine ⟨G_F, ?_, ?_⟩
    · intro h0
      exact hg_ne (Polynomial.map_injective _ (IsFractionRing.injective R_T F)
        (h0.trans (Polynomial.map_zero _).symm))
    · rw [← hloc_evalR j g_poly]
      exact (hloc_mem_iff _).mpr hg_in_P
  have hex_deg : ∀ j : {j : Fin N // j ∈ S_dep},
      ∃ d : ℕ, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree = d ∧
        Polynomial.aeval (MvPolynomial.X j) q ∈ m := fun j ↦
    let ⟨q, hq_ne, hq_mem⟩ := hex_poly j
    ⟨q.natDegree, q, hq_ne, rfl, hq_mem⟩
  let minDeg : {j : Fin N // j ∈ S_dep} → ℕ := fun j ↦ Nat.find (hex_deg j)
  let p_dep : {j : Fin N // j ∈ S_dep} → Polynomial F :=
    fun j ↦ (Nat.find_spec (hex_deg j)).choose
  have hp_spec : ∀ j, p_dep j ≠ 0 ∧ (p_dep j).natDegree = minDeg j ∧
      Polynomial.aeval (MvPolynomial.X j) (p_dep j) ∈ m :=
    fun j ↦ (Nat.find_spec (hex_deg j)).choose_spec
  have hp_min : ∀ j (q : Polynomial F), q ≠ 0 →
      Polynomial.aeval (MvPolynomial.X j) q ∈ m → minDeg j ≤ q.natDegree :=
    fun j q hq_ne hq_mem ↦ Nat.find_min' (hex_deg j) ⟨q, hq_ne, rfl, hq_mem⟩
  have hp_pos : ∀ j, 0 < (p_dep j).natDegree := fun j ↦ by
    by_contra h0
    have hdeg0 : (p_dep j).natDegree = 0 := by omega
    have hC : p_dep j = Polynomial.C ((p_dep j).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc_ne : (p_dep j).coeff 0 ≠ 0 := fun hc0 ↦ (hp_spec j).1 (by rw [hC, hc0, map_zero])
    have h1 : (1 : MvPolynomial {j : Fin N // j ∈ S_dep} F) ∈ m := by
      have hmem := (hp_spec j).2.2
      rw [hC, Polynomial.aeval_C] at hmem
      have hmul : MvPolynomial.C ((p_dep j).coeff 0)⁻¹ *
          MvPolynomial.C ((p_dep j).coeff 0) =
          (1 : MvPolynomial {j : Fin N // j ∈ S_dep} F) := by
        rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
      rw [← hmul]
      exact m.mul_mem_left _ hmem
    exact hm_prime.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
  have hp_irr : ∀ j, Irreducible (p_dep j) := fun j ↦ by
    refine ⟨?_, ?_⟩
    · intro hunit
      have := Polynomial.natDegree_eq_zero_of_isUnit hunit
      have := hp_pos j
      omega
    · intro a b hab
      have ha_ne : a ≠ 0 := fun ha0 ↦ (hp_spec j).1 (by rw [hab, ha0, zero_mul])
      have hb_ne : b ≠ 0 := fun hb0 ↦ (hp_spec j).1 (by rw [hab, hb0, mul_zero])
      have hmem : Polynomial.aeval (MvPolynomial.X j) a *
          Polynomial.aeval (MvPolynomial.X j) b ∈ m := by
        rw [← map_mul, ← hab]
        exact (hp_spec j).2.2
      have hdeg_add : (p_dep j).natDegree = a.natDegree + b.natDegree := by
        rw [hab, Polynomial.natDegree_mul ha_ne hb_ne]
      rcases hm_prime.mem_or_mem hmem with ha | hb
      · right
        have hle := hp_min j a ha_ne ha
        have hb0 : b.natDegree = 0 := by have := (hp_spec j).2.1; omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h ↦
          hb_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, h, map_zero])))
      · left
        have hle := hp_min j b hb_ne hb
        have ha0 : a.natDegree = 0 := by have := (hp_spec j).2.1; omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h ↦
          ha_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, h, map_zero])))
  have hp_der_not : ∀ j,
      Polynomial.aeval (MvPolynomial.X j) (Polynomial.derivative (p_dep j)) ∉ m := by
    intro j hmem
    have hsep := @Irreducible.separable F _ hF_charZero (p_dep j) (hp_irr j)
    have hder_ne : Polynomial.derivative (p_dep j) ≠ 0 :=
      (Polynomial.separable_iff_derivative_ne_zero (hp_irr j)).mp hsep
    have hlt : (Polynomial.derivative (p_dep j)).natDegree < (p_dep j).natDegree :=
      Polynomial.natDegree_derivative_lt (hp_pos j).ne'
    have hle := hp_min j _ hder_ne hmem
    have := (hp_spec j).2.1
    omega
  choose d_j g_j hd_j_ne hg_j_eq using fun j : {j : Fin N // j ∈ S_dep} ↦
    exists_denom_clear_poly (p_dep j)
  let f : {j : Fin N // j ∈ S_dep} → R := fun j ↦ evalR j.val (g_j j)
  have hloc_f : ∀ j, loc (f j) =
      MvPolynomial.C (algebraMap R_T F (d_j j)) *
        Polynomial.aeval (MvPolynomial.X j) (p_dep j) := by
    intro j
    dsimp only [f]
    rw [hloc_evalR, ← hg_j_eq j, map_mul, Polynomial.aeval_C]
    rfl
  have hf_mem : ∀ j, f j ∈ P := fun j ↦ by
    rw [← hloc_mem_iff, hloc_f]
    exact m.mul_mem_left _ (hp_spec j).2.2
  have hpderiv_ιT : ∀ (k : {j : Fin N // j ∈ S_dep}) (c : R_T),
      MvPolynomial.pderiv k.val (ιT c) = 0 := by
    intro k c
    induction c using MvPolynomial.induction_on with
    | C a =>
      change MvPolynomial.pderiv k.val (MvPolynomial.rename Subtype.val (MvPolynomial.C a)) = 0
      rw [MvPolynomial.rename_C, MvPolynomial.pderiv_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a i ha =>
      have hik : i.val ≠ k.val := fun h ↦ Finset.mem_compl.mp k.property (h ▸ i.property)
      have hX : MvPolynomial.pderiv k.val (ιT (MvPolynomial.X i)) = 0 := by
        change MvPolynomial.pderiv k.val (MvPolynomial.rename Subtype.val (MvPolynomial.X i)) = 0
        rw [MvPolynomial.rename_X, MvPolynomial.pderiv_X_of_ne hik]
      rw [map_mul, MvPolynomial.pderiv_mul]
      simp [ha, hX]
  have hpderiv_evalR_ne : ∀ (j k : {j : Fin N // j ∈ S_dep}), j ≠ k →
      ∀ g : Polynomial R_T, MvPolynomial.pderiv k.val (evalR j.val g) = 0 := by
    intro j k hjk g
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | monomial n c =>
      have hne : j.val ≠ k.val := fun h ↦ hjk (Subtype.ext h)
      have hpow : MvPolynomial.pderiv k.val ((MvPolynomial.X j.val : R) ^ n) = 0 := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X_of_ne hne]
          simp
      change MvPolynomial.pderiv k.val
        (Polynomial.eval₂ ιT.toRingHom (MvPolynomial.X j.val) (Polynomial.monomial n c)) = 0
      rw [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.pderiv_mul, hpderiv_ιT k c, hpow]
      simp
  have hpderiv_evalR_self : ∀ (j : {j : Fin N // j ∈ S_dep}) (g : Polynomial R_T),
      MvPolynomial.pderiv j.val (evalR j.val g) = evalR j.val (Polynomial.derivative g) := by
    intro j g
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      have hpow : MvPolynomial.pderiv j.val ((MvPolynomial.X j.val : R) ^ n) =
          (n : R) * (MvPolynomial.X j.val : R) ^ (n - 1) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X_self]
          cases n with
          | zero => simp
          | succ n =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            rw [mul_assoc, ← pow_succ]
            ring
      change MvPolynomial.pderiv j.val
          (Polynomial.eval₂ ιT.toRingHom (MvPolynomial.X j.val) (Polynomial.monomial n c)) =
        Polynomial.eval₂ ιT.toRingHom (MvPolynomial.X j.val)
          (Polynomial.derivative (Polynomial.monomial n c))
      rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.pderiv_mul, hpderiv_ιT j c, hpow]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel, map_mul, map_natCast, zero_mul, zero_add]
        ring
  have hf_diag : ∀ j : {j : Fin N // j ∈ S_dep}, MvPolynomial.pderiv j.val (f j) ∉ P := by
    intro j hmem
    rw [← hloc_mem_iff] at hmem
    dsimp only [f] at hmem
    rw [hpderiv_evalR_self, hloc_evalR, ← Polynomial.derivative_map, ← hg_j_eq j,
      Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C] at hmem
    have hd_unit : algebraMap R_T F (d_j j) ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R_T F)
        (mem_nonZeroDivisors_iff_ne_zero.mpr (hd_j_ne j))
    have hmul := m.mul_mem_left (MvPolynomial.C (algebraMap R_T F (d_j j))⁻¹) hmem
    rw [← MvPolynomial.C_eq_algebraMap, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_unit,
      map_one, one_mul] at hmul
    exact hp_der_not j hmul
  let p_ext : Fin N → Polynomial F := fun k ↦
    if hk : k ∈ S_dep then p_dep ⟨k, hk⟩ else 0
  obtain ⟨e_F, he_F_not, he_F_iso⟩ := @exists_branch_isolator N F _ hF_charZero S_dep p_ext
    (fun k hk ↦ by simp only [p_ext, hk, ↓reduceDIte]; exact hp_irr ⟨k, hk⟩)
    m hm_prime
    (fun k hk ↦ by simp only [p_ext, hk, ↓reduceDIte]; exact (hp_spec ⟨k, hk⟩).2.2)
  obtain ⟨d_e, u, hd_e_ne, hu_eq⟩ := hloc_clear e_F
  have hu_not_P : u ∉ P := by
    intro huP
    have hloc_u : loc u ∈ m := (hloc_mem_iff u).mpr huP
    rw [← hu_eq] at hloc_u
    have hd_unit : algebraMap R_T F d_e ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R_T F)
        (mem_nonZeroDivisors_iff_ne_zero.mpr hd_e_ne)
    have he_mem := m.mul_mem_left (MvPolynomial.C (algebraMap R_T F d_e)⁻¹) hloc_u
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_unit, map_one, one_mul] at he_mem
    exact he_F_not he_mem
  have hclear_mem : ∀ q ∈ P, ∃ D_q : R_T, D_q ≠ 0 ∧
      ιT D_q * u * q ∈ Ideal.span (Set.range f) := by
    intro q hq
    have hmem_span := he_F_iso (loc q) ((hloc_mem_iff q).mpr hq)
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem_span
    obtain ⟨α, hα⟩ := hmem_span
    choose d_α r_α hd_α_ne hr_α_eq using
      fun j : {j : Fin N // j ∈ S_dep} ↦ hloc_clear (α j)
    let D_all : R_T := ∏ j : {j : Fin N // j ∈ S_dep}, (d_α j * d_j j)
    have hD_all_ne : D_all ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero (hd_α_ne j) (hd_j_ne j)
    let D_q : R_T := D_all
    refine ⟨D_q, hD_all_ne, ?_⟩
    let coeff : {j : Fin N // j ∈ S_dep} → R := fun j ↦
      ιT (d_e * ∏ j' ∈ Finset.univ.erase j, (d_α j' * d_j j')) * r_α j
    have hsum_eq : ιT D_q * u * q = ∑ j : {j : Fin N // j ∈ S_dep}, coeff j * f j := by
      apply hloc_inj
      rw [map_mul, map_mul, hloc_ιT, ← hu_eq, map_sum]
      calc MvPolynomial.C (algebraMap R_T F D_q) *
              (MvPolynomial.C (algebraMap R_T F d_e) * e_F) * loc q
          = MvPolynomial.C (algebraMap R_T F (d_e * D_all)) * (e_F * loc q) := by
            simp only [D_q, map_mul]; ring
        _ = MvPolynomial.C (algebraMap R_T F (d_e * D_all)) *
              ∑ j : {j : Fin N // j ∈ S_dep},
                α j * Polynomial.aeval (MvPolynomial.X j) (p_ext j.val) := by
            rw [← hα]
        _ = ∑ j : {j : Fin N // j ∈ S_dep}, loc (coeff j * f j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hD_split : D_all =
                (∏ j' ∈ Finset.univ.erase j, (d_α j' * d_j j')) * (d_α j * d_j j) := by
              rw [mul_comm]
              exact (Finset.mul_prod_erase Finset.univ (fun j' ↦ d_α j' * d_j j')
                (Finset.mem_univ j)).symm
            conv_rhs =>
              dsimp only [coeff]
              rw [map_mul, map_mul, hloc_ιT, hloc_f, ← hr_α_eq j]
            rw [hD_split]
            simp only [p_ext, j.property, ↓reduceDIte, map_mul]
            ring
    rw [hsum_eq]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨s_gen, hs_gen⟩ := IsNoetherian.noetherian P
  have hgen_mem : ∀ q ∈ s_gen, q ∈ P := fun q hq ↦ hs_gen ▸ Ideal.subset_span hq
  choose D_of hD_ne hD_mem using
    fun q : {q : R // q ∈ s_gen} ↦ hclear_mem q.val (hgen_mem q.val q.property)
  let D_tot : R_T := ∏ q ∈ s_gen.attach, D_of q
  have hD_tot_ne : D_tot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ hD_ne q
  let U : R := ιT D_tot * u
  have hU_not : U ∉ P :=
    Ideal.IsPrime.mul_notMem inferInstance (hιT_not_P D_tot hD_tot_ne) hu_not_P
  refine ⟨S_dep, f, U, hf_mem, fun j k hjk ↦ hpderiv_evalR_ne j k hjk (g_j j),
    hf_diag, hU_not, ?_⟩
  intro q hq
  rw [← hs_gen] at hq
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Ideal.add_mem _ ha hb)
    (fun a b _ hb ↦ by
      rw [smul_eq_mul]
      have : U * (a * b) = a * (U * b) := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hb) hq
  intro g hg
  let gSub : {q : R // q ∈ s_gen} := ⟨g, hg⟩
  have hD_split : D_tot = (∏ q' ∈ s_gen.attach.erase gSub, D_of q') * D_of gSub := by
    rw [mul_comm]
    exact (Finset.mul_prod_erase s_gen.attach D_of (Finset.mem_attach _ gSub)).symm
  have hmul : U * g =
      ιT (∏ q' ∈ s_gen.attach.erase gSub, D_of q') * (ιT (D_of gSub) * u * g) := by
    dsimp only [U]
    rw [hD_split, map_mul]
    ring
  rw [hmul]
  exact Ideal.mul_mem_left _ _ (hD_mem gSub)

end

end Complex
