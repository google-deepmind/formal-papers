module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-!
# Artin--Wedderburn Structure of Finite-Dimensional Complex $C^*$-Algebras

This module establishes the Artin--Wedderburn $\ast$-algebra structure theorem for
finite-dimensional complex $C^*$-algebras. Every normal (in particular, central) idempotent in a
non-unital $C^*$-algebra is automatically self-adjoint, every finite-dimensional unital complex
$C^*$-algebra is Artinian with vanishing Jacobson radical (hence a semisimple ring), every simple
finite-dimensional complex $C^*$-algebra is $\ast$-isomorphic to $M_n(\mathbb{C})$ for some
$n \ge 1$, and every finite-dimensional complex $C^*$-algebra decomposes as a finite direct
product $\prod_{i=1}^k M_{n_i}(\mathbb{C})$ of full complex matrix algebras.

## Main declarations

* `CStarAlgebra.isSelfAdjoint_of_isIdempotentElem_of_commute_star`,
  `CStarAlgebra.isStarProjection_of_isIdempotentElem_of_commute_star`,
  `CStarAlgebra.isSelfAdjoint_of_isIdempotentElem_of_mem_center`,
  `CStarAlgebra.isStarProjection_of_isIdempotentElem_of_mem_center`,
  `CStarAlgebra.isSelfAdjoint_of_isIdempotentElem_of_mem_subalgebraCenter`: normal and central
  idempotents in a $C^*$-algebra are self-adjoint ($\ast$-projections).
* `CStarAlgebra.isSemisimpleRing_of_finiteDimensional`: every finite-dimensional unital complex
  $C^*$-algebra is a semisimple ring.
* `CStarAlgebra.exists_starAlgEquiv_matrix_of_isSimpleRing`: every simple finite-dimensional
  unital complex $C^*$-algebra is $\ast$-isomorphic to $M_n(\mathbb{C})$ for some $n \ge 1$.
* `CStarAlgebra.exists_starAlgEquiv_pi_matrix`: every finite-dimensional unital complex
  $C^*$-algebra is $\ast$-isomorphic to $\prod_{i : \mathrm{Fin}\,k} M_{n_i}(\mathbb{C})$ with
  each $n_i \ge 1$.
* `CStarAlgebra.piFinOneMatrixOneStarAlgEquiv`, `CStarAlgebra.piFinTwoMatrixOneStarAlgEquiv`,
  `CStarAlgebra.piFinOneMatrixStarAlgEquiv`: canonical $\mathbb{C}$-$\ast$-algebra equivalences
  identifying single-block and scalar-block Wedderburn products with $\mathbb{C}$,
  $\mathbb{C} \times \mathbb{C}$, and $M_m(\mathbb{C})$.
* `CStarAlgebra.exists_idempotent_not_isSelfAdjoint_matrixTwo`,
  `CStarAlgebra.semisimple_and_wedderburn_prod_complex_matrixTwo`: sharpness witness for
  non-normal idempotents in $M_2(\mathbb{C})$ and non-commutative multi-block Wedderburn witness
  on $\mathbb{C} \times M_2(\mathbb{C})$.

## References

* Bojan Kuzma, Srdjan Stefanović, *Additive preservers of mutual strong Birkhoff-James
  orthogonality on finite-dimensional $C^\ast$-algebras*, arXiv:2605.08096 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CStarAlgebra

open scoped Matrix.Norms.L2Operator Matrix

/-! ### Normal and Central Idempotents in $C^*$-Algebras -/

section NormalIdempotent

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Every normal idempotent $e$ (satisfying $e^2 = e$ and $e e^* = e^* e$) in a possibly
non-unital complex $C^*$-algebra is self-adjoint. -/
theorem isSelfAdjoint_of_isIdempotentElem_of_commute_star {e : A} (he : IsIdempotentElem e)
    (hc : Commute e (star e)) : IsSelfAdjoint e := by
  have hse : star e * star e = star e := by
    simpa only [star_mul] using congrArg star he.eq
  have hzero : star (e - star e * e) * (e - star e * e) = 0 := by
    have h1 : star (e - star e * e) = star e - star e * e := by
      simp [star_sub, star_mul]
    rw [h1]
    calc
      (star e - star e * e) * (e - star e * e) =
          star e * e - (star e * star e) * e - star e * (e * e) +
            star e * (e * star e) * e := by noncomm_ring
      _ = star e * e - (star e * star e) * e - star e * (e * e) +
            (star e * star e) * (e * e) := by
        rw [hc.eq]
        noncomm_ring
      _ = 0 := by
        rw [hse, he.eq]
        abel
  have heq : e = star e * e := sub_eq_zero.mp (star_mul_self_eq_zero.mp hzero)
  rw [heq]
  exact IsSelfAdjoint.star_mul_self e

/-- Every normal idempotent $e$ in a possibly non-unital complex $C^*$-algebra is a
$\ast$-projection. -/
theorem isStarProjection_of_isIdempotentElem_of_commute_star {e : A} (he : IsIdempotentElem e)
    (hc : Commute e (star e)) : IsStarProjection e :=
  ⟨he, isSelfAdjoint_of_isIdempotentElem_of_commute_star he hc⟩

/-- Every central idempotent $e \in Z(A)$ in a possibly non-unital complex $C^*$-algebra is
self-adjoint. -/
theorem isSelfAdjoint_of_isIdempotentElem_of_mem_center {e : A} (he : IsIdempotentElem e)
    (hz : e ∈ Subsemigroup.center A) : IsSelfAdjoint e :=
  isSelfAdjoint_of_isIdempotentElem_of_commute_star he
    ((Subsemigroup.mem_center_iff.mp hz (star e)).symm)

/-- Every central idempotent $e \in Z(A)$ in a possibly non-unital complex $C^*$-algebra is a
$\ast$-projection. -/
theorem isStarProjection_of_isIdempotentElem_of_mem_center {e : A} (he : IsIdempotentElem e)
    (hz : e ∈ Subsemigroup.center A) : IsStarProjection e :=
  ⟨he, isSelfAdjoint_of_isIdempotentElem_of_mem_center he hz⟩

end NormalIdempotent

section UnitalCenterIdempotent

variable {A : Type*} [CStarAlgebra A]

/-- Every idempotent $e$ belonging to the algebra center `Subalgebra.center ℂ A` of a unital
complex $C^*$-algebra is self-adjoint. -/
theorem isSelfAdjoint_of_isIdempotentElem_of_mem_subalgebraCenter {e : A} (he : IsIdempotentElem e)
    (hz : e ∈ Subalgebra.center ℂ A) : IsSelfAdjoint e :=
  isSelfAdjoint_of_isIdempotentElem_of_mem_center he
    (Subsemigroup.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hz))

end UnitalCenterIdempotent

/-! ### Semisimplicity of Finite-Dimensional $C^*$-Algebras -/

section Semisimple

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

/-- Every finite-dimensional unital complex $C^*$-algebra has vanishing Jacobson radical and is
therefore a semisimple ring. -/
theorem isSemisimpleRing_of_finiteDimensional : IsSemisimpleRing A := by
  have : IsArtinianRing A := .of_finite ℂ A
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  have hh_mem : star x * x ∈ Ring.jacobson A := Ideal.mul_mem_left _ (star x) hx
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hpow_mem : (star x * x) ^ (2 ^ m) ∈ (Ring.jacobson A) ^ (2 ^ m) :=
    Ideal.pow_mem_pow hh_mem (2 ^ m)
  have hpow_le : (Ring.jacobson A) ^ (2 ^ m) ≤ (Ring.jacobson A) ^ m :=
    Ideal.pow_le_pow_right m.lt_two_pow_self.le
  have hpow_zero : (star x * x) ^ (2 ^ m) = 0 := by
    have hbot : (star x * x) ^ (2 ^ m) ∈ (0 : Ideal A) := hm ▸ hpow_le hpow_mem
    simpa using hbot
  have hnorm_pow : ‖star x * x‖ ^ (2 ^ m) = 0 := by
    rw [← (IsSelfAdjoint.star_mul_self x).norm_pow_two_pow m, hpow_zero, norm_zero]
  have hh_zero : star x * x = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_pow)
  exact star_mul_self_eq_zero.mp hh_zero

end Semisimple

/-! ### Minimal Projections, Matrix Units, and Simple Finite-Dimensional $C^*$-Algebras -/

section SimpleMatrix

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

private def IsMinStarProj (p : A) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q₁ q₂ : A, IsStarProjection q₁ → IsStarProjection q₂ →
      q₁ * q₂ = 0 → p = q₁ + q₂ → q₁ = 0 ∨ q₂ = 0

omit [FiniteDimensional ℂ A] in
private lemma isStarProjection_sum {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, IsStarProjection (f i))
    (horth : (s : Set ι).Pairwise fun i j ↦ f i * f j = 0) :
    IsStarProjection (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : IsStarProjection (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : IsStarProjection (∑ i ∈ s, f i) :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (horth.mono (Finset.subset_insert a s))
    refine hfa.add hfs ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i hi ↦ horth (Finset.mem_insert_self a s)
      (Finset.mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi ha).symm

private lemma finite_spectrum_real (h : A) : (spectrum ℝ h).Finite := by
  by_cases hnt : Nontrivial A
  · obtain ⟨P, hP_monic, hP_eval⟩ :=
      isIntegral_of_noetherian (IsNoetherian.iff_fg.2 ‹FiniteDimensional ℂ A›) h
    have hC : (spectrum ℂ h).Finite := by
      refine (P.rootSet_finite ℂ).subset fun z hz ↦ ?_
      have hsub := spectrum.subset_polynomial_aeval h P ⟨z, hz, rfl⟩
      rw [Polynomial.aeval_def, hP_eval, spectrum.zero_eq, Set.mem_singleton_iff] at hsub
      exact (Polynomial.mem_rootSet_of_ne hP_monic.ne_zero).mpr hsub
    rw [← spectrum.preimage_algebraMap ℂ]
    exact hC.preimage (algebraMap ℝ ℂ).injective.injOn
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hemp : spectrum ℝ h = ∅ :=
      Set.eq_empty_of_forall_notMem fun r hr ↦
        hr ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    rw [hemp]
    exact Set.finite_empty

omit [FiniteDimensional ℂ A] in
private lemma coe_real_smul_eq (r : ℝ) (x : A) : (r : ℂ) • x = r • x := by
  calc
    (r : ℂ) • x = (r • (1 : ℂ)) • x := by simp
    _ = r • x := by rw [smul_assoc, one_smul]

private lemma exists_real_smul_of_isMinStarProj {p h : A} (hp : IsMinStarProj p)
    (hh : IsSelfAdjoint h) (hph : p * h = h) (hhp : h * p = h) :
    ∃ r : ℝ, h = (r : ℂ) • p := by
  classical
  rcases hp with ⟨hp_proj, hp_ne, hp_min⟩
  have hfin : (spectrum ℝ h).Finite := finite_spectrum_real h
  let s : Finset ℝ := hfin.toFinset
  have hp_comm : Commute p h := hph.trans hhp.symm
  let ind : ℝ → ℝ → ℝ := fun μ ↦ ({μ} : Set ℝ).indicator (1 : ℝ → ℝ)
  let Q : ℝ → A := fun μ ↦ p * cfc (ind μ) h
  have hQ_comm : ∀ μ, Commute p (cfc (ind μ) h) :=
    fun μ ↦ (Commute.cfc_real hp_comm.symm (ind μ)).symm
  have hQ_proj : ∀ μ, IsStarProjection (Q μ) :=
    fun μ ↦ hp_proj.mul (TauCeti.isStarProjection_cfc_indicator h {μ}) (hQ_comm μ)
  have hQ_orth : ∀ {μ ν : ℝ}, μ ≠ ν → Q μ * Q ν = 0 := by
    intro μ ν hne
    have hcfc_orth : cfc (ind μ) h * cfc (ind ν) h = 0 := by
      rw [← cfc_mul (ind μ) (ind ν) h (hfin.continuousOn _) (hfin.continuousOn _)]
      have hcongr : cfc (fun x ↦ ind μ x * ind ν x) h = cfc (fun _ : ℝ ↦ (0 : ℝ)) h :=
        cfc_congr fun x _ ↦ by
          by_cases hx : x = μ <;> simp [ind, hx, hne]
      rw [hcongr, cfc_const_zero]
    calc
      Q μ * Q ν = p * (cfc (ind μ) h * p) * cfc (ind ν) h := by
        simp only [Q]
        noncomm_ring
      _ = p * (p * cfc (ind μ) h) * cfc (ind ν) h := by rw [(hQ_comm μ).eq]
      _ = (p * p) * (cfc (ind μ) h * cfc (ind ν) h) := by noncomm_ring
      _ = 0 := by rw [hcfc_orth, mul_zero]
  have hsum_Q : ∑ μ ∈ s, Q μ = p := by
    have hsum_cfc : ∑ μ ∈ s, cfc (ind μ) h = 1 := by
      rw [← cfc_sum ind h s (fun μ _ ↦ hfin.continuousOn _), ← cfc_const_one ℝ h]
      refine cfc_congr fun x hx ↦ ?_
      have hxs : x ∈ s := hfin.mem_toFinset.mpr hx
      simp only [Finset.sum_apply, ind]
      rw [Finset.sum_eq_single x]
      · simp
      · intro μ _ hμx
        simp [Ne.symm hμx]
      · intro hx_not
        exact absurd hxs hx_not
    rw [← Finset.mul_sum, hsum_cfc, mul_one]
  obtain ⟨μ₀, hμ₀s, hQμ₀⟩ : ∃ μ₀ ∈ s, Q μ₀ ≠ 0 := by
    by_contra! hall
    exact hp_ne (hsum_Q.symm.trans (Finset.sum_eq_zero hall))
  have hrest_zero : ∑ μ ∈ s.erase μ₀, Q μ = 0 := by
    let R := ∑ μ ∈ s.erase μ₀, Q μ
    have hR_proj : IsStarProjection R :=
      isStarProjection_sum (s.erase μ₀) Q (fun μ _ ↦ hQ_proj μ)
        (fun μ _ ν _ hne ↦ hQ_orth hne)
    have hQR : Q μ₀ * R = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun μ hμ ↦ hQ_orth (Finset.ne_of_mem_erase hμ).symm
    have hp_split : p = Q μ₀ + R := by
      rw [← hsum_Q, ← Finset.add_sum_erase _ _ hμ₀s]
    exact (hp_min (Q μ₀) R (hQ_proj μ₀) hR_proj hQR hp_split).resolve_left hQμ₀
  have hQ_eq_zero : ∀ μ ∈ s, μ ≠ μ₀ → Q μ = 0 := by
    intro μ hμ hne
    have hmem : μ ∈ s.erase μ₀ := Finset.mem_erase.mpr ⟨hne, hμ⟩
    have hmul : Q μ * (∑ ν ∈ s.erase μ₀, Q ν) = 0 := by rw [hrest_zero, mul_zero]
    rw [Finset.mul_sum, Finset.sum_eq_single μ] at hmul
    · rwa [(hQ_proj μ).isIdempotentElem.eq] at hmul
    · intro ν _ hνμ
      exact hQ_orth hνμ.symm
    · intro hnot
      exact absurd hmem hnot
  have hQμ₀_eq_p : Q μ₀ = p := by
    rw [← hsum_Q, ← Finset.add_sum_erase _ _ hμ₀s, hrest_zero, add_zero]
  have hid_cfc : cfc (fun x : ℝ ↦ x) h = ∑ μ ∈ s, (μ : ℂ) • cfc (ind μ) h := by
    have hsmul : ∀ μ : ℝ, (μ : ℂ) • cfc (ind μ) h = cfc (fun x ↦ μ • ind μ x) h := by
      intro μ
      rw [cfc_smul μ (ind μ) h (hfin.continuousOn _), coe_real_smul_eq]
    simp_rw [hsmul]
    rw [← cfc_sum (fun μ x ↦ μ • ind μ x) h s (fun μ _ ↦ hfin.continuousOn _)]
    refine cfc_congr fun x hx ↦ ?_
    have hxs : x ∈ s := hfin.mem_toFinset.mpr hx
    simp only [Finset.sum_apply, ind, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro μ _ hμx
      simp [Ne.symm hμx]
    · intro hnot
      exact absurd hxs hnot
  refine ⟨μ₀, ?_⟩
  calc
    h = p * cfc (fun x : ℝ ↦ x) h := by rw [cfc_id' ℝ h hh, hph]
    _ = ∑ μ ∈ s, (μ : ℂ) • Q μ := by
      rw [hid_cfc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [mul_smul_comm]
    _ = (μ₀ : ℂ) • p := by
      rw [Finset.sum_eq_single μ₀]
      · rw [hQμ₀_eq_p]
      · intro μ hμ hne
        rw [hQ_eq_zero μ hμ hne, smul_zero]
      · intro hnot
        exact absurd hμ₀s hnot

private lemma exists_complex_smul_of_isMinStarProj {p : A} (hp : IsMinStarProj p) (x : A) :
    ∃ c : ℂ, p * x * p = c • p := by
  let y : A := p * x * p
  have hpy : p * y = y := by
    calc p * (p * x * p) = (p * p) * x * p := by noncomm_ring
      _ = y := by rw [hp.1.isIdempotentElem.eq]
  have hyp : y * p = y := by
    calc (p * x * p) * p = p * x * (p * p) := by noncomm_ring
      _ = y := by rw [hp.1.isIdempotentElem.eq]
  have hp_sy : p * star y = star y := by
    simpa only [star_mul, hp.1.isSelfAdjoint.star_eq] using congrArg star hyp
  have hsy_p : star y * p = star y := by
    simpa only [star_mul, hp.1.isSelfAdjoint.star_eq] using congrArg star hpy
  let h₁ : A := (2⁻¹ : ℂ) • (y + star y)
  let h₂ : A := (-(2⁻¹ : ℂ) * Complex.I) • (y - star y)
  have hh₁_sa : IsSelfAdjoint h₁ := by
    change star h₁ = h₁
    simp [h₁, star_smul, star_add, add_comm]
  have hh₂_sa : IsSelfAdjoint h₂ := by
    change star h₂ = h₂
    have hc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      simp [Complex.conj_I]
    rw [star_smul, hc, star_sub, star_star]
    change ((2⁻¹ : ℂ) * Complex.I) • (star y - y) = (-(2⁻¹ : ℂ) * Complex.I) • (y - star y)
    module
  obtain ⟨r₁, hr₁⟩ := exists_real_smul_of_isMinStarProj hp hh₁_sa
    (by simp [h₁, mul_add, hpy, hp_sy])
    (by simp [h₁, add_mul, hyp, hsy_p])
  obtain ⟨r₂, hr₂⟩ := exists_real_smul_of_isMinStarProj hp hh₂_sa
    (by simp [h₂, mul_sub, hpy, hp_sy])
    (by simp [h₂, sub_mul, hyp, hsy_p])
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  have hy_decomp : h₁ + Complex.I • h₂ = y := by
    simp only [h₁, h₂, smul_smul]
    have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      calc Complex.I * (-(2⁻¹ : ℂ) * Complex.I)
          = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI, smul_add, smul_sub]
    module
  calc
    p * x * p = h₁ + Complex.I • h₂ := hy_decomp.symm
    _ = ((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) • p := by
      rw [hr₁, hr₂, smul_smul, add_smul]

private lemma card_le_finrank_of_orthogonal_proj {m : ℕ} {p : Fin m → A}
    (hp_proj : ∀ i, IsStarProjection (p i)) (hp_ne : ∀ i, p i ≠ 0)
    (hp_orth : Pairwise fun i j ↦ p i * p j = 0) :
    m ≤ Module.finrank ℂ A := by
  have hli : LinearIndependent ℂ p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmul : p i * ∑ j, c j • p j = 0 := by rw [hc, mul_zero]
    rw [Finset.mul_sum, Finset.sum_eq_single i] at hmul
    · rw [mul_smul_comm, (hp_proj i).isIdempotentElem.eq, smul_eq_zero] at hmul
      exact hmul.resolve_right (hp_ne i)
    · intro j _ hji
      rw [mul_smul_comm, hp_orth hji.symm, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  simpa using hli.fintype_card_le_finrank

omit [FiniteDimensional ℂ A] in
private lemma extend_orthogonal_family {Q : A → Prop} {m : ℕ} {p : Fin m → A}
    (hp_proj : ∀ i, IsStarProjection (p i)) (hpQ : ∀ i, Q (p i)) (hp_ne : ∀ i, p i ≠ 0)
    (hp_orth : Pairwise fun i j ↦ p i * p j = 0) (hp_sum : ∑ i, p i = 1)
    {i₀ : Fin m} {q₁ q₂ : A} (hq₁ : IsStarProjection q₁) (hq₁Q : Q q₁)
    (hq₂ : IsStarProjection q₂) (hq₂Q : Q q₂) (hq₁_ne : q₁ ≠ 0) (hq₂_ne : q₂ ≠ 0)
    (hq_orth : q₁ * q₂ = 0) (hsplit : p i₀ = q₁ + q₂) :
    ∃ p' : Fin (m + 1) → A,
      (∀ k, IsStarProjection (p' k)) ∧ (∀ k, Q (p' k)) ∧ (∀ k, p' k ≠ 0) ∧
      Pairwise (fun k₁ k₂ ↦ p' k₁ * p' k₂ = 0) ∧ ∑ k, p' k = 1 := by
  classical
  have hq₂₁ : q₂ * q₁ = 0 := by
    simpa only [star_mul, hq₁.isSelfAdjoint.star_eq, hq₂.isSelfAdjoint.star_eq, star_zero]
      using congrArg star hq_orth
  have hpj_q₁ : ∀ j, j ≠ i₀ → p j * q₁ = 0 := fun j hj ↦ by
    have h0 : p j * (q₁ + q₂) * q₁ = 0 := by rw [← hsplit, hp_orth hj, zero_mul]
    simpa [mul_add, add_mul, mul_assoc, hq₁.isIdempotentElem.eq, hq₂₁] using h0
  have hq₁_pj : ∀ j, j ≠ i₀ → q₁ * p j = 0 := fun j hj ↦ by
    simpa only [star_mul, hq₁.isSelfAdjoint.star_eq, (hp_proj j).isSelfAdjoint.star_eq, star_zero]
      using congrArg star (hpj_q₁ j hj)
  have hpj_q₂ : ∀ j, j ≠ i₀ → p j * q₂ = 0 := fun j hj ↦ by
    have h0 : p j * (q₁ + q₂) * q₂ = 0 := by rw [← hsplit, hp_orth hj, zero_mul]
    simpa [mul_add, add_mul, mul_assoc, hq₂.isIdempotentElem.eq, hq_orth] using h0
  have hq₂_pj : ∀ j, j ≠ i₀ → q₂ * p j = 0 := fun j hj ↦ by
    simpa only [star_mul, hq₂.isSelfAdjoint.star_eq, (hp_proj j).isSelfAdjoint.star_eq, star_zero]
      using congrArg star (hpj_q₂ j hj)
  let u : Fin m → A := Function.update p i₀ q₁
  let p' : Fin (m + 1) → A := Fin.snoc u q₂
  refine ⟨p', ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · by_cases hj : j = i₀ <;> simp [p', u, hj, hq₁, hp_proj j]
    · simpa [p'] using hq₂
  · intro k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · by_cases hj : j = i₀ <;> simp [p', u, hj, hq₁Q, hpQ j]
    · simpa [p'] using hq₂Q
  · intro k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · by_cases hj : j = i₀ <;> simp [p', u, hj, hq₁_ne, hp_ne j]
    · simpa [p'] using hq₂_ne
  · intro k₁ k₂ hk
    rcases Fin.eq_castSucc_or_eq_last k₁ with ⟨j₁, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last k₂ with ⟨j₂, rfl⟩ | rfl
      · have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hk (congrArg Fin.castSucc h)
        simp only [p', Fin.snoc_castSucc, u]
        by_cases hj₁ : j₁ = i₀
        · subst hj₁; simp [hj₁₂.symm, hq₁_pj j₂ hj₁₂.symm]
        · by_cases hj₂ : j₂ = i₀
          · subst hj₂; simp [hj₁, hpj_q₁ j₁ hj₁]
          · simp [hj₁, hj₂, hp_orth hj₁₂]
      · simp only [p', Fin.snoc_castSucc, Fin.snoc_last, u]
        by_cases hj₁ : j₁ = i₀
        · subst hj₁; simpa using hq_orth
        · simpa [hj₁] using hpj_q₂ j₁ hj₁
    · rcases Fin.eq_castSucc_or_eq_last k₂ with ⟨j₂, rfl⟩ | rfl
      · simp only [p', Fin.snoc_last, Fin.snoc_castSucc, u]
        by_cases hj₂ : j₂ = i₀
        · subst hj₂; simpa using hq₂₁
        · simpa [hj₂] using hq₂_pj j₂ hj₂
      · exact absurd rfl hk
  · rw [Fin.sum_univ_castSucc]
    simp only [p', Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [u, Function.update_self]
    have herase : ∑ x ∈ Finset.univ.erase i₀, Function.update p i₀ q₁ x =
        ∑ x ∈ Finset.univ.erase i₀, p x :=
      Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) q₁ p
    rw [herase, add_right_comm, ← hsplit, Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hp_sum]

private lemma exists_max_orthogonal_partition [Nontrivial A] (Q : A → Prop) (hQ1 : Q 1) :
    ∃ (n : ℕ) (_ : NeZero n) (p : Fin n → A),
      (∀ i, IsStarProjection (p i)) ∧ (∀ i, Q (p i)) ∧ (∀ i, p i ≠ 0) ∧
      (∀ i q₁ q₂, IsStarProjection q₁ → Q q₁ → IsStarProjection q₂ → Q q₂ →
        q₁ * q₂ = 0 → p i = q₁ + q₂ → q₁ = 0 ∨ q₂ = 0) ∧
      Pairwise (fun i j ↦ p i * p j = 0) ∧ ∑ i, p i = 1 := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ p : Fin m → A, (∀ i, IsStarProjection (p i)) ∧ (∀ i, Q (p i)) ∧ (∀ i, p i ≠ 0) ∧
      Pairwise (fun i j ↦ p i * p j = 0) ∧ ∑ i, p i = 1
  have hP1 : P 1 :=
    ⟨fun _ ↦ 1, fun _ ↦ .one A, fun _ ↦ hQ1, fun _ ↦ one_ne_zero, Subsingleton.pairwise, by simp⟩
  let N : ℕ := max 1 (Module.finrank ℂ A)
  have h1N : 1 ≤ N := le_max_left _ _
  let n : ℕ := Nat.findGreatest P N
  have hn_pos : 1 ≤ n := Nat.le_findGreatest h1N hP1
  have hn_ne : NeZero n := ⟨by omega⟩
  have ⟨p, hp_proj, hpQ, hp_ne, hp_orth, hp_sum⟩ := Nat.findGreatest_spec h1N hP1
  refine ⟨n, hn_ne, p, hp_proj, hpQ, hp_ne, ?_, hp_orth, hp_sum⟩
  intro i q₁ q₂ hq₁ hq₁Q hq₂ hq₂Q hq_orth hsplit
  by_contra! hboth
  have hPsucc : P (n + 1) :=
    extend_orthogonal_family hp_proj hpQ hp_ne hp_orth hp_sum hq₁ hq₁Q hq₂ hq₂Q
      hboth.1 hboth.2 hq_orth hsplit
  have ⟨p', hp'₁, _, hp'₃, hp'₄, _⟩ := hPsucc
  have hle : n + 1 ≤ N :=
    (card_le_finrank_of_orthogonal_proj hp'₁ hp'₃ hp'₄).trans (le_max_right _ _)
  exact Nat.findGreatest_is_greatest (lt_add_one n) hle hPsucc

private lemma exists_matrixUnits_of_isSimpleRing [IsSimpleRing A] :
    ∃ (n : ℕ) (_ : NeZero n) (p : Fin n → A) (e : Fin n → Fin n → A),
      (∀ i, IsMinStarProj (p i)) ∧ ∑ i, p i = 1 ∧
      (∀ i, e i i = p i) ∧ (∀ i j, star (e i j) = e j i) ∧
      (∀ i j, p i * e i j = e i j) ∧ (∀ i j, e i j * p j = e i j) ∧
      (∀ i j k l, e i j * e k l = if j = k then e i l else 0) := by
  classical
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  obtain ⟨n, hn, p, hp_proj, _, hp_ne, hp_min', hp_orth, hp_sum⟩ :=
    exists_max_orthogonal_partition (A := A) (fun _ ↦ True) trivial
  have hp_min : ∀ i, IsMinStarProj (p i) := fun i ↦
    ⟨hp_proj i, hp_ne i, fun q₁ q₂ h₁ h₂ ↦ hp_min' i q₁ q₂ h₁ trivial h₂ trivial⟩
  have hex_corner : ∀ i : Fin n, ∃ v : A, p 0 * v * p i ≠ 0 := by
    intro i
    by_contra! hzero
    let I : Ideal A :=
      { carrier := {x : A | ∀ a b : A, a * x * b * p i = 0}
        add_mem' := fun {x y} hx hy a b ↦ by
          rw [mul_add, add_mul, add_mul, hx a b, hy a b, add_zero]
        zero_mem' := fun a b ↦ by simp
        smul_mem' := fun r {x} hx a b ↦ by
          simpa only [smul_eq_mul, mul_assoc] using hx (a * r) b }
    have hI_two : I.IsTwoSided :=
      ⟨fun {x} r hx a b ↦ by simpa only [mul_assoc] using hx a (r * b)⟩
    have hp0_mem : p 0 ∈ I := fun a b ↦ by
      calc
        a * p 0 * b * p i = a * (p 0 * b * p i) := by noncomm_ring
        _ = 0 := by rw [hzero b, mul_zero]
    have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ hp_ne 0 (by simpa [hbot] using hp0_mem)
    have hI_top : I = ⊤ :=
      ((isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing A›).2 I hI_two).resolve_left hI_ne_bot
    have h1_mem : (1 : A) ∈ I := hI_top ▸ Submodule.mem_top
    exact hp_ne i (by simpa using h1_mem 1 1)
  choose v hv using hex_corner
  let u : Fin n → A := fun i ↦ p 0 * v i * p i
  have hu_left : ∀ i, p 0 * u i = u i := fun i ↦ by
    calc p 0 * (p 0 * v i * p i) = (p 0 * p 0) * v i * p i := by noncomm_ring
      _ = u i := by rw [(hp_proj 0).isIdempotentElem.eq]
  have hu_right : ∀ i, u i * p i = u i := fun i ↦ by
    calc (p 0 * v i * p i) * p i = p 0 * v i * (p i * p i) := by noncomm_ring
      _ = u i := by rw [(hp_proj i).isIdempotentElem.eq]
  have hu_pos_scalar : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧ u i * star (u i) = (r : ℂ) • p 0 := by
    intro i
    have hsa : IsSelfAdjoint (u i * star (u i)) := IsSelfAdjoint.mul_star_self (u i)
    have hleft : p 0 * (u i * star (u i)) = u i * star (u i) := by
      rw [← mul_assoc, hu_left i]
    have hright : (u i * star (u i)) * p 0 = u i * star (u i) := by
      simpa only [star_mul, hsa.star_eq, (hp_proj 0).isSelfAdjoint.star_eq]
        using congrArg star hleft
    obtain ⟨r, hr⟩ := exists_real_smul_of_isMinStarProj (hp_min 0) hsa hleft hright
    have hne : u i * star (u i) ≠ 0 := mul_star_self_ne_zero.mpr (hv i)
    have hr_ne : r ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hr)
    have hr_pos : 0 < r := by
      by_contra! hr_le
      have hr_neg : 0 < -r := neg_pos.mpr (lt_of_le_of_ne hr_le hr_ne)
      have hnonneg₁ : 0 ≤ (r : ℂ) • p 0 := by
        rw [← hr]
        exact mul_star_self_nonneg (u i)
      have hnonneg₂ : 0 ≤ -((r : ℂ) • p 0) := by
        have h : -((r : ℂ) • p 0) = (-r : ℝ) • p 0 := by
          rw [← neg_smul, ← Complex.ofReal_neg, coe_real_smul_eq]
        rw [h]
        exact smul_nonneg hr_neg.le (hp_proj 0).nonneg
      exact hne (hr.trans (le_antisymm (neg_nonneg.mp hnonneg₂) hnonneg₁))
    exact ⟨r, hr_pos, hr⟩
  choose r hr_pos hr_eq using hu_pos_scalar
  let w : Fin n → A := fun i ↦ (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ) • u i
  have hw_left : ∀ i, p 0 * w i = w i := fun i ↦ by
    simp [w, hu_left i]
  have hw_right : ∀ i, w i * p i = w i := fun i ↦ by
    simp [w, hu_right i]
  have hw_mul_star : ∀ i, w i * star (w i) = p 0 := by
    intro i
    have hsq : (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ) =
        ((r i)⁻¹ : ℂ) := by
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (hr_pos i).le]
    simp only [w, star_smul, Complex.star_def, Complex.conj_ofReal, mul_smul_comm, smul_mul_assoc,
      smul_smul, hr_eq i]
    have hri_ne : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos i).ne'
    rw [← mul_assoc, hsq, inv_mul_cancel₀ hri_ne, one_smul]
  have hstar_mul_w : ∀ i, star (w i) * w i = p i := by
    intro i
    let q : A := star (w i) * w i
    have hq_proj : IsStarProjection q := by
      refine ⟨?_, IsSelfAdjoint.star_mul_self (w i)⟩
      change (star (w i) * w i) * (star (w i) * w i) = star (w i) * w i
      calc
        (star (w i) * w i) * (star (w i) * w i) = star (w i) * (w i * star (w i)) * w i := by
          noncomm_ring
        _ = star (w i) * (p 0 * w i) := by rw [hw_mul_star i, mul_assoc]
        _ = q := by rw [hw_left i]
    have hw_ne : w i ≠ 0 := fun h0 ↦ hp_ne 0 (by simpa [h0] using (hw_mul_star i).symm)
    have hq_ne : q ≠ 0 := star_mul_self_ne_zero.mpr hw_ne
    have hq_pi : q * p i = q := by simp [q, mul_assoc, hw_right i]
    have hsub_proj : IsStarProjection (p i - q) := hq_proj.sub_of_mul_eq_left (hp_proj i) hq_pi
    have hq_orth_sub : q * (p i - q) = 0 := by
      rw [mul_sub, hq_pi, hq_proj.isIdempotentElem.eq, sub_self]
    have hsub_zero : p i - q = 0 :=
      ((hp_min i).2.2 q (p i - q) hq_proj hsub_proj hq_orth_sub (add_sub_cancel q (p i)).symm)
        |>.resolve_left hq_ne
    exact (sub_eq_zero.mp hsub_zero).symm
  let e : Fin n → Fin n → A := fun i j ↦ star (w i) * w j
  have he_diag : ∀ i, e i i = p i := hstar_mul_w
  have he_star : ∀ i j, star (e i j) = e j i := fun i j ↦ by simp [e]
  have he_left : ∀ i j, p i * e i j = e i j := fun i j ↦ by
    have hpi_sw : p i * star (w i) = star (w i) := by
      simpa only [star_mul, (hp_proj i).isSelfAdjoint.star_eq] using congrArg star (hw_right i)
    rw [← mul_assoc, hpi_sw]
  have he_right : ∀ i j, e i j * p j = e i j := fun i j ↦ by
    rw [mul_assoc, hw_right j]
  have he_mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0 := by
    intro i j k l
    split_ifs with hjk
    · subst hjk
      calc
        (star (w i) * w j) * (star (w j) * w l) = star (w i) * (w j * star (w j)) * w l := by
          noncomm_ring
        _ = star (w i) * (p 0 * w l) := by rw [hw_mul_star j, mul_assoc]
        _ = e i l := by rw [hw_left l]
    · calc
        e i j * e k l = (e i j * p j) * (p k * e k l) := by rw [he_right i j, he_left k l]
        _ = e i j * (p j * p k) * e k l := by noncomm_ring
        _ = 0 := by rw [hp_orth hjk, mul_zero, zero_mul]
  exact ⟨n, hn, p, e, hp_min, hp_sum, he_diag, he_star, he_left, he_right, he_mul⟩

/-- Every simple finite-dimensional unital complex $C^*$-algebra is $\ast$-isomorphic to a full
complex matrix algebra $M_n(\mathbb{C})$ for some $n \ge 1$. -/
theorem exists_starAlgEquiv_matrix_of_isSimpleRing [IsSimpleRing A] :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) := by
  classical
  obtain ⟨n, hn, p, e, hp_min, hp_sum, he_diag, he_star, he_left, he_right, he_mul⟩ :=
    exists_matrixUnits_of_isSimpleRing (A := A)
  have hex_entry : ∀ (x : A) (i j : Fin n), ∃ c : ℂ, e 0 i * x * e j 0 = c • p 0 := by
    intro x i j
    have h0 : p 0 * (e 0 i * x * e j 0) * p 0 = e 0 i * x * e j 0 := by
      calc
        p 0 * (e 0 i * x * e j 0) * p 0 = (p 0 * e 0 i) * x * (e j 0 * p 0) := by noncomm_ring
        _ = e 0 i * x * e j 0 := by rw [he_left 0 i, he_right j 0]
    obtain ⟨c, hc⟩ := exists_complex_smul_of_isMinStarProj (hp_min 0) (e 0 i * x * e j 0)
    exact ⟨c, h0.symm.trans hc⟩
  choose ψ hψ using hex_entry
  let φ : Matrix (Fin n) (Fin n) ℂ → A := fun M ↦ ∑ i, ∑ j, M i j • e i j
  have hleft_inv : Function.LeftInverse (fun x ↦ Matrix.of (ψ x)) φ := by
    intro M
    ext i j
    have hcalc : e 0 i * φ M * e j 0 = M i j • p 0 := by
      simp only [φ, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [he_mul, he_diag 0]
        · intro l _ hlj
          simp [he_mul, hlj]
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot
      · intro k _ hki
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [he_mul, Ne.symm hki]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    have heq : ψ (φ M) i j • p 0 = M i j • p 0 := (hψ (φ M) i j).symm.trans hcalc
    have hsub : (ψ (φ M) i j - M i j) • p 0 = 0 := by rw [sub_smul, heq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hp_min 0).2.1)
  have hright_inv : Function.RightInverse (fun x ↦ Matrix.of (ψ x)) φ := by
    intro x
    have hterm : ∀ k l : Fin n, ψ x k l • e k l = p k * x * p l := by
      intro k l
      have hekl : e k 0 * p 0 * e 0 l = e k l := by
        rw [← he_diag 0, he_mul k 0 0 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          he_mul k 0 0 l, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      calc
        ψ x k l • e k l = e k 0 * (ψ x k l • p 0) * e 0 l := by
          rw [mul_smul_comm, smul_mul_assoc, hekl]
        _ = e k 0 * (e 0 k * x * e l 0) * e 0 l := by rw [← hψ x k l]
        _ = (e k 0 * e 0 k) * x * (e l 0 * e 0 l) := by noncomm_ring
        _ = p k * x * p l := by
          rw [he_mul k 0 0 k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            he_mul l 0 0 l, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), he_diag k, he_diag l]
    simp only [φ, Matrix.of_apply, hterm]
    calc
      ∑ k, ∑ l, p k * x * p l = ∑ k, p k * x * (∑ l, p l) := by
        refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ k, p k) * x * (∑ l, p l) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      _ = x := by rw [hp_sum, one_mul, mul_one]
  let equiv : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] A :=
    { toFun := φ
      invFun := fun x ↦ Matrix.of (ψ x)
      left_inv := hleft_inv
      right_inv := hright_inv
      map_mul' := fun M N ↦ by
        calc
          φ (M * N) = ∑ i, ∑ l, ∑ j, (M i j * N j l) • e i l := by
            simp only [φ, Matrix.mul_apply, Finset.sum_smul]
          _ = ∑ i, ∑ j, ∑ l, (M i j * N j l) • e i l := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, ∑ l, (M i j * N k l) • (e i j * e k l) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            symm
            rw [Finset.sum_eq_single j]
            · refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [he_mul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            · intro k _ hkj
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              have h0 : e i j * e k l = 0 := by
                rw [he_mul]
                simp [hkj.symm]
              rw [h0, smul_zero]
            · intro hnot
              exact absurd (Finset.mem_univ j) hnot
          _ = φ M * φ N := by
            simp only [φ]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      map_add' := fun M N ↦ by
        simp only [φ, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        simp only [φ, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
      map_star' := fun M ↦ by
        simp only [φ, star_sum, star_smul, he_star, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply]
        exact Finset.sum_comm }
  exact ⟨n, hn, ⟨equiv.symm⟩⟩

end SimpleMatrix

/-! ### Central Corners and Full Artin--Wedderburn Decomposition -/

section ArtinWedderburn

section CentralCorner

variable {A : Type*} [CStarAlgebra A]

private def IsMinCentralStarProj (z : A) : Prop :=
  IsStarProjection z ∧ z ∈ Subsemigroup.center A ∧ z ≠ 0 ∧
    ∀ q₁ q₂ : A, IsStarProjection q₁ → q₁ ∈ Subsemigroup.center A →
      IsStarProjection q₂ → q₂ ∈ Subsemigroup.center A →
      q₁ * q₂ = 0 → z = q₁ + q₂ → q₁ = 0 ∨ q₂ = 0

private def centralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : NonUnitalStarSubalgebra ℂ A where
  carrier := {x : A | z * x = x}
  mul_mem' {x y} hx hy := by
    change z * (x * y) = x * y
    rw [← mul_assoc, hx]
  add_mem' {x y} hx hy := by
    change z * (x + y) = x + y
    rw [mul_add, hx, hy]
  zero_mem' := mul_zero z
  smul_mem' c {x} hx := by
    change z * (c • x) = c • x
    rw [mul_smul_comm, hx]
  star_mem' {x} hx := by
    change z * star x = star x
    calc
      z * star x = star x * z := (Subsemigroup.mem_center_iff.mp hzc (star x)).symm
      _ = star (z * x) := by rw [star_mul, hz.isSelfAdjoint.star_eq]
      _ = star x := by rw [hx]

private instance isClosed_centralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : IsClosed (centralCorner hz hzc : Set A) :=
  isClosed_eq (continuous_const_mul z) continuous_id

private instance instOneCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : One (centralCorner hz hzc) where
  one := ⟨z, hz.isIdempotentElem.eq⟩

private noncomputable instance instRingCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : Ring (centralCorner hz hzc) where
  __ := (inferInstance : NonUnitalRing (centralCorner hz hzc))
  __ := instOneCentralCorner hz hzc
  one_mul x := Subtype.ext x.property
  mul_one x := Subtype.ext ((Subsemigroup.mem_center_iff.mp hzc x.val).trans x.property)

private noncomputable instance instNormedRingCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : NormedRing (centralCorner hz hzc) where
  __ := instRingCentralCorner hz hzc
  __ := (inferInstance : NonUnitalNormedRing (centralCorner hz hzc))

private noncomputable instance instAlgebraCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : Algebra ℂ (centralCorner hz hzc) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

private noncomputable instance instNormedAlgebraCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : NormedAlgebra ℂ (centralCorner hz hzc) where
  __ := instAlgebraCentralCorner hz hzc
  norm_smul_le := norm_smul_le

private noncomputable instance instCStarAlgebraCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : CStarAlgebra (centralCorner hz hzc) where
  __ := instNormedRingCentralCorner hz hzc
  __ := instNormedAlgebraCentralCorner hz hzc
  __ := (inferInstance : NonUnitalCStarAlgebra (centralCorner hz hzc))

private instance instFiniteDimensionalCentralCorner [FiniteDimensional ℂ A] {z : A}
    (hz : IsStarProjection z) (hzc : z ∈ Subsemigroup.center A) :
    FiniteDimensional ℂ (centralCorner hz hzc) :=
  FiniteDimensional.of_injective
    ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      centralCorner hz hzc →ₗ[ℂ] A)
    Subtype.val_injective

private lemma exists_minCentralStarProj_partition [FiniteDimensional ℂ A] [Nontrivial A] :
    ∃ (k : ℕ) (_ : NeZero k) (z : Fin k → A),
      (∀ i, IsMinCentralStarProj (z i)) ∧ Pairwise (fun i j ↦ z i * z j = 0) ∧ ∑ i, z i = 1 := by
  have h1 : (1 : A) ∈ Subsemigroup.center A := Subsemigroup.mem_center_iff.mpr fun a ↦ by simp
  obtain ⟨k, hk, z, hz_proj, hz_cent, hz_ne, hz_min, hz_orth, hz_sum⟩ :=
    exists_max_orthogonal_partition (A := A) (· ∈ Subsemigroup.center A) h1
  exact ⟨k, hk, z, fun i ↦ ⟨hz_proj i, hz_cent i, hz_ne i, hz_min i⟩, hz_orth, hz_sum⟩

private lemma isSimpleRing_centralCorner_of_min [FiniteDimensional ℂ A] {z : A}
    (hz : IsMinCentralStarProj z) :
    IsSimpleRing (centralCorner hz.1 hz.2.1) := by
  let B := centralCorner hz.1 hz.2.1
  have hss : IsSemisimpleRing B := isSemisimpleRing_of_finiteDimensional
  have hnt : Nontrivial B := ⟨⟨1, 0, fun h ↦ hz.2.2.1 (congrArg Subtype.val h)⟩⟩
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨hnt, fun I hI_two ↦ ?_⟩
  obtain ⟨e, he_idem, hI_eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  let Iop : Ideal Bᵐᵒᵖ :=
    { carrier := {x : Bᵐᵒᵖ | x.unop ∈ I}
      add_mem' := fun hx hy ↦ I.add_mem hx hy
      zero_mem' := I.zero_mem
      smul_mem' := fun r {x} hx ↦ Ideal.mul_mem_right r.unop I hx }
  obtain ⟨fop, hfop_idem, hIop_eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent Iop
  let f : B := fop.unop
  have hf_idem : IsIdempotentElem f := by
    change f * f = f
    exact congrArg MulOpposite.unop hfop_idem.eq
  have hmem_right : ∀ x : B, x ∈ I → x * e = x := by
    intro x hx
    rw [hI_eq, Ideal.mem_span_singleton'] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [mul_assoc, he_idem.eq]
  have hmem_left : ∀ x : B, x ∈ I → f * x = x := by
    intro x hx
    have hxop : MulOpposite.op x ∈ Iop := hx
    rw [hIop_eq, Ideal.mem_span_singleton'] at hxop
    obtain ⟨a, ha⟩ := hxop
    have hfa : f * a.unop = x := congrArg MulOpposite.unop ha
    rw [← hfa, ← mul_assoc, hf_idem.eq]
  have he_mem : e ∈ I := hI_eq ▸ Ideal.subset_span rfl
  have hf_mem : f ∈ I := by
    have hfop_mem : fop ∈ Iop := hIop_eq ▸ Ideal.subset_span rfl
    exact hfop_mem
  have hfe : f = e := (hmem_right f hf_mem).symm.trans (hmem_left e he_mem)
  have he_cent_B : e ∈ Subsemigroup.center B := by
    rw [Subsemigroup.mem_center_iff]
    intro b
    have heb : e * b * e = e * b := hmem_right (e * b) (Ideal.mul_mem_right b I he_mem)
    have hbe : f * (b * e) = b * e := hmem_left (b * e) (I.mul_mem_left b he_mem)
    rw [hfe, ← mul_assoc] at hbe
    exact hbe.symm.trans heb
  have he_proj_B : IsStarProjection e :=
    isStarProjection_of_isIdempotentElem_of_mem_center he_idem he_cent_B
  have he_proj_A : IsStarProjection (e : A) :=
    ⟨congrArg Subtype.val he_idem.eq, congrArg Subtype.val he_proj_B.isSelfAdjoint.star_eq⟩
  have he_cent_A : (e : A) ∈ Subsemigroup.center A := by
    rw [Subsemigroup.mem_center_iff]
    intro a
    have hza : z * a ∈ B := by
      change z * (z * a) = z * a
      rw [← mul_assoc, hz.1.isIdempotentElem.eq]
    have hez : (e : A) * z = (e : A) :=
      (Subsemigroup.mem_center_iff.mp hz.2.1 (e : A)).trans e.property
    have hcommB : (⟨z * a, hza⟩ : B) * e = e * ⟨z * a, hza⟩ :=
      Subsemigroup.mem_center_iff.mp he_cent_B ⟨z * a, hza⟩
    have hcommA : (z * a) * (e : A) = (e : A) * (z * a) := congrArg Subtype.val hcommB
    calc
      a * (e : A) = a * (z * (e : A)) := by rw [e.property]
      _ = (a * z) * (e : A) := by rw [mul_assoc]
      _ = (z * a) * (e : A) := by rw [Subsemigroup.mem_center_iff.mp hz.2.1 a]
      _ = (e : A) * (z * a) := hcommA
      _ = ((e : A) * z) * a := by rw [mul_assoc]
      _ = (e : A) * a := by rw [hez]
  let q₂B : B := 1 - e
  have hq₂_proj_B : IsStarProjection q₂B := he_proj_B.one_sub
  have hq₂_proj_A : IsStarProjection (q₂B : A) :=
    ⟨congrArg Subtype.val hq₂_proj_B.isIdempotentElem.eq,
      congrArg Subtype.val hq₂_proj_B.isSelfAdjoint.star_eq⟩
  have hq₂_cent_A : (q₂B : A) ∈ Subsemigroup.center A := by
    rw [Subsemigroup.mem_center_iff]
    intro a
    change a * (z - (e : A)) = (z - (e : A)) * a
    rw [mul_sub, sub_mul, Subsemigroup.mem_center_iff.mp hz.2.1 a,
      Subsemigroup.mem_center_iff.mp he_cent_A a]
  have horthA : (e : A) * (q₂B : A) = 0 :=
    congrArg Subtype.val he_proj_B.mul_one_sub_self
  have hsplitA : z = (e : A) + (q₂B : A) := by
    change z = (e : A) + (z - (e : A))
    abel
  rcases hz.2.2.2 (e : A) (q₂B : A) he_proj_A he_cent_A hq₂_proj_A hq₂_cent_A horthA hsplitA with
    he0 | hq₂0
  · left
    have heB0 : e = 0 := Subtype.ext he0
    simp [hI_eq, heB0]
  · right
    have heB1 : e = 1 := by
      apply Subtype.ext
      have hsub : z - (e : A) = 0 := hq₂0
      exact (sub_eq_zero.mp hsub).symm
    simp [hI_eq, heB1]

end CentralCorner

/-- **Artin--Wedderburn Theorem for Finite-Dimensional Complex $C^*$-Algebras**: every
finite-dimensional unital complex $C^*$-algebra is $\ast$-isomorphic to a finite direct product
$\prod_{i : \mathrm{Fin}\,k} M_{n_i}(\mathbb{C})$ of full complex matrix algebras with $n_i \ge 1$
for each $i$. -/
theorem exists_starAlgEquiv_pi_matrix {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] :
    ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, NeZero (n i)) ∧
      Nonempty (A ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) := by
  by_cases hnt : Nontrivial A
  · obtain ⟨k, _, z, hz_min, hz_orth, hz_sum⟩ := exists_minCentralStarProj_partition (A := A)
    let B : Fin k → Type _ := fun i ↦ centralCorner (hz_min i).1 (hz_min i).2.1
    have hB_simple : ∀ i, IsSimpleRing (B i) := fun i ↦
      isSimpleRing_centralCorner_of_min (hz_min i)
    have hB_mat : ∀ i : Fin k,
        ∃ (m : ℕ) (_ : NeZero m), Nonempty (B i ≃⋆ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) :=
      fun i ↦ exists_starAlgEquiv_matrix_of_isSimpleRing (A := B i)
    choose n hn he using hB_mat
    let eB : ∀ i, B i ≃⋆ₐ[ℂ] Matrix (Fin (n i)) (Fin (n i)) ℂ := fun i ↦ (he i).some
    have hproj_mem : ∀ (i : Fin k) (x : A), z i * x ∈ centralCorner (hz_min i).1 (hz_min i).2.1 :=
      fun i x ↦ by
        change z i * (z i * x) = z i * x
        rw [← mul_assoc, (hz_min i).1.isIdempotentElem.eq]
    let decomp : A ≃⋆ₐ[ℂ] ∀ i : Fin k, B i :=
      { toFun := fun x i ↦ ⟨z i * x, hproj_mem i x⟩
        invFun := fun f ↦ ∑ i, (f i : A)
        left_inv := fun x ↦ by
          simp only [← Finset.sum_mul, hz_sum, one_mul]
        right_inv := fun f ↦ by
          ext j
          change z j * ∑ i, (f i : A) = (f j : A)
          rw [Finset.mul_sum, Finset.sum_eq_single j]
          · exact (f j).property
          · intro i _ hij
            calc
              z j * (f i : A) = z j * (z i * (f i : A)) := by rw [(f i).property]
              _ = (z j * z i) * (f i : A) := by rw [mul_assoc]
              _ = 0 := by rw [hz_orth hij.symm, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_univ j) hnot
        map_mul' := fun x y ↦ by
          ext i
          change z i * (x * y) = (z i * x) * (z i * y)
          calc
            z i * (x * y) = (z i * z i) * x * y := by
              rw [(hz_min i).1.isIdempotentElem.eq, mul_assoc]
            _ = z i * (z i * x) * y := by noncomm_ring
            _ = z i * (x * z i) * y := by
              rw [Subsemigroup.mem_center_iff.mp (hz_min i).2.1 x]
            _ = (z i * x) * (z i * y) := by noncomm_ring
        map_add' := fun x y ↦ by
          ext i
          exact mul_add (z i) x y
        map_smul' := fun c x ↦ by
          ext i
          exact mul_smul_comm c (z i) x
        map_star' := fun x ↦ by
          ext i
          change z i * star x = star (z i * x)
          rw [← Subsemigroup.mem_center_iff.mp (hz_min i).2.1 (star x), star_mul,
            (hz_min i).1.isSelfAdjoint.star_eq] }
    let piMat : (∀ i : Fin k, B i) ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ :=
      { toFun := fun f i ↦ eB i (f i)
        invFun := fun g i ↦ (eB i).symm (g i)
        left_inv := fun f ↦ funext fun i ↦ (eB i).symm_apply_apply (f i)
        right_inv := fun g ↦ funext fun i ↦ (eB i).apply_symm_apply (g i)
        map_mul' := fun f g ↦ funext fun i ↦ map_mul (eB i) (f i) (g i)
        map_add' := fun f g ↦ funext fun i ↦ map_add (eB i) (f i) (g i)
        map_smul' := fun c f ↦ funext fun i ↦ map_smul (eB i) c (f i)
        map_star' := fun f ↦ funext fun i ↦ map_star (eB i) (f i) }
    exact ⟨k, n, hn, ⟨decomp.trans piMat⟩⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, ⟨?_⟩⟩
    exact
      { toFun := fun _ i ↦ i.elim0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun f ↦ funext fun i ↦ i.elim0
        map_mul' := fun _ _ ↦ funext fun i ↦ i.elim0
        map_add' := fun _ _ ↦ funext fun i ↦ i.elim0
        map_smul' := fun _ _ ↦ funext fun i ↦ i.elim0
        map_star' := fun _ ↦ funext fun i ↦ i.elim0 }

end ArtinWedderburn

/-! ### Canonical Low-Rank Wedderburn $\ast$-Algebra Equivalences and Benchmarks -/

section CanonicalEquivs

/-- Canonical $\mathbb{C}$-$\ast$-algebra equivalence identifying a single $1 \times 1$ matrix
block $\prod_{i : \mathrm{Fin}\,1} M_1(\mathbb{C})$ with $\mathbb{C}$. -/
def piFinOneMatrixOneStarAlgEquiv : (∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℂ) ≃⋆ₐ[ℂ] ℂ where
  toFun f := f 0 0 0
  invFun z _ := Matrix.of fun _ _ ↦ z
  left_inv f := by
    funext i
    refine Matrix.ext fun r s ↦ ?_
    rw [Fin.eq_zero i, Fin.eq_zero r, Fin.eq_zero s]
    rfl
  right_inv _ := rfl
  map_mul' f g := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Definitional unfolding of `CStarAlgebra.piFinOneMatrixOneStarAlgEquiv`. -/
theorem piFinOneMatrixOneStarAlgEquiv_def (f : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℂ) :
    piFinOneMatrixOneStarAlgEquiv f = f 0 0 0 := rfl

@[simp, grind =]
theorem piFinOneMatrixOneStarAlgEquiv_apply (f : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℂ) :
    piFinOneMatrixOneStarAlgEquiv f = f 0 0 0 := rfl

@[simp, grind =]
theorem piFinOneMatrixOneStarAlgEquiv_symm_apply (z : ℂ) (i r s : Fin 1) :
    piFinOneMatrixOneStarAlgEquiv.symm z i r s = z := rfl

/-- Canonical $\mathbb{C}$-$\ast$-algebra equivalence identifying two $1 \times 1$ matrix blocks
$\prod_{i : \mathrm{Fin}\,2} M_1(\mathbb{C})$ with $\mathbb{C} \times \mathbb{C}$. -/
def piFinTwoMatrixOneStarAlgEquiv : (∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ) ≃⋆ₐ[ℂ] ℂ × ℂ where
  toFun f := (f 0 0 0, f 1 0 0)
  invFun p i := Matrix.of fun _ _ ↦ if i = 0 then p.1 else p.2
  left_inv f := by
    funext i
    refine Matrix.ext fun r s ↦ ?_
    rw [Fin.eq_zero r, Fin.eq_zero s]
    fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' f g := by ext <;> simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Definitional unfolding of `CStarAlgebra.piFinTwoMatrixOneStarAlgEquiv`. -/
theorem piFinTwoMatrixOneStarAlgEquiv_def (f : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ) :
    piFinTwoMatrixOneStarAlgEquiv f = (f 0 0 0, f 1 0 0) := rfl

@[simp, grind =]
theorem piFinTwoMatrixOneStarAlgEquiv_apply (f : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ) :
    piFinTwoMatrixOneStarAlgEquiv f = (f 0 0 0, f 1 0 0) := rfl

@[simp, grind =]
theorem piFinTwoMatrixOneStarAlgEquiv_symm_apply_zero (p : ℂ × ℂ) (r s : Fin 1) :
    piFinTwoMatrixOneStarAlgEquiv.symm p 0 r s = p.1 := rfl

@[simp, grind =]
theorem piFinTwoMatrixOneStarAlgEquiv_symm_apply_one (p : ℂ × ℂ) (r s : Fin 1) :
    piFinTwoMatrixOneStarAlgEquiv.symm p 1 r s = p.2 := rfl

/-- Canonical $\mathbb{C}$-$\ast$-algebra equivalence identifying a single $m \times m$ matrix
block $\prod_{i : \mathrm{Fin}\,1} M_m(\mathbb{C})$ with $M_m(\mathbb{C})$. -/
def piFinOneMatrixStarAlgEquiv (m : ℕ) :
    (∀ _ : Fin 1, Matrix (Fin m) (Fin m) ℂ) ≃⋆ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun f := f 0
  invFun M _ := M
  left_inv f := by
    funext i
    rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Definitional unfolding of `CStarAlgebra.piFinOneMatrixStarAlgEquiv`. -/
theorem piFinOneMatrixStarAlgEquiv_def (m : ℕ) (f : ∀ _ : Fin 1, Matrix (Fin m) (Fin m) ℂ) :
    piFinOneMatrixStarAlgEquiv m f = f 0 := rfl

@[simp, grind =]
theorem piFinOneMatrixStarAlgEquiv_apply (m : ℕ) (f : ∀ _ : Fin 1, Matrix (Fin m) (Fin m) ℂ) :
    piFinOneMatrixStarAlgEquiv m f = f 0 := rfl

@[simp, grind =]
theorem piFinOneMatrixStarAlgEquiv_symm_apply (m : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) (i : Fin 1) :
    (piFinOneMatrixStarAlgEquiv m).symm M i = M := rfl

/-- Sharpness witness for `isSelfAdjoint_of_isIdempotentElem_of_commute_star`: the $2 \times 2$
complex matrix algebra $M_2(\mathbb{C})$ contains a non-normal idempotent that is not
self-adjoint. -/
theorem exists_idempotent_not_isSelfAdjoint_matrixTwo :
    ∃ e : Matrix (Fin 2) (Fin 2) ℂ,
      IsIdempotentElem e ∧ ¬ Commute e (star e) ∧ ¬ IsSelfAdjoint e := by
  let e : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  refine ⟨e, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, e, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  · intro hc
    have h00 := congrFun (congrFun hc.eq 0) 0
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, e] at h00
  · intro hsa
    have h01 := congrFun (congrFun hsa.star_eq 0) 1
    simp [e] at h01

/-- Non-degenerate multi-block Artin--Wedderburn witness: the $5$-dimensional non-commutative,
non-simple unital complex $C^*$-algebra $\mathbb{C} \times M_2(\mathbb{C})$ is semisimple and
admits an explicit two-summand matrix $\ast$-isomorphism with block sizes $(1, 2)$. -/
theorem semisimple_and_wedderburn_prod_complex_matrixTwo :
    IsSemisimpleRing (ℂ × Matrix (Fin 2) (Fin 2) ℂ) ∧
      ¬ IsSimpleRing (ℂ × Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∃ x y : ℂ × Matrix (Fin 2) (Fin 2) ℂ, x * y ≠ y * x) ∧
      Nonempty ((ℂ × Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℂ]
        ∀ i : Fin 2,
          Matrix (Fin (match i with | ⟨0, _⟩ => 1 | ⟨_ + 1, _⟩ => 2))
            (Fin (match i with | ⟨0, _⟩ => 1 | ⟨_ + 1, _⟩ => 2)) ℂ) := by
  refine ⟨isSemisimpleRing_of_finiteDimensional, ?_, ?_, ⟨?_⟩⟩
  · intro hsimple
    let I : Ideal (ℂ × Matrix (Fin 2) (Fin 2) ℂ) :=
      { carrier := {p | p.2 = 0}
        add_mem' := fun {x y} hx hy ↦ by
          change x.2 + y.2 = 0
          rw [hx, hy, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r {x} hx ↦ by
          change r.2 * x.2 = 0
          rw [hx, mul_zero] }
    have hI_two : I.IsTwoSided :=
      ⟨fun {x} r hx ↦ by
        change x.2 * r.2 = 0
        rw [hx, zero_mul]⟩
    rcases (isSimpleRing_iff_isTwoSided_imp.mp hsimple).2 I hI_two with hbot | htop
    · have hmem : ((1 : ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ I := rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact one_ne_zero (congrArg Prod.fst hmem)
    · have hmem : ((0 : ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ I := htop ▸ Submodule.mem_top
      have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := hmem
      exact one_ne_zero (congrFun (congrFun h10 0) 0)
  · let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let b : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    refine ⟨(0, a), (0, b), fun hcomm ↦ ?_⟩
    have hmat : a * b = b * a := congrArg Prod.snd hcomm
    have h00 := congrFun (congrFun hmat 0) 0
    simp [Matrix.mul_apply, a, b] at h00
  · exact
      { toFun := fun p i ↦
          match i with
          | ⟨0, _⟩ => Matrix.of fun _ _ ↦ p.1
          | ⟨_ + 1, _⟩ => p.2
        invFun := fun f ↦ (f 0 0 0, f 1)
        left_inv := fun p ↦ by ext <;> rfl
        right_inv := fun f ↦ by
          funext ⟨i, hi⟩
          match i, hi with
          | 0, _ =>
            refine Matrix.ext fun r s ↦ ?_
            rw [Fin.eq_zero r, Fin.eq_zero s]
            rfl
          | 1, _ => rfl
        map_mul' := fun p q ↦ by
          funext ⟨i, hi⟩
          match i, hi with
          | 0, _ =>
            refine Matrix.ext fun r s ↦ ?_
            rw [Fin.eq_zero r, Fin.eq_zero s]
            simp [Matrix.mul_apply]
          | 1, _ => rfl
        map_add' := fun p q ↦ by funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
        map_smul' := fun c p ↦ by funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
        map_star' := fun p ↦ by funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl }

end CanonicalEquivs

end CStarAlgebra
