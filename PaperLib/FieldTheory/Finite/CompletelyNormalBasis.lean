/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.CompletelyNormalElement
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.FieldTheory.Finite.CyclotomicEigenspace
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Completely Normal Bases of Finite Fields (Blessenohl--Johnsen Theorem)

An element $\alpha \in E$ of a finite extension of finite fields $E / F$ is *completely normal*
over $F$ (`FiniteField.IsCompletelyNormalElement`) if it generates a normal basis of $E / M$
simultaneously for every intermediate field $M$ between $F$ and $E$. Building on the
coprime-degree product theorem and characteristic-$p$ prime-power theorem in
`PaperLib.FieldTheory.Finite.CompletelyNormalElement` together with the non-characteristic
prime-power theorem in `PaperLib.FieldTheory.Finite.CyclotomicEigenspace`, this module proves
the Blessenohl--Johnsen completely normal basis theorem for arbitrary finite extensions of finite
fields, together with concrete degree-$4$ examples and a degree-$6$ separation counterexample over
$\mathbb{F}_2$.

## Main results

- `FiniteField.exists_isCompletelyNormalElement`: every finite extension of finite fields $E / F$
  admits a completely normal element $\alpha \in E$.
- `FiniteField.exists_completelyNormalBasis`: simultaneous Galois normal basis form of the
  Blessenohl--Johnsen theorem.
- `FiniteField.exists_isCompletelyNormalElement_galoisField_two_four`,
  `FiniteField.isCompletelyNormalElement_iff_isNormalElement_galoisField_two_four`,
  `FiniteField.not_isCompletelyNormalElement_one_galoisField_two_four`,
  `FiniteField.exists_isNormalElement_not_isCompletelyNormalElement_galoisField_two_six`:
  concrete examples and a degree-$6$ separation counterexample over `ZMod 2`.

## References

- D. Blessenohl and K. Johnsen, *Eine Verschärfung des Satzes von der Normalbasis*, J. Algebra
  **103** (1986), no. 1, 141–159, `doi:10.1016/0021-8693(86)90174-2`.
- D. Hachenberger, *Finite Fields: Normal Bases and Completely Free Elements*, Springer US, 1997,
  `doi:10.1007/978-1-4615-6269-6`, ISBN 978-1-4613-7877-8.
- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications, vol. 20, Cambridge University Press, 1997, `doi:10.1017/cbo9780511525926`.
* Patrik Lundström, *An infinite completely normal basis theorem*, arXiv:2610.22247 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace FiniteField

section MainTheorem

/-- **Blessenohl--Johnsen Completely Normal Basis Theorem**: every finite extension of finite
fields $E / F$ admits a completely normal element $\alpha \in E$. -/
theorem exists_isCompletelyNormalElement (F E : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] :
    ∃ α : E, IsCompletelyNormalElement F α := by
  classical
  have hrec : ∀ n : ℕ, ∀ (E : Type _) [Field E] [Finite E] [Algebra F E],
      Module.finrank F E = n → ∃ α : E, IsCompletelyNormalElement F α := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E _ _ _ hn
      rcases Nat.lt_trichotomy n 1 with h0 | rfl | hn2
      · have hpos : 0 < n := hn ▸ Module.finrank_pos (R := F) (M := E)
        omega
      · -- Step 1: Trivial extension `[E : F] = 1 = char(F)^0`.
        obtain ⟨α, hα⟩ := exists_isNormalElement F E
        exact ⟨α, isCompletelyNormalElement_of_isNormalElement_of_finrank_eq_char_pow F
          (by rw [hn, pow_zero]) hα⟩
      · -- Step 2: Split `[E : F] = m₁ * m₂` using its least prime factor `ℓ`.
        set ℓ := n.minFac
        have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
        set a := n.factorization ℓ
        have ha : 1 ≤ a := hℓ.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
        set m₁ := ℓ ^ a
        set m₂ := n / m₁
        have hm₁_dvd : m₁ ∣ n := Nat.ordProj_dvd n ℓ
        have hm_eq : m₁ * m₂ = n := Nat.mul_div_cancel' hm₁_dvd
        have hcop : Nat.Coprime m₁ m₂ := (Nat.coprime_ordCompl hℓ (by omega)).pow_left a
        by_cases hm₂1 : m₂ = 1
        · -- Step 2a: Prime-power degree `[E : F] = ℓ^a`, splitting on `ℓ ∣ |F|`.
          have hfin_pow : Module.finrank F E = ℓ ^ a := by rw [hn, ← hm_eq, hm₂1, mul_one]
          by_cases hℓ_dvd : ℓ ∣ Fintype.card F
          · obtain ⟨p, _, f, hp, hcard⟩ := FiniteField.card' F
            have hp_eq : p = ℓ :=
              ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow (hcard ▸ hℓ_dvd))).symm
            have hr_eq : ringChar F = ℓ := by rw [← hp_eq]; exact ringChar.eq F p
            obtain ⟨α, hα⟩ := exists_isNormalElement F E
            exact ⟨α, isCompletelyNormalElement_of_isNormalElement_of_finrank_eq_char_pow F
              (hr_eq ▸ hfin_pow) hα⟩
          · exact exists_isCompletelyNormalElement_of_finrank_eq_prime_pow_coprime F hℓ hℓ_dvd
              hfin_pow
        · -- Step 2b: Composite degree with coprime subfields `E₁, E₂` of strictly smaller degree.
          have hm₂_pos : 0 < m₂ :=
            Nat.div_pos (Nat.le_of_dvd (by omega) hm₁_dvd) (pow_pos hℓ.pos a)
          have hm₁_gt1 : 1 < m₁ := Nat.one_lt_pow (by omega : a ≠ 0) hℓ.one_lt
          have hm₂_ge2 : 2 ≤ m₂ := by omega
          have hm₁_lt : m₁ < n := by nlinarith
          have hm₂_lt : m₂ < n := by nlinarith
          let E₁ := IntermediateField.frobeniusPow F E m₁
          let E₂ := IntermediateField.frobeniusPow F E m₂
          obtain ⟨α₁, hα₁⟩ := ih m₁ hm₁_lt E₁
            (IntermediateField.finrank_frobeniusPow_of_dvd (hn.symm ▸ hm₁_dvd))
          obtain ⟨α₂, hα₂⟩ := ih m₂ hm₂_lt E₂
            (IntermediateField.finrank_frobeniusPow_of_dvd
              (hn.symm ▸ ⟨m₁, hm_eq.symm.trans (mul_comm m₁ m₂)⟩))
          exact ⟨(α₁ : E) * (α₂ : E),
            IsCompletelyNormalElement.mul_of_coprime F
                (hn.symm ▸ hm_eq) hcop α₁.property α₂.property hα₁ hα₂⟩
  exact hrec (Module.finrank F E) E rfl

/-- Simultaneous Galois normal basis theorem: every finite extension of finite fields $E / F$
admits a single element $\alpha \in E$ whose $\mathrm{Gal}(E / M)$-orbit is an $M$-basis of $E$
for every intermediate field $M$ of $E / F$. -/
theorem exists_completelyNormalBasis (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] :
    ∃ (α : E) (b : ∀ M : IntermediateField F E, Module.Basis Gal(E/M) M E),
      ∀ (M : IntermediateField F E) (σ : Gal(E/M)), b M σ = σ α := by
  let _ := Fintype.ofFinite F
  obtain ⟨α, hα⟩ := exists_isCompletelyNormalElement F E
  exact ⟨α, fun M ↦ hα.galoisBasis F M, fun M σ ↦ hα.galoisBasis_apply F M σ⟩

end MainTheorem

section Examples

private lemma finrank_ker_aeval_of_dvd_minpoly {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {f : Module.End K V} (hf : f.IsCyclicEnd)
    {p : K[X]} (hp : p ∣ minpoly K f) :
    Module.finrank K (LinearMap.ker (aeval f p)) = p.natDegree := by
  classical
  obtain ⟨v, hv⟩ := Module.End.isCyclicEnd_iff.mp hf
  have hmin0 : minpoly K f ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral f)
  obtain ⟨r, hr⟩ := hp
  have hp0 : p ≠ 0 := left_ne_zero_of_mul (hr ▸ hmin0)
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hmin0)
  let g : K[X] →ₗ[K] LinearMap.ker (aeval f p) :=
    { toFun := fun s ↦ ⟨aeval f (r * s) v, by
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
          show p * (r * s) = minpoly K f * s by rw [hr, mul_assoc], map_mul, minpoly.aeval,
          zero_mul, LinearMap.zero_apply]⟩
      map_add' := fun s₁ s₂ ↦ by ext; simp [mul_add]
      map_smul' := fun c s ↦ by
        ext
        simp }
  have hker : LinearMap.ker g = (Ideal.span {p}).restrictScalars K := by
    ext s
    rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change aeval f (r * s) v = 0 ↔ s ∈ Ideal.span {p}
    rw [← Module.End.mem_krylovAnnihilator_iff, hv.krylovAnnihilator_eq_span_minpoly,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, hr, mul_comm p r,
      mul_dvd_mul_iff_left hr0]
  have hsurj : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp
      (hv.krylovSubmodule_eq_top ▸ Submodule.mem_top : x ∈ f.krylovSubmodule v)
    have hmem : p * q ∈ Ideal.span {minpoly K f} := by
      rw [← hv.krylovAnnihilator_eq_span_minpoly, Module.End.mem_krylovAnnihilator_iff, map_mul,
        mul_apply_eq_comp, hq]
      exact LinearMap.mem_ker.mp hx
    have hdvd : r ∣ q := (mul_dvd_mul_iff_left hp0).mp (hr ▸ Ideal.mem_span_singleton.mp hmem)
    obtain ⟨s, rfl⟩ := hdvd
    exact ⟨s, Subtype.ext hq⟩
  have heq : (K[X] ⧸ Ideal.span {p}) ≃ₗ[K] LinearMap.ker (aeval f p) :=
    (Submodule.Quotient.restrictScalarsEquiv K (Ideal.span {p})).symm.trans <|
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)
  rw [← heq.finrank_eq, finrank_quotient_span_eq_natDegree]

private lemma frobeniusPow_two_apply_eq_sq_galoisField_two_six
    {M : IntermediateField (ZMod 2) (GaloisField 2 6)} [Fintype M]
    (hM : M = IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 2) (x : GaloisField 2 6) :
    frobeniusLinearMap M (GaloisField 2 6) x =
      (frobeniusLinearMap (ZMod 2) (GaloisField 2 6) ^ 2) x := by
  subst hM
  let F := ZMod 2
  let E := GaloisField 2 6
  let M : IntermediateField F E := IntermediateField.frobeniusPow F E 2
  have hfin : Module.finrank F E = 6 := GaloisField.finrank 2 (by decide)
  have hM_fin : Module.finrank F M = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hfin]; decide)
  have hcard : Fintype.card M = 4 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := M), hM_fin,
      Nat.card_zmod]
    norm_num
  rw [frobeniusLinearMap_apply, hcard, frobeniusLinearMap_pow_apply, ZMod.card 2]
  norm_num

private lemma exists_quadratic_frobenius_eigenvector_galoisField_two_six :
    ∃ (uM : IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 2)
      (v : GaloisField 2 6),
      (uM : GaloisField 2 6) ^ 4 = uM ∧ (uM : GaloisField 2 6) ^ 2 + uM + 1 = 0 ∧
      (uM : GaloisField 2 6) ≠ 1 ∧ v ≠ 0 ∧
      (frobeniusLinearMap (ZMod 2) (GaloisField 2 6) ^ 2) v = uM * v := by
  classical
  let F := ZMod 2
  let E := GaloisField 2 6
  let M : IntermediateField F E := IntermediateField.frobeniusPow F E 2
  let _ := Fintype.ofFinite M
  have hfin : Module.finrank F E = 6 := GaloisField.finrank 2 (by decide)
  have hM_fin : Module.finrank F M = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hfin]; decide)
  have hME_fin : Module.finrank M E = 3 := by
    have hmul := Module.finrank_mul_finrank F M E
    rw [hM_fin, hfin] at hmul
    omega
  -- Step 1: Pick `uM ∈ M \ F`, so `u = (uM : E)` generates `𝔽₄` with `u² + u + 1 = 0`.
  obtain ⟨uM, huM_nbot⟩ : ∃ u : M, (u : E) ∉ (⊥ : IntermediateField F E) := by
    by_contra h
    push Not at h
    have hbot : M = ⊥ := le_antisymm (fun x hx ↦ h ⟨x, hx⟩) bot_le
    have hfin_eq := congrArg (fun K : IntermediateField F E ↦ Module.finrank F K) hbot
    rw [hM_fin, IntermediateField.finrank_bot] at hfin_eq
    omega
  set u : E := (uM : E)
  have hu_pow4 : u ^ 4 = u := by
    have hmem := uM.property
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hmem
    simpa using hmem
  have hu_ne0 : u ≠ 0 := fun h ↦ huM_nbot (h ▸ zero_mem _)
  have hu_ne1 : u ≠ 1 := fun h ↦ huM_nbot (h ▸ one_mem _)
  have hu_sq : u ^ 2 + u + 1 = 0 := by
    have h0 : u * (u - 1) * (u ^ 2 + u + 1) = 0 := by
      calc u * (u - 1) * (u ^ 2 + u + 1) = u ^ 4 - u := by ring
        _ = 0 := by rw [hu_pow4, sub_self]
    rcases mul_eq_zero.mp h0 with h01 | h02
    · rcases mul_eq_zero.mp h01 with h1 | h2
      · exact (hu_ne0 h1).elim
      · exact (hu_ne1 (sub_eq_zero.mp h2)).elim
    · exact h02
  have huM_cube : uM ^ 3 = 1 := Subtype.ext <| sub_eq_zero.mp <| by
    change u ^ 3 - 1 = 0
    calc u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) := by ring
      _ = 0 := by rw [hu_sq, mul_zero]
  -- Step 2: Pick a nonzero `uM`-eigenvector `v` of `frobeniusLinearMap M E = φ ^ 2`.
  set φM := frobeniusLinearMap M E
  have _ : FiniteDimensional M E := Module.Finite.of_finite
  have hlin_dvd : X - C uM ∣ minpoly M φM := by
    rw [minpoly_frobeniusLinearMap, hME_fin]
    exact dvd_iff_isRoot.mpr (by simp [huM_cube])
  have hker_dim : Module.finrank M (LinearMap.ker (aeval φM (X - C uM))) = 1 := by
    rw [finrank_ker_aeval_of_dvd_minpoly (isCyclicEnd_frobeniusLinearMap M E) hlin_dvd,
      natDegree_X_sub_C]
  have _ : Nontrivial (LinearMap.ker (aeval φM (X - C uM))) :=
    Module.nontrivial_of_finrank_eq_succ hker_dim
  obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker (aeval φM (X - C uM)))
  have hv_ne0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hφM_v : φM v = u * v := by
    rw [LinearMap.mem_ker, map_sub, aeval_X, aeval_C, LinearMap.sub_apply] at hv_ker
    have h1 := sub_eq_zero.mp hv_ker
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Algebra.smul_def] at h1
    exact h1
  have hφ_pow2_v : (frobeniusLinearMap F E ^ 2) v = u * v := by
    rwa [← frobeniusPow_two_apply_eq_sq_galoisField_two_six rfl v]
  exact ⟨uM, v, hu_pow4, hu_sq, hu_ne1, hv_ne0, hφ_pow2_v⟩

private lemma isNormalElement_add_of_galoisField_two_six {u v : GaloisField 2 6}
    (hu_pow4 : u ^ 4 = u) (hu_sq : u ^ 2 + u + 1 = 0) (hu_ne1 : u ≠ 1) (hv_ne0 : v ≠ 0)
    (hφ_pow2_v : (frobeniusLinearMap (ZMod 2) (GaloisField 2 6) ^ 2) v = u * v) :
    IsNormalElement (ZMod 2) (u + v) := by
  classical
  let F := ZMod 2
  let E := GaloisField 2 6
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank F E = 6 := GaloisField.finrank 2 (by decide)
  have hcardF : Fintype.card F = 2 := ZMod.card 2
  have _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  have hchar2_E : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have h2F : (2 : F[X]) = 0 := CharP.cast_eq_zero F[X] 2
  set φ := frobeniusLinearMap F E
  -- Step 1: Compute the action of `(T + 1)^2` and `(T^2 + T + 1)^2` on `u` and `v`.
  have hφ_pow2_u : (φ ^ 2) u = u := by
    rw [frobeniusLinearMap_pow_apply, hcardF]
    norm_num
    exact hu_pow4
  have hφ_u : φ u = u + 1 := by
    rw [frobeniusLinearMap_apply, hcardF]
    linear_combination hu_sq - (u + 1) * hchar2_E
  have hφ_pow4_v : (φ ^ 4) v = u ^ 2 * v := by
    have h4 : (φ ^ 4) v = (φ ^ 2) ((φ ^ 2) v) := by rw [← mul_apply_eq_comp, ← pow_add]
    have hv4 : v ^ 2 ^ 2 = u * v := by rwa [frobeniusLinearMap_pow_apply, hcardF] at hφ_pow2_v
    rw [h4, hφ_pow2_v, frobeniusLinearMap_pow_apply, hcardF, mul_pow,
      show u ^ 2 ^ 2 = u ^ 4 by norm_num, hu_pow4, hv4]
    ring
  have h_p2_u : aeval φ (X ^ 2 + X + 1 : F[X]) u = u + 1 := by
    simp only [map_add, map_pow, map_one, aeval_X, LinearMap.add_apply, one_apply_eq_self,
      hφ_pow2_u, hφ_u]
    linear_combination u * hchar2_E
  have h_p2_sq_u : aeval φ ((X ^ 2 + X + 1 : F[X]) ^ 2) u = u := by
    rw [pow_two, map_mul, mul_apply_eq_comp, h_p2_u]
    simp only [map_add, map_pow, map_one, aeval_X, LinearMap.add_apply, one_apply_eq_self,
      hφ_pow2_u, hφ_u, show φ 1 = 1 by simp [φ, frobeniusLinearMap_apply],
      show (φ ^ 2) 1 = 1 by simp [φ, frobeniusLinearMap_pow_apply]]
    linear_combination (u + 2) * hchar2_E
  have h_p2_sq_v : aeval φ ((X ^ 2 + X + 1 : F[X]) ^ 2) v = 0 := by
    have hsq : (X ^ 2 + X + 1 : F[X]) ^ 2 = X ^ 4 + X ^ 2 + 1 := by
      linear_combination (X ^ 3 + X ^ 2 + X) * h2F
    rw [hsq]
    simp only [map_add, map_pow, map_one, aeval_X, LinearMap.add_apply, one_apply_eq_self,
      hφ_pow4_v, hφ_pow2_v]
    linear_combination v * hu_sq
  have h_p1_sq_u : aeval φ ((X + 1 : F[X]) ^ 2) u = 0 := by
    rw [show (X + 1 : F[X]) ^ 2 = X ^ 2 + 1 by linear_combination X * h2F]
    simp only [map_add, map_pow, map_one, aeval_X, LinearMap.add_apply, one_apply_eq_self,
      hφ_pow2_u]
    linear_combination u * hchar2_E
  have h_p2_v_ne0 : aeval φ (X ^ 2 + X + 1 : F[X]) v ≠ 0 := by
    intro h0
    simp only [map_add, map_pow, map_one, aeval_X, LinearMap.add_apply, one_apply_eq_self,
      hφ_pow2_v] at h0
    have hφv' : φ v = (u + 1) * v := by linear_combination h0 - (u + 1) * v * hchar2_E
    have hφ_u1 : φ (u + 1) = u := by
      rw [map_add, hφ_u, show φ 1 = 1 by simp [φ, frobeniusLinearMap_apply]]
      linear_combination hchar2_E
    have h_quad : u * ((u + 1) * v) = u * v := by
      calc u * ((u + 1) * v) = φ (u + 1) * φ v := by rw [hφ_u1, hφv']
        _ = φ ((u + 1) * v) := by simp only [φ, frobeniusLinearMap_apply, mul_pow]
        _ = (φ ^ 2) v := by rw [← hφv', pow_two, mul_apply_eq_comp]
        _ = u * v := hφ_pow2_v
    have hveq : (u - 1) * v = 0 := by linear_combination -h_quad + v * hu_sq - v * hchar2_E
    rcases mul_eq_zero.mp hveq with h1 | h2
    · exact hu_ne1 (sub_eq_zero.mp h1)
    · exact hv_ne0 h2
  -- Step 2: Verify that neither maximal proper divisor of `T^6 - 1` annihilates `u + v`.
  set α := u + v
  have h_f1 : aeval φ ((X + 1 : F[X]) * (X ^ 2 + X + 1 : F[X]) ^ 2) α ≠ 0 := by
    rw [map_add, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h_p2_sq_u, h_p2_sq_v, map_zero,
      add_zero, map_add, aeval_X, map_one, LinearMap.add_apply, one_apply_eq_self, hφ_u,
      show u + 1 + u = 1 by linear_combination u * hchar2_E]
    exact one_ne_zero
  have h_f2 : aeval φ ((X + 1 : F[X]) ^ 2 * (X ^ 2 + X + 1 : F[X])) α ≠ 0 := by
    rw [map_add, show aeval φ ((X + 1 : F[X]) ^ 2 * (X ^ 2 + X + 1)) u = 0 by
      rw [mul_comm, map_mul, mul_apply_eq_comp, h_p1_sq_u, map_zero], zero_add, map_mul,
      mul_apply_eq_comp]
    set w := aeval φ (X ^ 2 + X + 1 : F[X]) v
    have hw_ann : aeval φ (X ^ 2 + X + 1 : F[X]) w = 0 := by
      rw [← mul_apply_eq_comp, ← map_mul, ← pow_two]
      exact h_p2_sq_v
    intro h0
    rw [show (X + 1 : F[X]) ^ 2 = X ^ 2 + 1 by linear_combination X * h2F] at h0
    simp only [map_add, map_pow, map_one, aeval_X, LinearMap.add_apply, one_apply_eq_self]
      at h0 hw_ann
    have hφw : φ w = 0 := by linear_combination hw_ann - h0
    exact h_p2_v_ne0 (sq_eq_zero_iff.mp (by rwa [frobeniusLinearMap_apply, hcardF] at hφw))
  -- Step 3: Conclude `krylovAnnihilator φ α = (minpoly F φ)` via UFD factorization in `𝔽₂[T]`.
  rw [isNormalElement_iff_isCyclicVector, Module.End.isCyclicVector_def]
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  set I := φ.krylovAnnihilator α
  let g := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hmin_eq : minpoly F φ = (X + 1 : F[X]) ^ 2 * (X ^ 2 + X + 1) ^ 2 := by
    rw [minpoly_frobeniusLinearMap, hfin]
    linear_combination -(2 * X ^ 5 + 4 * X ^ 4 + 5 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1) * h2F
  have hg_dvd : g ∣ (X + 1 : F[X]) ^ 2 * (X ^ 2 + X + 1) ^ 2 := by
    rw [← hmin_eq]
    exact Ideal.mem_span_singleton.mp (hI ▸ φ.ker_aeval_le_krylovAnnihilator α
      (RingHom.mem_ker.mpr (minpoly.aeval F φ)))
  have hirr1 : Irreducible (X + 1 : F[X]) := by
    rw [show (X + 1 : F[X]) = X - C 1 by rw [map_one]; linear_combination h2F]
    exact irreducible_X_sub_C 1
  have hirr2 : Irreducible (X ^ 2 + X + 1 : F[X]) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [show (X ^ 2 + X + 1 : F[X]).natDegree = 2 by compute_degree!]; decide) fun x ↦ ?_
    rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide
  have hUFD : Associated g ((X + 1 : F[X]) ^ 2 * (X ^ 2 + X + 1) ^ 2) := by
    by_contra hnot
    obtain ⟨h, hh⟩ := hg_dvd
    have hnu : ¬ IsUnit h := fun hu ↦ hnot ⟨hu.unit, hh.symm⟩
    have hh0 : h ≠ 0 := right_ne_zero_of_mul (hh ▸ mul_ne_zero (pow_ne_zero 2 hirr1.ne_zero)
      (pow_ne_zero 2 hirr2.ne_zero))
    obtain ⟨P, hPh⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hh0 hnu
    have hPirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPh
    have hPdvd : P ∣ (X + 1 : F[X]) ^ 2 * (X ^ 2 + X + 1) ^ 2 :=
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPh).trans ⟨g, by rw [hh, mul_comm]⟩
    rcases hPirr.prime.dvd_or_dvd hPdvd with hP1 | hP2
    · obtain ⟨h', hh'⟩ : X + 1 ∣ h := (hPirr.associated_of_dvd hirr1
        (hPirr.prime.dvd_of_dvd_pow hP1)).symm.dvd.trans
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPh)
      have hmem : (X + 1 : F[X]) * (X ^ 2 + X + 1) ^ 2 ∈ I := by
        rw [hI, Ideal.mem_span_singleton]
        exact ⟨h', mul_left_cancel₀ hirr1.ne_zero (by linear_combination hh + g * hh')⟩
      exact h_f1 ((Module.End.mem_krylovAnnihilator_iff).mp hmem)
    · obtain ⟨h', hh'⟩ : X ^ 2 + X + 1 ∣ h := (hPirr.associated_of_dvd hirr2
        (hPirr.prime.dvd_of_dvd_pow hP2)).symm.dvd.trans
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPh)
      have hmem : (X + 1 : F[X]) ^ 2 * (X ^ 2 + X + 1) ∈ I := by
        rw [hI, Ideal.mem_span_singleton]
        exact ⟨h', mul_left_cancel₀ hirr2.ne_zero (by linear_combination hh + g * hh')⟩
      exact h_f2 ((Module.End.mem_krylovAnnihilator_iff).mp hmem)
  have hI_min : I = Ideal.span {minpoly F φ} := by
    rw [hI, hmin_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr hUFD
  have hfin_quot : Module.finrank F (F[X] ⧸ I) = Module.finrank F E := by
    rw [hI_min, finrank_quotient_span_eq_natDegree, minpoly_frobeniusLinearMap, hfin]
    simpa using natDegree_X_pow_sub_C (n := 6) (1 : F)
  exact Submodule.eq_top_of_finrank_eq ((φ.krylovQuotientEquiv α).finrank_eq.symm.trans hfin_quot)

private lemma not_isCompletelyNormalElement_add_of_galoisField_two_six
    {uM : IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 2} {v : GaloisField 2 6}
    (hu_pow4 : (uM : GaloisField 2 6) ^ 4 = uM)
    (hφ_pow2_v : (frobeniusLinearMap (ZMod 2) (GaloisField 2 6) ^ 2) v = uM * v) :
    ¬ IsCompletelyNormalElement (ZMod 2) ((uM : GaloisField 2 6) + v) := by
  classical
  let F := ZMod 2
  let E := GaloisField 2 6
  let M : IntermediateField F E := IntermediateField.frobeniusPow F E 2
  let _ := Fintype.ofFinite M
  have hfin : Module.finrank F E = 6 := GaloisField.finrank 2 (by decide)
  have hM_fin : Module.finrank F M = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hfin]; decide)
  have hME_fin : Module.finrank M E = 3 := by
    have hmul := Module.finrank_mul_finrank F M E
    rw [hM_fin, hfin] at hmul
    omega
  set u : E := (uM : E)
  set φ := frobeniusLinearMap F E
  set φM := frobeniusLinearMap M E
  have hφ_pow2_u : (φ ^ 2) u = u := by
    rw [frobeniusLinearMap_pow_apply, ZMod.card 2]
    norm_num
    exact hu_pow4
  have hφM_v : φM v = u * v := by
    rwa [frobeniusPow_two_apply_eq_sq_galoisField_two_six rfl]
  intro hc
  have hkill : aeval φM ((X - C 1 : M[X]) * (X - C uM)) (u + v) = 0 := by
    have h1 : aeval φM (X - C 1 : M[X]) u = 0 := by
      rw [map_sub, aeval_X, map_one, map_one, LinearMap.sub_apply, one_apply_eq_self,
        frobeniusPow_two_apply_eq_sq_galoisField_two_six rfl, hφ_pow2_u, sub_self]
    have h2 : aeval φM (X - C uM : M[X]) v = 0 := by
      rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, hφM_v, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self, Algebra.smul_def]
      exact sub_self (u * v)
    rw [map_add, show aeval φM ((X - C 1 : M[X]) * (X - C uM)) u = 0 by
      rw [mul_comm, map_mul, mul_apply_eq_comp, h1, map_zero],
      show aeval φM ((X - C 1 : M[X]) * (X - C uM)) v = 0 by
      rw [map_mul, mul_apply_eq_comp, h2, map_zero], add_zero]
  have hcyc : φM.IsCyclicVector (u + v) :=
    (isNormalElement_iff_isCyclicVector M).mp (hc.isNormalElement_intermediateField F M)
  have hglob : aeval φM ((X - C 1 : M[X]) * (X - C uM)) = 0 := by
    rw [hcyc.aeval_eq_zero_iff_krylovEval_eq_zero, Module.End.krylovEval_apply]
    exact hkill
  have hdvd := minpoly.dvd M φM hglob
  rw [minpoly_frobeniusLinearMap, hME_fin] at hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd
    (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero uM))
  rw [natDegree_mul (X_sub_C_ne_zero 1) (X_sub_C_ne_zero uM),
    natDegree_X_sub_C, natDegree_X_sub_C] at hdeg
  have hdeg3 : (X ^ 3 - 1 : M[X]).natDegree = 3 := by
    simpa using natDegree_X_pow_sub_C (n := 3) (1 : M)
  omega

/-- `GaloisField 2 4` admits a completely normal element over `ZMod 2`. -/
theorem exists_isCompletelyNormalElement_galoisField_two_four :
    ∃ α : GaloisField 2 4, IsCompletelyNormalElement (ZMod 2) α :=
  exists_isCompletelyNormalElement (ZMod 2) (GaloisField 2 4)

/-- Over `ZMod 2`, because $[\mathbb{F}_{16} : \mathbb{F}_2] = 2^2$, an element of
`GaloisField 2 4` is completely normal if and only if it is normal. -/
theorem isCompletelyNormalElement_iff_isNormalElement_galoisField_two_four
    (α : GaloisField 2 4) :
    IsCompletelyNormalElement (ZMod 2) α ↔ IsNormalElement (ZMod 2) α := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 4) = ringChar (ZMod 2) ^ 2 := by
    rw [GaloisField.finrank 2 (by decide), ZMod.ringChar_zmod_n]; norm_num
  exact isCompletelyNormalElement_iff_isNormalElement_of_finrank_eq_char_pow (ZMod 2) hfin α

/-- The element $1 \in \mathbb{F}_{16}$ is not completely normal over $\mathbb{F}_2$. -/
theorem not_isCompletelyNormalElement_one_galoisField_two_four :
    ¬ IsCompletelyNormalElement (ZMod 2) (1 : GaloisField 2 4) := by
  intro h
  have hdeg := (h.isNormalElement (ZMod 2)).natDegree_minpoly_eq (ZMod 2)
  rw [minpoly.one, GaloisField.finrank 2 (by decide)] at hdeg
  have h1 : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ZMod 2)
  omega

/-- In degree $6$, `GaloisField 2 6` admits an element that is normal over `ZMod 2` yet fails to
be completely normal (specifically, it is not normal over $\mathbb{F}_4$). -/
theorem exists_isNormalElement_not_isCompletelyNormalElement_galoisField_two_six :
    ∃ α : GaloisField 2 6,
      IsNormalElement (ZMod 2) α ∧ ¬ IsCompletelyNormalElement (ZMod 2) α := by
  obtain ⟨uM, v, hu_pow4, hu_sq, hu_ne1, hv_ne0, hφ_pow2_v⟩ :=
    exists_quadratic_frobenius_eigenvector_galoisField_two_six
  exact ⟨(uM : GaloisField 2 6) + v,
    isNormalElement_add_of_galoisField_two_six hu_pow4 hu_sq hu_ne1 hv_ne0 hφ_pow2_v,
    not_isCompletelyNormalElement_add_of_galoisField_two_six hu_pow4 hφ_pow2_v⟩

end Examples

end FiniteField
