/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Multiarrangement

import TauCeti.Algebra.MvPolynomial.Division

/-!
# Two-Dimensional Central Multiarrangements: Balancedness and Freeness

Develops the foundational theory of central multiarrangements `(A, k)` in a `2`-dimensional vector
space `V` over a field `K`:
- **Balancedness and multiplicity congruence**: `IsBalancedMulti`, invariance under linear
  equivalences (`isBalancedMulti_mapCentral_iff`), minimum arrangement cardinality
  `three_le_card_of_isBalancedMulti_nonempty`, and pointwise multiplicity congruence for
  `logDerMultiSubmodule` and `multiExponents`.
- **Ziegler's `2`-dimensional freeness theorem**: `exists_saitoBasis_update_succ_fin_two`,
  `isFreeMultiCoord_fin_two`, and `isFreeMultiCentral_of_finrank_eq_two`, proving that every
  central `2`-multiarrangement over an arbitrary field `K` is free and that incrementing a single
  multiplicity increases exactly one homogeneous basis degree by `1`.

## Main declarations

* `IsBalancedMulti`, `isBalancedMulti_iff`, `isBalancedMulti_iff_rat`,
  `isBalancedMulti_mapCentral_iff`, `three_le_card_of_isBalancedMulti_nonempty`.
* `logDerMultiSubmodule_congr`, `coordMultiExponents_congr`, `multiExponents_congr`,
  `exists_pair_of_multiExponents_finrank_two`.
* `exists_saitoBasis_update_succ_fin_two`, `isFreeMultiCoord_fin_two`,
  `isFreeMultiCentral_of_finrank_eq_two`.
* `normalize_line_to_zero`, `linearPoly_eq_C_mul_X_zero_of_hyperplane_eq`,
  `pow_dvd_deriv_linearPoly_iff_X_zero`, `det_saitoMatrix_fin_two`.

## References

* Shota Maehara, *On an exponent-preserving duality for Coxeter multiarrangements of type
  $B_2$*, arXiv:2610.36547 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X pderiv)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep)

section BalancedAndCongr
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A central multiarrangement `(A, k)` is *balanced* if `k H < |k| / 2` for every `H ∈ A`,
expressed in natural-number arithmetic as `2 * k H < ∑ J ∈ A, k J`. -/
def IsBalancedMulti (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) : Prop :=
  ∀ H ∈ A, 2 * k H < ∑ J ∈ A, k J

lemma isBalancedMulti_def (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsBalancedMulti A k ↔ ∀ H ∈ A, 2 * k H < ∑ J ∈ A, k J := Iff.rfl

@[simp, grind =] theorem isBalancedMulti_iff {A : Finset (ℙ K (Dual K V))}
    {k : ℙ K (Dual K V) → ℕ} :
    IsBalancedMulti A k ↔ ∀ H ∈ A, 2 * k H < ∑ J ∈ A, k J := Iff.rfl

/-- Characterization of `IsBalancedMulti A k` via rational division `(k H : ℚ) < |k| / 2`. -/
theorem isBalancedMulti_iff_rat {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ} :
    IsBalancedMulti A k ↔ ∀ H ∈ A, (k H : ℚ) < (∑ J ∈ A, k J : ℚ) / 2 := by
  rw [isBalancedMulti_iff]
  refine forall₂_congr fun H _ ↦ ?_
  have hcast : (2 * k H : ℚ) < (∑ J ∈ A, k J : ℚ) ↔ 2 * k H < ∑ J ∈ A, k J := by
    exact_mod_cast Iff.rfl
  rw [← hcast]
  constructor <;> intro h <;> linarith

/-- Linear equivalences preserve `IsBalancedMulti`. -/
theorem isBalancedMulti_mapCentral_iff [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W)
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsBalancedMulti (mapCentral e A) (k ∘ mapDual e.symm) ↔ IsBalancedMulti A k := by
  classical
  have hsum : ∑ H' ∈ mapCentral e A, (k ∘ mapDual e.symm) H' = ∑ J ∈ A, k J := by
    rw [mapCentral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    change k (mapDual e.symm (mapDual e J)) = k J
    rw [← mapDual_symm, Equiv.symm_apply_apply]
  simp only [isBalancedMulti_iff, hsum, mem_mapCentral_iff]
  refine ⟨fun h H hH ↦ ?_, fun h H' hH' ↦ h _ hH'⟩
  simpa [← mapDual_symm] using h (mapDual e H) (by simpa [← mapDual_symm] using hH)

/-- Any nonempty balanced central multiarrangement contains at least `3` hyperplanes. -/
theorem three_le_card_of_isBalancedMulti_nonempty {A : Finset (ℙ K (Dual K V))}
    (hne : A.Nonempty) {k : ℙ K (Dual K V) → ℕ} (hbal : IsBalancedMulti A k) :
    3 ≤ A.card := by
  classical
  by_contra hlt
  have hle : A.card ≤ 2 := by omega
  rcases eq_or_lt_of_le hle with h2 | h1
  · obtain ⟨H₀, H₁, hne12, rfl⟩ := Finset.card_eq_two.mp h2
    have h0 := hbal H₀ (Finset.mem_insert_self H₀ {H₁})
    have h1 := hbal H₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self H₁))
    rw [Finset.sum_insert (Finset.notMem_singleton.mpr hne12), Finset.sum_singleton] at h0 h1
    omega
  · have hcard0 : A.card ≠ 0 := Finset.card_pos.mpr hne |>.ne'
    obtain ⟨H₀, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
    have h0 := hbal H₀ (Finset.mem_singleton_self H₀)
    rw [Finset.sum_singleton] at h0
    omega

/-- Pointwise equal multiplicities on `A` yield identical logarithmic derivation submodules. -/
theorem logDerMultiSubmodule_congr {σ : Type*} [Fintype σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} {k₁ k₂ : ℙ K (Dual K (σ → K)) → ℕ}
    (hk : ∀ H ∈ A, k₁ H = k₂ H) :
    logDerMultiSubmodule A k₁ = logDerMultiSubmodule A k₂ := by
  ext θ
  simp only [mem_logDerMultiSubmodule_iff]
  exact forall₂_congr fun H hH ↦ by rw [hk H hH]

/-- Pointwise equal multiplicities on `A` yield identical coordinate multi-exponents. -/
theorem coordMultiExponents_congr {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} {k₁ k₂ : ℙ K (Dual K (σ → K)) → ℕ}
    (hk : ∀ H ∈ A, k₁ H = k₂ H) :
    coordMultiExponents A k₁ = coordMultiExponents A k₂ := by
  have hQ : multiDefiningPoly A k₁ = multiDefiningPoly A k₂ := by
    simp only [multiDefiningPoly_def]
    exact Finset.prod_congr rfl fun H hH ↦ by rw [hk H hH]
  have hfree : IsFreeMultiCoord A k₁ ↔ IsFreeMultiCoord A k₂ := by
    simp only [isFreeMultiCoord_def, logDerMultiSubmodule_congr hk, hQ]
  by_cases h1 : IsFreeMultiCoord A k₁
  · obtain ⟨θ, d, hθd, hdet⟩ := (isFreeMultiCoord_def A k₁).mp h1
    rw [coordMultiExponents_eq_of_saito hθd hdet,
      coordMultiExponents_eq_of_saito (fun j ↦ ⟨(logDerMultiSubmodule_congr hk) ▸ (hθd j).1,
        (hθd j).2⟩) (hQ ▸ hdet)]
  · rw [coordMultiExponents_of_not_isFreeMultiCoord h1,
      coordMultiExponents_of_not_isFreeMultiCoord (mt hfree.mpr h1)]

/-- Pointwise equal multiplicities on `A` yield identical multi-exponents. -/
theorem multiExponents_congr [Module.Finite K V]
    {A : Finset (ℙ K (Dual K V))} {k₁ k₂ : ℙ K (Dual K V) → ℕ}
    (hk : ∀ H ∈ A, k₁ H = k₂ H) :
    multiExponents A k₁ = multiExponents A k₂ := by
  let e := (Module.finBasis K V).equivFun
  rw [multiExponents_eq_coordMultiExponents e, multiExponents_eq_coordMultiExponents e]
  refine coordMultiExponents_congr fun H' hH' ↦ ?_
  obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
  simp [← mapDual_symm, hk H hH]

/-- Any free `2`-multiarrangement has multi-exponents `{d₁, d₂}` with `d₁ ≤ d₂` and
`d₁ + d₂ = ∑ H ∈ A, k H`. -/
theorem exists_pair_of_multiExponents_finrank_two [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    (hfree : IsFreeMultiCentral A k) :
    ∃ d₁ d₂ : ℕ, d₁ ≤ d₂ ∧ multiExponents A k = {d₁, d₂} ∧ d₁ + d₂ = ∑ H ∈ A, k H := by
  have hcard : (multiExponents A k).card = 2 := hfree.card_multiExponents.trans hdim
  have hsum : (multiExponents A k).sum = ∑ H ∈ A, k H := hfree.sum_multiExponents
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
  rcases le_total a b with h | h
  · refine ⟨a, b, h, hab, ?_⟩
    simpa [hab] using hsum
  · refine ⟨b, a, h, hab.trans (Multiset.pair_comm a b), ?_⟩
    simpa [hab, add_comm] using hsum

end BalancedAndCongr

section DimensionTwoFreeness
variable {K V : Type*} [Field K]

/-- Any line `H₀` in `ℙ K (Dual K (Fin 2 → K))` is mapped by a linear equivalence to
`ker (LinearMap.proj 0)`. -/
lemma normalize_line_to_zero (H₀ : ℙ K (Dual K (Fin 2 → K))) :
    ∃ e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      hyperplane (mapDual e H₀) = LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero H₀.rep_ne_zero
  let e₁ := shearToCoordEquiv H₀.rep i₀ hi₀
  let e₂ : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := LinearEquiv.funCongrLeft K K (Equiv.swap i₀ 0)
  refine ⟨e₁.trans e₂, ?_⟩
  ext w
  rw [mapDual_trans, Equiv.trans_apply, hyperplane_mapDual, hyperplane_mapDual,
    Submodule.mem_map_equiv, Submodule.mem_map_equiv, mem_hyperplane_iff_rep,
    LinearMap.mem_ker, LinearMap.proj_apply]
  have hd := LinearMap.congr_fun (shearToCoordEquiv_dual H₀.rep i₀ hi₀) (e₂.symm w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply] at hd
  rw [show H₀.rep (e₁.symm (e₂.symm w)) = (e₂.symm w) i₀ from hd]
  simp [e₂]

private lemma exists_coeff_dvd_pow_succ_of_isHomogeneous_of_pow_dvd
    {P : MvPolynomial (Fin 2) K} {d r : ℕ}
    (hP : P.IsHomogeneous d) (hdvd : (X 0 : MvPolynomial (Fin 2) K) ^ r ∣ P) :
    (d < r ∧ (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ P) ∨
      (r ≤ d ∧ ∃ c : K, (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣
        P - C c * (X 0 : MvPolynomial (Fin 2) K) ^ r *
          (X 1 : MvPolynomial (Fin 2) K) ^ (d - r)) := by
  have hsupp : ∀ μ ∈ P.support, r ≤ μ 0 ∧ μ 0 + μ 1 = d := fun μ hμ ↦ by
    have h01 := hP (MvPolynomial.mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at h01
    exact ⟨MvPolynomial.X_pow_dvd_iff.mp hdvd μ hμ, by simpa using h01⟩
  by_cases hdr : d < r
  · refine Or.inl ⟨hdr, MvPolynomial.X_pow_dvd_iff.mpr fun μ hμ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hsupp μ hμ
    omega
  · have hrd : r ≤ d := by omega
    refine Or.inr ⟨hrd, P.coeff (Finsupp.single 0 r + Finsupp.single 1 (d - r)), ?_⟩
    set μ₀ : Fin 2 →₀ ℕ := Finsupp.single 0 r + Finsupp.single 1 (d - r)
    set Q : MvPolynomial (Fin 2) K :=
      P - C (P.coeff μ₀) * (X 0 : MvPolynomial (Fin 2) K) ^ r *
        (X 1 : MvPolynomial (Fin 2) K) ^ (d - r)
    have hmon : C (P.coeff μ₀) * (X 0 : MvPolynomial (Fin 2) K) ^ r *
        (X 1 : MvPolynomial (Fin 2) K) ^ (d - r) = MvPolynomial.monomial μ₀ (P.coeff μ₀) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [MvPolynomial.X_pow_dvd_iff]
    intro μ hμ
    have hμ_ne : μ ≠ μ₀ := fun heq ↦ by
      rw [heq, MvPolynomial.mem_support_iff] at hμ
      dsimp only [Q] at hμ
      rw [hmon] at hμ
      exact hμ (by simp)
    have hμ_supp : μ ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hμ ⊢
      dsimp only [Q] at hμ
      rw [hmon] at hμ
      simpa [hμ_ne] using hμ
    obtain ⟨hr1, hr2⟩ := hsupp μ hμ_supp
    by_contra hlt
    have hμ0 : μ 0 = r := by omega
    have hμ1 : μ 1 = d - r := by omega
    apply hμ_ne
    ext j
    fin_cases j
    · simp [μ₀, hμ0]
    · simp [μ₀, hμ1]

/-- If `H.hyperplane = ker (LinearMap.proj 0)` in `Fin 2 → K`, then `linearPoly H.rep = C c * X 0`
for some `c : Kˣ`. -/
lemma linearPoly_eq_C_mul_X_zero_of_hyperplane_eq
    {H : ℙ K (Dual K (Fin 2 → K))}
    (hH : hyperplane H = LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2))) :
    ∃ c : Kˣ, linearPoly H.rep = C (c : K) * X 0 := by
  have hne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this
  have hmk : Projectivization.mk K H.rep H.rep_ne_zero =
      Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) hne := by
    apply hyperplane_injective
    simpa [hyperplane_mk, H.mk_rep] using hH
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ H.rep_ne_zero hne).mp hmk
  refine ⟨c, ?_⟩
  rw [← hc, Units.smul_def, linearPoly_smul, linearPoly_proj]

/-- If `H.hyperplane = ker (LinearMap.proj 0)`, divisibility by `linearPoly H.rep ^ r` in
`θ (linearPoly H.rep)` reduces to divisibility by `X 0 ^ r` in `θ (X 0)`. -/
lemma pow_dvd_deriv_linearPoly_iff_X_zero {H : ℙ K (Dual K (Fin 2 → K))}
    (hH : hyperplane H = LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2))) (r : ℕ)
    (θ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    linearPoly H.rep ^ r ∣ θ (linearPoly H.rep) ↔ (X 0 : MvPolynomial (Fin 2) K) ^ r ∣ θ (X 0) := by
  have hne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this
  have hmk : Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) hne = H := by
    apply hyperplane_injective
    simpa [hyperplane_mk] using hH.symm
  simpa [linearPoly_proj] using (dvd_deriv_linearPoly_pow_iff_of_mk_eq hne hmk r θ).symm

/-- Determinant of the `2 × 2` Saito matrix `saitoMatrix ![θ₀, θ₁]`. -/
lemma det_saitoMatrix_fin_two
    (θ₀ θ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    (saitoMatrix ![θ₀, θ₁]).det = θ₀ (X 0) * θ₁ (X 1) - θ₁ (X 0) * θ₀ (X 1) := by
  rw [Matrix.det_fin_two]
  simp [saitoMatrix_apply]

/-- **Ziegler's rank-`2` Saito basis step**: incrementing the multiplicity of a single hyperplane
`H ∈ A` by `1` in `Fin 2 → K` produces a homogeneous Saito basis whose degree pair increases by `1`
in exactly one coordinate. -/
theorem exists_saitoBasis_update_succ_fin_two
    [DecidableEq (ℙ K (Dual K (Fin 2 → K)))]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {H : ℙ K (Dual K (Fin 2 → K))} (hH : H ∈ A)
    {θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)} {d : Fin 2 → ℕ}
    (hθd : ∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k)) :
    ∃ (θ' : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      (d' : Fin 2 → ℕ),
      (∀ j, θ' j ∈ logDerMultiSubmodule A (Function.update k H (k H + 1)) ∧
        IsHomogeneousDeriv (θ' j) (d' j)) ∧
      Associated (saitoMatrix θ').det (multiDefiningPoly A (Function.update k H (k H + 1))) ∧
      ((d' 0 = d 0 + 1 ∧ d' 1 = d 1) ∨ (d' 0 = d 0 ∧ d' 1 = d 1 + 1)) := by
  obtain ⟨e, he⟩ := normalize_line_to_zero (K := K) H
  set B := mapCentral e A
  set m : ℙ K (Dual K (Fin 2 → K)) → ℕ := k ∘ mapDual e.symm
  set H₀ := mapDual e H
  set r := m H₀
  set m' : ℙ K (Dual K (Fin 2 → K)) → ℕ := Function.update m H₀ (r + 1)
  have hH₀ : H₀ ∈ B := (mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩
  have hm_upd : m' = Function.update k H (k H + 1) ∘ mapDual e.symm := by
    ext J
    by_cases hJ : J = H₀
    · subst hJ
      have hJH : mapDual e.symm H₀ = H := by simp [H₀, ← mapDual_symm]
      simp [m', r, m, hJH]
    · have hJH : mapDual e.symm J ≠ H := fun h ↦ hJ (by
        simpa [H₀, ← mapDual_symm] using congrArg (mapDual e) h)
      simp [m', m, hJ, hJH]
  have hAB : mapCentral e.symm B = A := mapCentral_symm_mapCentral e A
  have hk_upd : m' ∘ mapDual e.symm.symm = Function.update k H (k H + 1) := by
    rw [hm_upd]; ext J; simp [← mapDual_symm]
  let η : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    fun j ↦ transportDeriv e (θ j)
  have hηd : ∀ j, η j ∈ logDerMultiSubmodule B m ∧ IsHomogeneousDeriv (η j) (d j) := fun j ↦
    ⟨(mem_logDerMultiSubmodule_transportDeriv_iff_mapCentral e).mpr (hθd j).1,
      (isHomogeneousDeriv_transportDeriv e).mpr (hθd j).2⟩
  have hdetB : Associated (saitoMatrix η).det (multiDefiningPoly B m) :=
    ((associated_det_saitoMatrix_transportDeriv e θ).trans
      (hdet.map (coordAlgEquiv e).toMonoidHom)).trans
      (associated_multiDefiningPoly_mapCentral e A k)
  have hdiv_r : ∀ j : Fin 2, (X 0 : MvPolynomial (Fin 2) K) ^ r ∣ η j (X 0) := fun j ↦ by
    rw [← pow_dvd_deriv_linearPoly_iff_X_zero he r (η j)]
    exact (mem_logDerMultiSubmodule_iff.mp (hηd j).1) H₀ hH₀
  have step_pair :
      ∀ (ζ₀ ζ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
        (e₀ e₁ : ℕ),
        (ζ₀ ∈ logDerMultiSubmodule B m' ∧ IsHomogeneousDeriv ζ₀ e₀) →
        (ζ₁ ∈ logDerMultiSubmodule B m' ∧ IsHomogeneousDeriv ζ₁ e₁) →
        Associated (saitoMatrix ![ζ₀, ζ₁]).det (X 0 * (saitoMatrix η).det) →
        ((e₀ = d 0 + 1 ∧ e₁ = d 1) ∨ (e₀ = d 0 ∧ e₁ = d 1 + 1)) →
        ∃ (θ' : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
          (d' : Fin 2 → ℕ),
          (∀ j, θ' j ∈ logDerMultiSubmodule A (Function.update k H (k H + 1)) ∧
            IsHomogeneousDeriv (θ' j) (d' j)) ∧
          Associated (saitoMatrix θ').det (multiDefiningPoly A (Function.update k H (k H + 1))) ∧
          ((d' 0 = d 0 + 1 ∧ d' 1 = d 1) ∨ (d' 0 = d 0 ∧ d' 1 = d 1 + 1)) := by
    intro ζ₀ ζ₁ e₀ e₁ h0 h1 hdet_ζ hdeg
    have hQ : Associated (X 0 * multiDefiningPoly B m) (multiDefiningPoly B m') := by
      rw [multiDefiningPoly_def, multiDefiningPoly_def, ← Finset.mul_prod_erase B _ hH₀,
        ← Finset.mul_prod_erase B _ hH₀]
      have hm'0 : m' H₀ = r + 1 := by simp [m']
      rw [hm'0]
      obtain ⟨u, hu⟩ := linearPoly_eq_C_mul_X_zero_of_hyperplane_eq he
      have hhead : Associated (X 0 * linearPoly H₀.rep ^ r) (linearPoly H₀.rep ^ (r + 1)) := by
        rw [pow_succ, hu, mul_comm (X 0)]
        have hunit : Associated (X 0 : MvPolynomial (Fin 2) K) (C (u : K) * X 0) :=
          ⟨Units.map (C : K →+* MvPolynomial (Fin 2) K).toMonoidHom u, by simp [mul_comm]⟩
        exact hunit.mul_left _
      have htail : ∏ H' ∈ B.erase H₀, linearPoly H'.rep ^ m H' =
          ∏ H' ∈ B.erase H₀, linearPoly H'.rep ^ m' H' :=
        Finset.prod_congr rfl fun H' hH' ↦ by
          simp [m', Finset.ne_of_mem_erase hH']
      rw [← mul_assoc, htail]
      exact hhead.mul_right _
    have hdetB' : Associated (saitoMatrix ![ζ₀, ζ₁]).det (multiDefiningPoly B m') :=
      hdet_ζ.trans ((hdetB.mul_left (X 0)).trans hQ)
    have hζd : ∀ j : Fin 2,
        (![ζ₀, ζ₁] j) ∈ logDerMultiSubmodule B m' ∧
          IsHomogeneousDeriv (![ζ₀, ζ₁] j) (![e₀, e₁] j) := fun j ↦ by
      fin_cases j <;> assumption
    refine ⟨fun j ↦ transportDeriv e.symm (![ζ₀, ζ₁] j), ![e₀, e₁], fun j ↦ ?_, ?_, hdeg⟩
    · refine ⟨?_, (isHomogeneousDeriv_transportDeriv e.symm).mpr (hζd j).2⟩
      have ht := (mem_logDerMultiSubmodule_transportDeriv_iff_mapCentral e.symm
        (θ := ![ζ₀, ζ₁] j) (A := B) (k := m')).mpr (hζd j).1
      rwa [hAB, hk_upd] at ht
    · have hdet_tr := ((associated_det_saitoMatrix_transportDeriv e.symm ![ζ₀, ζ₁]).trans
        (hdetB'.map (coordAlgEquiv e.symm).toMonoidHom)).trans
        (associated_multiDefiningPoly_mapCentral e.symm B m')
      rwa [hAB, hk_upd] at hdet_tr
  have x0_smul_mem : ∀ j : Fin 2, (X 0 : MvPolynomial (Fin 2) K) • η j ∈
      logDerMultiSubmodule B m' := fun j ↦ by
    rw [mem_logDerMultiSubmodule_iff]
    intro H' hH'
    by_cases hH'0 : H' = H₀
    · subst hH'0
      rw [show m' H₀ = r + 1 by simp [m'], pow_dvd_deriv_linearPoly_iff_X_zero he (r + 1),
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, pow_succ']
      exact mul_dvd_mul_left (X 0) (hdiv_r j)
    · have hm_eq : m' H' = m H' := by simp [m', hH'0]
      rw [hm_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_right ((mem_logDerMultiSubmodule_iff.mp (hηd j).1) H' hH') (X 0)
  have mem_of_dvd_succ : ∀ (ζ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)),
      ζ ∈ logDerMultiSubmodule B m →
      (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ ζ (X 0) →
      ζ ∈ logDerMultiSubmodule B m' := by
    intro ζ hζm hζx
    rw [mem_logDerMultiSubmodule_iff]
    intro H' hH'
    by_cases hH'0 : H' = H₀
    · subst hH'0
      rw [show m' H₀ = r + 1 by simp [m'], pow_dvd_deriv_linearPoly_iff_X_zero he (r + 1) ζ]
      exact hζx
    · have hm_eq : m' H' = m H' := by simp [m', hH'0]
      rw [hm_eq]
      exact (mem_logDerMultiSubmodule_iff.mp hζm) H' hH'
  rcases exists_coeff_dvd_pow_succ_of_isHomogeneous_of_pow_dvd
      ((isHomogeneousDeriv_iff.mp (hηd 0).2) 0) (hdiv_r 0) with ⟨_, h0_dvd⟩ | ⟨hr0, c₀, hc₀⟩
  · exact step_pair (η 0) ((X 0 : MvPolynomial (Fin 2) K) • η 1) (d 0) (d 1 + 1)
      ⟨mem_of_dvd_succ (η 0) (hηd 0).1 h0_dvd, (hηd 0).2⟩
      ⟨x0_smul_mem 1, by simpa [add_comm] using
        isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hηd 1).2⟩
      (by
        rw [det_saitoMatrix_fin_two]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hdet_eq : η 0 (X 0) * (X 0 * η 1 (X 1)) - X 0 * η 1 (X 0) * η 0 (X 1) =
            X 0 * (saitoMatrix η).det := by
          rw [Matrix.det_fin_two]; simp only [saitoMatrix_apply]; ring
        rw [hdet_eq])
      (Or.inr ⟨rfl, rfl⟩)
  · by_cases hc₀_zero : c₀ = 0
    · have h0_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ η 0 (X 0) := by
        simpa [hc₀_zero] using hc₀
      exact step_pair (η 0) ((X 0 : MvPolynomial (Fin 2) K) • η 1) (d 0) (d 1 + 1)
        ⟨mem_of_dvd_succ (η 0) (hηd 0).1 h0_dvd, (hηd 0).2⟩
        ⟨x0_smul_mem 1, by simpa [add_comm] using
          isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hηd 1).2⟩
        (by
          rw [det_saitoMatrix_fin_two]
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          have hdet_eq : η 0 (X 0) * (X 0 * η 1 (X 1)) - X 0 * η 1 (X 0) * η 0 (X 1) =
              X 0 * (saitoMatrix η).det := by
            rw [Matrix.det_fin_two]; simp only [saitoMatrix_apply]; ring
          rw [hdet_eq])
        (Or.inr ⟨rfl, rfl⟩)
    · rcases exists_coeff_dvd_pow_succ_of_isHomogeneous_of_pow_dvd
          ((isHomogeneousDeriv_iff.mp (hηd 1).2) 0) (hdiv_r 1) with ⟨_, h1_dvd⟩ | ⟨hr1, c₁, hc₁⟩
      · exact step_pair ((X 0 : MvPolynomial (Fin 2) K) • η 0) (η 1) (d 0 + 1) (d 1)
          ⟨x0_smul_mem 0, by simpa [add_comm] using
            isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hηd 0).2⟩
          ⟨mem_of_dvd_succ (η 1) (hηd 1).1 h1_dvd, (hηd 1).2⟩
          (by
            rw [det_saitoMatrix_fin_two]
            simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            have hdet_eq : X 0 * η 0 (X 0) * η 1 (X 1) - η 1 (X 0) * (X 0 * η 0 (X 1)) =
                X 0 * (saitoMatrix η).det := by
              rw [Matrix.det_fin_two]; simp only [saitoMatrix_apply]; ring
            rw [hdet_eq])
          (Or.inl ⟨rfl, rfl⟩)
      · by_cases hc₁_zero : c₁ = 0
        · have h1_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ η 1 (X 0) := by
            simpa [hc₁_zero] using hc₁
          exact step_pair ((X 0 : MvPolynomial (Fin 2) K) • η 0) (η 1) (d 0 + 1) (d 1)
            ⟨x0_smul_mem 0, by simpa [add_comm] using
              isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hηd 0).2⟩
            ⟨mem_of_dvd_succ (η 1) (hηd 1).1 h1_dvd, (hηd 1).2⟩
            (by
              rw [det_saitoMatrix_fin_two]
              simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
              have hdet_eq : X 0 * η 0 (X 0) * η 1 (X 1) - η 1 (X 0) * (X 0 * η 0 (X 1)) =
                  X 0 * (saitoMatrix η).det := by
                rw [Matrix.det_fin_two]; simp only [saitoMatrix_apply]; ring
              rw [hdet_eq])
            (Or.inl ⟨rfl, rfl⟩)
        · rcases le_total (d 0) (d 1) with hd01 | hd10
          · let f : MvPolynomial (Fin 2) K := C (c₁ * c₀⁻¹) * X 1 ^ (d 1 - d 0)
            let ζ₁ := η 1 - f • η 0
            have hf_hom : f.IsHomogeneous (d 1 - d 0) := by
              simpa only [one_mul] using
                ((MvPolynomial.isHomogeneous_X K 1).pow (d 1 - d 0)).C_mul (c₁ * c₀⁻¹)
            have hζ₁_hom : IsHomogeneousDeriv ζ₁ (d 1) := by
              have hfsm := isHomogeneousDeriv_smul hf_hom (hηd 0).2
              rw [show d 1 - d 0 + d 0 = d 1 by omega] at hfsm
              rw [isHomogeneousDeriv_iff]
              intro i
              simpa [ζ₁, sub_eq_add_neg] using
                (isHomogeneousDeriv_iff.mp (hηd 1).2 i).add (isHomogeneousDeriv_iff.mp hfsm i).neg
            have hζ₁_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ ζ₁ (X 0) := by
              have hpow : X 1 ^ (d 1 - d 0) * X 1 ^ (d 0 - r) =
                  (X 1 : MvPolynomial (Fin 2) K) ^ (d 1 - r) := by
                rw [← pow_add, show d 1 - d 0 + (d 0 - r) = d 1 - r by omega]
              have hpoly : ζ₁ (X 0) =
                  (η 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) -
                    f * (η 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) := by
                simp only [ζ₁, f, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                calc η 1 (X 0) - C (c₁ * c₀⁻¹) * X 1 ^ (d 1 - d 0) * η 0 (X 0)
                    = (η 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) -
                        C (c₁ * c₀⁻¹) * X 1 ^ (d 1 - d 0) *
                          (η 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) +
                        C c₁ * X 0 ^ r * X 1 ^ (d 1 - r) -
                        C (c₁ * c₀⁻¹ * c₀) * X 0 ^ r *
                          (X 1 ^ (d 1 - d 0) * X 1 ^ (d 0 - r)) := by
                      rw [map_mul (C : K →+* MvPolynomial (Fin 2) K) (c₁ * c₀⁻¹) c₀]
                      ring
                  _ = (η 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) -
                        C (c₁ * c₀⁻¹) * X 1 ^ (d 1 - d 0) *
                          (η 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) := by
                      rw [inv_mul_cancel_right₀ hc₀_zero, hpow, add_sub_cancel_right]
              rw [hpoly]
              exact dvd_sub hc₁ (dvd_mul_of_dvd_right hc₀ f)
            exact step_pair ((X 0 : MvPolynomial (Fin 2) K) • η 0) ζ₁ (d 0 + 1) (d 1)
              ⟨x0_smul_mem 0, by simpa [add_comm] using
                isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hηd 0).2⟩
              ⟨mem_of_dvd_succ ζ₁ ((logDerMultiSubmodule B m).sub_mem (hηd 1).1
                ((logDerMultiSubmodule B m).smul_mem f (hηd 0).1)) hζ₁_dvd, hζ₁_hom⟩
              (by
                rw [det_saitoMatrix_fin_two]
                simp only [ζ₁, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
                  smul_eq_mul]
                have hdet_eq : X 0 * η 0 (X 0) * (η 1 (X 1) - f * η 0 (X 1)) -
                    (η 1 (X 0) - f * η 0 (X 0)) * (X 0 * η 0 (X 1)) =
                    X 0 * (saitoMatrix η).det := by
                  rw [Matrix.det_fin_two]; simp only [saitoMatrix_apply]; ring
                rw [hdet_eq])
              (Or.inl ⟨rfl, rfl⟩)
          · let f : MvPolynomial (Fin 2) K := C (c₀ * c₁⁻¹) * X 1 ^ (d 0 - d 1)
            let ζ₀ := η 0 - f • η 1
            have hf_hom : f.IsHomogeneous (d 0 - d 1) := by
              simpa only [one_mul] using
                ((MvPolynomial.isHomogeneous_X K 1).pow (d 0 - d 1)).C_mul (c₀ * c₁⁻¹)
            have hζ₀_hom : IsHomogeneousDeriv ζ₀ (d 0) := by
              have hfsm := isHomogeneousDeriv_smul hf_hom (hηd 1).2
              rw [show d 0 - d 1 + d 1 = d 0 by omega] at hfsm
              rw [isHomogeneousDeriv_iff]
              intro i
              simpa [ζ₀, sub_eq_add_neg] using
                (isHomogeneousDeriv_iff.mp (hηd 0).2 i).add (isHomogeneousDeriv_iff.mp hfsm i).neg
            have hζ₀_dvd : (X 0 : MvPolynomial (Fin 2) K) ^ (r + 1) ∣ ζ₀ (X 0) := by
              have hpow : X 1 ^ (d 0 - d 1) * X 1 ^ (d 1 - r) =
                  (X 1 : MvPolynomial (Fin 2) K) ^ (d 0 - r) := by
                rw [← pow_add, show d 0 - d 1 + (d 1 - r) = d 0 - r by omega]
              have hpoly : ζ₀ (X 0) =
                  (η 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) -
                    f * (η 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) := by
                simp only [ζ₀, f, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul]
                calc η 0 (X 0) - C (c₀ * c₁⁻¹) * X 1 ^ (d 0 - d 1) * η 1 (X 0)
                    = (η 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) -
                        C (c₀ * c₁⁻¹) * X 1 ^ (d 0 - d 1) *
                          (η 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) +
                        C c₀ * X 0 ^ r * X 1 ^ (d 0 - r) -
                        C (c₀ * c₁⁻¹ * c₁) * X 0 ^ r *
                          (X 1 ^ (d 0 - d 1) * X 1 ^ (d 1 - r)) := by
                      rw [map_mul (C : K →+* MvPolynomial (Fin 2) K) (c₀ * c₁⁻¹) c₁]
                      ring
                  _ = (η 0 (X 0) - C c₀ * X 0 ^ r * X 1 ^ (d 0 - r)) -
                        C (c₀ * c₁⁻¹) * X 1 ^ (d 0 - d 1) *
                          (η 1 (X 0) - C c₁ * X 0 ^ r * X 1 ^ (d 1 - r)) := by
                      rw [inv_mul_cancel_right₀ hc₁_zero, hpow, add_sub_cancel_right]
              rw [hpoly]
              exact dvd_sub hc₀ (dvd_mul_of_dvd_right hc₁ f)
            exact step_pair ζ₀ ((X 0 : MvPolynomial (Fin 2) K) • η 1) (d 0) (d 1 + 1)
              ⟨mem_of_dvd_succ ζ₀ ((logDerMultiSubmodule B m).sub_mem (hηd 0).1
                ((logDerMultiSubmodule B m).smul_mem f (hηd 1).1)) hζ₀_dvd, hζ₀_hom⟩
              ⟨x0_smul_mem 1, by simpa [add_comm] using
                isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hηd 1).2⟩
              (by
                rw [det_saitoMatrix_fin_two]
                simp only [ζ₀, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
                  smul_eq_mul]
                have hdet_eq : (η 0 (X 0) - f * η 1 (X 0)) * (X 0 * η 1 (X 1)) -
                    X 0 * η 1 (X 0) * (η 0 (X 1) - f * η 1 (X 1)) =
                    X 0 * (saitoMatrix η).det := by
                  rw [Matrix.det_fin_two]; simp only [saitoMatrix_apply]; ring
                rw [hdet_eq])
              (Or.inr ⟨rfl, rfl⟩)

/-- **Ziegler's coordinate `2`-dimensional freeness theorem**: over an arbitrary field `K`, every
central multiarrangement on `Fin 2 → K` is free. -/
theorem isFreeMultiCoord_fin_two (A : Finset (ℙ K (Dual K (Fin 2 → K))))
    (k : ℙ K (Dual K (Fin 2 → K)) → ℕ) : IsFreeMultiCoord A k := by
  classical
  rw [isFreeMultiCoord_def]
  induction hN : ∑ H ∈ A, k H generalizing k with
  | zero =>
    have hk0 : ∀ H ∈ A, k H = 0 := fun H hH ↦
      Nat.eq_zero_of_le_zero (hN ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hH)
    refine ⟨fun j ↦ pderiv j, fun _ ↦ 0, fun j ↦ ⟨?_, isHomogeneousDeriv_pderiv j⟩, ?_⟩
    · rw [mem_logDerMultiSubmodule_iff]
      intro H hH
      simp [hk0 H hH]
    · have hQ : multiDefiningPoly A k = 1 := by
        rw [multiDefiningPoly_def]
        exact Finset.prod_eq_one fun H hH ↦ by simp [hk0 H hH]
      have hdet : (saitoMatrix fun j : Fin 2 ↦ pderiv (R := K) j).det = 1 := by
        rw [show saitoMatrix (fun j : Fin 2 ↦ pderiv (R := K) j) = 1 from Matrix.ext fun i j ↦ by
          simp [saitoMatrix_apply, MvPolynomial.pderiv_X, Matrix.one_apply, Pi.single_apply],
          Matrix.det_one]
      rw [hQ, hdet]
  | succ N ih =>
    have hex : ∃ H ∈ A, k H ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ H ∈ A, k H = 0 := Finset.sum_eq_zero hall
      omega
    obtain ⟨H, hHA, hkH⟩ := hex
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkH
    let k' : ℙ K (Dual K (Fin 2 → K)) → ℕ := Function.update k H m
    have hk_eq : k = Function.update k' H (k' H + 1) := by
      ext J
      by_cases hJH : J = H
      · subst hJH; simp [k', hm]
      · simp [k', hJH]
    have hsum' : ∑ J ∈ A, k' J = N := by
      have h1 := Finset.add_sum_erase A k hHA
      have h2 := Finset.add_sum_erase A k' hHA
      have heq : ∑ J ∈ A.erase H, k' J = ∑ J ∈ A.erase H, k J :=
        Finset.sum_congr rfl fun J hJ ↦ by simp [k', Finset.ne_of_mem_erase hJ]
      have hk'H : k' H = m := by simp [k']
      omega
    obtain ⟨θ, d, hθd, hdet⟩ := ih k' hsum'
    obtain ⟨θ', d', hθ'd, hdet', _⟩ :=
      exists_saitoBasis_update_succ_fin_two A k' hHA hθd hdet
    rw [hk_eq]
    exact ⟨θ', d', hθ'd, hdet'⟩

/-- **Ziegler's `2`-dimensional freeness theorem**: over an arbitrary field `K`, every central
multiarrangement in a `2`-dimensional vector space `V` is free. -/
theorem isFreeMultiCentral_of_finrank_eq_two [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral A k := by
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  rw [isFreeMultiCentral_iff_of_equiv e]
  exact isFreeMultiCoord_fin_two (mapCentral e A) (k ∘ mapDual e.symm)

end DimensionTwoFreeness

end HyperplaneArrangement
