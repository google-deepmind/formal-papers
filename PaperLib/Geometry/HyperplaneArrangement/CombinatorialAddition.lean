/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AdditiveFreeness

import PaperLib.Geometry.HyperplaneArrangement.FieldExtension
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Abe's Combinatorial One-Step Addition Theorem

Establishes the combinatorial one-step addition theorem underlying Abe's combinatorial invariance
of additive freeness: if `φ : Flat A ≃o Flat B` is an order isomorphism of intersection lattices
between central hyperplane arrangements `A` in `V₁` over `K₁` and `B` in `V₂` over `K₂`, `x : A`
is a hyperplane with corresponding hyperplane `y = flatOrderIsoHyperplaneEquiv φ x : B`, and the
three arrangements `A`, `A \ {x}`, and `B \ {y}` are free, then `B` is free
(`HyperplaneArrangement.isFreeCentral_of_flatOrderIso_of_isFreeCentral_erase`).

The proof proceeds by strong induction on `rank A`, combining:
1. Adapted-coordinate pivot sufficiency and necessity for Terao's addition step via the
   multiplicity quotient `q` of `(B \ {H₀}, B^{H₀})`, together with Euler-derivation basis
   replacement on essential arrangements;
2. Krull's height theorem in `MvPolynomial (Fin n) K`, yielding prime avoidance of `< n`
   homogeneous elements away from the homogeneous maximal ideal;
3. Arbitrary-field localization freeness and essentialized exponent invariance from
   `PaperLib.Geometry.HyperplaneArrangement.FieldExtension`.

## Source correspondence

- Abe, T. (2019), *Addition-deletion theorem for free hyperplane arrangements and combinatorics*,
  *Math. Ann.* 373(1–2), 581–595, Theorem 1.4.
- Abe, T. (2022), *Addition-deletion theorems for multiarrangements and hyperplane arrangements*,
  *J. Algebra* 610, 1–17.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep finrank_quotient_hyperplane)

section Helpers

open MvPolynomial (C X homogeneousComponent)

section PivotAndEuler
variable {K : Type*} [Field K]

private lemma exists_C_of_isHomogeneous_zero {σ : Type*} {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous 0) : ∃ c : K, p = C c :=
  ⟨p.coeff 0, by
    by_cases h : p = 0
    · simp [h]
    · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hp.totalDegree h)⟩

private lemma isHomogeneous_of_mul_eq {σ : Type*} {d m : ℕ} {p f q : MvPolynomial σ K}
    (hp : p.IsHomogeneous (d + m)) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (heq : p = f * q) :
    q.IsHomogeneous m := by
  have hc : p = f * homogeneousComponent m q := by
    rw [← (by simpa using MvPolynomial.homogeneousComponent_of_mem (m := d + m) hp :
      homogeneousComponent (d + m) p = p), heq]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]
    rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl fun r _ ↦
      MvPolynomial.homogeneousComponent_of_mem (m := d + m)
        (hf.mul (MvPolynomial.homogeneousComponent_isHomogeneous r q))]
    by_cases hlt : m < q.totalDegree + 1
    · rw [Finset.sum_eq_single m (fun _ _ hr ↦ by simp [Ne.symm hr])
        (fun hm ↦ absurd (Finset.mem_range.mpr hlt) hm)]
      simp
    · rw [MvPolynomial.homogeneousComponent_eq_zero m q (by omega), mul_zero]
      exact Finset.sum_eq_zero fun r hr ↦ by
        rw [Finset.mem_range] at hr
        simp [show m ≠ r by omega]
  rw [mul_left_cancel₀ hf0 (heq.symm.trans hc)]
  exact MvPolynomial.homogeneousComponent_isHomogeneous m q

private lemma eq_zero_of_mul_isHomogeneous_lt {σ : Type*} {d k : ℕ} {p q r : MvPolynomial σ K}
    (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous d) (hq0 : q ≠ 0) (hlt : k < d)
    (heq : p = q * r) : r = 0 := by_contra fun hr0 ↦ by
  have htd := congrArg MvPolynomial.totalDegree heq
  rw [hp.totalDegree (heq ▸ mul_ne_zero hq0 hr0),
    MvPolynomial.totalDegree_mul_of_isDomain hq0 hr0, hq.totalDegree hq0] at htd
  omega

private lemma homog_span_coeffs {σ : Type*} [Fintype σ] {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule A ∧ IsHomogeneousDeriv (θ j) (d j))
    (hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerSubmodule A)
    {η : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {k : ℕ}
    (hηA : η ∈ logDerSubmodule A) (hηk : IsHomogeneousDeriv η k) :
    ∃ p : σ → MvPolynomial σ K, ∑ j : σ, p j • θ j = η ∧ (∀ j, k < d j → p j = 0) ∧
      (∀ j, d j ≤ k → (p j).IsHomogeneous (k - d j)) := by
  classical
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp (hspan.symm ▸ hηA)
  have hcomp := congrArg (homogComponentDeriv k) hc
  rw [homogComponentDeriv_of_isHomogeneousDeriv hηk, homogComponentDeriv_sum] at hcomp
  refine ⟨fun j ↦ if d j ≤ k then homogeneousComponent (k - d j) (c j) else 0, ?_,
    fun j hgt ↦ by simp [show ¬ d j ≤ k by omega],
    fun j hle ↦ by simp [hle, MvPolynomial.homogeneousComponent_isHomogeneous]⟩
  rw [← hcomp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [homogComponentDeriv_smul_of_isHomogeneousDeriv k (c j) (hθd j).2]
  by_cases h : d j ≤ k <;> simp [h]

private lemma sum_subtype_filter {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : ι → M) :
    ∑ i ∈ Finset.univ.filter p, f i = ∑ x : {i : ι // p i}, f x.val :=
  Finset.sum_subtype (Finset.univ.filter p) (by simp) f

private lemma sum_eq_sum_subtype {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : ι → M) (h0 : ∀ i, ¬ p i → f i = 0) :
    ∑ i, f i = ∑ x : {i : ι // p i}, f x.val := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter p))
    (fun i _ hi ↦ h0 i fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)),
    sum_subtype_filter]

private lemma card_subtype_of_multiset_eq {n : ℕ} {d : Fin (n + 1) → ℕ} {e : Fin n → ℕ} {a : ℕ}
    (h : Finset.univ.val.map d = Finset.univ.val.map e + {a}) (p : ℕ → Prop) [DecidablePred p] :
    Fintype.card {j : Fin (n + 1) // p (d j)} =
      Fintype.card {i : Fin n // p (e i)} + if p a then 1 else 0 := by
  have h1 := congrArg (fun M : Multiset ℕ ↦ (M.filter p).card) h
  simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton] at h1
  have hmap : ∀ {σ : Type} [Fintype σ] (f : σ → ℕ),
      ((Finset.univ.val.map f).filter p).card = Fintype.card {x : σ // p (f x)} := fun f ↦ by
    rw [Multiset.filter_map, Multiset.card_map, Fintype.card_subtype, ← Finset.card_val]
    rfl
  rw [hmap d, hmap e] at h1
  by_cases hp : p a <;> simp_all

private lemma det_saitoMatrix_updateCol_sum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (j₀ : σ)
    (c : σ → MvPolynomial σ K) :
    (saitoMatrix (Function.update θ j₀ (∑ j : σ, c j • θ j))).det =
      c j₀ * (saitoMatrix θ).det := by
  rw [show saitoMatrix (Function.update θ j₀ (∑ j : σ, c j • θ j)) =
      (saitoMatrix θ).updateCol j₀ (fun k ↦ ∑ i, c i • saitoMatrix θ k i) from
    Matrix.ext fun i k ↦ if hk : k = j₀ then by subst hk; simp [saitoMatrix_apply]
      else by simp [hk, saitoMatrix_apply], Matrix.det_updateCol_sum, smul_eq_mul]

private lemma projZero_ne_zero (n : ℕ) :
    (LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) ↦ K) 0 : Dual K (Fin (n + 1) → K)) ≠ 0 :=
  fun h ↦ by simpa [Pi.single_eq_same] using LinearMap.congr_fun h (Pi.single (0 : Fin (n + 1)) 1)

private lemma mk_projZero_eq (n : ℕ) :
    Projectivization.mk K
      (LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) ↦ K) 0) (projZero_ne_zero n) =
      projZeroHyperplane K n := by
  apply hyperplane_injective
  rw [hyperplane_mk, hyperplane_projZeroHyperplane]

private lemma mem_logDerSubmodule_of_erase_of_evalZero_eq_zero {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))]
    {B : Finset (ℙ K (Dual K (Fin (n + 1) → K)))}
    {θ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    (hθ : θ ∈ logDerSubmodule (B.erase (projZeroHyperplane K n)))
    (h0 : evalZeroAlgHom (θ (X 0)) = 0) : θ ∈ logDerSubmodule B :=
  mem_logDerSubmodule_iff.mpr fun H hH ↦ if hH0 : H = projZeroHyperplane K n then by
    subst hH0
    rw [← dvd_deriv_linearPoly_iff_of_mk_eq (projZero_ne_zero n) (mk_projZero_eq n),
      linearPoly_proj]
    exact evalZeroAlgHom_eq_zero_iff_X_zero_dvd.mp h0
  else (mem_logDerSubmodule_iff.mp hθ) H (Finset.mem_erase.mpr ⟨hH0, hH⟩)

private lemma associated_definingPoly_X_zero_mul_erase {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))]
    {B : Finset (ℙ K (Dual K (Fin (n + 1) → K)))} (hH0 : projZeroHyperplane K n ∈ B) :
    Associated (definingPoly B) ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K) *
      definingPoly (B.erase (projZeroHyperplane K n))) := by
  conv_lhs => rw [← Finset.insert_erase hH0, definingPoly_insert (Finset.notMem_erase _ B)]
  refine Associated.mul_right (c := definingPoly (B.erase (projZeroHyperplane K n))) ?_
  rw [← linearPoly_proj (K := K) (0 : Fin (n + 1)),
    associated_linearPoly_iff (projZeroHyperplane K n).rep_ne_zero (projZero_ne_zero n),
    Projectivization.mk_rep, mk_projZero_eq]

private lemma associated_evalZero_linearPoly_restrict {n : ℕ}
    {H : ℙ K (Dual K (Fin (n + 1) → K))} (hne : H ≠ projZeroHyperplane K n) :
    Associated (evalZeroAlgHom (linearPoly H.rep))
      (linearPoly (mapDual (tailHyperplaneEquiv K n) (restrictPoint hne)).rep) := by
  have heq_le : ∀ {H₁ H₂ : ℙ K (Dual K (Fin (n + 1) → K))},
      hyperplane H₁ ≤ hyperplane H₂ → H₁ = H₂ := fun {H₁ H₂} hle ↦
    hyperplane_injective <| le_antisymm hle fun v hv ↦
      (Submodule.Quotient.mk_eq_zero _).mp <|
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          ((finrank_quotient_hyperplane H₁).trans (finrank_quotient_hyperplane H₂).symm)).mpr
          (Submodule.factor_surjective hle)
          (by simpa using (Submodule.Quotient.mk_eq_zero _).mpr hv)
  have hcomp : H.rep.comp (consZeroLin K n) ≠ 0 := fun h0 ↦ hne (heq_le fun v hv ↦ by
    have hv0 : v 0 = 0 := by simpa [hyperplane_projZeroHyperplane] using hv
    rw [mem_hyperplane_iff_rep, show v = consZeroLin K n (Fin.tail v) from
      funext fun i ↦ Fin.cases (by simp [hv0]) (fun _ ↦ by simp [Fin.tail]) i]
    exact LinearMap.congr_fun h0 (Fin.tail v)).symm
  rw [evalZeroAlgHom_linearPoly, associated_linearPoly_iff hcomp
    (mapDual (tailHyperplaneEquiv K n) (restrictPoint hne)).rep_ne_zero, Projectivization.mk_rep]
  exact hyperplane_injective <| by
    ext w
    simp [hyperplane_mk, hyperplane_mapDual, Submodule.mem_map_equiv,
      hyperplane_restrictPoint, mem_hyperplane_iff_rep]

private lemma exists_adaptedCoordEquiv {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n : ℕ} (hdim : finrank K V = n + 1) (H : ℙ K (Dual K V)) :
    ∃ e : V ≃ₗ[K] (Fin (n + 1) → K), mapDual e H = projZeroHyperplane K n := by
  let e₀ := (Module.finBasisOfFinrankEq K V hdim).equivFun
  set H₁ := mapDual e₀ H
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), H₁.rep (Pi.single i₀ 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply H₁.rep_ne_zero
    apply linearPoly_eq_zero_iff.mp
    rw [linearPoly_def]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
  let e₁ := shearToCoordEquiv H₁.rep i₀ hi₀
  let e₂ := LinearEquiv.funCongrLeft K K (Equiv.swap i₀ (0 : Fin (n + 1)))
  refine ⟨(e₀.trans e₁).trans e₂, hyperplane_injective <| by
    rw [hyperplane_projZeroHyperplane]
    ext w
    rw [show mapDual ((e₀.trans e₁).trans e₂) H = mapDual e₂ (mapDual e₁ H₁) by
        simp [H₁, mapDual_trans], hyperplane_mapDual, hyperplane_mapDual, Submodule.mem_map_equiv,
      Submodule.mem_map_equiv, mem_hyperplane_iff_rep, LinearMap.mem_ker,
      show H₁.rep (e₁.symm (e₂.symm w)) = (e₂.symm w) i₀ from by
        simpa using LinearMap.congr_fun (shearToCoordEquiv_dual H₁.rep i₀ hi₀) (e₂.symm w)]
    simp [e₂]⟩

private lemma exists_quot_poly_of_dvd {n d : ℕ}
    {B' : Finset (ℙ K (Dual K (Fin (n + 1) → K)))}
    {θ : Fin (n + 1) → Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    {deg : Fin (n + 1) → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule B' ∧ IsHomogeneousDeriv (θ j) (deg j))
    {q : MvPolynomial (Fin n) K} (hq_ne : q ≠ 0) (hq_hom : q.IsHomogeneous d)
    (hq_dvd : ∀ η ∈ logDerSubmodule B', q ∣ evalZeroAlgHom (η (X 0))) (j : Fin (n + 1)) :
    ∃ g : MvPolynomial (Fin n) K,
      evalZeroAlgHom (θ j (X 0)) = g * q ∧ (d ≤ deg j → g.IsHomogeneous (deg j - d)) ∧
      (deg j < d → g = 0) := by
  obtain ⟨g, hg⟩ := hq_dvd (θ j) (hθd j).1
  have hev := evalZeroAlgHom_isHomogeneous (isHomogeneousDeriv_iff.mp (hθd j).2 0)
  exact ⟨g, by rw [hg, mul_comm], fun hge ↦ isHomogeneous_of_mul_eq
    (by rwa [Nat.add_sub_of_le hge]) hq_hom hq_ne hg,
    fun hlt ↦ eq_zero_of_mul_isHomogeneous_lt hev hq_hom hq_ne hlt hg⟩

private lemma isFreeCoord_of_exists_pivot {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))]
    {B : Finset (ℙ K (Dual K (Fin (n + 1) → K)))} (hH0 : projZeroHyperplane K n ∈ B)
    {θ : Fin (n + 1) → Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    {deg : Fin (n + 1) → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule (B.erase (projZeroHyperplane K n)) ∧
      IsHomogeneousDeriv (θ j) (deg j))
    (hdet' : Associated (saitoMatrix θ).det (definingPoly (B.erase (projZeroHyperplane K n))))
    {j₀ : Fin (n + 1)}
    (hj₀_deg : deg j₀ = (B.erase (projZeroHyperplane K n)).card - (restrictCoordZero K B).card)
    (hj₀_ne : evalZeroAlgHom (θ j₀ (X 0)) ≠ 0) :
    IsFreeCoord B := by
  set B' := B.erase (projZeroHyperplane K n)
  set B'' := restrictCoordZero K B
  set d := B'.card - B''.card
  obtain ⟨q, hq_ne, hq_hom, _, hq_dvd⟩ := exists_multiplicityQuot_dvd_evalZero_apply_X_zero B
  choose g hg_eq hg_hom hg_zero using exists_quot_poly_of_dvd hθd hq_ne hq_hom hq_dvd
  have hg0 : (g j₀).IsHomogeneous 0 := by
    have h := hg_hom j₀ hj₀_deg.ge
    rwa [hj₀_deg, Nat.sub_self] at h
  obtain ⟨c₀, hc₀⟩ := exists_C_of_isHomogeneous_zero hg0
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ hj₀_ne (by rw [hg_eq j₀, hc₀, h, map_zero, zero_mul])
  let r : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
    fun j ↦ C c₀⁻¹ * MvPolynomial.rename Fin.succ (g j)
  let θnew : Fin (n + 1) →
      Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K) :=
    fun j ↦ if j = j₀ then (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K) • θ j₀
      else θ j - r j • θ j₀
  let degnew : Fin (n + 1) → ℕ := Function.update deg j₀ (d + 1)
  have hθnew : ∀ j, θnew j ∈ logDerSubmodule B ∧ IsHomogeneousDeriv (θnew j) (degnew j) := fun j ↦
    if hj : j = j₀ then by
      subst hj
      simp only [θnew, degnew, ↓reduceIte, Function.update_self]
      refine ⟨mem_logDerSubmodule_of_erase_of_evalZero_eq_zero
        (Submodule.smul_mem _ _ (hθd j).1) (by simp), ?_⟩
      simpa [hj₀_deg, add_comm] using
        isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hθd j).2
    else ⟨mem_logDerSubmodule_of_erase_of_evalZero_eq_zero (by
        simp only [θnew, hj, ↓reduceIte]
        exact Submodule.sub_mem _ (hθd j).1 (Submodule.smul_mem _ (r j) (hθd j₀).1)) (by
        simp only [θnew, hj, ↓reduceIte, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_sub, map_mul, r, evalZeroAlgHom_C,
          evalZeroAlgHom_rename_succ, hg_eq, hc₀]
        rw [show C c₀⁻¹ * g j * (C c₀ * q) = C (c₀⁻¹ * c₀) * (g j * q) by rw [map_mul]; ring,
          inv_mul_cancel₀ hc₀_ne, map_one, one_mul, sub_self]), by
        simp only [θnew, degnew, hj, ↓reduceIte, Function.update_of_ne hj]
        by_cases hlt : deg j < d
        · rw [show r j = 0 by simp [r, hg_zero j hlt], zero_smul, sub_zero]
          exact (hθd j).2
        · have hge : (B.erase (projZeroHyperplane K n)).card - (restrictCoordZero K B).card ≤
              deg j := Nat.le_of_not_lt hlt
          have h2 : IsHomogeneousDeriv (r j • θ j₀) (deg j) := by
            have := isHomogeneousDeriv_smul
              (((hg_hom j hge).rename_isHomogeneous (f := Fin.succ)).C_mul c₀⁻¹) (hθd j₀).2
            rwa [hj₀_deg, Nat.sub_add_cancel hge] at this
          exact isHomogeneousDeriv_iff.mpr fun k ↦
            (isHomogeneousDeriv_iff.mp (hθd j).2 k).sub (isHomogeneousDeriv_iff.mp h2 k)⟩
  have hdet_new : Associated (saitoMatrix θnew).det (definingPoly B) := by
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) K) :=
      (1 : Matrix _ _ _).updateRow j₀ (Function.update (fun j ↦ -r j) j₀ (X 0))
    have hmat : saitoMatrix θnew = saitoMatrix θ * T := Matrix.ext fun i k ↦ by
      rw [Matrix.mul_apply, saitoMatrix_apply]
      by_cases hk : k = j₀
      · subst hk
        rw [Finset.sum_eq_single k (fun j _ hj ↦ by
          simp [T, Matrix.updateRow_ne hj, Matrix.one_apply_ne hj])
          (fun h ↦ (h (Finset.mem_univ k)).elim)]
        simp [θnew, T, saitoMatrix_apply, mul_comm]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩),
          Finset.sum_eq_zero fun j hj ↦ by
            simp [T, Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)),
              Matrix.one_apply_ne (Finset.ne_of_mem_erase hj)], add_zero]
        simp [θnew, T, hk, saitoMatrix_apply]
        ring
    have hTdet : T.det = X 0 := by
      simpa [show (∑ k, Function.update (fun j ↦ -r j) j₀ (X 0) k • (1 : Matrix _ _ _) k) =
        Function.update (fun j ↦ -r j) j₀ (X 0) from funext fun _ ↦ by simp [Matrix.one_apply]]
        using Matrix.det_updateRow_sum
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) K))
          j₀ (Function.update (fun j ↦ -r j) j₀ (X 0))
    rw [hmat, Matrix.det_mul, hTdet, mul_comm]
    exact (hdet'.mul_left (X 0)).trans (associated_definingPoly_X_zero_mul_erase hH0).symm
  exact (isFreeCoord_def _).mpr ⟨θnew, degnew, hθnew, hdet_new⟩

private lemma exists_pivot_of_isFreeCoord {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))]
    {B : Finset (ℙ K (Dual K (Fin (n + 1) → K)))} (hH0 : projZeroHyperplane K n ∈ B)
    (hB : IsFreeCoord B) (hB' : IsFreeCoord (B.erase (projZeroHyperplane K n)))
    {q : MvPolynomial (Fin n) K} (hq_ne : q ≠ 0)
    (hq_hom : q.IsHomogeneous
      ((B.erase (projZeroHyperplane K n)).card - (restrictCoordZero K B).card))
    (hQ'_eq : evalZeroAlgHom (definingPoly (B.erase (projZeroHyperplane K n))) =
      q * definingPoly (restrictCoordZero K B))
    (hq_dvd : ∀ θ ∈ logDerSubmodule (B.erase (projZeroHyperplane K n)),
      q ∣ evalZeroAlgHom (θ (X 0))) :
    ∃ (ξ₀ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K))
      (c₀ : K), ξ₀ ∈ logDerSubmodule (B.erase (projZeroHyperplane K n)) ∧ c₀ ≠ 0 ∧
        evalZeroAlgHom (ξ₀ (X 0)) = C c₀ * q := by
  classical
  set B' := B.erase (projZeroHyperplane K n)
  set B'' := restrictCoordZero K B
  have hBC : IsFreeCentral B := (isFreeCentral_coord_iff B).mpr hB
  have hB'C : IsFreeCentral B' := (isFreeCentral_coord_iff B').mpr hB'
  obtain ⟨hresC, d, _, hd2⟩ := exists_exponents_add_of_isFreeCentral_of_erase hH0 hBC hB'C
  have hB''C : IsFreeCentral B'' := by
    rw [show B'' = restrictCoordZero K B from rfl, restrictCoordZero_def]
    exact (isFreeCentral_mapCentral_iff (tailHyperplaneEquiv K n) _).mpr hresC
  have hB'' : IsFreeCoord B'' := (isFreeCentral_coord_iff B'').mp hB''C
  have hE' : coordExponents B' = coordExponents B'' + {d} := by
    rw [← exponents_coord B', ← exponents_coord B'',
      show B'' = restrictCoordZero K B from rfl, restrictCoordZero_def,
      exponents_mapCentral, hd2]
  obtain ⟨θ, deg, hθd, hdet'⟩ := (isFreeCoord_def _).mp hB'
  obtain ⟨φ, deg'', hφd, hdet''⟩ := (isFreeCoord_def _).mp hB''
  have hmult : Finset.univ.val.map deg = Finset.univ.val.map deg'' + {d} := by
    rw [← coordExponents_eq_of_saito hθd hdet', ← coordExponents_eq_of_saito hφd hdet'', hE']
  have hd_eq : B'.card - B''.card = d := by
    have hs1 := hB'C.sum_exponents
    have hs2 := hB''C.sum_exponents
    rw [exponents_coord B', hE', Multiset.sum_add, Multiset.sum_singleton, ← exponents_coord B'',
      hs2] at hs1
    omega
  rw [hd_eq] at hq_hom
  choose g hg_eq hg_hom hg_zero using exists_quot_poly_of_dvd hθd hq_ne hq_hom hq_dvd
  obtain ⟨j₀, hj₀_deg, hj₀_ne⟩ : ∃ j₀ : Fin (n + 1), deg j₀ = d ∧ g j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have ⟨hspan'', _⟩ := (saito_criterion (fun i ↦ (hφd i).1)).mpr hdet''
    let S := {j : Fin (n + 1) // deg j ≤ d}
    let T := {i : Fin n // deg'' i ≤ d}
    have hcard : Fintype.card T < Fintype.card S := by
      have h1 := card_subtype_of_multiset_eq hmult (· ≤ d)
      simp only [le_refl, ↓reduceIte] at h1
      change Fintype.card {i // deg'' i ≤ d} < Fintype.card {j // deg j ≤ d}
      omega
    have hg0 : ∀ j : S, evalZeroAlgHom (θ j.val (X 0)) = 0 := fun j ↦ by
      rw [hg_eq]
      rcases lt_or_eq_of_le j.property with h | h <;> simp [hg_zero, hall, h]
    choose c hc_eq hc_zero _ using fun j : S ↦ homog_span_coeffs hφd hspan''
      (restrictDeriv_mem_logDerSubmodule hH0
        (mem_logDerSubmodule_of_erase_of_evalZero_eq_zero (hθd j.val).1 (hg0 j)))
      (isHomogeneousDeriv_restrictDeriv (hθd j.val).2)
    let K' := FractionRing (MvPolynomial (Fin n) K)
    let ι := algebraMap (MvPolynomial (Fin n) K) K'
    obtain ⟨x, hx, j₁, hj₁⟩ := Fintype.not_linearIndependent_iff.mp (show
      ¬ LinearIndependent K' (fun (j : S) (i : T) ↦ ι (c j i.val)) from fun hli ↦ by
        have hle := hli.fintype_card_le_finrank
        rw [Module.finrank_pi] at hle
        omega)
    let y : Fin (n + 1) → K' := fun j ↦ if h : deg j ≤ d then x ⟨j, h⟩ else 0
    let M := (saitoMatrix θ).map evalZeroAlgHom.toRingHom
    let N := M.map ι
    have hNy : N.mulVec y = 0 := funext fun r ↦ by
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct,
        sum_eq_sum_subtype (fun j : Fin (n + 1) ↦ deg j ≤ d) _ fun j hj ↦ by simp [y, hj]]
      refine Fin.cases (Finset.sum_eq_zero fun j _ ↦ by simp [N, M, saitoMatrix_apply, hg0 j])
        (fun k ↦ ?_) r
      calc ∑ j : S, N k.succ j.val * y j.val
          = ∑ j : S, x j * ∑ i : T, ι (c j i.val) * ι (φ i.val (X k)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp only [y, j.property, ↓reduceDIte, N, M, Matrix.map_apply, saitoMatrix_apply]
              rw [mul_comm]
              congr 1
              change ι (evalZeroAlgHom (θ j.val (X k.succ))) = _
              rw [← restrictDeriv_X, ← hc_eq j, deriv_sum_apply, map_sum,
                sum_eq_sum_subtype (fun i : Fin n ↦ deg'' i ≤ d) _ fun i hi ↦ by
                  have := j.property; simp [hc_zero j i (by omega)]]
              exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_mul]
        _ = ∑ i : T, (∑ j : S, x j * ι (c j i.val)) * ι (φ i.val (X k)) := by
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            have hi := congrFun hx i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            rw [hi, zero_mul]
    have hMdet : M.det = 0 := IsFractionRing.injective (MvPolynomial (Fin n) K) K' <| by
      rw [map_zero, ← ringHom_map_det_eq ι M]
      by_contra hdet0
      apply hj₁
      obtain ⟨Ni, hNi⟩ := ((Matrix.isUnit_iff_isUnit_det N).mpr (Ne.isUnit hdet0)).exists_left_inv
      have h1 := congrArg Ni.mulVec hNy
      rw [Matrix.mulVec_mulVec, hNi, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      simpa [y, j₁.property] using congrFun h1 j₁.val
    have h1 : Associated (evalZeroAlgHom.toRingHom (saitoMatrix θ).det)
        (evalZeroAlgHom (definingPoly B')) := hdet'.map evalZeroAlgHom.toRingHom.toMonoidHom
    rw [← ringHom_map_det_eq evalZeroAlgHom.toRingHom (saitoMatrix θ), hQ'_eq] at h1
    obtain ⟨u, hu⟩ := h1
    exact mul_ne_zero hq_ne (definingPoly_ne_zero B'') (by rw [← hu, hMdet, zero_mul])
  obtain ⟨c₀, hc₀⟩ :=
    exists_C_of_isHomogeneous_zero (by simpa [hj₀_deg] using hg_hom j₀ hj₀_deg.ge)
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ hj₀_ne (by simp [hc₀, h])
  exact ⟨θ j₀, c₀, (hθd j₀).1, hc₀_ne, by rw [hg_eq j₀, hc₀]⟩

private lemma exists_saito_with_eulerDeriv {n : ℕ}
    {C' : Finset (ℙ K (Dual K (Fin (n + 1) → K)))} (hEss : IsEssentialCentral C')
    (hFree : IsFreeCoord C') :
    ∃ (θ : Fin (n + 1) → Derivation K (MvPolynomial (Fin (n + 1)) K)
        (MvPolynomial (Fin (n + 1)) K))
      (deg : Fin (n + 1) → ℕ) (k₀ : Fin (n + 1)),
      (∀ j, θ j ∈ logDerSubmodule C' ∧ IsHomogeneousDeriv (θ j) (deg j)) ∧
      Associated (saitoMatrix θ).det (definingPoly C') ∧
      deg k₀ = 1 ∧ θ k₀ = eulerDeriv K (Fin (n + 1)) := by
  obtain ⟨θ₀, deg, hθd, hdet⟩ := (isFreeCoord_def C').mp hFree
  have hdeg_pos : ∀ j : Fin (n + 1), 1 ≤ deg j := fun j ↦ by
    by_contra hlt
    have hd0 : deg j = 0 := by omega
    let v : Fin (n + 1) → K := fun i ↦ (θ₀ j (X i)).coeff 0
    have hX : ∀ i : Fin (n + 1), θ₀ j (X i) = C (v i) := fun i ↦ by
      have h := MvPolynomial.homogeneousComponent_of_mem (m := 0)
        (hd0 ▸ isHomogeneousDeriv_iff.mp (hθd j).2 i)
      simp only [↓reduceIte, MvPolynomial.homogeneousComponent_zero] at h
      exact h.symm
    have hv_cent : v ∈ center C' := mem_center_iff.mpr fun H hH ↦ by
      rw [mem_hyperplane_iff_rep]
      have hlin : θ₀ j (linearPoly H.rep) = C (H.rep v) := by
        rw [deriv_apply_linearPoly, ← eval_linearPoly v H.rep, linearPoly_def, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hX i, map_mul]; simp
      have hdvd := (mem_logDerSubmodule_iff.mp (hθd j).1) H hH
      rw [hlin] at hdvd
      by_contra hnz
      exact (irreducible_linearPoly H.rep_ne_zero).not_isUnit
        (isUnit_of_dvd_unit hdvd ((Units.mk0 _ hnz).isUnit.map C))
    rw [(isEssentialCentral_def C').mp hEss, Submodule.mem_bot] at hv_cent
    have hdet0 : (saitoMatrix θ₀).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by
        rw [saitoMatrix_apply, hX i, show v i = 0 from congrFun hv_cent i, map_zero]
    obtain ⟨u, hu⟩ := hdet
    exact definingPoly_ne_zero C' (by rw [← hu, hdet0, zero_mul])
  have hspan := span_eq_logDerSubmodule_of_associated_det (fun j ↦ (hθd j).1) hdet
  obtain ⟨p, hp_eq, hp_zero, hp_hom⟩ := homog_span_coeffs hθd hspan
    (eulerDeriv_mem_logDerSubmodule C') isHomogeneousDeriv_eulerDeriv
  obtain ⟨k₀, hk₀_deg, hk₀_ne⟩ : ∃ k₀ : Fin (n + 1), deg k₀ = 1 ∧ p k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hp_all0 : ∀ j : Fin (n + 1), p j = 0 := fun j ↦ by
      rcases lt_or_eq_of_le (hdeg_pos j) with hgt | heq
      · exact hp_zero j hgt
      · exact hall j heq.symm
    have hX0 := congrArg (fun D ↦ D (X (0 : Fin (n + 1)))) hp_eq
    simp only [hp_all0, zero_smul, Finset.sum_const_zero, zero_apply,
      eulerDeriv_X] at hX0
    exact MvPolynomial.X_ne_zero (0 : Fin (n + 1)) hX0.symm
  obtain ⟨c₀, hc₀⟩ :=
    exists_C_of_isHomogeneous_zero (by simpa [hk₀_deg] using hp_hom k₀ hk₀_deg.le)
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ hk₀_ne (by simp [hc₀, h])
  let θ : Fin (n + 1) →
      Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K) :=
    Function.update θ₀ k₀ (eulerDeriv K (Fin (n + 1)))
  have hθ_mem : ∀ j, θ j ∈ logDerSubmodule C' ∧ IsHomogeneousDeriv (θ j) (deg j) := fun j ↦ by
    by_cases hj : j = k₀
    · subst hj
      simp only [θ, Function.update_self, hk₀_deg]
      exact ⟨eulerDeriv_mem_logDerSubmodule C', isHomogeneousDeriv_eulerDeriv⟩
    · simp only [θ, Function.update_of_ne hj]
      exact hθd j
  have hθ_det : Associated (saitoMatrix θ).det (definingPoly C') := by
    have hup := det_saitoMatrix_updateCol_sum θ₀ k₀ p
    rw [hp_eq, hc₀] at hup
    change Associated (saitoMatrix (Function.update θ₀ k₀ _)).det (definingPoly C')
    rw [hup, mul_comm]
    exact (associated_mul_unit_left (saitoMatrix θ₀).det (C c₀)
      ((Units.mk0 c₀ hc₀_ne).isUnit.map C)).trans hdet
  exact ⟨θ, deg, k₀, hθ_mem, hθ_det, hk₀_deg, Function.update_self k₀ _ θ₀⟩

end PivotAndEuler

section KrullPrimeAvoidance

private noncomputable def evalFirstZero (K : Type*) [Field K] (n r : ℕ) :
    MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
  (MvPolynomial.aeval fun i : Fin n ↦
    if i.val < r then (0 : MvPolynomial (Fin n) K) else X i).toRingHom

private noncomputable def firstZeroPrime (K : Type*) [Field K] (n r : ℕ) :
    Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (evalFirstZero K n r)

private lemma isPrime_firstZeroPrime (K : Type*) [Field K] (n r : ℕ) :
    (firstZeroPrime K n r).IsPrime :=
  RingHom.ker_isPrime _

private lemma firstZeroPrime_strictMono (K : Type*) [Field K] {n r : ℕ} (hr : r < n) :
    firstZeroPrime K n r < firstZeroPrime K n (r + 1) := by
  let stepHom : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    (MvPolynomial.aeval fun i : Fin n ↦
      if i.val = r then (0 : MvPolynomial (Fin n) K) else X i).toRingHom
  have hcomp : stepHom.comp (evalFirstZero K n r) = evalFirstZero K n (r + 1) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [stepHom, evalFirstZero]
    · intro i
      simp only [RingHom.comp_apply, evalFirstZero, stepHom, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X]
      by_cases hlt : i.val < r
      · simp [hlt, show i.val < r + 1 by omega]
      · by_cases heq : i.val = r
        · simp [heq]
        · simp [hlt, heq, show ¬ i.val < r + 1 by omega]
  have hle : firstZeroPrime K n r ≤ firstZeroPrime K n (r + 1) := fun f hf ↦ by
    change evalFirstZero K n (r + 1) f = 0
    rw [← hcomp, RingHom.comp_apply, show evalFirstZero K n r f = 0 from hf, map_zero]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let i₀ : Fin n := ⟨r, hr⟩
  have hmem : (X i₀ : MvPolynomial (Fin n) K) ∈ firstZeroPrime K n (r + 1) := by
    change evalFirstZero K n (r + 1) (X i₀) = 0
    simp [evalFirstZero, i₀]
  have hnot : (X i₀ : MvPolynomial (Fin n) K) ∉ firstZeroPrime K n r := by
    change evalFirstZero K n r (X i₀) ≠ 0
    simp [evalFirstZero, i₀, MvPolynomial.X_ne_zero]
  exact hnot (heq ▸ hmem)

private lemma le_height_firstZeroPrime (K : Type*) [Field K] (n : ℕ) :
    ∀ k ≤ n, (k : ℕ∞) ≤ (firstZeroPrime K n k).height
  | 0, _ => by simp
  | k + 1, hk => by
    have : (firstZeroPrime K n k).IsPrime := isPrime_firstZeroPrime K n k
    have : (firstZeroPrime K n (k + 1)).IsPrime := isPrime_firstZeroPrime K n (k + 1)
    have ih := le_height_firstZeroPrime K n k (Nat.le_of_succ_le hk)
    have hlt : firstZeroPrime K n k < firstZeroPrime K n (k + 1) :=
      firstZeroPrime_strictMono K (Nat.lt_of_succ_le hk)
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by simp
      _ ≤ (firstZeroPrime K n k).height + 1 := by gcongr
      _ ≤ (firstZeroPrime K n (k + 1)).height := hstep

private lemma isHomogeneous_pos_mem_firstZeroPrime_self {K : Type*} [Field K] {n m : ℕ}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous m) (hm : 1 ≤ m) :
    f ∈ firstZeroPrime K n n := by
  classical
  change evalFirstZero K n n f = 0
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hsum : (∑ i ∈ d.support, d i) = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (MvPolynomial.mem_support_iff.mp hd)
  obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ : ∃ i₀ ∈ d.support, d i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero hall] at hsum
    omega
  simp only [evalFirstZero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial,
    Fin.is_lt, ↓reduceIte]
  rw [Finsupp.prod, Finset.prod_eq_zero hi₀_mem (zero_pow hi₀_pos), mul_zero]

private lemma firstZeroPrime_self_le_span_X (K : Type*) [Field K] (n : ℕ) :
    firstZeroPrime K n n ≤ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K)) := by
  classical
  set I := Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K))
  intro f hf
  have hsub_mem : f - C (f.coeff 0) ∈ I := by
    have hdecomp :
        f - C (f.coeff 0) = ∑ d ∈ f.support.erase 0, MvPolynomial.monomial d (f.coeff d) := by
      ext m
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq (f.support.erase 0) m]
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · have hC0 : (C (f.coeff 0) : MvPolynomial (Fin n) K).coeff m = 0 := by
          simp [MvPolynomial.coeff_C, hm0]
        by_cases hms : m ∈ f.support
        · rw [hC0, sub_zero]
          simp [Finset.mem_erase.mpr ⟨hm0, hms⟩]
        · rw [hC0, sub_zero, MvPolynomial.notMem_support_iff.mp hms]
          simp [show m ∉ f.support.erase 0 from fun h ↦ hms (Finset.mem_of_mem_erase h)]
    rw [hdecomp]
    refine Ideal.sum_mem I fun d hd ↦ ?_
    obtain ⟨hd0, _⟩ := Finset.mem_erase.mp hd
    obtain ⟨i, hi⟩ : ∃ i : Fin n, d i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd0 (Finsupp.ext hall)
    have hdvd : (X i : MvPolynomial (Fin n) K) ∣ MvPolynomial.monomial d (f.coeff d) := by
      refine ⟨MvPolynomial.monomial (d - Finsupp.single i 1) (f.coeff d), ?_⟩
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      congr 2
      ext j
      rw [add_apply, Finsupp.tsub_apply]
      by_cases hj : j = i
      · subst hj
        have hpos : 1 ≤ d j := Nat.pos_of_ne_zero hi
        rw [Finsupp.single_eq_same, Nat.add_sub_of_le hpos]
      · rw [Finsupp.single_eq_of_ne hj, zero_add, Nat.sub_zero]
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    exact I.mul_mem_right q (Ideal.subset_span ⟨i, rfl⟩)
  have hXI : I ≤ firstZeroPrime K n n := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    change evalFirstZero K n n (X i) = 0
    simp [evalFirstZero])
  have hC_mem : (C (f.coeff 0) : MvPolynomial (Fin n) K) ∈ firstZeroPrime K n n := by
    have := (firstZeroPrime K n n).sub_mem hf (hXI hsub_mem)
    simpa using this
  have hc0 : (C (f.coeff 0) : MvPolynomial (Fin n) K) = 0 := by
    simpa [firstZeroPrime, evalFirstZero] using hC_mem
  simpa [hc0] using hsub_mem

private lemma exists_prime_sup_and_X_notMem_of_card_lt {K : Type*} [Field K] {n : ℕ}
    {s : Finset (MvPolynomial (Fin n) K)}
    (hs_mem : ∀ g ∈ s, g ∈ firstZeroPrime K n n) (hs_card : s.card < n) :
    ∃ (p : Ideal (MvPolynomial (Fin n) K)) (_ : p.IsPrime) (i : Fin n),
      (s : Set (MvPolynomial (Fin n) K)) ⊆ p ∧ (X i : MvPolynomial (Fin n) K) ∉ p := by
  have : (firstZeroPrime K n n).IsPrime := isPrime_firstZeroPrime K n n
  have hspan_le : Ideal.span (s : Set (MvPolynomial (Fin n) K)) ≤ firstZeroPrime K n n :=
    Ideal.span_le.mpr hs_mem
  obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hspan_le
  have : p.IsPrime := hp_min.1.1
  have hht_p : p.height ≤ s.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp_min
  have hht_n : (n : ℕ∞) ≤ (firstZeroPrime K n n).height := le_height_firstZeroPrime K n n le_rfl
  have hp_ne : p ≠ firstZeroPrime K n n := fun heq ↦ by
    rw [heq] at hht_p
    have hlt : (s.card : ℕ∞) < (n : ℕ∞) := Nat.cast_lt.mpr hs_card
    exact not_lt_of_ge (hht_n.trans hht_p) hlt
  have hnot_span : ¬ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K)) ≤ p :=
    fun hle ↦ hp_ne (le_antisymm hp_le ((firstZeroPrime_self_le_span_X K n).trans hle))
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (X i : MvPolynomial (Fin n) K) ∉ p := by
    by_contra hall
    push Not at hall
    exact hnot_span (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hall i))
  exact ⟨p, inferInstance, i, Ideal.subset_span.trans hp_min.1.2, hi⟩

end KrullPrimeAvoidance

section AbeStep

private lemma isFreeCentral_of_prodCentral_empty {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {A₁ : Finset (ℙ K (Dual K V₁))}
    (h : IsFreeCentral (prodCentral A₁ (∅ : Finset (ℙ K (Dual K V₂))))) : IsFreeCentral A₁ := by
  let E₂ : Finset (ℙ K (Dual K V₂)) := ∅
  let B : Finset (ℙ K (Dual K (V₁ × V₂))) := prodCentral A₁ E₂
  have hcent : center B = (center A₁).prod ⊤ := by
    rw [show B = prodCentral A₁ E₂ from rfl, center_prodCentral, center_empty]
  let f : V₁ × V₂ →ₗ[K] (V₁ ⧸ center A₁) := (center A₁).mkQ.comp (LinearMap.fst K V₁ V₂)
  have hker : LinearMap.ker f = center B := by
    rw [hcent]
    ext ⟨v₁, v₂⟩
    simp [f, Submodule.mem_prod, Submodule.Quotient.mk_eq_zero]
  have hf_surj : Function.Surjective f :=
    (Submodule.mkQ_surjective (center A₁)).comp LinearMap.fst_surjective
  let e : ((V₁ × V₂) ⧸ center B) ≃ₗ[K] (V₁ ⧸ center A₁) :=
    (Submodule.quotEquivOfEq (center B) (LinearMap.ker f) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective f hf_surj)
  have he_mkQ : ∀ v₁ : V₁, ∀ v₂ : V₂, e ((center B).mkQ (v₁, v₂)) = (center A₁).mkQ v₁ :=
    fun v₁ v₂ ↦ by
      change (LinearMap.quotKerEquivOfSurjective f hf_surj)
        ((Submodule.quotEquivOfEq (center B) (LinearMap.ker f) hker.symm)
          (Submodule.Quotient.mk (v₁, v₂))) = (center A₁).mkQ v₁
      rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
      rfl
  have hpt : ∀ {H₁ : ℙ K (Dual K V₁)} (hH₁ : H₁ ∈ A₁) (hB : inlDual (V₂ := V₂) H₁ ∈ B),
      mapDual e (essentializePoint B hB) = essentializePoint A₁ hH₁ := fun hH₁ hB ↦ by
    apply hyperplane_injective
    rw [hyperplane_mapDual, hyperplane_essentializePoint, hyperplane_essentializePoint,
      hyperplane_inlDual]
    ext q
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x, ⟨⟨v₁, v₂⟩, hv, rfl⟩, rfl⟩
      exact ⟨v₁, (Submodule.mem_prod.mp hv).1, (he_mkQ v₁ v₂).symm⟩
    · rintro ⟨v₁, hv₁, rfl⟩
      exact ⟨(center B).mkQ (v₁, (0 : V₂)),
        ⟨(v₁, (0 : V₂)), Submodule.mem_prod.mpr ⟨hv₁, trivial⟩, rfl⟩, he_mkQ v₁ 0⟩
  have hmap : mapCentral e (essentialize B) = essentialize A₁ := by
    ext H'
    rw [mem_mapCentral_iff_exists, mem_essentialize_iff]
    constructor
    · rintro ⟨J, hJB, rfl⟩
      obtain ⟨L, hLB, rfl⟩ := mem_essentialize_iff.mp hJB
      obtain ⟨H₁, hH₁, rfl⟩ | ⟨H₂, hH₂, _⟩ := mem_prodCentral_iff.mp hLB
      · exact ⟨H₁, hH₁, (hpt hH₁ hLB).symm⟩
      · simp [E₂] at hH₂
    · rintro ⟨H₁, hH₁, rfl⟩
      have hLB : inlDual (V₂ := V₂) H₁ ∈ B := mem_prodCentral_iff.mpr (Or.inl ⟨H₁, hH₁, rfl⟩)
      exact ⟨essentializePoint B hLB, mem_essentialize_iff.mpr ⟨_, hLB, rfl⟩, hpt hH₁ hLB⟩
  rw [← isFreeCentral_essentialize_iff A₁, ← hmap, isFreeCentral_mapCentral_iff,
    isFreeCentral_essentialize_iff]
  exact h

private lemma exists_equiv_prod_restrict_erase_of_not_center_le {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hnot : ¬ center (A.erase H) ≤ hyperplane H) :
    ∃ e : V ≃ₗ[K] ↥(hyperplane H) × K,
      mapCentral e (A.erase H) = prodCentral (restrictCentral A H) ∅ := by
  have ⟨v₀, hv₀c, hv₀H⟩ : ∃ v₀ ∈ center (A.erase H), v₀ ∉ hyperplane H := by
    by_contra h
    push Not at h
    exact hnot h
  have hrep0 : H.rep v₀ ≠ 0 := mt mem_hyperplane_iff_rep.mpr hv₀H
  let e : V ≃ₗ[K] ↥(hyperplane H) × K :=
    { toFun := fun v ↦ (⟨v - (H.rep v / H.rep v₀) • v₀, by
        rw [mem_hyperplane_iff_rep, map_sub, map_smul, smul_eq_mul,
          div_mul_cancel₀ _ hrep0, sub_self]⟩, H.rep v / H.rep v₀)
      invFun := fun p ↦ p.1.val + p.2 • v₀
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp [add_div, add_smul]; abel))
        (by simp [add_div])
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp [mul_div_assoc, mul_smul, smul_sub]))
        (by simp [mul_div_assoc])
      left_inv := fun _ ↦ by simp
      right_inv := fun p ↦
        have hp : H.rep p.1.val = 0 := mem_hyperplane_iff_rep.mp p.1.property
        Prod.ext (Subtype.ext (by simp [hp, mul_div_cancel_right₀ _ hrep0]))
          (by simp [hp, mul_div_cancel_right₀ _ hrep0]) }
  have hhyp : ∀ {J : ℙ K (Dual K V)} (hJ : J ∈ A.erase H) (hne : J ≠ H),
      mapDual e J = inlDual (restrictPoint hne) := fun {J} hJ hne ↦
    hyperplane_injective <| by
      ext p
      simp only [hyperplane_inlDual, hyperplane_mapDual, Submodule.mem_map_equiv,
        hyperplane_restrictPoint, Submodule.mem_prod, Submodule.mem_top, and_true,
        Submodule.mem_comap, Submodule.coe_subtype]
      have hvJ := Submodule.smul_mem (hyperplane J) p.2 (center_le_hyperplane hJ hv₀c)
      change p.1.val + p.2 • v₀ ∈ hyperplane J ↔ p.1.val ∈ hyperplane J
      exact ⟨fun h ↦ by simpa using (hyperplane J).sub_mem h hvJ,
        fun h ↦ (hyperplane J).add_mem h hvJ⟩
  refine ⟨e, ?_⟩
  ext K'
  rw [mem_mapCentral_iff_exists, mem_prodCentral_iff]
  simp only [Finset.notMem_empty, false_and, exists_false, or_false]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    have hne : J ≠ H := Finset.ne_of_mem_erase hJ
    exact ⟨restrictPoint hne,
      mem_restrictCentral_iff.mpr ⟨J, Finset.mem_of_mem_erase hJ, hne, rfl⟩, (hhyp hJ hne).symm⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨J, hJA, hne, rfl⟩ := mem_restrictCentral_iff.mp hL
    have hJ : J ∈ A.erase H := Finset.mem_erase.mpr ⟨hne, hJA⟩
    exact ⟨J, hJ, hhyp hJ hne⟩

private lemma exists_primeFlat_of_no_pivot {K : Type*} [Field K] {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))] (hn : 2 ≤ n)
    {B₀ : Finset (ℙ K (Dual K (Fin (n + 1) → K)))} (hEssB₀ : IsEssentialCentral B₀)
    (hH₀ : projZeroHyperplane K n ∈ B₀)
    {θ : Fin (n + 1) → Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    {deg : Fin (n + 1) → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule (B₀.erase (projZeroHyperplane K n)) ∧
      IsHomogeneousDeriv (θ j) (deg j))
    {k₀ j₁ : Fin (n + 1)} (hk₀_eul : θ k₀ = eulerDeriv K (Fin (n + 1)))
    (hj₁_ne : j₁ ≠ k₀)
    (hj₁_deg : deg j₁ = (B₀.erase (projZeroHyperplane K n)).card - (restrictCoordZero K B₀).card)
    (hpiv : ∀ j : Fin (n + 1),
      deg j = (B₀.erase (projZeroHyperplane K n)).card - (restrictCoordZero K B₀).card →
        evalZeroAlgHom (θ j (X 0)) = 0)
    {q : MvPolynomial (Fin n) K} (hq_ne : q ≠ 0)
    (hq_hom : q.IsHomogeneous
      ((B₀.erase (projZeroHyperplane K n)).card - (restrictCoordZero K B₀).card))
    (hq_dvd : ∀ η ∈ logDerSubmodule (B₀.erase (projZeroHyperplane K n)),
      q ∣ evalZeroAlgHom (η (X 0))) :
    ∃ (p : Ideal (MvPolynomial (Fin n) K)) (_ : p.IsPrime)
      (g : Fin (n + 1) → MvPolynomial (Fin n) K)
      (B_P : Finset (ℙ K (Dual K (Fin (n + 1) → K)))) (Y : Flat B₀),
      (∀ H, H ∈ B_P ↔ H ∈ B₀ ∧ linearPoly H.rep ∈ Ideal.comap evalZeroAlgHom.toRingHom p) ∧
      (∀ j, evalZeroAlgHom (θ j (X 0)) = g j * q ∧ g j ∈ p) ∧
      Y < ⊤ ∧ localize B₀ Y.subspace = B_P ∧ projZeroHyperplane K n ∈ B_P := by
  classical
  set e := (B₀.erase (projZeroHyperplane K n)).card - (restrictCoordZero K B₀).card
  choose g hg_eq hg_hom hg_zero using exists_quot_poly_of_dvd hθd hq_ne hq_hom hq_dvd
  have hg_le0 : ∀ j : Fin (n + 1), deg j ≤ e → g j = 0 := fun j hle_e ↦ by
    rcases lt_or_eq_of_le hle_e with hlt | heq
    · exact hg_zero j hlt
    · exact mul_right_cancel₀ hq_ne (by rw [← hg_eq j, hpiv j heq, zero_mul])
  have hg_k0 : g k₀ = 0 := mul_right_cancel₀ hq_ne (by rw [← hg_eq k₀, hk₀_eul]; simp)
  have hg_j1 : g j₁ = 0 := hg_le0 j₁ hj₁_deg.le
  let Jrem : Finset (Fin (n + 1)) := (Finset.univ.erase k₀).erase j₁
  have hJrem_lt : Jrem.card < n := by
    have h1 : j₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ j₁⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
    omega
  let s : Finset (MvPolynomial (Fin n) K) := Jrem.image g
  have hs_card : s.card < n := Finset.card_image_le.trans_lt hJrem_lt
  have hs_mem : ∀ f ∈ s, f ∈ firstZeroPrime K n n := by
    intro f hf
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    by_cases hle_e : deg j ≤ e
    · rw [hg_le0 j hle_e]
      exact (firstZeroPrime K n n).zero_mem
    · exact isHomogeneous_pos_mem_firstZeroPrime_self (hg_hom j (by omega)) (by omega)
  obtain ⟨p, hp_prime, i_star, hs_sub_p, hXi_notMem⟩ :=
    exists_prime_sup_and_X_notMem_of_card_lt hs_mem hs_card
  have hg_in_p : ∀ j : Fin (n + 1), g j ∈ p := fun j ↦ by
    by_cases hjk : j = k₀
    · subst hjk; rw [hg_k0]; exact p.zero_mem
    · by_cases hjj : j = j₁
      · subst hjj; rw [hg_j1]; exact p.zero_mem
      · exact hs_sub_p (Finset.mem_coe.mpr (Finset.mem_image_of_mem g
          (Finset.mem_erase.mpr ⟨hjj, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩)))
  let P : Ideal (MvPolynomial (Fin (n + 1)) K) := Ideal.comap evalZeroAlgHom.toRingHom p
  have : P.IsPrime := Ideal.IsPrime.comap evalZeroAlgHom.toRingHom
  have hX0_P : (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K) ∈ P := by
    change evalZeroAlgHom (X 0) ∈ p
    simp [p.zero_mem]
  have hXsucc_notP : (X i_star.succ : MvPolynomial (Fin (n + 1)) K) ∉ P := by
    change evalZeroAlgHom (X i_star.succ) ∉ p
    simpa using hXi_notMem
  let B_P := B₀.filter fun H ↦ linearPoly H.rep ∈ P
  let W : Subspace K (Dual K (Fin (n + 1) → K)) :=
    Submodule.span K (B_P.image (fun J ↦ J.rep) : Set _)
  have hco : W.dualCoannihilator = center B_P := by
    ext v
    simp only [Submodule.mem_dualCoannihilator, mem_center_iff, W]
    refine ⟨fun hv J hJ ↦ mem_hyperplane_iff_rep.mpr
      (hv J.rep (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hJ)))),
      fun hv ψ hψ ↦ Submodule.span_induction (fun _ h ↦ by
        obtain ⟨J, hJB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
        exact mem_hyperplane_iff_rep.mp (hv J hJB)) (by simp)
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hψ⟩
  have hda : W = W.dualCoannihilator.dualAnnihilator := Submodule.eq_of_le_of_finrank_eq
    (Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mpr le_rfl) (by
      have := Subspace.finrank_add_finrank_dualCoannihilator_eq W
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq W.dualCoannihilator
      omega)
  have hW_mem : ∀ ψ ∈ W, linearPoly ψ ∈ P := fun ψ hψ ↦ Submodule.span_induction
    (fun _ h ↦ by
      obtain ⟨J, hJB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
      exact (Finset.mem_filter.mp hJB).2)
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [linearPoly_add]; exact P.add_mem ha hb)
    (fun _ _ _ ha ↦ by rw [linearPoly_smul]; exact P.mul_mem_left _ ha) hψ
  let Y : Flat B₀ :=
    Flat.ofSubspace (center B_P) (mem_flatFinset_iff.mpr ⟨B_P, Finset.filter_subset _ B₀, rfl⟩)
  have hYsub : Y.subspace = center B_P := Flat.subspace_ofSubspace _ _
  have hlocY : localize B₀ Y.subspace = B_P := by
    ext H
    rw [mem_localize_iff, hYsub]
    exact ⟨fun ⟨hHB, hleY⟩ ↦ Finset.mem_filter.mpr ⟨hHB, hW_mem H.rep (by
        rw [hda, Submodule.mem_dualAnnihilator, hco]
        exact fun v hv ↦ mem_hyperplane_iff_rep.mp (hleY hv))⟩,
      fun hHB ↦ ⟨(Finset.mem_filter.mp hHB).1, center_le_hyperplane hHB⟩⟩
  have hYlt : Y < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hXsucc_notP <| by
    simpa [linearPoly_proj] using hW_mem (LinearMap.proj i_star.succ) ((show W = ⊤ by
      rw [hda, hco, ← hYsub, htop, Flat.subspace_top,
        (isEssentialCentral_def B₀).mp hEssB₀, Submodule.dualAnnihilator_bot]) ▸ trivial)
  have hH₀_BP : projZeroHyperplane K n ∈ B_P := by
    refine Finset.mem_filter.mpr ⟨hH₀, ?_⟩
    obtain ⟨u, hu⟩ :=
      (associated_linearPoly_iff (projZeroHyperplane K n).rep_ne_zero (projZero_ne_zero n)).mpr
        ((projZeroHyperplane K n).mk_rep.trans (mk_projZero_eq n).symm)
    have hlin0 : linearPoly (LinearMap.proj (R := K) (0 : Fin (n + 1))) = X 0 := linearPoly_proj 0
    obtain ⟨u_inv, hu_inv⟩ := u.isUnit.exists_right_inv
    have hH₀_eq : linearPoly (projZeroHyperplane K n).rep = X 0 * u_inv := by
      calc linearPoly (projZeroHyperplane K n).rep
          = linearPoly (projZeroHyperplane K n).rep * ((u : _) * u_inv) := by rw [hu_inv, mul_one]
        _ = (linearPoly (projZeroHyperplane K n).rep * u) * u_inv := by ring
        _ = X 0 * u_inv := by rw [hu, hlin0]
    rw [hH₀_eq]
    exact P.mul_mem_right u_inv hX0_P
  exact ⟨p, hp_prime, g, B_P, Y, fun H ↦ Finset.mem_filter, fun j ↦ ⟨hg_eq j, hg_in_p j⟩,
    hYlt, hlocY, hH₀_BP⟩

private lemma false_of_primeFlat_isFreeCoord {K : Type*} [Field K] {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))]
    {B₀ B_P : Finset (ℙ K (Dual K (Fin (n + 1) → K)))}
    {θ : Fin (n + 1) → Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    (hθ_mem : ∀ j, θ j ∈ logDerSubmodule (B₀.erase (projZeroHyperplane K n)))
    (hdet : Associated (saitoMatrix θ).det (definingPoly (B₀.erase (projZeroHyperplane K n))))
    {q : MvPolynomial (Fin n) K} (hq_ne : q ≠ 0)
    (hQ'_eq : evalZeroAlgHom (definingPoly (B₀.erase (projZeroHyperplane K n))) =
      q * definingPoly (restrictCoordZero K B₀))
    {p : Ideal (MvPolynomial (Fin n) K)} (hp_prime : p.IsPrime)
    (hBP_mem : ∀ H, H ∈ B_P ↔ H ∈ B₀ ∧ linearPoly H.rep ∈ Ideal.comap evalZeroAlgHom.toRingHom p)
    {g : Fin (n + 1) → MvPolynomial (Fin n) K}
    (hg : ∀ j, evalZeroAlgHom (θ j (X 0)) = g j * q ∧ g j ∈ p)
    (hH₀_BP : projZeroHyperplane K n ∈ B_P)
    (hFBP : IsFreeCoord B_P)
    (hFBP' : IsFreeCoord (B_P.erase (projZeroHyperplane K n))) :
    False := by
  classical
  let H₀ := projZeroHyperplane K n
  set B₀' := B₀.erase H₀
  set B₀'' := restrictCoordZero K B₀
  set B_P' := B_P.erase H₀
  set B_P'' := restrictCoordZero K B_P
  obtain ⟨qY, hqY_ne, hqY_hom, hQ'Y_eq, hqY_dvd⟩ :=
    exists_multiplicityQuot_dvd_evalZero_apply_X_zero B_P
  obtain ⟨ξ₀, c_star, hξ₀_mem, hc_star_ne, hξ₀_eval⟩ :=
    exists_pivot_of_isFreeCoord hH₀_BP hFBP hFBP' hqY_ne hqY_hom hQ'Y_eq hqY_dvd
  have hsub_BP : B_P ⊆ B₀ := fun H hH ↦ ((hBP_mem H).mp hH).1
  have hsub_BP' : B_P' ⊆ B₀' := Finset.erase_subset_erase H₀ hsub_BP
  set u := definingPoly (B₀' \ B_P')
  have huξ_mem : u • ξ₀ ∈ logDerSubmodule B₀' := by
    refine mem_logDerSubmodule_iff.mpr fun H hHB₀' ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hHBP' : H ∈ B_P'
    · exact dvd_mul_of_dvd_right ((mem_logDerSubmodule_iff.mp hξ₀_mem) H hHBP') u
    · refine dvd_mul_of_dvd_left ?_ _
      rw [show u = ∏ J ∈ B₀' \ B_P', linearPoly J.rep from definingPoly_def _]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hHB₀', hHBP'⟩)
  have hspan_θ := span_eq_logDerSubmodule_of_associated_det hθ_mem hdet
  obtain ⟨b, hb_eq⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin (n + 1)) K)).mp
      (hspan_θ.symm ▸ huξ_mem)
  have heval_sum : evalZeroAlgHom u * (C c_star * qY) =
      (∑ j : Fin (n + 1), evalZeroAlgHom (b j) * g j) * q := by
    have h1 := congrArg (fun D ↦ evalZeroAlgHom (D (X 0))) hb_eq
    simp only [deriv_sum_apply, map_sum, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      map_mul, hξ₀_eval, fun j ↦ (hg j).1] at h1
    rw [← h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub_BP'' : B_P'' ⊆ B₀'' := by
    intro K' hK'
    rw [show B_P'' = restrictCoordZero K B_P from rfl, restrictCoordZero_def] at hK'
    rw [show B₀'' = restrictCoordZero K B₀ from rfl, restrictCoordZero_def]
    obtain ⟨L, hL, rfl⟩ := (mem_mapCentral_iff_exists _).mp hK'
    obtain ⟨H, hHBP, hne, rfl⟩ := mem_restrictCentral_iff.mp hL
    exact (mem_mapCentral_iff_exists _).mpr
      ⟨restrictPoint hne, mem_restrictCentral_iff.mpr
        ⟨H, hsub_BP hHBP, hne, rfl⟩, rfl⟩
  have hdef_B₀' : definingPoly B₀' = definingPoly B_P' * u := by
    rw [definingPoly_def, definingPoly_def, show u = definingPoly (B₀' \ B_P') from rfl,
      definingPoly_def, mul_comm, Finset.prod_sdiff hsub_BP']
  have hdef_B₀'' : definingPoly B₀'' = definingPoly B_P'' * definingPoly (B₀'' \ B_P'') := by
    rw [definingPoly_def, definingPoly_def, definingPoly_def, mul_comm,
      Finset.prod_sdiff hsub_BP'']
  have hq_rel : q * definingPoly (B₀'' \ B_P'') = evalZeroAlgHom u * qY := by
    have h1 := congrArg evalZeroAlgHom hdef_B₀'
    rw [hQ'_eq, map_mul, hQ'Y_eq, hdef_B₀''] at h1
    refine mul_left_cancel₀ (definingPoly_ne_zero B_P'') ?_
    calc definingPoly B_P'' * (q * definingPoly (B₀'' \ B_P''))
        = q * (definingPoly B_P'' * definingPoly (B₀'' \ B_P'')) := by ring
      _ = (qY * definingPoly B_P'') * evalZeroAlgHom u := h1
      _ = definingPoly B_P'' * (evalZeroAlgHom u * qY) := by ring
  have hprod_eq : definingPoly (B₀'' \ B_P'') * C c_star =
      ∑ j : Fin (n + 1), evalZeroAlgHom (b j) * g j := by
    refine mul_left_cancel₀ hq_ne ?_
    calc q * (definingPoly (B₀'' \ B_P'') * C c_star)
        = (q * definingPoly (B₀'' \ B_P'')) * C c_star := by ring
      _ = (evalZeroAlgHom u * qY) * C c_star := by rw [hq_rel]
      _ = evalZeroAlgHom u * (C c_star * qY) := by ring
      _ = (∑ j : Fin (n + 1), evalZeroAlgHom (b j) * g j) * q := heval_sum
      _ = q * ∑ j : Fin (n + 1), evalZeroAlgHom (b j) * g j := by ring
  have hlhs_mem : definingPoly (B₀'' \ B_P'') * C c_star ∈ p := by
    rw [hprod_eq]
    exact p.sum_mem fun j _ ↦ p.mul_mem_left _ (hg j).2
  have hC_notMem : (C c_star : MvPolynomial (Fin n) K) ∉ p := fun hc_mem ↦
    hp_prime.ne_top (Ideal.eq_top_of_isUnit_mem p hc_mem
      ((Units.mk0 c_star hc_star_ne).isUnit.map C))
  have hdef_mem : definingPoly (B₀'' \ B_P'') ∈ p :=
    (hp_prime.mul_mem_iff_mem_or_mem.mp hlhs_mem).resolve_right hC_notMem
  rw [definingPoly_def] at hdef_mem
  obtain ⟨K', hK'_sdiff, hK'_p⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hp_prime)).mp hdef_mem
  obtain ⟨hK'_B₀'', hK'_not⟩ := Finset.mem_sdiff.mp hK'_sdiff
  rw [show B₀'' = restrictCoordZero K B₀ from rfl, restrictCoordZero_def] at hK'_B₀''
  obtain ⟨L, hL, rfl⟩ := (mem_mapCentral_iff_exists (tailHyperplaneEquiv K n)).mp hK'_B₀''
  obtain ⟨H, hHB₀, hne, rfl⟩ := mem_restrictCentral_iff.mp hL
  obtain ⟨u_r, hu_r⟩ := (associated_evalZero_linearPoly_restrict hne).symm
  have hev_p : evalZeroAlgHom (linearPoly H.rep) ∈ p := by
    rw [← hu_r]
    exact p.mul_mem_right _ hK'_p
  have hH_BP : H ∈ B_P := (hBP_mem H).mpr ⟨hHB₀, hev_p⟩
  apply hK'_not
  rw [show B_P'' = restrictCoordZero K B_P from rfl, restrictCoordZero_def]
  exact (mem_mapCentral_iff_exists (tailHyperplaneEquiv K n)).mpr
    ⟨restrictPoint hne, mem_restrictCentral_iff.mpr ⟨H, hH_BP, hne, rfl⟩, rfl⟩

private lemma flatOrderIsoMapCentral_ofHyperplane {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    flatOrderIsoMapCentral e A (Flat.ofHyperplane A hH) =
      Flat.ofHyperplane (mapCentral e A) ((mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩) := by
  apply (flatOrderIsoMapCentral e A).symm.injective
  rw [OrderIso.symm_apply_apply]
  apply Flat.ext
  ext v
  simp [Flat.subspace_ofHyperplane, hyperplane_mapDual]

private lemma flatOrderIsoEssentialize_ofHyperplane {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (B : Finset (ℙ K (Dual K V))) {H : ℙ K (Dual K V)} (hH : H ∈ B) :
    flatOrderIsoEssentialize B (Flat.ofHyperplane B hH) =
      Flat.ofHyperplane (essentialize B) (mem_essentialize_iff.mpr ⟨H, hH, rfl⟩) := by
  apply (flatOrderIsoEssentialize B).symm.injective
  rw [OrderIso.symm_apply_apply]
  apply Flat.ext
  rw [SetLike.ext_iff]
  intro v
  rw [subspace_flatOrderIsoEssentialize_symm, Flat.subspace_ofHyperplane,
    Submodule.mem_comap, Flat.subspace_ofHyperplane, hyperplane_essentializePoint,
    Submodule.mem_map]
  constructor
  · exact fun hv ↦ ⟨v, hv, rfl⟩
  · rintro ⟨u, hu, huv⟩
    have hdiff : v - u ∈ center B := by
      rw [← Submodule.ker_mkQ (center B), LinearMap.mem_ker, map_sub, huv, sub_self]
    simpa using (hyperplane H).add_mem (center_le_hyperplane hH hdiff) hu

private lemma isFreeCoord_of_flatOrderIso_erase_step {K₁ K₂ : Type*} [Field K₁] [Field K₂] :
    ∀ (r : ℕ) {m₁ m₂ : ℕ}
      {A : Finset (ℙ K₁ (Dual K₁ (Fin m₁ → K₁)))}
      {B : Finset (ℙ K₂ (Dual K₂ (Fin m₂ → K₂)))}
      (φ : Flat A ≃o Flat B) (x : A),
      rank A = r → IsFreeCentral A →
      IsFreeCentral (by classical exact A.erase x.val) →
      IsFreeCentral (by classical exact B.erase (flatOrderIsoHyperplaneEquiv φ x).val) →
      IsFreeCentral B := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro m₁ m₂ A B φ x hrA hFA hFA' hFB'
    classical
    let y : B := flatOrderIsoHyperplaneEquiv φ x
    have hrB : rank B = r := (flatOrderIso_arrangement_rank_eq φ).symm.trans hrA
    by_cases hr2 : r ≤ 2
    · exact isFreeCentral_of_rank_le_two (hrB.le.trans hr2)
    push Not at hr2
    have hmap_er : mapSubarrangement φ (A.erase x.val) = B.erase y.val := by
      rw [mapSubarrangement_erase φ x.property A, mapSubarrangement_self]
    by_cases hle : center (A.erase x.val) ≤ hyperplane x.val
    · set n : ℕ := r - 1
      have hr_eq : r = n + 1 := by omega
      have hn_ge2 : 2 ≤ n := by omega
      have hleB : center (B.erase y.val) ≤ hyperplane y.val := by
        rw [← hmap_er]
        exact (center_mapSubarrangement_le_hyperplane_iff φ
            (Finset.erase_subset x.val A) x.property).mpr hle
      have hcentA : center (A.erase x.val) = center A := by
        conv_rhs => rw [← Finset.insert_erase x.property, center_insert]
        exact (inf_eq_right.mpr hle).symm
      have hcentB : center (B.erase y.val) = center B := by
        conv_rhs => rw [← Finset.insert_erase y.property, center_insert]
        exact (inf_eq_right.mpr hleB).symm
      have hdim_essB : finrank K₂ ((Fin m₂ → K₂) ⧸ center B) = n + 1 := by
        rw [← rank_def, hrB, hr_eq]
      let y_ess : ℙ K₂ (Dual K₂ ((Fin m₂ → K₂) ⧸ center B)) := essentializePoint B y.property
      obtain ⟨e₂, he₂⟩ := exists_adaptedCoordEquiv hdim_essB y_ess
      let B₀ : Finset (ℙ K₂ (Dual K₂ (Fin (n + 1) → K₂))) := mapCentral e₂ (essentialize B)
      let H₀ : ℙ K₂ (Dual K₂ (Fin (n + 1) → K₂)) := projZeroHyperplane K₂ n
      have hH₀ : H₀ ∈ B₀ :=
        (mem_mapCentral_iff_exists e₂).mpr ⟨y_ess, mem_essentialize_iff.mpr ⟨y.val, y.property,
            rfl⟩, he₂⟩
      let φ₀ : Flat A ≃o Flat B₀ :=
        φ.trans ((flatOrderIsoEssentialize B).trans (flatOrderIsoMapCentral e₂ (essentialize B)))
      have hφ₀_x : (flatOrderIsoHyperplaneEquiv φ₀ x).val = H₀ := by
        apply hyperplane_injective
        have h1 := congrArg Flat.subspace (flatOrderIsoHyperplaneEquiv_ofHyperplane φ₀ x)
        rw [Flat.subspace_ofHyperplane] at h1
        have htot : φ₀ (Flat.ofHyperplane A x.property) = Flat.ofHyperplane B₀ hH₀ := by
          dsimp only [φ₀]
          rw [OrderIso.trans_apply, OrderIso.trans_apply,
            flatOrderIsoHyperplaneEquiv_ofHyperplane φ x,
            flatOrderIsoEssentialize_ofHyperplane B y.property,
            flatOrderIsoMapCentral_ofHyperplane e₂ (essentialize B)]
          apply Flat.ext
          rw [Flat.subspace_ofHyperplane, Flat.subspace_ofHyperplane, he₂]
        rw [htot, Flat.subspace_ofHyperplane] at h1
        exact h1.symm
      have hEssB₀ : IsEssentialCentral B₀ := by
        rw [isEssentialCentral_def, show B₀ = mapCentral e₂ (essentialize B) from rfl,
          center_mapCentral, (isEssentialCentral_def _).mp (isEssentialCentral_essentialize B),
          Submodule.map_bot]
      set B₀' := B₀.erase H₀
      set B₀'' := restrictCoordZero K₂ B₀
      let φ₀' : Flat (A.erase x.val) ≃o Flat B₀' :=
        (flatOrderIsoSubarrangement φ₀ (Finset.erase_subset x.val A)).trans
          (by rw [mapSubarrangement_erase φ₀ x.property A, mapSubarrangement_self, hφ₀_x])
      have hFB₀'_cent : IsFreeCentral B₀' := by
        let qeq : ((Fin m₂ → K₂) ⧸ center (B.erase y.val)) ≃ₗ[K₂] ((Fin m₂ → K₂) ⧸ center B) :=
          Submodule.quotEquivOfEq _ _ hcentB
        let e_er : ((Fin m₂ → K₂) ⧸ center (B.erase y.val)) ≃ₗ[K₂] (Fin (n + 1) → K₂) :=
          qeq.trans e₂
        have hqeq_mk : ∀ v : Fin m₂ → K₂,
            qeq ((center (B.erase y.val)).mkQ v) = (center B).mkQ v := fun v ↦
          Submodule.quotEquivOfEq_mk (center (B.erase y.val)) (center B) hcentB v
        have hpt_er : ∀ {J : ℙ K₂ (Dual K₂ (Fin m₂ → K₂))} (hJB' : J ∈ B.erase y.val)
            (hJB : J ∈ B),
            mapDual e_er (essentializePoint (B.erase y.val) hJB') =
              mapDual e₂ (essentializePoint B hJB) := fun {J} hJB' hJB ↦ by
          apply hyperplane_injective
          rw [SetLike.ext_iff]
          intro w
          rw [hyperplane_mapDual, hyperplane_mapDual, Submodule.mem_map, Submodule.mem_map]
          constructor
          · rintro ⟨q, hq, rfl⟩
            rw [hyperplane_essentializePoint, Submodule.mem_map] at hq
            obtain ⟨v, hv, rfl⟩ := hq
            refine ⟨(center B).mkQ v, ?_, ?_⟩
            · rw [hyperplane_essentializePoint, Submodule.mem_map]
              exact ⟨v, hv, rfl⟩
            · exact (congrArg e₂ (hqeq_mk v)).symm
          · rintro ⟨q, hq, rfl⟩
            rw [hyperplane_essentializePoint, Submodule.mem_map] at hq
            obtain ⟨v, hv, rfl⟩ := hq
            refine ⟨(center (B.erase y.val)).mkQ v, ?_, ?_⟩
            · rw [hyperplane_essentializePoint, Submodule.mem_map]
              exact ⟨v, hv, rfl⟩
            · exact congrArg e₂ (hqeq_mk v)
        have hmap_ess_er : mapCentral e_er (essentialize (B.erase y.val)) = B₀' := by
          ext J'
          rw [mem_mapCentral_iff_exists, Finset.mem_erase]
          constructor
          · rintro ⟨L, hL, rfl⟩
            obtain ⟨J, hJB', rfl⟩ := mem_essentialize_iff.mp hL
            obtain ⟨hJy, hJB⟩ := Finset.mem_erase.mp hJB'
            rw [hpt_er hJB' hJB]
            refine ⟨fun hEq ↦ hJy ?_,
              (mem_mapCentral_iff_exists e₂).mpr ⟨_, mem_essentialize_iff.mpr ⟨J, hJB, rfl⟩, rfl⟩⟩
            have h1 := congrArg hyperplane
              ((mapDual e₂).injective (hEq.trans he₂.symm))
            apply hyperplane_injective
            rw [SetLike.ext_iff]
            intro v
            constructor
            · intro hv
              have hmk : (center B).mkQ v ∈ hyperplane y_ess := by
                rw [← h1, hyperplane_essentializePoint, Submodule.mem_map]
                exact ⟨v, hv, rfl⟩
              rw [show y_ess = essentializePoint B y.property from rfl,
                hyperplane_essentializePoint, Submodule.mem_map] at hmk
              obtain ⟨u, hu, huv⟩ := hmk
              have hdiff : v - u ∈ center B := by
                rw [← Submodule.ker_mkQ (center B), LinearMap.mem_ker, map_sub, huv, sub_self]
              simpa using (hyperplane y.val).add_mem (center_le_hyperplane y.property hdiff) hu
            · intro hv
              have hmk : (center B).mkQ v ∈ hyperplane (essentializePoint B hJB) := by
                rw [h1, show y_ess = essentializePoint B y.property from rfl,
                  hyperplane_essentializePoint, Submodule.mem_map]
                exact ⟨v, hv, rfl⟩
              rw [hyperplane_essentializePoint, Submodule.mem_map] at hmk
              obtain ⟨u, hu, huv⟩ := hmk
              have hdiff : v - u ∈ center B := by
                rw [← Submodule.ker_mkQ (center B), LinearMap.mem_ker, map_sub, huv, sub_self]
              simpa using (hyperplane J).add_mem (center_le_hyperplane hJB hdiff) hu
          · rintro ⟨hne0, hJ'B₀⟩
            obtain ⟨L, hL, rfl⟩ := (mem_mapCentral_iff_exists e₂).mp hJ'B₀
            obtain ⟨J, hJB, rfl⟩ := mem_essentialize_iff.mp hL
            have hJy : J ≠ y.val := fun hEq ↦ hne0 (by subst hEq; exact he₂)
            have hJB' : J ∈ B.erase y.val := Finset.mem_erase.mpr ⟨hJy, hJB⟩
            exact ⟨essentializePoint (B.erase y.val) hJB',
              mem_essentialize_iff.mpr ⟨J, hJB', rfl⟩, hpt_er hJB' hJB⟩
        rw [← hmap_ess_er, isFreeCentral_mapCentral_iff, isFreeCentral_essentialize_iff]
        exact hFB'
      have hFB₀' : IsFreeCoord B₀' := (isFreeCentral_coord_iff B₀').mp hFB₀'_cent
      have hEssB₀' : IsEssentialCentral B₀' := by
        rw [isEssentialCentral_def]
        have hrk' : rank B₀' = n + 1 := by
          rw [← flatOrderIso_arrangement_rank_eq φ₀', rank_def, hcentA, ← rank_def, hrA, hr_eq]
        have hsum := rank_add_finrank_center B₀'
        rw [hrk', Module.finrank_fin_fun] at hsum
        exact Submodule.finrank_eq_zero.mp (by omega)
      set e := B₀'.card - B₀''.card
      obtain ⟨hFA'', dA, _, hdA2⟩ :=
          exists_exponents_add_of_isFreeCentral_of_erase x.property hFA hFA'
      have hdA_eq : dA = e := by
        have hs1 := hFA'.sum_exponents
        have hs2 := hFA''.sum_exponents
        rw [hdA2, Multiset.sum_add, Multiset.sum_singleton, hs2] at hs1
        have hc1 : (A.erase x.val).card = B₀'.card := flatOrderIso_card_eq φ₀'
        have hc2 : (restrictCentral A x.val).card = B₀''.card := by
          have hcR := card_restrictCentral_eq_of_flatOrderIso φ₀ x
          rw [hφ₀_x] at hcR
          rw [hcR, show B₀'' = restrictCoordZero K₂ B₀ from rfl, restrictCoordZero_def,
            card_mapCentral]
        omega
      have hexp_B₀' : coordExponents B₀' =
          exponents (essentialize (restrictCentral A x.val)) + {e} := by
        have hEssEq : exponents (essentialize (A.erase x.val)) = exponents (essentialize B₀') :=
          exponents_essentialize_eq_of_flatOrderIso_of_isFreeCentral φ₀' hFA' hFB₀'_cent
        have hfc0 : finrank K₂ ↥(center B₀') = 0 :=
          Submodule.finrank_eq_zero.mpr ((isEssentialCentral_def B₀').mp hEssB₀')
        have hB₀'_ess : exponents B₀' = exponents (essentialize B₀') := by
          rw [exponents_eq_replicate_zero_add_essentialize hFB₀'_cent, hfc0,
            Multiset.replicate_zero, zero_add]
        have hA'_ess : exponents (essentialize (A.erase x.val)) =
            exponents (essentialize (restrictCentral A x.val)) + {dA} := by
          have h1 := exponents_eq_replicate_zero_add_essentialize hFA'
          have h2 := exponents_eq_replicate_zero_add_essentialize hFA''
          have hfc1 : finrank K₁ (center (A.erase x.val)) = finrank K₁ (center A) := by rw [hcentA]
          have hfc2 : finrank K₁ (center (restrictCentral A x.val)) = finrank K₁ (center A) := by
            have ha := rank_add_finrank_center (restrictCentral A x.val)
            have hb := rank_add_finrank_center A
            have hc := rank_restrictCentral x.property
            have hd := Submodule.finrank_quotient_add_finrank (hyperplane x.val)
            rw [finrank_quotient_hyperplane x.val] at hd
            omega
          rw [hdA2, h2, hfc1, hfc2, add_assoc] at h1
          exact add_left_cancel h1.symm
        rw [← exponents_coord B₀', hB₀'_ess, ← hEssEq, hA'_ess, hdA_eq]
      have h1_mem_res : 1 ∈ exponents (essentialize (restrictCentral A x.val)) := by
        have hFreeRes : IsFreeCentral (essentialize (restrictCentral A x.val)) :=
          (isFreeCentral_essentialize_iff _).mpr hFA''
        refine hFreeRes.one_mem_exponents_of_nonempty
          (Finset.ne_empty_iff_nonempty.mp fun hem ↦ ?_)
        have hrkR := rank_restrictCentral x.property
        have hrkEss : rank (essentialize (restrictCentral A x.val)) =
            rank (restrictCentral A x.val) :=
          (flatOrderIso_arrangement_rank_eq (flatOrderIsoEssentialize _)).symm
        rw [hem, rank_empty] at hrkEss
        omega
      obtain ⟨θ, deg, k₀, hθd, hdet, hk₀_deg, hk₀_eul⟩ :=
        exists_saito_with_eulerDeriv hEssB₀' hFB₀'
      have hj₁_ex : ∃ j₁ : Fin (n + 1), j₁ ≠ k₀ ∧ deg j₁ = e := by
        have hmap_exp : Finset.univ.val.map deg =
            exponents (essentialize (restrictCentral A x.val)) + {e} := by
          rw [← coordExponents_eq_of_saito hθd hdet, hexp_B₀']
        by_cases he1 : e = 1
        · rw [he1] at hmap_exp ⊢
          have hcnt : 2 ≤ (Finset.univ.filter fun j : Fin (n + 1) ↦ deg j = 1).card := by
            obtain ⟨M₀, hM₀⟩ := Multiset.exists_cons_of_mem h1_mem_res
            have hc := congrArg (Multiset.count 1) hmap_exp
            rw [hM₀] at hc
            simp only [Multiset.count_add, Multiset.count_cons_self,
              Multiset.count_singleton_self] at hc
            have hcard_eq : (Finset.univ.filter fun j : Fin (n + 1) ↦ deg j = 1).card =
                Multiset.count 1 (Finset.univ.val.map deg) := by
              rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
                ← Finset.card_val, Finset.filter_val]
              congr 2
              ext j
              exact eq_comm
            omega
          have hk₀_in : k₀ ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ deg j = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_deg⟩
          have hpos : 0 < ((Finset.univ.filter fun j : Fin (n + 1) ↦ deg j = 1).erase k₀).card := by
            rw [Finset.card_erase_of_mem hk₀_in]
            omega
          obtain ⟨j₁, hj₁_mem⟩ := Finset.card_pos.mp hpos
          exact ⟨j₁, (Finset.mem_erase.mp hj₁_mem).1,
            (Finset.mem_filter.mp (Finset.mem_erase.mp hj₁_mem).2).2⟩
        · have he_mem : e ∈ Finset.univ.val.map deg := by
            rw [hmap_exp]
            exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self e))
          obtain ⟨j₁, _, hj₁_deg⟩ := Multiset.mem_map.mp he_mem
          exact ⟨j₁, fun hjk ↦ he1 (hj₁_deg.symm.trans (hjk ▸ hk₀_deg)), hj₁_deg⟩
      obtain ⟨j₁, hj₁_ne, hj₁_deg⟩ := hj₁_ex
      suffices hFB₀ : IsFreeCoord B₀ by
        have hFB₀C : IsFreeCentral B₀ := (isFreeCentral_coord_iff B₀).mpr hFB₀
        exact (isFreeCentral_essentialize_iff B).mp
          ((isFreeCentral_mapCentral_iff e₂ (essentialize B)).mp hFB₀C)
      by_cases hpiv : ∃ j₀ : Fin (n + 1), deg j₀ = e ∧ evalZeroAlgHom (θ j₀ (X 0)) ≠ 0
      · obtain ⟨j₀, hj₀_d, hj₀_nz⟩ := hpiv
        exact isFreeCoord_of_exists_pivot hH₀ hθd hdet hj₀_d hj₀_nz
      exfalso
      push Not at hpiv
      obtain ⟨q, hq_ne, hq_hom, hQ'_eq, hq_dvd⟩ :=
        exists_multiplicityQuot_dvd_evalZero_apply_X_zero B₀
      obtain ⟨p, hp_prime, g, B_P, Y, hBP_mem, hg, hYlt, hlocY, hH₀_BP⟩ :=
        exists_primeFlat_of_no_pivot hn_ge2 hEssB₀ hH₀ hθd hk₀_eul hj₁_ne hj₁_deg hpiv
          hq_ne hq_hom hq_dvd
      let X : Flat A := φ₀.symm Y
      have hXlt : X < ⊤ := by
        rw [show (⊤ : Flat A) = φ₀.symm ⊤ by simp]
        exact φ₀.symm.lt_iff_lt.mpr hYlt
      have hrkX_lt : X.rank < r := by
        rw [← hrA, ← Flat.rank_top A]
        exact Flat.rank_lt_of_lt hXlt
      have hx_loc : x.val ∈ localize A X.subspace := by
        rw [mem_localize_iff]
        refine ⟨x.property, (Flat.ofHyperplane_le_iff x.property).mp ?_⟩
        rw [← φ₀.le_iff_le, flatOrderIsoHyperplaneEquiv_ofHyperplane φ₀ x]
        have hEqpt : flatOrderIsoHyperplaneEquiv φ₀ x = ⟨H₀, hH₀⟩ := Subtype.ext hφ₀_x
        rw [hEqpt, OrderIso.apply_symm_apply, Flat.ofHyperplane_le_iff hH₀]
        exact (mem_localize_iff.mp (hlocY.symm ▸ hH₀_BP)).2
      have hmap_locX : mapSubarrangement φ₀ (localize A X.subspace) = B_P := by
        rw [← hlocY]
        ext J'
        rw [mem_mapSubarrangement_iff, mem_localize_iff]
        constructor
        · rintro ⟨J, hJA, hJloc, rfl⟩
          have hleX := (Flat.ofHyperplane_le_iff hJA).mpr (mem_localize_iff.mp hJloc).2
          have hleY : Flat.ofHyperplane B₀ (flatOrderIsoHyperplaneEquiv φ₀ ⟨J, hJA⟩).property ≤
              Y := by
            rw [← flatOrderIsoHyperplaneEquiv_ofHyperplane φ₀ ⟨J, hJA⟩,
              show Y = φ₀ X from (φ₀.apply_symm_apply Y).symm]
            exact φ₀.le_iff_le.mpr hleX
          exact ⟨(flatOrderIsoHyperplaneEquiv φ₀ ⟨J, hJA⟩).property,
            (Flat.ofHyperplane_le_iff _).mp hleY⟩
        · rintro ⟨hJ'B₀, hleY⟩
          let z := (flatOrderIsoHyperplaneEquiv φ₀).symm ⟨J', hJ'B₀⟩
          refine ⟨z.val, z.property, mem_localize_iff.mpr ⟨z.property,
              (Flat.ofHyperplane_le_iff z.property).mp ?_⟩,
            congrArg Subtype.val ((flatOrderIsoHyperplaneEquiv φ₀).apply_symm_apply _)⟩
          rw [← φ₀.le_iff_le, flatOrderIsoHyperplaneEquiv_ofHyperplane φ₀ z,
            (flatOrderIsoHyperplaneEquiv φ₀).apply_symm_apply, OrderIso.apply_symm_apply]
          exact (Flat.ofHyperplane_le_iff hJ'B₀).mpr hleY
      let φ_loc : Flat (localize A X.subspace) ≃o Flat B_P :=
        (flatOrderIsoSubarrangement φ₀ (localize_subset A X.subspace)).trans
          (hmap_locX ▸ OrderIso.refl _)
      let x_loc : ↥(localize A X.subspace) := ⟨x.val, hx_loc⟩
      have hφ_loc_x : (flatOrderIsoHyperplaneEquiv φ_loc x_loc).val = H₀ := by
        apply hyperplane_injective
        have h1 := congrArg Flat.subspace (flatOrderIsoHyperplaneEquiv_ofHyperplane φ_loc x_loc)
        rw [Flat.subspace_ofHyperplane] at h1
        have hsub_eq : (φ_loc (Flat.ofHyperplane (localize A X.subspace) hx_loc)).subspace =
            (φ₀ (Flat.ofHyperplane A x.property)).subspace := by
          have hcast : ∀ {S₁ S₂ : Finset (ℙ K₂ (Dual K₂ (Fin (n + 1) → K₂)))} (h : S₁ = S₂)
              (Z : Flat S₁), ((h ▸ OrderIso.refl (Flat S₁) : Flat S₁ ≃o Flat S₂) Z).subspace =
              Z.subspace := by
            rintro S₁ _ rfl Z
            rfl
          dsimp only [φ_loc]
          rw [OrderIso.trans_apply, hcast hmap_locX, subspace_flatOrderIsoSubarrangement]
          congr 2
          apply Flat.ext
          simp [Flat.subspace_ofHyperplane]
        rw [hsub_eq, flatOrderIsoHyperplaneEquiv_ofHyperplane φ₀ x,
          Flat.subspace_ofHyperplane, hφ₀_x] at h1
        exact h1.symm
      have hFA_loc : IsFreeCentral (localize A X.subspace) :=
        hFA.localize_of_arbitrary X.subspace
      have hFA'_loc : IsFreeCentral ((localize A X.subspace).erase x_loc.val) := by
        have her : (localize A X.subspace).erase x.val = localize (A.erase x.val) X.subspace := by
          ext J; simp only [Finset.mem_erase, mem_localize_iff]; tauto
        rw [her]
        exact hFA'.localize_of_arbitrary X.subspace
      have hFB'_loc : IsFreeCentral (B_P.erase (flatOrderIsoHyperplaneEquiv φ_loc x_loc).val) := by
        rw [hφ_loc_x]
        have her : B_P.erase H₀ = localize B₀' Y.subspace := by
          rw [← hlocY]
          ext J; simp only [B₀', Finset.mem_erase, mem_localize_iff]; tauto
        rw [her]
        exact hFB₀'_cent.localize_of_arbitrary Y.subspace
      have hFBP_cent : IsFreeCentral B_P :=
        ih X.rank hrkX_lt φ_loc x_loc (rank_localize_flat X) hFA_loc hFA'_loc hFB'_loc
      have hFBP : IsFreeCoord B_P := (isFreeCentral_coord_iff B_P).mp hFBP_cent
      have hFBP' : IsFreeCoord (B_P.erase H₀) := by
        rw [← isFreeCentral_coord_iff, ← hφ_loc_x]
        exact hFB'_loc
      exact false_of_primeFlat_isFreeCoord (fun j ↦ (hθd j).1) hdet hq_ne hQ'_eq hp_prime
        hBP_mem hg hH₀_BP hFBP hFBP'
    · have hnotB : ¬ center (B.erase y.val) ≤ hyperplane y.val := by
        rw [← hmap_er]
        exact mt (center_mapSubarrangement_le_hyperplane_iff φ
          (Finset.erase_subset x.val A) x.property).mp hle
      obtain ⟨e_sp, he_sp⟩ := exists_equiv_prod_restrict_erase_of_not_center_le hnotB
      have hFB'' : IsFreeCentral (restrictCentral B y.val) :=
        isFreeCentral_of_prodCentral_empty (V₂ := K₂)
          (he_sp ▸ (isFreeCentral_mapCentral_iff e_sp (B.erase y.val)).mpr hFB')
      have hExpB' : exponents (B.erase y.val) = exponents (restrictCentral B y.val) + {0} := by
        rw [← exponents_mapCentral e_sp (B.erase y.val), he_sp,
          exponents_prodCentral hFB'' (isFreeCentral_empty (V := K₂)), exponents_empty,
          Module.finrank_self]
        rfl
      exact isFreeCentral_of_erase_of_restrict y.property hFB' hFB'' hExpB' rfl

end AbeStep

end Helpers

/-- **Abe's Combinatorial One-Step Addition Theorem**: let `φ : Flat A ≃o Flat B` be an order
isomorphism of intersection lattices between central hyperplane arrangements `A` in `V₁` over `K₁`
and `B` in `V₂` over `K₂` (over arbitrary fields and finite-dimensional ambient vector spaces),
and let `x : A` be a hyperplane of `A`. If `A`, `A \ {x}`, and
`B \ {flatOrderIsoHyperplaneEquiv φ x}` are all free, then `B` is free. -/
theorem isFreeCentral_of_flatOrderIso_of_isFreeCentral_erase
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    [DecidableEq (ℙ K₁ (Dual K₁ V₁))] [DecidableEq (ℙ K₂ (Dual K₂ V₂))]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) (x : A)
    (hFA : IsFreeCentral A) (hFA' : IsFreeCentral (A.erase x.val))
    (hFB' : IsFreeCentral (B.erase (flatOrderIsoHyperplaneEquiv φ x).val)) :
    IsFreeCentral B := by
  classical
  let e₁ := (Module.finBasis K₁ V₁).equivFun
  let e₂ := (Module.finBasis K₂ V₂).equivFun
  let A₀ := mapCentral e₁ A
  let B₀ := mapCentral e₂ B
  let ψ : Flat A₀ ≃o Flat B₀ :=
    (flatOrderIsoMapCentral e₁ A).symm.trans (φ.trans (flatOrderIsoMapCentral e₂ B))
  let x₀ : A₀ := ⟨mapDual e₁ x.val, (mem_mapCentral_iff_exists e₁).mpr ⟨x.val, x.property, rfl⟩⟩
  have hψ_x₀ : (flatOrderIsoHyperplaneEquiv ψ x₀).val =
      mapDual e₂ (flatOrderIsoHyperplaneEquiv φ x).val := by
    apply hyperplane_injective
    have h1 := congrArg Flat.subspace (flatOrderIsoHyperplaneEquiv_ofHyperplane ψ x₀)
    rw [Flat.subspace_ofHyperplane] at h1
    have hs1 : (flatOrderIsoMapCentral e₁ A).symm (Flat.ofHyperplane A₀ x₀.property) =
        Flat.ofHyperplane A x.property := by
      apply (flatOrderIsoMapCentral e₁ A).injective
      rw [OrderIso.apply_symm_apply, flatOrderIsoMapCentral_ofHyperplane e₁ A x.property]
    have htot : ψ (Flat.ofHyperplane A₀ x₀.property) =
        Flat.ofHyperplane B₀
          ((mem_mapCentral_iff_exists e₂).mpr
            ⟨_, (flatOrderIsoHyperplaneEquiv φ x).property, rfl⟩) := by
      dsimp only [ψ]
      rw [OrderIso.trans_apply, OrderIso.trans_apply, hs1,
        flatOrderIsoHyperplaneEquiv_ofHyperplane φ x,
        flatOrderIsoMapCentral_ofHyperplane e₂ B (flatOrderIsoHyperplaneEquiv φ x).property]
    rw [htot, Flat.subspace_ofHyperplane] at h1
    exact h1.symm
  have hFA₀ : IsFreeCentral A₀ := (isFreeCentral_mapCentral_iff e₁ A).mpr hFA
  have hFA₀' : IsFreeCentral (A₀.erase x₀.val) := by
    have her : A₀.erase x₀.val = mapCentral e₁ (A.erase x.val) := by
      simpa [A₀, x₀] using (mapCentral_erase e₁ A x.val).symm
    rw [her, isFreeCentral_mapCentral_iff]
    exact hFA'
  have hFB₀' : IsFreeCentral (B₀.erase (flatOrderIsoHyperplaneEquiv ψ x₀).val) := by
    have her : B₀.erase (mapDual e₂ (flatOrderIsoHyperplaneEquiv φ x).val) =
        mapCentral e₂ (B.erase (flatOrderIsoHyperplaneEquiv φ x).val) := by
      simpa [B₀] using (mapCentral_erase e₂ B (flatOrderIsoHyperplaneEquiv φ x).val).symm
    rw [hψ_x₀, her, isFreeCentral_mapCentral_iff]
    exact hFB'
  exact (isFreeCentral_mapCentral_iff e₂ B).mp
    (isFreeCoord_of_flatOrderIso_erase_step (rank A₀) ψ x₀ rfl hFA₀ hFA₀' hFB₀')

end HyperplaneArrangement
