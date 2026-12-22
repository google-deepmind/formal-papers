/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.DifferentialGalois.AutonomousDerivation

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Logarithmic-Derivative Descent for Autonomous Skew-Exponential Extensions

This module establishes the logarithmic-derivative descent theorem for autonomous skew-exponential
differential systems `x' = f(x)`, `y' = g(x) y` over an algebraically closed constant field `C` of
characteristic zero (`Derivation.exists_ratFunc_logDeriv_of_deriv_eq_nsmul_mul`):

If `(M, D_M) ⊆ (E, D_E)` are differential fields extending `(C, 0)`, `f, g : RatFunc C` (`f ≠ 0`)
with `f` satisfying Rosenlicht's exact or logarithmic-derivative criterion, `x : E` is
transcendental over `M` with `D_E x = f(x)`, and `M⟮x⟯` contains a nonzero element `z` satisfying
`D_E z = m * g(x) * z` for some positive integer `m : ℕ`, then there exist `m' : ℕ` (`0 < m'`),
`b : C`, and `v : RatFunc C` (`v ≠ 0`) such that
`(RatFunc.C b + (m' : ℤ) • g) / f = v⁻¹ * RatFunc.deriv v`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Derivation.exists_ratFunc_logDeriv_of_deriv_eq_nsmul_mul`: logarithmic-derivative descent for
  autonomous skew-exponential differential extensions over an algebraically closed field of
  characteristic zero.

## References

* M. Rosenlicht, *The nonminimality of the differential closure*, Pacific J. Math. **52** (1974),
  529–537, `doi:10.2140/pjm.1974.52.529`.
* M. Rosenlicht, *Integration in finite terms*, Amer. Math. Monthly **79** (1972), 963–972,
  `doi:10.2307/2318066`.
* Partha Kumbhakar, Varadharaj Ravi Srinivasan, *A note on internality of certain differential
  systems*, arXiv:2509.02439 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin Polynomial

noncomputable section

namespace Derivation

section SkewExponentialLogDerivDescent

private lemma ratFunc_C_ne_zero {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    (RatFunc.C a : RatFunc K) ≠ 0 :=
  (map_ne_zero RatFunc.C).mpr ha

private lemma exists_root_of_isAlgClosed_aeval_eq_zero {C M : Type*} [Field C] [IsAlgClosed C]
    [Field M] (φ : C →+* M) {γ : M} {p : C[X]} (hp0 : p ≠ 0) (hp : p.eval₂ φ γ = 0) :
    γ ∈ Set.range φ := by
  let p_mon := Polynomial.C p.leadingCoeff⁻¹ * p
  have hp_mon : p_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  have hev : p_mon.eval₂ φ γ = 0 := by simp [p_mon, Polynomial.eval₂_mul, hp]
  rw [(IsAlgClosed.splits p_mon).eq_prod_roots_of_monic hp_mon, Polynomial.eval₂_multiset_prod,
    Multiset.map_map] at hev
  obtain ⟨r, _, hrx⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev)
  simp only [Function.comp_apply, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hrx
  exact ⟨r, (sub_eq_zero.mp hrx).symm⟩

private lemma transcendental_of_notMem_range {C K₀ : Type*} [Field C] [IsAlgClosed C]
    [Field K₀] [Algebra C K₀] {γ : K₀} (hnot : γ ∉ Set.range (algebraMap C K₀)) :
    Transcendental C γ :=
  fun ⟨p, hp0, hp⟩ ↦ hnot (exists_root_of_isAlgClosed_aeval_eq_zero (algebraMap C K₀) hp0
    (by rwa [Polynomial.eval₂_eq_eval_map, Polynomial.eval_map_algebraMap]))

private lemma prod_algHom_X_sub_C_eq_minpoly_pow
    {K F E : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] [FiniteDimensional K F]
    [Field E] [IsAlgClosed E] [Algebra K E] (x : F) :
    ∏ σ : F →ₐ[K] E, (Polynomial.X - Polynomial.C (σ x) : E[X]) =
      ((minpoly K x).map (algebraMap K E)) ^ Module.finrank K⟮x⟯ F := by
  classical
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  have h1 : ∏ σ : F →ₐ[K] E, (Polynomial.X - Polynomial.C (σ x) : E[X]) =
      ((@Finset.univ _ (PowerBasis.AlgHom.fintype pb)).prod
        fun τ : K⟮x⟯ →ₐ[K] E ↦ (Polynomial.X - Polynomial.C (τ pb.gen) : E[X])) ^
        Module.finrank K⟮x⟯ F := by
    let _ : Fintype (K⟮x⟯ →ₐ[K] E) := PowerBasis.AlgHom.fintype pb
    have _ : FiniteDimensional K⟮x⟯ F := FiniteDimensional.right K K⟮x⟯ F
    rw [Fintype.prod_equiv algHomEquivSigma
      (fun σ : F →ₐ[K] E ↦ (Polynomial.X - Polynomial.C (σ x) : E[X]))
      (fun σ ↦ (Polynomial.X - Polynomial.C (σ.1 pb.gen) : E[X])) (fun _ ↦ rfl),
      ← Finset.univ_sigma_univ, Finset.prod_sigma, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    let _ : Algebra K⟮x⟯ E := τ.toRingHom.toAlgebra
    simp_rw [Finset.prod_const]
    congr 1
    exact AlgHom.card K⟮x⟯ F E
  rw [h1]
  congr 1
  have hmin_eq : minpoly K pb.gen = minpoly K x :=
    (minpoly.algebraMap_eq (algebraMap K⟮x⟯ F).injective pb.gen).symm
  rw [@Fintype.prod_equiv (K⟮x⟯ →ₐ[K] E) _ _ (PowerBasis.AlgHom.fintype pb) _ _ pb.liftEquiv'
    (fun τ ↦ (Polynomial.X - Polynomial.C (τ pb.gen) : E[X]))
    (fun r ↦ (Polynomial.X - Polynomial.C (r : E) : E[X])) (fun _ ↦ rfl), hmin_eq,
    Finset.prod_mem_multiset ((minpoly K x).aroots E)
      (fun r : {y // y ∈ (minpoly K x).aroots E} ↦ Polynomial.X - Polynomial.C (r : E))
      (fun r : E ↦ Polynomial.X - Polynomial.C r) (fun _ ↦ rfl),
    Polynomial.aroots_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots (minpoly.irreducible hx).separable.map)]
  exact ((IsAlgClosed.splits ((minpoly K x).map (algebraMap K E))).eq_prod_roots_of_monic
    ((minpoly.monic hx).map _)).symm

private def constSubfieldMapC {C K₀ : Type*} [CommSemiring C] [Field K₀] [Algebra C K₀]
    (D₀ : Derivation C K₀ K₀) : C →+* D₀.constantSubfield where
  toFun a := ⟨algebraMap C K₀ a, mem_constantSubfield_iff.mpr (D₀.map_algebraMap a)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

private lemma exists_poly_rel_of_logDeriv_eq {C K₀ : Type*} [Field C] [Field K₀] [CharZero K₀]
    [Algebra C K₀] [DecidableEq K₀]
    (D₀ : Derivation C K₀ K₀) {f g : RatFunc C} {m : ℕ} {lc : K₀} (S : Finset K₀) (k : K₀ → ℤ)
    (hk_ne : ∀ γ ∈ S, k γ ≠ 0)
    (hlog : RatFunc.C (D₀ lc / lc) + ∑ γ ∈ S, RatFunc.C (k γ : K₀) *
        ((RatFunc.mapFieldHom (algebraMap C K₀) f - RatFunc.C (D₀ γ)) /
          (RatFunc.X - RatFunc.C γ)) =
      (m : RatFunc K₀) * RatFunc.mapFieldHom (algebraMap C K₀) g) :
    let f_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) f
    let g_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) g
    let P_S : K₀[X] := ∏ δ ∈ S, (Polynomial.X - Polynomial.C δ)
    let P_erase (δ : K₀) : K₀[X] := ∏ η ∈ S.erase δ, (Polynomial.X - Polynomial.C η)
    (Polynomial.C (D₀ lc / lc) * f_K₀.denom * g_K₀.denom * P_S +
      ∑ δ ∈ S, Polynomial.C (k δ : K₀) * (f_K₀.num - Polynomial.C (D₀ δ) * f_K₀.denom) *
        g_K₀.denom * P_erase δ =
      Polynomial.C (m : K₀) * g_K₀.num * f_K₀.denom * P_S) ∧
    (∀ γ ∈ S, ∀ (hγ_tr : Transcendental C γ), D₀ γ = evalTranscendentalHom hγ_tr f) := by
  let f_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) f
  let g_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) g
  let P_S : K₀[X] := ∏ δ ∈ S, (Polynomial.X - Polynomial.C δ)
  let P_erase (δ : K₀) : K₀[X] := ∏ η ∈ S.erase δ, (Polynomial.X - Polynomial.C η)
  have hpoly : Polynomial.C (D₀ lc / lc) * f_K₀.denom * g_K₀.denom * P_S +
      ∑ δ ∈ S, Polynomial.C (k δ : K₀) * (f_K₀.num - Polynomial.C (D₀ δ) * f_K₀.denom) *
        g_K₀.denom * P_erase δ =
      Polynomial.C (m : K₀) * g_K₀.num * f_K₀.denom * P_S := by
    apply RatFunc.algebraMap_injective K₀
    have hfd_ne := RatFunc.algebraMap_ne_zero f_K₀.denom_ne_zero
    have hgd_ne := RatFunc.algebraMap_ne_zero g_K₀.denom_ne_zero
    have hsum_rf : (∑ δ ∈ S, RatFunc.C (k δ : K₀) *
        ((f_K₀ - RatFunc.C (D₀ δ)) / (RatFunc.X - RatFunc.C δ))) *
        (algebraMap K₀[X] (RatFunc K₀) f_K₀.denom *
          algebraMap K₀[X] (RatFunc K₀) g_K₀.denom *
          algebraMap K₀[X] (RatFunc K₀) P_S) =
        algebraMap K₀[X] (RatFunc K₀) (∑ δ ∈ S, Polynomial.C (k δ : K₀) *
          (f_K₀.num - Polynomial.C (D₀ δ) * f_K₀.denom) * g_K₀.denom * P_erase δ) := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      have hf_sub : f_K₀ - RatFunc.C (D₀ δ) =
          algebraMap K₀[X] (RatFunc K₀) (f_K₀.num - Polynomial.C (D₀ δ) * f_K₀.denom) /
            algebraMap K₀[X] (RatFunc K₀) f_K₀.denom := by
        conv_lhs => arg 1; rw [← f_K₀.num_div_denom]
        rw [map_sub, map_mul, RatFunc.algebraMap_C]
        field_simp [hfd_ne]
      have hXδ : algebraMap K₀[X] (RatFunc K₀) (Polynomial.X - Polynomial.C δ) =
          RatFunc.X - RatFunc.C δ := by
        rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      change RatFunc.C (k δ : K₀) * ((f_K₀ - RatFunc.C (D₀ δ)) / (RatFunc.X - RatFunc.C δ)) *
          (algebraMap K₀[X] (RatFunc K₀) f_K₀.denom * algebraMap K₀[X] (RatFunc K₀) g_K₀.denom *
            algebraMap K₀[X] (RatFunc K₀) (∏ η ∈ S, (Polynomial.X - Polynomial.C η))) = _
      rw [hf_sub, ← Finset.mul_prod_erase S _ hδ]
      simp only [map_mul, RatFunc.algebraMap_C, hXδ]
      field_simp [hfd_ne, RatFunc.X_sub_C_ne_zero δ]
      rfl
    have hmul := congrArg (· * (algebraMap K₀[X] (RatFunc K₀) f_K₀.denom *
      algebraMap K₀[X] (RatFunc K₀) g_K₀.denom * algebraMap K₀[X] (RatFunc K₀) P_S)) hlog
    rw [add_mul, hsum_rf] at hmul
    have hrhs : (m : RatFunc K₀) * g_K₀ * (algebraMap K₀[X] (RatFunc K₀) f_K₀.denom *
        algebraMap K₀[X] (RatFunc K₀) g_K₀.denom * algebraMap K₀[X] (RatFunc K₀) P_S) =
        algebraMap K₀[X] (RatFunc K₀)
          (Polynomial.C (m : K₀) * g_K₀.num * f_K₀.denom * P_S) := by
      conv_lhs => arg 1; arg 2; rw [← g_K₀.num_div_denom]
      simp only [map_mul, RatFunc.algebraMap_C]
      rw [← _root_.map_natCast (algebraMap K₀ (RatFunc K₀)), RatFunc.algebraMap_eq_C]
      field_simp [hgd_ne]
    rw [hrhs] at hmul
    simpa only [map_add, map_mul, RatFunc.algebraMap_C, mul_assoc] using hmul
  refine ⟨hpoly, fun γ hγ hγ_tr ↦ ?_⟩
  have hev := congrArg (Polynomial.eval γ) hpoly
  have hP0 : P_S.eval γ = 0 := by
    dsimp [P_S]
    rw [← Finset.mul_prod_erase S _ hγ]
    simp
  have hsum_ev : (∑ δ ∈ S, Polynomial.C (k δ : K₀) *
      (f_K₀.num - Polynomial.C (D₀ δ) * f_K₀.denom) * g_K₀.denom * P_erase δ).eval γ =
      (k γ : K₀) * (f_K₀.num.eval γ - D₀ γ * f_K₀.denom.eval γ) *
        g_K₀.denom.eval γ * (P_erase γ).eval γ := by
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single γ]
    · simp
    · intro δ _ hδγ
      rw [Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hδγ.symm, hγ⟩) (by simp), mul_zero]
    · intro hn; exact (hn hγ).elim
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hP0, mul_zero,
    zero_add, hsum_ev] at hev
  have hP_er_ne : (P_erase γ).eval γ ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun δ hδ ↦ by
      simpa [sub_eq_zero] using (Finset.ne_of_mem_erase hδ).symm
  have hgd_ev_ne : g_K₀.denom.eval γ ≠ 0 := by
    rw [RatFunc.denom_mapFieldHom, Polynomial.eval_map_algebraMap]
    exact fun h0 ↦ hγ_tr ⟨g.denom, g.denom_ne_zero, h0⟩
  have hfd_ev_ne : f_K₀.denom.eval γ ≠ 0 := by
    rw [RatFunc.denom_mapFieldHom, Polynomial.eval_map_algebraMap]
    exact fun h0 ↦ hγ_tr ⟨f.denom, f.denom_ne_zero, h0⟩
  have hsub0 : f_K₀.num.eval γ - D₀ γ * f_K₀.denom.eval γ = 0 := by
    have hprod_ne : (k γ : K₀) * g_K₀.denom.eval γ * (P_erase γ).eval γ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (hk_ne γ hγ)) hgd_ev_ne) hP_er_ne
    exact (mul_eq_zero.mp (by linear_combination hev :
      (f_K₀.num.eval γ - D₀ γ * f_K₀.denom.eval γ) *
        ((k γ : K₀) * g_K₀.denom.eval γ * (P_erase γ).eval γ) = 0)).resolve_right hprod_ne
  rw [eq_div_of_mul_eq hfd_ev_ne (sub_eq_zero.mp hsub0).symm, RatFunc.num_mapFieldHom,
    RatFunc.denom_mapFieldHom, Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap,
    evalTranscendentalHom_eq_div]

private lemma minpoly_root_of_evalTranscendentalHom_eq
    {C K₀ : Type*} [Field C]
    [Field K₀] [CharZero K₀] [IsAlgClosed K₀] [Algebra C K₀]
    {D₀ : Derivation C K₀ K₀} {θ₀ : K₀} (hDθ₀_ne : D₀ θ₀ ≠ 0)
    {u : RatFunc C} (hdu_ne : RatFunc.deriv u ≠ 0)
    {γ : K₀} (hγ_tr : Transcendental C γ)
    (ht_eq_L₁ : (D₀.constantSubfield)⟮evalTranscendentalHom hγ_tr u⟯ =
      (D₀.constantSubfield)⟮θ₀⟯) :
    let C₀ := D₀.constantSubfield
    let L₁ : IntermediateField C₀ K₀ := C₀⟮θ₀⟯
    let u_K₀ : RatFunc K₀ := RatFunc.mapFieldHom (algebraMap C K₀) u
    let t_γ : K₀ := evalTranscendentalHom hγ_tr u
    ∃ κ_γ : K₀, κ_γ ≠ 0 ∧ IsIntegral L₁ γ ∧
      algebraMap K₀[X] (RatFunc K₀) ((minpoly L₁ γ).map (algebraMap L₁ K₀)) =
        RatFunc.C κ_γ * algebraMap K₀[X] (RatFunc K₀) u_K₀.denom *
          (u_K₀ - RatFunc.C t_γ) := by
  classical
  -- Step 1: Verify transcendence of `u_C₀` and `t_γ` over `C₀` to build `C₀⟮u_C₀⟯ ≃ₐ[C₀] L₁`.
  let C₀ := D₀.constantSubfield
  have _ : IsAlgClosed C₀ := isAlgClosed_constantSubfield D₀
  let L₁ : IntermediateField C₀ K₀ := C₀⟮θ₀⟯
  let u_K₀ : RatFunc K₀ := RatFunc.mapFieldHom (algebraMap C K₀) u
  let t_γ : K₀ := evalTranscendentalHom hγ_tr u
  let constMapC : C →+* C₀ := constSubfieldMapC D₀
  let u_C₀ : RatFunc C₀ := RatFunc.mapFieldHom constMapC u
  have hu_C₀_notC : ¬ ∃ c₀ : C₀, u_C₀ = RatFunc.C c₀ := by
    rintro ⟨c₀, hc₀⟩
    have hd0 : RatFunc.deriv u_C₀ = 0 := by rw [hc₀, RatFunc.deriv_C]
    rw [RatFunc.deriv_mapFieldHom] at hd0
    exact hdu_ne ((map_eq_zero (RatFunc.mapFieldHom constMapC)).mp hd0)
  have ht_mem : t_γ ∈ L₁ := by
    change t_γ ∈ C₀⟮θ₀⟯
    rw [← ht_eq_L₁]
    exact IntermediateField.mem_adjoin_simple_self C₀ t_γ
  let t_L₁ : L₁ := ⟨t_γ, ht_mem⟩
  have ht_tr_C₀ : Transcendental C₀ t_γ := by
    rintro ⟨p, hp0, hp⟩
    obtain ⟨r, hr⟩ := exists_root_of_isAlgClosed_aeval_eq_zero (algebraMap C₀ K₀) hp0
      (by rwa [Polynomial.eval₂_eq_eval_map, Polynomial.eval_map_algebraMap])
    have hsub : C₀⟮t_γ⟯ ≤ ⊥ := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact IntermediateField.mem_bot.mpr ⟨r, hr⟩
    obtain ⟨r', hr'⟩ := IntermediateField.mem_bot.mp
      (hsub (ht_eq_L₁.symm ▸ IntermediateField.mem_adjoin_simple_self C₀ θ₀))
    exact hDθ₀_ne (hr' ▸ mem_constantSubfield_iff.mp r'.property)
  have ht_L₁_tr : Transcendental C₀ t_L₁ := fun ⟨p, hp0, hp⟩ ↦ ht_tr_C₀ ⟨p, hp0, by
    have h1 := congrArg L₁.val.toRingHom hp
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    simpa [Polynomial.aeval_def] using h1⟩
  have hu_C₀_tr : Transcendental C₀ u_C₀ := RatFunc.transcendental_of_ne_C u_C₀ hu_C₀_notC
  have ht_eq_map : (IntermediateField.adjoin C₀ ({t_L₁} : Set L₁)).map L₁.val = C₀⟮t_γ⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have ht_L₁_top : C₀⟮t_L₁⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy' : (y : K₀) ∈ C₀⟮t_γ⟯ := ht_eq_L₁.symm ▸ y.property
    rw [← ht_eq_map, IntermediateField.mem_map] at hy'
    obtain ⟨y', hy'mem, hy'eq⟩ := hy'
    exact Subtype.ext hy'eq ▸ hy'mem
  let e_u_to_L₁ : C₀⟮u_C₀⟯ ≃ₐ[C₀] L₁ :=
    ((RatFunc.algEquivOfTranscendental u_C₀ hu_C₀_tr).symm.trans
      (RatFunc.algEquivOfTranscendental t_L₁ ht_L₁_tr)).trans
      ((IntermediateField.equivOfEq ht_L₁_top).trans IntermediateField.topEquiv)
  -- Step 2: Transport the irreducible minimal polynomial of `X` over `C₀⟮u_C₀⟯` to `L₁[X]`.
  let H_min : L₁[X] := (u_C₀.minpolyX C₀⟮u_C₀⟯).map e_u_to_L₁.toRingEquiv.toRingHom
  have hH_irr : Irreducible H_min :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e_u_to_L₁.toRingEquiv).toMulEquiv).mpr
      (u_C₀.irreducible_minpolyX hu_C₀_notC)
  have h_gen_val : (algebraMap L₁ K₀)
      (e_u_to_L₁ (algebraMap (Algebra.adjoin C₀ ({u_C₀} : Set (RatFunc C₀))) C₀⟮u_C₀⟯
        ⟨u_C₀, Algebra.self_mem_adjoin_singleton C₀ u_C₀⟩)) = t_γ := by
    have hgen_eq : (algebraMap (Algebra.adjoin C₀ ({u_C₀} : Set (RatFunc C₀))) C₀⟮u_C₀⟯
        ⟨u_C₀, Algebra.self_mem_adjoin_singleton C₀ u_C₀⟩) =
        IntermediateField.AdjoinSimple.gen C₀ u_C₀ := rfl
    rw [hgen_eq]
    have hstep1 : ((RatFunc.algEquivOfTranscendental u_C₀ hu_C₀_tr).symm
        (IntermediateField.AdjoinSimple.gen C₀ u_C₀)) = RatFunc.X :=
      RatFunc.algEquivOfTranscendental_symm_gen u_C₀ hu_C₀_tr
    have hstep3 : (e_u_to_L₁ (IntermediateField.AdjoinSimple.gen C₀ u_C₀) : L₁) = t_L₁ := by
      dsimp [e_u_to_L₁]
      rw [hstep1]
      exact RatFunc.algEquivOfTranscendental_X t_L₁ ht_L₁_tr
    rw [hstep3]
    rfl
  have hH_map_eq : H_min.map (algebraMap L₁ K₀) = u_K₀.num - Polynomial.C t_γ * u_K₀.denom := by
    have hnum_map : u_C₀.num.map (algebraMap C₀ K₀) = u_K₀.num := by
      rw [RatFunc.num_mapFieldHom, RatFunc.num_mapFieldHom, Polynomial.map_map]
      rfl
    have hden_map : u_C₀.denom.map (algebraMap C₀ K₀) = u_K₀.denom := by
      rw [RatFunc.denom_mapFieldHom, RatFunc.denom_mapFieldHom, Polynomial.map_map]
      rfl
    have hcomp : ((algebraMap L₁ K₀).comp (e_u_to_L₁ : C₀⟮u_C₀⟯ →+* L₁)).comp
        (algebraMap C₀ C₀⟮u_C₀⟯) = algebraMap C₀ K₀ :=
      RingHom.ext fun a ↦ congrArg Subtype.val (e_u_to_L₁.commutes a)
    dsimp [H_min]
    rw [Polynomial.map_map, RatFunc.minpolyX, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_map, Polynomial.map_map]
    change u_C₀.num.map (((algebraMap L₁ K₀).comp (e_u_to_L₁ : C₀⟮u_C₀⟯ →+* L₁)).comp
        (algebraMap C₀ C₀⟮u_C₀⟯)) -
      Polynomial.C ((algebraMap L₁ K₀) (e_u_to_L₁ _)) *
      u_C₀.denom.map (((algebraMap L₁ K₀).comp (e_u_to_L₁ : C₀⟮u_C₀⟯ →+* L₁)).comp
        (algebraMap C₀ C₀⟮u_C₀⟯)) = _
    rw [hcomp, h_gen_val, hnum_map, hden_map]
  -- Step 3: Show `γ` is a root of `H_min`, normalize to `minpoly L₁ γ`, and pass to `RatFunc K₀`.
  have hH_aeval : Polynomial.aeval γ H_min = 0 := by
    have hev : Polynomial.aeval γ (H_min.map (algebraMap L₁ K₀)) = 0 := by
      rw [hH_map_eq, map_sub, map_mul, Polynomial.aeval_C, RatFunc.num_mapFieldHom,
        RatFunc.denom_mapFieldHom, Polynomial.aeval_map_algebraMap, Polynomial.aeval_map_algebraMap]
      have hden_ne : Polynomial.aeval γ u.denom ≠ 0 :=
        fun h0 ↦ hγ_tr ⟨u.denom, u.denom_ne_zero, h0⟩
      change Polynomial.aeval γ u.num - t_γ * Polynomial.aeval γ u.denom = 0
      rw [show t_γ = evalTranscendentalHom hγ_tr u from rfl, evalTranscendentalHom_eq_div,
        div_mul_cancel₀ _ hden_ne, sub_self]
    simpa only [Polynomial.aeval_map_algebraMap] using hev
  have hγ_int : IsIntegral L₁ γ := ⟨H_min * Polynomial.C H_min.leadingCoeff⁻¹,
    Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one
      (mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hH_irr.ne_zero)),
    by change Polynomial.aeval γ (H_min * Polynomial.C H_min.leadingCoeff⁻¹) = 0
       rw [map_mul, hH_aeval, zero_mul]⟩
  have hmin_eq : minpoly L₁ γ = H_min * Polynomial.C H_min.leadingCoeff⁻¹ :=
    (minpoly.eq_of_irreducible hH_irr hH_aeval).symm
  let κ_γ : K₀ := algebraMap L₁ K₀ H_min.leadingCoeff⁻¹
  have hκ_ne : κ_γ ≠ 0 := (map_ne_zero (algebraMap L₁ K₀)).mpr
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hH_irr.ne_zero))
  refine ⟨κ_γ, hκ_ne, hγ_int, ?_⟩
  rw [hmin_eq, Polynomial.map_mul, Polynomial.map_C, hH_map_eq, map_mul, map_sub, map_mul,
    RatFunc.algebraMap_C, RatFunc.algebraMap_C]
  have hden_rf := RatFunc.algebraMap_ne_zero u_K₀.denom_ne_zero
  have hu_sub : u_K₀ - RatFunc.C t_γ =
      (algebraMap K₀[X] (RatFunc K₀) u_K₀.num -
        RatFunc.C t_γ * algebraMap K₀[X] (RatFunc K₀) u_K₀.denom) /
        algebraMap K₀[X] (RatFunc K₀) u_K₀.denom := by
    conv_lhs => arg 1; rw [← u_K₀.num_div_denom]
    field_simp [hden_rf]
  rw [hu_sub, mul_assoc (RatFunc.C κ_γ), mul_div_cancel₀ _ hden_rf]
  change (algebraMap K₀[X] (RatFunc K₀) u_K₀.num -
      RatFunc.C t_γ * algebraMap K₀[X] (RatFunc K₀) u_K₀.denom) * RatFunc.C κ_γ =
    RatFunc.C κ_γ * (algebraMap K₀[X] (RatFunc K₀) u_K₀.num -
      RatFunc.C t_γ * algebraMap K₀[X] (RatFunc K₀) u_K₀.denom)
  exact mul_comm _ _

private lemma logDeriv_descent_galois_sum
    {C K₀ : Type*} [Field C] [IsAlgClosed C]
    [Field K₀] [CharZero K₀] [IsAlgClosed K₀] [Algebra C K₀]
    {D₀ : Derivation C K₀ K₀} {θ₀ : K₀} (hDθ₀_mem : D₀ θ₀ ∈ (D₀.constantSubfield)⟮θ₀⟯)
    {f g : RatFunc C} {m : ℕ} {lc : K₀} (S : Finset K₀) (k : K₀ → ℤ)
    (hk_ne : ∀ γ ∈ S, k γ ≠ 0)
    (hlog_eq : RatFunc.C (D₀ lc / lc) + ∑ γ ∈ S, RatFunc.C (k γ : K₀) *
        ((RatFunc.mapFieldHom (algebraMap C K₀) f - RatFunc.C (D₀ γ)) /
          (RatFunc.X - RatFunc.C γ)) =
      (m : RatFunc K₀) * RatFunc.mapFieldHom (algebraMap C K₀) g)
    (hS_int : ∀ γ ∈ (S : Set K₀), IsIntegral (D₀.constantSubfield)⟮θ₀⟯ γ)
    (hD₀_γ : ∀ γ ∈ S, ∀ (hγ_tr : Transcendental C γ), D₀ γ = evalTranscendentalHom hγ_tr f) :
    let C₀ := D₀.constantSubfield
    let L₁ : IntermediateField C₀ K₀ := C₀⟮θ₀⟯
    let F_gal : IntermediateField L₁ K₀ := IntermediateField.adjoin L₁ (S : Set K₀)
    let _ : FiniteDimensional L₁ F_gal := IntermediateField.finiteDimensional_adjoin hS_int
    let N_deg : ℕ := Module.finrank L₁ F_gal
    let f_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) f
    let g_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) g
    let γF (γ : S) : F_gal := ⟨γ.val, IntermediateField.subset_adjoin L₁ _ γ.property⟩
    ∃ sum_σ : K₀, RatFunc.C sum_σ + ∑ γ ∈ S.attach, RatFunc.C (k γ.val : K₀) *
        ∑ σ : F_gal →ₐ[L₁] K₀,
          ((f_K₀ - RatFunc.C (D₀ (σ (γF γ)))) / (RatFunc.X - RatFunc.C (σ (γF γ)))) =
      ((N_deg * m : ℕ) : RatFunc K₀) * g_K₀ := by
  classical
  -- Step 1: Restrict `D₀` to `L₁ = C₀⟮θ₀⟯` and extend uniquely to the finite extension `F_gal`.
  let C₀ := D₀.constantSubfield
  have _ : IsAlgClosed C₀ := isAlgClosed_constantSubfield D₀
  let L₁ : IntermediateField C₀ K₀ := C₀⟮θ₀⟯
  have _ : CharZero L₁ := inferInstance
  let f_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) f
  let g_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) g
  let constMapC : C →+* C₀ := constSubfieldMapC D₀
  let cToL₁ : C →+* L₁ := (algebraMap C₀ L₁).comp constMapC
  let D₀C₀ : Derivation C₀ K₀ K₀ :=
    toConstDerivation D₀ (fun a : C₀ ↦ mem_constantSubfield_iff.mp a.property)
  have hL₁_diffC₀ : L₁.IsDifferentialIntermediateField D₀C₀ :=
    isDifferentialIntermediateField_adjoin (D_M := (0 : Derivation C₀ C₀ C₀)) (D_F := D₀C₀)
      (fun a ↦ (mem_constantSubfield_iff.mp a.property).trans (map_zero _).symm) {θ₀}
      (fun _ hv ↦ Set.mem_singleton_iff.mp hv ▸ hDθ₀_mem)
  let D_L₁ : Derivation C₀ L₁ L₁ := hL₁_diffC₀.restrictDerivation
  have hL₁_K₀ : ∀ a : L₁, D₀C₀ (algebraMap L₁ K₀ a) = algebraMap L₁ K₀ (D_L₁ a) := fun _ ↦ rfl
  let F_gal : IntermediateField L₁ K₀ := IntermediateField.adjoin L₁ (S : Set K₀)
  have _ : FiniteDimensional L₁ F_gal := IntermediateField.finiteDimensional_adjoin hS_int
  have _ : CharZero F_gal := inferInstance
  have _ : Algebra.IsAlgebraic L₁ F_gal := Algebra.IsAlgebraic.of_finite L₁ F_gal
  let D_Fgal : Derivation C₀ F_gal F_gal := D_L₁.extendOfIsAlgebraic F_gal
  have hL₁_Fgal : ∀ a : L₁, D_Fgal (algebraMap L₁ F_gal a) = algebraMap L₁ F_gal (D_L₁ a) :=
    extendOfIsAlgebraic_algebraMap D_L₁
  have hσ_comm : ∀ (σ : F_gal →ₐ[L₁] K₀) (a : F_gal), D₀ (σ a) = σ (D_Fgal a) :=
    fun σ a ↦ algHom_commutes_of_isAlgebraic hL₁_Fgal hL₁_K₀ σ a
  let N_deg : ℕ := Module.finrank L₁ F_gal
  let cToFgal : C →+* F_gal := (algebraMap L₁ F_gal).comp cToL₁
  have hFgal_val_c : F_gal.val.toRingHom.comp cToFgal = algebraMap C K₀ := rfl
  -- Step 2: Show `D₀ lc / lc ∈ F_gal` by evaluating the cleared-denominator polynomial at `x₀ ∈ C`.
  obtain ⟨hpoly_id, -⟩ := exists_poly_rel_of_logDeriv_eq D₀ S k hk_ne hlog_eq
  let P_S : K₀[X] := ∏ δ ∈ S, (Polynomial.X - Polynomial.C δ)
  let P_erase (δ : K₀) : K₀[X] := ∏ η ∈ S.erase δ, (Polynomial.X - Polynomial.C η)
  have hlc_mem : D₀ lc / lc ∈ F_gal := by
    have hFgal_diff : F_gal.IsDifferentialIntermediateField D₀ :=
      isDifferentialIntermediateField_adjoin hL₁_K₀ (S : Set K₀) fun γ hγ ↦ by
        by_cases hC : γ ∈ Set.range (algebraMap C K₀)
        · obtain ⟨r, rfl⟩ := hC; change D₀ (algebraMap C K₀ r) ∈ F_gal
          rw [D₀.map_algebraMap]; exact F_gal.zero_mem
        · change D₀ γ ∈ F_gal
          rw [hD₀_γ γ hγ (transcendental_of_notMem_range hC), evalTranscendentalHom_eq_div]
          have hγF : γ ∈ F_gal := IntermediateField.subset_adjoin L₁ _ hγ
          have heval_mem : ∀ p : C[X], Polynomial.aeval γ p ∈ F_gal := fun p ↦ by
            induction p using Polynomial.induction_on' with
            | add a b ha hb => rw [map_add]; exact F_gal.add_mem ha hb
            | monomial n a =>
              rw [Polynomial.aeval_monomial]
              exact F_gal.mul_mem (F_gal.algebraMap_mem (cToL₁ a)) (pow_mem hγF n)
          exact F_gal.div_mem (heval_mem f.num) (heval_mem f.denom)
    let bad : Finset C := f.denom.roots.toFinset ∪ g.denom.roots.toFinset ∪
      S.image (fun γ ↦ if h : ∃ r : C, algebraMap C K₀ r = γ then h.choose else 0)
    obtain ⟨r₀, hr₀⟩ := Infinite.exists_notMem_finset bad
    have hfr₀ : f.denom.eval r₀ ≠ 0 := fun h0 ↦ hr₀ <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ <| Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots f.denom_ne_zero).mpr h0)
    have hgr₀ : g.denom.eval r₀ ≠ 0 := fun h0 ↦ hr₀ <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ <| Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots g.denom_ne_zero).mpr h0)
    have hr₀S : ∀ γ ∈ S, algebraMap C K₀ r₀ ≠ γ := fun γ hγ h0 ↦ hr₀ <|
      Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨γ, hγ, by
        have hex : ∃ r : C, algebraMap C K₀ r = γ := ⟨r₀, h0⟩
        rw [dite_eq_iff.mpr
          (Or.inl ⟨hex, (algebraMap C K₀).injective (hex.choose_spec.trans h0.symm)⟩)]⟩
    let x₀ : K₀ := algebraMap C K₀ r₀
    have hev_x₀ := congrArg (Polynomial.eval x₀) hpoly_id
    have hx₀_F : x₀ ∈ F_gal := F_gal.algebraMap_mem (cToL₁ r₀)
    have hfd_x₀ : f_K₀.denom.eval x₀ ≠ 0 := by
      rw [RatFunc.denom_mapFieldHom, Polynomial.eval_map_apply]
      exact (map_ne_zero (algebraMap C K₀)).mpr hfr₀
    have hgd_x₀ : g_K₀.denom.eval x₀ ≠ 0 := by
      rw [RatFunc.denom_mapFieldHom, Polynomial.eval_map_apply]
      exact (map_ne_zero (algebraMap C K₀)).mpr hgr₀
    have hPS_x₀ : P_S.eval x₀ ≠ 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun δ hδ ↦ by simpa [sub_eq_zero] using hr₀S δ hδ
    have hden_ev_F : ∀ p : C[X], (p.map (algebraMap C K₀)).eval x₀ ∈ F_gal := fun p ↦ by
      rw [Polynomial.eval_map_apply]
      exact F_gal.algebraMap_mem (cToL₁ (p.eval r₀))
    have hPSF : P_S.eval x₀ ∈ F_gal := by
      rw [Polynomial.eval_prod]
      refine F_gal.prod_mem fun δ hδ ↦ ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact F_gal.sub_mem hx₀_F (IntermediateField.subset_adjoin L₁ _ hδ)
    have hsum_F : (∑ δ ∈ S, Polynomial.C (k δ : K₀) * (f_K₀.num -
        Polynomial.C (D₀ δ) * f_K₀.denom) * g_K₀.denom * P_erase δ).eval x₀ ∈ F_gal := by
      rw [Polynomial.eval_finsetSum]
      refine F_gal.sum_mem fun δ hδ ↦ ?_
      have hDδF : D₀ δ ∈ F_gal := hFgal_diff (IntermediateField.subset_adjoin L₁ _ hδ)
      have hPerF : (P_erase δ).eval x₀ ∈ F_gal := by
        rw [Polynomial.eval_prod]
        refine F_gal.prod_mem fun η hη ↦ ?_
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact F_gal.sub_mem hx₀_F
          (IntermediateField.subset_adjoin L₁ _ (Finset.mem_of_mem_erase hη))
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]
      rw [RatFunc.num_mapFieldHom, RatFunc.denom_mapFieldHom, RatFunc.denom_mapFieldHom]
      exact F_gal.mul_mem (F_gal.mul_mem (F_gal.mul_mem (F_gal.intCast_mem _)
        (F_gal.sub_mem (hden_ev_F f.num) (F_gal.mul_mem hDδF (hden_ev_F f.denom))))
        (hden_ev_F g.denom)) hPerF
    have hrhs_F : (Polynomial.C (m : K₀) * g_K₀.num * f_K₀.denom * P_S).eval x₀ ∈ F_gal := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [RatFunc.num_mapFieldHom, RatFunc.denom_mapFieldHom]
      exact F_gal.mul_mem (F_gal.mul_mem (F_gal.mul_mem (F_gal.natCast_mem _)
        (hden_ev_F g.num)) (hden_ev_F f.denom)) hPSF
    have hcoeff_F : D₀ lc / lc * (f_K₀.denom.eval x₀ * g_K₀.denom.eval x₀ * P_S.eval x₀) ∈
        F_gal := by
      have hev_x₀' : D₀ lc / lc * f_K₀.denom.eval x₀ * g_K₀.denom.eval x₀ * P_S.eval x₀ +
          (∑ δ ∈ S, Polynomial.C (k δ : K₀) * (f_K₀.num - Polynomial.C (D₀ δ) * f_K₀.denom) *
            g_K₀.denom * P_erase δ).eval x₀ =
          (Polynomial.C (m : K₀) * g_K₀.num * f_K₀.denom * P_S).eval x₀ := by
        simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hev_x₀
      have h1 : D₀ lc / lc * (f_K₀.denom.eval x₀ * g_K₀.denom.eval x₀ * P_S.eval x₀) =
          (Polynomial.C (m : K₀) * g_K₀.num * f_K₀.denom * P_S).eval x₀ -
            (∑ δ ∈ S, Polynomial.C (k δ : K₀) * (f_K₀.num - Polynomial.C (D₀ δ) * f_K₀.denom) *
              g_K₀.denom * P_erase δ).eval x₀ := by
        linear_combination hev_x₀'
      rw [h1]
      exact F_gal.sub_mem hrhs_F hsum_F
    have hprod_F : f_K₀.denom.eval x₀ * g_K₀.denom.eval x₀ * P_S.eval x₀ ∈ F_gal := by
      rw [RatFunc.denom_mapFieldHom, RatFunc.denom_mapFieldHom]
      exact F_gal.mul_mem (F_gal.mul_mem (hden_ev_F f.denom) (hden_ev_F g.denom)) hPSF
    have hdiv_F := F_gal.div_mem hcoeff_F hprod_F
    rwa [mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hfd_x₀ hgd_x₀) hPS_x₀)] at hdiv_F
  -- Step 3: Transport the partial-fraction identity along all embeddings `σ : F_gal →ₐ[L₁] K₀`.
  let γF (γ : S) : F_gal := ⟨γ.val, IntermediateField.subset_adjoin L₁ _ γ.property⟩
  let α_lc : F_gal := ⟨D₀ lc / lc, hlc_mem⟩
  let f_Fgal : RatFunc F_gal := RatFunc.mapFieldHom cToFgal f
  let g_Fgal : RatFunc F_gal := RatFunc.mapFieldHom cToFgal g
  have hlog_map_eval : ∀ (ψ : F_gal →ₐ[L₁] K₀),
      RatFunc.mapFieldHom ψ.toRingHom
        (RatFunc.C α_lc + ∑ γ ∈ S.attach, RatFunc.C (k γ.val : F_gal) *
          ((f_Fgal - RatFunc.C (D_Fgal (γF γ))) / (RatFunc.X - RatFunc.C (γF γ)))) =
      RatFunc.C (ψ α_lc) + ∑ γ ∈ S.attach, RatFunc.C (k γ.val : K₀) *
        ((f_K₀ - RatFunc.C (D₀ (ψ (γF γ)))) / (RatFunc.X - RatFunc.C (ψ (γF γ)))) := fun ψ ↦ by
    have hψ_c : ψ.toRingHom.comp cToFgal = algebraMap C K₀ := RingHom.ext fun a ↦ by
      change ψ (algebraMap L₁ F_gal (cToL₁ a)) = algebraMap C K₀ a
      rw [ψ.commutes]
      rfl
    have hf_map : RatFunc.mapFieldHom ψ.toRingHom f_Fgal = f_K₀ := by
      dsimp [f_Fgal]
      rw [RatFunc.mapFieldHom_comp]
      exact congrArg (fun φ ↦ RatFunc.mapFieldHom φ f) hψ_c
    rw [map_add, RatFunc.mapFieldHom_C, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_mul, map_div₀, map_sub, map_sub, RatFunc.mapFieldHom_C, RatFunc.mapFieldHom_C,
      RatFunc.mapFieldHom_C, RatFunc.mapFieldHom_X, hf_map, _root_.map_intCast ψ.toRingHom]
    change RatFunc.C (k γ.val : K₀) * ((f_K₀ - RatFunc.C (ψ (D_Fgal (γF γ)))) /
      (RatFunc.X - RatFunc.C (ψ (γF γ)))) = _
    rw [hσ_comm ψ (γF γ)]
  have hlog_Fgal_id : RatFunc.C α_lc + ∑ γ ∈ S.attach, RatFunc.C (k γ.val : F_gal) *
      ((f_Fgal - RatFunc.C (D_Fgal (γF γ))) / (RatFunc.X - RatFunc.C (γF γ))) =
      (m : RatFunc F_gal) * g_Fgal := by
    apply (RatFunc.mapFieldHom F_gal.val.toRingHom).injective
    have hg_map : RatFunc.mapFieldHom F_gal.val.toRingHom g_Fgal = g_K₀ := by
      dsimp [g_Fgal]
      rw [RatFunc.mapFieldHom_comp]
      exact congrArg (fun φ ↦ RatFunc.mapFieldHom φ g) hFgal_val_c
    rw [hlog_map_eval (IntermediateField.val F_gal), map_mul, _root_.map_natCast, hg_map]
    let g_term : K₀ → RatFunc K₀ := fun δ ↦
      RatFunc.C (k δ : K₀) * ((f_K₀ - RatFunc.C (D₀ δ)) / (RatFunc.X - RatFunc.C δ))
    have hsum_k : (∑ γ ∈ S.attach, RatFunc.C (k γ.val : K₀) *
        ((f_K₀ - RatFunc.C (D₀ ((IntermediateField.val F_gal) (γF γ)))) /
          (RatFunc.X - RatFunc.C ((IntermediateField.val F_gal) (γF γ))))) =
        ∑ γ ∈ S, g_term γ :=
      Finset.sum_attach S g_term
    change RatFunc.C (D₀ lc / lc) + _ = _
    rw [hsum_k]
    exact hlog_eq
  let term (σ : F_gal →ₐ[L₁] K₀) (γ : S) : RatFunc K₀ :=
    RatFunc.C (k γ.val : K₀) *
      ((f_K₀ - RatFunc.C (D₀ (σ (γF γ)))) / (RatFunc.X - RatFunc.C (σ (γF γ))))
  have hlog_σ : ∀ σ : F_gal →ₐ[L₁] K₀,
      RatFunc.C (σ α_lc) + ∑ γ ∈ S.attach, term σ γ = (m : RatFunc K₀) * g_K₀ := fun σ ↦ by
    have hσ_c : σ.toRingHom.comp cToFgal = algebraMap C K₀ := RingHom.ext fun a ↦ by
      change σ (algebraMap L₁ F_gal (cToL₁ a)) = algebraMap C K₀ a
      rw [σ.commutes]
      rfl
    have hg_map : RatFunc.mapFieldHom σ.toRingHom g_Fgal = g_K₀ := by
      dsimp [g_Fgal]
      rw [RatFunc.mapFieldHom_comp]
      exact congrArg (fun φ ↦ RatFunc.mapFieldHom φ g) hσ_c
    have h1 := congrArg (RatFunc.mapFieldHom σ.toRingHom) hlog_Fgal_id
    rw [hlog_map_eval σ, map_mul, _root_.map_natCast, hg_map] at h1
    exact h1
  refine ⟨∑ σ : F_gal →ₐ[L₁] K₀, σ α_lc, ?_⟩
  have hsum_card : (N_deg : ℕ) = Fintype.card (F_gal →ₐ[L₁] K₀) := (AlgHom.card L₁ F_gal K₀).symm
  have hsum : (∑ σ : F_gal →ₐ[L₁] K₀, (RatFunc.C (σ α_lc) + ∑ γ ∈ S.attach, term σ γ)) =
      ((N_deg * m : ℕ) : RatFunc K₀) * g_K₀ := by
    rw [Finset.sum_congr rfl fun σ _ ↦ hlog_σ σ, Finset.sum_const, Finset.card_univ,
      ← hsum_card, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← map_sum RatFunc.C, Finset.sum_comm] at hsum
  rw [← hsum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  change RatFunc.C (k γ.val : K₀) * ∑ σ : F_gal →ₐ[L₁] K₀,
      ((f_K₀ - RatFunc.C (D₀ (σ (γF γ)))) / (RatFunc.X - RatFunc.C (σ (γF γ)))) =
    ∑ σ : F_gal →ₐ[L₁] K₀, RatFunc.C (k γ.val : K₀) *
      ((f_K₀ - RatFunc.C (D₀ (σ (γF γ)))) / (RatFunc.X - RatFunc.C (σ (γF γ))))
  exact Finset.mul_sum _ _ _

private lemma logDeriv_descent_over_extension
    {C M K₀ : Type*} [Field C] [CharZero C] [IsAlgClosed C]
    [Field M] [Field K₀] [CharZero K₀] [IsAlgClosed K₀]
    [Algebra C M] [Algebra C K₀] (φ_MK₀ : M →+* K₀)
    (hφ_comp : φ_MK₀.comp (algebraMap C M) = algebraMap C K₀)
    {D_MC : Derivation C M M} {D₀ : Derivation C K₀ K₀}
    (hMK₀ : ∀ a : M, D₀ (φ_MK₀ a) = φ_MK₀ (D_MC a))
    {f g u : RatFunc C} (hf0 : f ≠ 0) (hdu_ne : RatFunc.deriv u ≠ 0)
    {m : ℕ} (hm : 0 < m) {z_M : RatFunc M} (hz_M0 : z_M ≠ 0)
    (hDz_M : autonRatFuncDeriv D_MC (RatFunc.mapFieldHom (algebraMap C M) f) z_M =
      (m : RatFunc M) * RatFunc.mapFieldHom (algebraMap C M) g * z_M)
    {θ₀ : K₀} (hDθ₀_ne : D₀ θ₀ ≠ 0) (hDθ₀_mem : D₀ θ₀ ∈ (D₀.constantSubfield)⟮θ₀⟯)
    (κ₀ : C)
    (h_int : ∀ (γ : K₀) (hγ_tr : Transcendental C γ),
      D₀ γ = evalTranscendentalHom hγ_tr f →
      (D₀.constantSubfield)⟮evalTranscendentalHom hγ_tr u⟯ = (D₀.constantSubfield)⟮θ₀⟯ ∧
      autonRatFuncDeriv D₀ (RatFunc.mapFieldHom (algebraMap C K₀) f)
          (RatFunc.mapFieldHom (algebraMap C K₀) u - RatFunc.C (evalTranscendentalHom hγ_tr u)) =
        RatFunc.C (algebraMap C K₀ κ₀) *
          (RatFunc.mapFieldHom (algebraMap C K₀) u -
            RatFunc.C (evalTranscendentalHom hγ_tr u))) :
    ∃ (m' : ℕ) (b : C) (v : RatFunc C), 0 < m' ∧ v ≠ 0 ∧
      (RatFunc.C b + (m' : ℤ) • g) / f = v⁻¹ * RatFunc.deriv v := by
  classical
  -- Step 1: Factor `z_K₀` linearly over `K₀` and deduce the partial-fraction identity.
  let C₀ := D₀.constantSubfield
  have _ : IsAlgClosed C₀ := isAlgClosed_constantSubfield D₀
  let f_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) f
  let g_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) g
  let u_K₀ := RatFunc.mapFieldHom (algebraMap C K₀) u
  let z_K₀ := RatFunc.mapFieldHom φ_MK₀ z_M
  have hz_K₀0 : z_K₀ ≠ 0 := (map_ne_zero (RatFunc.mapFieldHom φ_MK₀)).mpr hz_M0
  let D_tot : Derivation C (RatFunc K₀) (RatFunc K₀) := autonRatFuncDeriv D₀ f_K₀
  have hf_K₀_eq : f_K₀ = RatFunc.mapFieldHom φ_MK₀ (RatFunc.mapFieldHom (algebraMap C M) f) := by
    dsimp [f_K₀]
    rw [RatFunc.mapFieldHom_comp, hφ_comp]
  have hg_K₀_eq : g_K₀ = RatFunc.mapFieldHom φ_MK₀ (RatFunc.mapFieldHom (algebraMap C M) g) := by
    dsimp [g_K₀]
    rw [RatFunc.mapFieldHom_comp, hφ_comp]
  have hDz_K₀ : D_tot z_K₀ / z_K₀ = (m : RatFunc K₀) * g_K₀ := by
    have h1 : D_tot z_K₀ = (m : RatFunc K₀) * g_K₀ * z_K₀ := by
      dsimp [D_tot, z_K₀]
      rw [hf_K₀_eq, autonRatFuncDeriv_mapFieldHom φ_MK₀ hMK₀, hDz_M, map_mul, map_mul,
        _root_.map_natCast, ← hg_K₀_eq]
    rw [h1, mul_div_cancel_right₀ _ hz_K₀0]
  obtain ⟨lc, S, k, hlc, hk_ne, hz_fac⟩ := RatFunc.exists_linear_factorization hz_K₀0
  have hlog_eq : RatFunc.C (D₀ lc / lc) +
      ∑ γ ∈ S, RatFunc.C (k γ : K₀) * ((f_K₀ - RatFunc.C (D₀ γ)) / (RatFunc.X - RatFunc.C γ)) =
      (m : RatFunc K₀) * g_K₀ := by
    rw [← hDz_K₀, hz_fac, logDeriv_mul D_tot (ratFunc_C_ne_zero hlc)
      (Finset.prod_ne_zero_iff.mpr fun γ _ ↦ zpow_ne_zero _ (RatFunc.X_sub_C_ne_zero γ)),
      autonRatFuncDeriv_C, ← map_div₀, logDeriv_prod D_tot S _
        (fun γ _ ↦ zpow_ne_zero _ (RatFunc.X_sub_C_ne_zero γ))]
    congr 1
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [logDeriv_zpow D_tot (RatFunc.X_sub_C_ne_zero γ) (k γ), map_sub, autonRatFuncDeriv_X,
      autonRatFuncDeriv_C, ← RatFunc.algebraMap_eq_C,
      ← _root_.map_intCast (algebraMap K₀ (RatFunc K₀)), RatFunc.algebraMap_eq_C]
  -- Step 2: Show every `γ ∈ S` is algebraic over `L₁ = C₀⟮θ₀⟯` and sum over `F_gal →ₐ[L₁] K₀`.
  obtain ⟨_, hD₀_γ_all⟩ := exists_poly_rel_of_logDeriv_eq D₀ S k hk_ne hlog_eq
  let L₁ : IntermediateField C₀ K₀ := C₀⟮θ₀⟯
  have _ : CharZero L₁ := inferInstance
  let constMapC : C →+* C₀ := constSubfieldMapC D₀
  let cToL₁ : C →+* L₁ := (algebraMap C₀ L₁).comp constMapC
  have hminpoly_notC : ∀ γ ∈ S, ∀ (hnot : γ ∉ Set.range (algebraMap C K₀)),
      let hγ_tr := transcendental_of_notMem_range hnot
      ∃ (κ_γ : K₀), κ_γ ≠ 0 ∧ IsIntegral L₁ γ ∧
        algebraMap K₀[X] (RatFunc K₀) ((minpoly L₁ γ).map (algebraMap L₁ K₀)) =
          RatFunc.C κ_γ * algebraMap K₀[X] (RatFunc K₀) u_K₀.denom *
            (u_K₀ - RatFunc.C (evalTranscendentalHom hγ_tr u)) := fun γ hγ hnot ↦ by
    have hγ_tr := transcendental_of_notMem_range hnot
    obtain ⟨ht_eq_L₁, -⟩ := h_int γ hγ_tr (hD₀_γ_all γ hγ hγ_tr)
    exact minpoly_root_of_evalTranscendentalHom_eq hDθ₀_ne hdu_ne hγ_tr ht_eq_L₁
  have hS_int : ∀ γ ∈ (S : Set K₀), IsIntegral L₁ γ := fun γ hγ ↦ by
    by_cases hC : γ ∈ Set.range (algebraMap C K₀)
    · obtain ⟨r, rfl⟩ := hC
      change IsIntegral L₁ (algebraMap L₁ K₀ (cToL₁ r))
      exact isIntegral_algebraMap
    · obtain ⟨_, _, hγ_int, _⟩ := hminpoly_notC γ hγ hC
      exact hγ_int
  let F_gal : IntermediateField L₁ K₀ := IntermediateField.adjoin L₁ (S : Set K₀)
  have _ : FiniteDimensional L₁ F_gal := IntermediateField.finiteDimensional_adjoin hS_int
  let N_deg : ℕ := Module.finrank L₁ F_gal
  have hN_pos : 0 < N_deg := Module.finrank_pos
  let γF (γ : S) : F_gal := ⟨γ.val, IntermediateField.subset_adjoin L₁ _ γ.property⟩
  obtain ⟨sum_σ, hsum_eq⟩ := logDeriv_descent_galois_sum hDθ₀_mem S k hk_ne hlog_eq hS_int
    hD₀_γ_all
  -- Step 3: Express each Galois orbit sum as a `K₀`-constant plus `f_K₀` times a `C(X)` log-deriv.
  have hsum_card : (N_deg : ℕ) = Fintype.card (F_gal →ₐ[L₁] K₀) := (AlgHom.card L₁ F_gal K₀).symm
  let W_C : S → RatFunc C := fun γ ↦
    if hC : γ.val ∈ Set.range (algebraMap C K₀) then
      RatFunc.X - RatFunc.C (Classical.choose hC)
    else algebraMap C[X] (RatFunc C) u.denom
  let pow_W : S → ℕ := fun γ ↦
    if _ : γ.val ∈ Set.range (algebraMap C K₀) then N_deg else Module.finrank L₁⟮γF γ⟯ F_gal
  have hW_C_ne : ∀ γ : S, W_C γ ≠ 0 := fun γ ↦ by
    dsimp [W_C]
    split_ifs
    · exact RatFunc.X_sub_C_ne_zero _
    · exact RatFunc.algebraMap_ne_zero u.denom_ne_zero
  have hW_log : ∀ γ : S, ∃ c_γ : K₀,
      (∑ σ : F_gal →ₐ[L₁] K₀,
        (f_K₀ - RatFunc.C (D₀ (σ (γF γ)))) / (RatFunc.X - RatFunc.C (σ (γF γ)))) =
        RatFunc.C c_γ + (pow_W γ : RatFunc K₀) * f_K₀ *
          (RatFunc.deriv (RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ)) /
            RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ)) := by
    intro γ
    let γF_loc : F_gal := γF γ
    by_cases hC : γ.val ∈ Set.range (algebraMap C K₀)
    · refine ⟨0, ?_⟩
      rw [map_zero, zero_add]
      have hr : algebraMap C K₀ (Classical.choose hC) = γ.val := Classical.choose_spec hC
      have hσ_fix : ∀ σ : F_gal →ₐ[L₁] K₀, σ (γF γ) = γ.val := fun σ ↦ by
        have h1 : γF γ = algebraMap L₁ F_gal (cToL₁ (Classical.choose hC)) := Subtype.ext hr.symm
        rw [h1, σ.commutes]
        exact hr
      have hDγ0 : D₀ γ.val = 0 := by rw [← hr, D₀.map_algebraMap]
      have hW_eq : RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ) = RatFunc.X - RatFunc.C γ.val := by
        dsimp [W_C]
        rw [dite_eq_iff.mpr (Or.inl ⟨hC, rfl⟩), map_sub, RatFunc.mapFieldHom_X,
          RatFunc.mapFieldHom_C, hr]
      have hpow_eq : pow_W γ = N_deg := dite_eq_iff.mpr (Or.inl ⟨hC, rfl⟩)
      have hsum_const : (∑ σ : F_gal →ₐ[L₁] K₀,
          (f_K₀ - RatFunc.C (D₀ (σ (γF γ)))) / (RatFunc.X - RatFunc.C (σ (γF γ)))) =
          (N_deg : RatFunc K₀) * (f_K₀ / (RatFunc.X - RatFunc.C γ.val)) := by
        have hterm : ∀ σ : F_gal →ₐ[L₁] K₀,
            (f_K₀ - RatFunc.C (D₀ (σ (γF γ)))) / (RatFunc.X - RatFunc.C (σ (γF γ))) =
            f_K₀ / (RatFunc.X - RatFunc.C γ.val) := fun σ ↦ by
          rw [hσ_fix σ, hDγ0, map_zero, sub_zero]
        rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
          ← hsum_card, nsmul_eq_mul]
      rw [hsum_const, hpow_eq, hW_eq, RatFunc.deriv_sub, RatFunc.deriv_X, RatFunc.deriv_C,
        sub_zero]
      ring
    · let hγ_tr := transcendental_of_notMem_range hC
      let t_γ := evalTranscendentalHom hγ_tr u
      obtain ⟨κ_γ, hκ_ne, _, hmin_eq⟩ := hminpoly_notC γ.val γ.property hC
      obtain ⟨_, hD_ut⟩ := h_int γ.val hγ_tr (hD₀_γ_all γ.val γ.property hγ_tr)
      let d_γ : ℕ := Module.finrank L₁⟮γF_loc⟯ F_gal
      have hpow_eq : pow_W γ = d_γ := dite_eq_right_iff.mpr (fun h ↦ (hC h).elim)
      let W_tot : RatFunc K₀ := ∏ σ : F_gal →ₐ[L₁] K₀, (RatFunc.X - RatFunc.C (σ γF_loc))
      have hLHS : (∑ σ : F_gal →ₐ[L₁] K₀,
          (f_K₀ - RatFunc.C (D₀ (σ γF_loc))) / (RatFunc.X - RatFunc.C (σ γF_loc))) =
          D_tot W_tot / W_tot := by
        symm
        rw [logDeriv_prod D_tot Finset.univ _ (fun σ _ ↦ RatFunc.X_sub_C_ne_zero (σ γF_loc))]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_sub, autonRatFuncDeriv_X, autonRatFuncDeriv_C]
      have hW_prod_eq : W_tot = RatFunc.C (κ_γ ^ d_γ) *
          (algebraMap K₀[X] (RatFunc K₀) u_K₀.denom) ^ d_γ *
          (u_K₀ - RatFunc.C t_γ) ^ d_γ := by
        have hpoly := congrArg (algebraMap K₀[X] (RatFunc K₀))
          (prod_algHom_X_sub_C_eq_minpoly_pow (K := L₁) (F := F_gal) (E := K₀) γF_loc)
        have hmin_γF : minpoly L₁ γF_loc = minpoly L₁ γ.val :=
          (minpoly.algebraMap_eq F_gal.val.injective γF_loc).symm
        rw [map_prod, map_pow, hmin_γF, hmin_eq, mul_pow, mul_pow, ← map_pow RatFunc.C] at hpoly
        refine Eq.trans (Finset.prod_congr rfl fun σ _ ↦ ?_) hpoly
        rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      have hut_ne : u_K₀ - RatFunc.C t_γ ≠ 0 := fun h0 ↦ by
        have hd0 : RatFunc.deriv u_K₀ = 0 := by rw [sub_eq_zero.mp h0, RatFunc.deriv_C]
        rw [RatFunc.deriv_mapFieldHom] at hd0
        exact hdu_ne ((map_eq_zero (RatFunc.mapFieldHom (algebraMap C K₀))).mp hd0)
      have hu_den_ne := RatFunc.algebraMap_ne_zero u_K₀.denom_ne_zero
      have hc_eq : RatFunc.C (D₀ (κ_γ ^ d_γ) / κ_γ ^ d_γ +
          (d_γ : K₀) * algebraMap C K₀ κ₀) =
          D_tot (RatFunc.C (κ_γ ^ d_γ)) / RatFunc.C (κ_γ ^ d_γ) +
            D_tot ((u_K₀ - RatFunc.C t_γ) ^ d_γ) / (u_K₀ - RatFunc.C t_γ) ^ d_γ := by
        rw [autonRatFuncDeriv_C, ← map_div₀, logDeriv_pow D_tot hut_ne d_γ, hD_ut,
          mul_div_cancel_right₀ _ hut_ne, map_add, map_mul]
        congr 1; congr 1
        rw [← RatFunc.algebraMap_eq_C, _root_.map_natCast]
      refine ⟨D₀ (κ_γ ^ d_γ) / κ_γ ^ d_γ + (d_γ : K₀) * algebraMap C K₀ κ₀, ?_⟩
      rw [hLHS, hW_prod_eq, logDeriv_mul D_tot
        (mul_ne_zero (ratFunc_C_ne_zero (pow_ne_zero _ hκ_ne)) (pow_ne_zero _ hu_den_ne))
        (pow_ne_zero _ hut_ne),
        logDeriv_mul D_tot (ratFunc_C_ne_zero (pow_ne_zero _ hκ_ne))
          (pow_ne_zero _ hu_den_ne),
        logDeriv_pow D_tot hu_den_ne d_γ]
      have hW_den_map : RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ) =
          algebraMap K₀[X] (RatFunc K₀) u_K₀.denom := by
        dsimp [W_C]
        rw [dite_eq_right_iff.mpr (fun h ↦ (hC h).elim), RatFunc.mapFieldHom_algebraMap]
        exact congrArg (algebraMap K₀[X] (RatFunc K₀))
          (RatFunc.denom_mapFieldHom (algebraMap C K₀) u).symm
      have hD_den : D_tot (algebraMap K₀[X] (RatFunc K₀) u_K₀.denom) =
          f_K₀ * RatFunc.deriv (algebraMap K₀[X] (RatFunc K₀) u_K₀.denom) := by
        rw [← hW_den_map, autonRatFuncDeriv_of_const_coeffs (algebraMap C K₀) D₀ D₀.map_algebraMap,
          RatFunc.deriv_mapFieldHom]
      rw [hpow_eq, hW_den_map, hD_den, hc_eq]
      ring
  -- Step 4: Gather orbit factors into `v ∈ C(X)` and descend the additive constant `b₀` to `C`.
  choose c_γ hc_γ using hW_log
  let b₀ : K₀ := sum_σ + ∑ γ ∈ S.attach, (k γ.val : K₀) * c_γ γ
  let v : RatFunc C := ∏ γ ∈ S.attach, W_C γ ^ (k γ.val * (pow_W γ : ℤ))
  have hv_ne : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun γ _ ↦ zpow_ne_zero _ (hW_C_ne γ)
  have hK₀_id : ((N_deg * m : ℕ) : RatFunc K₀) * g_K₀ =
      RatFunc.C b₀ + f_K₀ * (RatFunc.deriv (RatFunc.mapFieldHom (algebraMap C K₀) v) /
        RatFunc.mapFieldHom (algebraMap C K₀) v) := by
    have hv_log : RatFunc.deriv (RatFunc.mapFieldHom (algebraMap C K₀) v) /
        RatFunc.mapFieldHom (algebraMap C K₀) v =
        ∑ γ ∈ S.attach, RatFunc.C ((k γ.val : K₀) * (pow_W γ : K₀)) *
          (RatFunc.deriv (RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ)) /
            RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ)) := by
      have hv_map : RatFunc.mapFieldHom (algebraMap C K₀) v =
          ∏ γ ∈ S.attach,
            (RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ)) ^ (k γ.val * (pow_W γ : ℤ)) := by
        dsimp [v]
        rw [map_prod]
        exact Finset.prod_congr rfl fun γ _ ↦ map_zpow₀ _ _ _
      rw [← ratFuncXDeriv_eq_deriv, hv_map,
        logDeriv_prod (ratFuncXDeriv K₀) S.attach _ (fun γ _ ↦ zpow_ne_zero _
          ((map_ne_zero (RatFunc.mapFieldHom (algebraMap C K₀))).mpr (hW_C_ne γ)))]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [logDeriv_zpow (ratFuncXDeriv K₀)
          ((map_ne_zero (RatFunc.mapFieldHom (algebraMap C K₀))).mpr (hW_C_ne γ)),
        ratFuncXDeriv_eq_deriv]
      push_cast
      rw [← RatFunc.algebraMap_eq_C, map_mul, _root_.map_intCast, _root_.map_natCast]
    rw [← hsum_eq, hv_log, Finset.mul_sum]
    have hterm_rw : ∀ γ ∈ S.attach,
        f_K₀ * (RatFunc.C ((k γ.val : K₀) * (pow_W γ : K₀)) *
          (RatFunc.deriv (RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ)) /
            RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ))) =
        RatFunc.C (k γ.val : K₀) * ((pow_W γ : RatFunc K₀) * f_K₀ *
          (RatFunc.deriv (RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ)) /
            RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ))) := fun γ _ ↦ by
      rw [map_mul, ← RatFunc.algebraMap_eq_C, _root_.map_natCast, RatFunc.algebraMap_eq_C]
      ring
    have hsum_split : (∑ γ ∈ S.attach, RatFunc.C (k γ.val : K₀) *
          (∑ σ : F_gal →ₐ[L₁] K₀,
            (f_K₀ - RatFunc.C (D₀ (σ (γF γ)))) / (RatFunc.X - RatFunc.C (σ (γF γ))))) =
        (∑ γ ∈ S.attach, RatFunc.C (k γ.val : K₀) * RatFunc.C (c_γ γ)) +
        ∑ γ ∈ S.attach, f_K₀ * (RatFunc.C ((k γ.val : K₀) * (pow_W γ : K₀)) *
          (RatFunc.deriv (RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ)) /
            RatFunc.mapFieldHom (algebraMap C K₀) (W_C γ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [hc_γ γ, mul_add, hterm_rw γ hγ]
    have hconst : RatFunc.C sum_σ + ∑ γ ∈ S.attach, RatFunc.C (k γ.val : K₀) * RatFunc.C (c_γ γ) =
        RatFunc.C b₀ := by
      simp only [b₀, map_add, map_sum, ← map_mul RatFunc.C]
    change RatFunc.C sum_σ +
        (∑ γ ∈ S.attach, RatFunc.C (k γ.val : K₀) *
          (∑ σ : F_gal →ₐ[L₁] K₀,
            (f_K₀ - RatFunc.C (D₀ (σ (γF γ)))) / (RatFunc.X - RatFunc.C (σ (γF γ))))) = _
    rw [hsum_split, ← add_assoc, hconst]
  have hb₀_map : RatFunc.mapFieldHom (algebraMap C K₀)
      (((N_deg * m : ℕ) : ℤ) • g - f * (RatFunc.deriv v / v)) = RatFunc.C b₀ := by
    have h1 : RatFunc.mapFieldHom (algebraMap C K₀)
          (((N_deg * m : ℕ) : ℤ) • g - f * (RatFunc.deriv v / v)) =
        ((N_deg * m : ℕ) : RatFunc K₀) * g_K₀ - f_K₀ *
          (RatFunc.deriv (RatFunc.mapFieldHom (algebraMap C K₀) v) /
            RatFunc.mapFieldHom (algebraMap C K₀) v) := by
      simp only [map_sub, map_mul, map_div₀, RatFunc.deriv_mapFieldHom, zsmul_eq_mul,
        Int.cast_natCast, _root_.map_natCast]
      rfl
    rw [h1, hK₀_id]
    ring
  obtain ⟨b_neg, hb_eq, -⟩ := RatFunc.eq_C_of_mapFieldHom_eq_C (algebraMap C K₀) hb₀_map
  refine ⟨N_deg * m, -b_neg, v, Nat.mul_pos hN_pos hm, hv_ne, ?_⟩
  have h2 : (RatFunc.C (-b_neg) + ((N_deg * m : ℕ) : ℤ) • g) = f * (RatFunc.deriv v / v) := by
    rw [map_neg, ← hb_eq]
    ring
  rw [h2, mul_div_cancel_left₀ _ hf0]
  ring

private lemma deriv_evalTranscendental_eq_mul_f {C K₀ : Type*} [Field C] [Field K₀]
    [Algebra C K₀] (D₀ : Derivation C K₀ K₀) {f : RatFunc C}
    {γ : K₀} (hγ_tr : Transcendental C γ) (hDγ : D₀ γ = evalTranscendentalHom hγ_tr f)
    (r : RatFunc C) :
    D₀ (evalTranscendentalHom hγ_tr r) =
      evalTranscendentalHom hγ_tr (RatFunc.deriv r) * evalTranscendentalHom hγ_tr f := by
  have hid : RatFunc.mapFieldHom (RingHom.id C) f = f := RatFunc.mapFieldHom_id f
  have h1 := apply_evalTranscendentalHom (D_M := (0 : Derivation C C C))
    (fun a ↦ by simp) hγ_tr (RatFunc.mapFieldHom (RingHom.id C) f) (by rwa [hid]) r
  rw [h1]
  have h0 : autonRatFuncDeriv (0 : Derivation C C C) (RatFunc.mapFieldHom (RingHom.id C) f) r =
      RatFunc.deriv r * f := by
    calc
      autonRatFuncDeriv (0 : Derivation C C C) (RatFunc.mapFieldHom (RingHom.id C) f) r
          = autonRatFuncDeriv (0 : Derivation C C C) (RatFunc.mapFieldHom (RingHom.id C) f)
              (RatFunc.mapFieldHom (RingHom.id C) r) := by rw [RatFunc.mapFieldHom_id r]
      _ = RatFunc.mapFieldHom (RingHom.id C) f *
            RatFunc.mapFieldHom (RingHom.id C) (RatFunc.deriv r) :=
          autonRatFuncDeriv_of_const_coeffs (RingHom.id C) (0 : Derivation C C C) (fun _ ↦ rfl) _ r
      _ = RatFunc.deriv r * f := by rw [hid, RatFunc.mapFieldHom_id, mul_comm]
  rw [h0, map_mul]

/-- **Logarithmic-derivative descent for autonomous skew-exponential extensions**:
let `C` be an algebraically closed field of characteristic zero, `(M, D_M) ⊆ (E, D_E)` be
differential fields extending `(C, 0)`, and `f, g : RatFunc C` (`f ≠ 0`) with `f` satisfying
Rosenlicht's exact or logarithmic-derivative condition. If `x : E` is transcendental over `M` with
`D_E x = f(x)` and `M⟮x⟯` contains a nonzero element `z` satisfying `D_E z = m * g(x) * z` for
some `m : ℕ` with `0 < m`, then there exist `m' : ℕ` (`0 < m'`), `b : C`, and `v : RatFunc C`
(`v ≠ 0`) such that `(RatFunc.C b + (m' : ℤ) • g) / f = v⁻¹ * RatFunc.deriv v`. -/
theorem exists_ratFunc_logDeriv_of_deriv_eq_nsmul_mul
    {k C M E : Type*} [CommSemiring k] [Field C] [CharZero C] [IsAlgClosed C]
    [Field M] [Field E] [Algebra k M] [Algebra k E]
    [Algebra C M] [Algebra C E] [Algebra M E] [IsScalarTower C M E]
    {D_M : Derivation k M M} {D_E : Derivation k E E}
    (hCM : ∀ a : C, D_M (algebraMap C M a) = 0)
    (hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a))
    {f g : RatFunc C} (hf0 : f ≠ 0)
    (hf_ros : (∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
      (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧
        f⁻¹ = RatFunc.C c / u * RatFunc.deriv u))
    {x : E} (hx : Transcendental M x)
    (hDx : D_E x = Polynomial.aeval x f.num / Polynomial.aeval x f.denom)
    {m : ℕ} (hm : 0 < m) {z : E} (hz_mem : z ∈ M⟮x⟯) (hz0 : z ≠ 0)
    (hDz : D_E z = (m : E) * (Polynomial.aeval x g.num / Polynomial.aeval x g.denom) * z) :
    ∃ (m' : ℕ) (b : C) (v : RatFunc C), 0 < m' ∧ v ≠ 0 ∧
      (RatFunc.C b + (m' : ℤ) • g) / f = v⁻¹ * RatFunc.deriv v := by
  classical
  -- Step 1: Identify `M⟮x⟯ ≃ₐ[M] RatFunc M` and transfer `D_E z = m g(x) z` to `autonRatFuncDeriv`.
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap C M).injective
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  have hCE : ∀ a : C, D_E (algebraMap C E a) = 0 := fun a ↦ by
    rw [IsScalarTower.algebraMap_apply C M E, hME, hCM, map_zero]
  let D_MC : Derivation C M M := toConstDerivation D_M hCM
  let D_EC : Derivation C E E := toConstDerivation D_E hCE
  have hME_C : ∀ a : M, D_EC (algebraMap M E a) = algebraMap M E (D_MC a) := hME
  let z_M : RatFunc M := (RatFunc.algEquivOfTranscendental x hx).symm ⟨z, hz_mem⟩
  have hev_zM : evalTranscendentalHom hx z_M = z := by simp [evalTranscendentalHom_def, z_M]
  have hz_M0 : z_M ≠ 0 := fun h0 ↦ hz0 (by rw [← hev_zM, h0, map_zero])
  let f_M : RatFunc M := RatFunc.mapFieldHom (algebraMap C M) f
  let g_M : RatFunc M := RatFunc.mapFieldHom (algebraMap C M) g
  have hDz_M : autonRatFuncDeriv D_MC f_M z_M = (m : RatFunc M) * g_M * z_M := by
    apply (evalTranscendentalHom hx).injective
    change evalTranscendentalHom hx (autonRatFuncDeriv D_MC f_M z_M) =
      evalTranscendentalHom hx ((m : RatFunc M) * g_M * z_M)
    rw [← apply_evalTranscendentalHom hME_C hx f_M
      ((hDx.trans (evalTranscendentalHom_mapFieldHom hx f).symm) : D_EC x = _), hev_zM]
    change D_E z = _
    rw [hDz, map_mul, map_mul, _root_.map_natCast, hev_zM, evalTranscendentalHom_mapFieldHom]
  -- Step 2: Split on Rosenlicht's exact vs. logarithmic-derivative criterion and apply descent.
  rcases hf_ros with ⟨u, hu⟩ | ⟨c, u, hc0, hu0, hcu⟩
  · -- Case 1 (exact derivative): adjoin a generic primitive `θ₀' = 1` and pass to `K₀ = M(θ₀)̄`.
    have hdu_ne : RatFunc.deriv u ≠ 0 := by rw [← hu]; exact inv_ne_zero hf0
    let M₁ := RatFunc M
    have _ : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap M M₁).injective
    let D₁ : Derivation C M₁ M₁ := primRatFuncDerivation D_MC 1
    let K₀ := AlgebraicClosure M₁
    let φ_MM₁ : M →+* M₁ := algebraMap M M₁
    let φ_M₁K₀ : M₁ →+* K₀ := algebraMap M₁ K₀
    let φ_MK₀ : M →+* K₀ := φ_M₁K₀.comp φ_MM₁
    have _ : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap M₁ K₀).injective
    let D₀ : Derivation C K₀ K₀ := D₁.extendOfIsAlgebraic K₀
    let θ₀ : K₀ := φ_M₁K₀ RatFunc.X
    have hDθ₀ : D₀ θ₀ = 1 := by
      dsimp [θ₀, D₀, φ_M₁K₀]
      rw [extendOfIsAlgebraic_algebraMap]
      have hX1 : D₁ RatFunc.X = 1 := by
        dsimp [D₁]
        rw [primRatFuncDerivation_X, map_one]
      rw [hX1, map_one]
    have hMK₀ : ∀ a : M, D₀ (φ_MK₀ a) = φ_MK₀ (D_MC a) := fun a ↦ by
      dsimp [φ_MK₀, φ_M₁K₀, φ_MM₁, D₀]
      rw [extendOfIsAlgebraic_algebraMap, primRatFuncDerivation_extends]
    have hDθ₀_ne : D₀ θ₀ ≠ 0 := by rw [hDθ₀]; exact one_ne_zero
    have hDθ₀_mem : D₀ θ₀ ∈ (D₀.constantSubfield)⟮θ₀⟯ := by
      rw [hDθ₀]
      exact IntermediateField.one_mem _
    refine logDeriv_descent_over_extension (C := C) (M := M) (K₀ := K₀) φ_MK₀ rfl hMK₀ hf0 hdu_ne
      hm hz_M0 hDz_M (θ₀ := θ₀) hDθ₀_ne hDθ₀_mem (0 : C) ?_
    intro γ hγ_tr hDγ
    let t_γ := evalTranscendentalHom hγ_tr u
    have hDt_γ : D₀ t_γ = 1 := by
      have hdu_mul : RatFunc.deriv u * f = 1 := by rw [← hu, inv_mul_cancel₀ hf0]
      rw [deriv_evalTranscendental_eq_mul_f D₀ hγ_tr hDγ u, ← map_mul, hdu_mul, map_one]
    have hdiff0 : D₀ (t_γ - θ₀) = 0 := by rw [map_sub, hDt_γ, hDθ₀, sub_self]
    let μ : D₀.constantSubfield := ⟨t_γ - θ₀, mem_constantSubfield_iff.mpr hdiff0⟩
    have ht_eq : t_γ = θ₀ + (μ : K₀) := by dsimp [μ]; ring
    have hθ_eq : θ₀ = t_γ - (μ : K₀) := by dsimp [μ]; ring
    have h_alg_eq : (D₀.constantSubfield)⟮t_γ⟯ = (D₀.constantSubfield)⟮θ₀⟯ := by
      apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff]
      · rintro z hz
        rcases Set.mem_singleton_iff.mp hz with rfl
        rw [ht_eq]
        exact IntermediateField.add_mem _
          (IntermediateField.mem_adjoin_simple_self _ θ₀) (IntermediateField.algebraMap_mem _ μ)
      · rintro z hz
        rcases Set.mem_singleton_iff.mp hz with rfl
        rw [hθ_eq]
        exact IntermediateField.sub_mem _
          (IntermediateField.mem_adjoin_simple_self _ t_γ) (IntermediateField.algebraMap_mem _ μ)
    refine ⟨h_alg_eq, ?_⟩
    rw [map_sub, autonRatFuncDeriv_of_const_coeffs (algebraMap C K₀) D₀ D₀.map_algebraMap,
      autonRatFuncDeriv_C, hDt_γ, ← map_mul,
      show f * RatFunc.deriv u = 1 by rw [← hu, mul_inv_cancel₀ hf0], map_one, map_zero,
      show RatFunc.C (1 : K₀) = 1 from map_one _, sub_self,
      show RatFunc.C (0 : K₀) = 0 from map_zero _, zero_mul]
  · -- Case 2 (logarithmic derivative): adjoin a generic exponential `θ₀' = c⁻¹ θ₀` in `K₀`.
    have hdu_ne : RatFunc.deriv u ≠ 0 := fun h0 ↦ inv_ne_zero hf0 (by rw [hcu, h0, mul_zero])
    let M₁ := RatFunc M
    have _ : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap M M₁).injective
    let D₁ : Derivation C M₁ M₁ := expRatFuncDerivation D_MC (algebraMap C M c⁻¹)
    let K₀ := AlgebraicClosure M₁
    let φ_MM₁ : M →+* M₁ := algebraMap M M₁
    let φ_M₁K₀ : M₁ →+* K₀ := algebraMap M₁ K₀
    let φ_MK₀ : M →+* K₀ := φ_M₁K₀.comp φ_MM₁
    have _ : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap M₁ K₀).injective
    let D₀ : Derivation C K₀ K₀ := D₁.extendOfIsAlgebraic K₀
    let θ₀ : K₀ := φ_M₁K₀ RatFunc.X
    have hθ₀_ne : θ₀ ≠ 0 := (map_ne_zero φ_M₁K₀).mpr RatFunc.X_ne_zero
    have hDθ₀ : D₀ θ₀ = algebraMap C K₀ c⁻¹ * θ₀ := by
      dsimp [θ₀, D₀, φ_M₁K₀]
      rw [extendOfIsAlgebraic_algebraMap, expRatFuncDerivation_X, map_mul]
      rfl
    have hMK₀ : ∀ a : M, D₀ (φ_MK₀ a) = φ_MK₀ (D_MC a) := fun a ↦ by
      dsimp [φ_MK₀, φ_M₁K₀, φ_MM₁, D₀]
      rw [extendOfIsAlgebraic_algebraMap, expRatFuncDerivation_extends]
    have hDθ₀_ne : D₀ θ₀ ≠ 0 := by
      rw [hDθ₀]
      exact mul_ne_zero ((map_ne_zero (algebraMap C K₀)).mpr (inv_ne_zero hc0)) hθ₀_ne
    have hDθ₀_mem : D₀ θ₀ ∈ (D₀.constantSubfield)⟮θ₀⟯ := by
      rw [hDθ₀]
      let c_const : D₀.constantSubfield := ⟨algebraMap C K₀ c⁻¹, mem_constantSubfield_iff.mpr
        (D₀.map_algebraMap c⁻¹)⟩
      exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ c_const)
        (IntermediateField.mem_adjoin_simple_self _ θ₀)
    refine logDeriv_descent_over_extension (C := C) (M := M) (K₀ := K₀) φ_MK₀ rfl hMK₀ hf0 hdu_ne
      hm hz_M0 hDz_M (θ₀ := θ₀) hDθ₀_ne hDθ₀_mem (c⁻¹ : C) ?_
    intro γ hγ_tr hDγ
    let t_γ := evalTranscendentalHom hγ_tr u
    have hdu_mul : f * RatFunc.deriv u = RatFunc.C c⁻¹ * u := by
      have h1 : f * f⁻¹ = 1 := mul_inv_cancel₀ hf0
      rw [hcu] at h1
      calc f * RatFunc.deriv u = (f * (RatFunc.C c / u * RatFunc.deriv u)) *
            (RatFunc.C c⁻¹ * u) := by rw [map_inv₀]; field_simp [ratFunc_C_ne_zero hc0, hu0]
        _ = 1 * (RatFunc.C c⁻¹ * u) := by rw [h1]
        _ = RatFunc.C c⁻¹ * u := one_mul _
    have hDt_γ : D₀ t_γ = algebraMap C K₀ c⁻¹ * t_γ := by
      rw [deriv_evalTranscendental_eq_mul_f D₀ hγ_tr hDγ u,
        mul_comm (evalTranscendentalHom hγ_tr (RatFunc.deriv u)), ← map_mul, hdu_mul, map_mul,
        show evalTranscendentalHom hγ_tr (RatFunc.C c⁻¹) = algebraMap C K₀ c⁻¹ from
          (evalTranscendentalHom hγ_tr).commutes c⁻¹]
    have hdiv_const : D₀ (t_γ / θ₀) = 0 := by
      rw [D₀.leibniz_div, hDt_γ, hDθ₀, smul_eq_mul, smul_eq_mul]
      ring
    let μ : D₀.constantSubfield := ⟨t_γ / θ₀, mem_constantSubfield_iff.mpr hdiv_const⟩
    have hμ_ne : (μ : K₀) ≠ 0 := fun h0 ↦ by
      have ht0 : t_γ = 0 := (div_eq_zero_iff.mp h0).resolve_right hθ₀_ne
      exact hγ_tr ⟨u.num, RatFunc.num_ne_zero hu0, by
        have h1 : Polynomial.aeval γ u.num / Polynomial.aeval γ u.denom = 0 :=
          (evalTranscendentalHom_eq_div hγ_tr u).symm.trans ht0
        exact (div_eq_zero_iff.mp h1).resolve_right
          fun h0 ↦ hγ_tr ⟨u.denom, u.denom_ne_zero, h0⟩⟩
    have ht_eq : t_γ = (μ : K₀) * θ₀ := (div_mul_cancel₀ t_γ hθ₀_ne).symm
    have hθ_eq : θ₀ = (μ : K₀)⁻¹ * t_γ := by rw [ht_eq, inv_mul_cancel_left₀ hμ_ne]
    have h_alg_eq : (D₀.constantSubfield)⟮t_γ⟯ = (D₀.constantSubfield)⟮θ₀⟯ := by
      apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff]
      · rintro z hz
        rcases Set.mem_singleton_iff.mp hz with rfl
        rw [ht_eq]
        exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ μ)
          (IntermediateField.mem_adjoin_simple_self _ θ₀)
      · rintro z hz
        rcases Set.mem_singleton_iff.mp hz with rfl
        rw [hθ_eq]
        exact IntermediateField.mul_mem _
          (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ μ))
          (IntermediateField.mem_adjoin_simple_self _ t_γ)
    refine ⟨h_alg_eq, ?_⟩
    rw [map_sub, autonRatFuncDeriv_of_const_coeffs (algebraMap C K₀) D₀ D₀.map_algebraMap,
      autonRatFuncDeriv_C, hDt_γ, ← map_mul, hdu_mul, map_mul, RatFunc.mapFieldHom_C,
      map_mul, ← mul_sub]

end SkewExponentialLogDerivDescent

end Derivation

end
