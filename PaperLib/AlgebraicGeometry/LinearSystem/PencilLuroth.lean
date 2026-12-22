module

public import PaperLib.AlgebraicGeometry.LinearSystem.Basic
public import PaperLib.AlgebraicGeometry.LinearSystem.SubfieldLuroth
public import PaperLib.FieldTheory.Separable.Regular
public import Mathlib.Algebra.Polynomial.Homogenize

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Bertini Pencil Lüroth Infrastructure

Support module for `PaperLib.AlgebraicGeometry.LinearSystem.BertiniTheorem`, housing the
binary homogeneous substitution `MvPolynomial.evalBinHomog` and the composite-pencil Lüroth
factorization `MvPolynomial.pencil_luroth_factorization`.

## Main declarations

* `MvPolynomial.evalBinHomog`, `MvPolynomial.evalBinHomog_def`, `MvPolynomial.evalBinHomog_apply`,
  `MvPolynomial.isHomogeneous_evalBinHomog`: binary homogeneous substitution `P(u, v)`.
* `MvPolynomial.pencil_luroth_factorization`: over an algebraically closed field, a coprime
  degree-`d ≥ 2` pencil whose members are all reducible factors as a binary pencil over a
  smaller-degree pencil `u, v` with only finitely many reducible members.

## References

* Shamil Asgarli, Dragos Ghioca, Zinovy Reichstein, *Linear system of hypersurfaces passing
  through a Galois orbit*, arXiv:2310.10361 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped IntermediateField Polynomial TensorProduct

namespace MvPolynomial

open PaperLib.MvPolynomial (fractionRingX fractionRingX_apply aeval_fractionRingX
  algebraicIndependent_fractionRingX adjoin_range_fractionRingX_eq_top
  algebraicIndependent_fractionRingX_compl algebraicClosure_fractionRing_eq_bot)

section PencilLuroth

/-- Binary homogeneous substitution `P(u, v) = MvPolynomial.aeval ![u, v] P`. -/
noncomputable def evalBinHomog {K σ : Type*} [CommSemiring K]
    (u v : MvPolynomial σ K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial σ K :=
  aeval ![u, v]

/-- Definitional formula for `MvPolynomial.evalBinHomog`. -/
lemma evalBinHomog_def {K σ : Type*} [CommSemiring K] (u v : MvPolynomial σ K) :
    evalBinHomog u v = aeval ![u, v] := rfl

/-- Evaluation formula for `MvPolynomial.evalBinHomog`. -/
@[simp, grind =]
lemma evalBinHomog_apply {K σ : Type*} [CommSemiring K] (u v : MvPolynomial σ K)
    (P : MvPolynomial (Fin 2) K) :
    evalBinHomog u v P = aeval ![u, v] P := rfl

/-- Evaluating a degree-`m` homogeneous binary form at degree-`dz` forms produces a degree-`m * dz`
homogeneous form. -/
lemma isHomogeneous_evalBinHomog {K σ : Type*} [CommSemiring K]
    {u v : MvPolynomial σ K} {dz m : ℕ} (hu : u.IsHomogeneous dz) (hv : v.IsHomogeneous dz)
    {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous m) :
    (evalBinHomog u v P).IsHomogeneous (m * dz) := by
  rw [evalBinHomog, P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  have hs_deg : s 0 + s 1 = m := by
    have hw := hP (mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simpa using hw
  have hprod : (s.prod fun i k ↦ (![u, v] : Fin 2 → MvPolynomial σ K) i ^ k) =
      u ^ s 0 * v ^ s 1 := by
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp
  rw [hprod]
  have hmul := (hu.pow (s 0)).mul (hv.pow (s 1))
  rw [mul_comm dz (s 0), mul_comm dz (s 1), ← add_mul, hs_deg] at hmul
  exact hmul.C_mul _

private lemma exists_relPrime_div_eq {K σ : Type*} [Field K]
    (z : FractionRing (MvPolynomial σ K)) :
    ∃ u v : MvPolynomial σ K, v ≠ 0 ∧ IsRelPrime u v ∧
      z = algebraMap (MvPolynomial σ K) _ u / algebraMap (MvPolynomial σ K) _ v := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨u, v, c, hrel, ha, hb'⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a b hb0
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (hb' ▸ hb0)
  have hv0 : v ≠ 0 := right_ne_zero_of_mul (hb' ▸ hb0)
  refine ⟨u, v, hv0, hrel, ?_⟩
  rw [← ha, ← hb', map_mul, map_mul]
  exact mul_div_mul_left _ _
    ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial σ K) _)).mpr hc0)

private lemma rescale_const_eq_of_isHomogeneous {K σ : Type*} [Field K]
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) (t : K) :
    rescale (fun _ : σ ↦ t) p = C (t ^ d) * p := by
  ext m
  rw [coeff_rescale, coeff_C_mul]
  by_cases hm : m.degree = d
  · congr 1
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hm]
  · rw [hp.coeff_eq_zero hm, mul_zero, mul_zero]

private noncomputable def scaleFractionEquiv {K : Type*} (σ : Type*) [Field K] (t : Kˣ) :
    FractionRing (MvPolynomial σ K) ≃ₐ[K] FractionRing (MvPolynomial σ K) :=
  IsFractionRing.algEquivOfAlgEquiv (rescaleEquiv (fun _ : σ ↦ t))

private lemma scaleFractionEquiv_algebraMap {K : Type*} (σ : Type*) [Field K] (t : Kˣ)
    (p : MvPolynomial σ K) :
    scaleFractionEquiv σ t (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
        (rescale (fun _ : σ ↦ (t : K)) p) := by
  rw [scaleFractionEquiv, IsFractionRing.algEquivOfAlgEquiv_algebraMap, rescaleEquiv_apply]

private lemma isHomogeneous_relPrime_of_div_isAlgebraic_over_homog_ratio {K σ : Type*}
    [Field K] [Infinite K] {d : ℕ} {f g : MvPolynomial σ K}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    {w z : FractionRing (MvPolynomial σ K)}
    (hw_eq : w = -(algebraMap (MvPolynomial σ K) _ f / algebraMap (MvPolynomial σ K) _ g))
    (hz_alg : IsAlgebraic K⟮w⟯ z) (hz_tr : Transcendental K z)
    {u v : MvPolynomial σ K} (hv0 : v ≠ 0) (huv : IsRelPrime u v)
    (hz_eq : z = algebraMap (MvPolynomial σ K) _ u / algebraMap (MvPolynomial σ K) _ v) :
    ∃ dz : ℕ, 1 ≤ dz ∧ u.IsHomogeneous dz ∧ v.IsHomogeneous dz ∧ u ≠ 0 := by
  classical
  let L := FractionRing (MvPolynomial σ K)
  let ι : MvPolynomial σ K →+* L := algebraMap (MvPolynomial σ K) L
  have hι_inj : Function.Injective ι := IsFractionRing.injective (MvPolynomial σ K) L
  have hu0 : u ≠ 0 := fun h0 ↦ hz_tr <| by
    rw [hz_eq, h0, map_zero, zero_div]
    exact isAlgebraic_zero
  have hscale_w (t : Kˣ) : scaleFractionEquiv σ t w = w := by
    have htd0 : ι (C ((t : K) ^ d)) ≠ 0 :=
      (map_ne_zero_iff _ hι_inj).mpr ((map_ne_zero C).mpr (pow_ne_zero d t.ne_zero))
    rw [hw_eq, map_neg, map_div₀, scaleFractionEquiv_algebraMap, scaleFractionEquiv_algebraMap,
      rescale_const_eq_of_isHomogeneous hf, rescale_const_eq_of_isHomogeneous hg,
      map_mul, map_mul, mul_div_mul_left _ _ htd0]
  have hfix_Kw (t : Kˣ) (x : K⟮w⟯) : scaleFractionEquiv σ t x.val = x.val := by
    let Ffix : IntermediateField K L :=
      { (scaleFractionEquiv σ t).toAlgHom.toRingHom.eqLocus (AlgHom.id K L).toRingHom with
        algebraMap_mem' := fun c ↦ (scaleFractionEquiv σ t).commutes c
        inv_mem' := fun {y} (hy : scaleFractionEquiv σ t y = y) ↦ by
          change scaleFractionEquiv σ t y⁻¹ = y⁻¹
          rw [map_inv₀, hy] }
    have hle : K⟮w⟯ ≤ Ffix := IntermediateField.adjoin_simple_le_iff.mpr (hscale_w t)
    exact hle x.property
  let P : K⟮w⟯[X] := minpoly K⟮w⟯ z
  have hP0 : P ≠ 0 := minpoly.ne_zero hz_alg.isIntegral
  let P_L : L[X] := P.map (algebraMap K⟮w⟯ L)
  have hP_L0 : P_L ≠ 0 := Polynomial.map_ne_zero hP0
  have hroot_scale (t : Kˣ) : scaleFractionEquiv σ t z ∈ P_L.roots := by
    rw [Polynomial.mem_roots hP_L0, Polynomial.IsRoot.def]
    have haev : Polynomial.eval₂ (algebraMap K⟮w⟯ L) z P = 0 := by
      rw [← Polynomial.aeval_def]; exact minpoly.aeval K⟮w⟯ z
    have hmap := congrArg (scaleFractionEquiv σ t).toRingHom haev
    rw [map_zero, Polynomial.hom_eval₂] at hmap
    have hcomp : (scaleFractionEquiv σ t).toRingHom.comp (algebraMap K⟮w⟯ L) = algebraMap K⟮w⟯ L :=
      RingHom.ext fun x ↦ hfix_Kw t x
    rwa [hcomp, ← Polynomial.eval_map] at hmap
  have hKunits_inf : Infinite Kˣ := by
    have hne0_inf : ({a : K | a ≠ 0}).Infinite :=
      (Set.finite_singleton (0 : K)).infinite_compl
    have : Infinite {a : K | a ≠ 0} := hne0_inf.to_subtype
    exact Infinite.of_injective (fun x : {a : K | a ≠ 0} ↦ Units.mk0 x.val x.property) fun x y h ↦
      Subtype.ext (congrArg Units.val h)
  let rootMap : Kˣ → P_L.roots.toFinset :=
    fun t ↦ ⟨scaleFractionEquiv σ t z, Multiset.mem_toFinset.mpr (hroot_scale t)⟩
  obtain ⟨r₀, hr₀_sub⟩ := Finite.exists_infinite_fiber rootMap
  have hr₀ : (rootMap ⁻¹' {r₀}).Infinite := Set.infinite_coe_iff.mp hr₀_sub
  obtain ⟨t₀, ht₀⟩ := hr₀.nonempty
  have hstab_inf : ({s : Kˣ | scaleFractionEquiv σ s z = z}).Infinite := by
    have hinj : Function.Injective (fun t : Kˣ ↦ t₀⁻¹ * t) := mul_right_injective t₀⁻¹
    refine (hr₀.image hinj.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht_eq : scaleFractionEquiv σ t z = scaleFractionEquiv σ t₀ z := by
      have h1 : (rootMap t : L) = r₀.val := congrArg Subtype.val (Set.mem_preimage.mp ht)
      have h2 : (rootMap t₀ : L) = r₀.val := congrArg Subtype.val (Set.mem_preimage.mp ht₀)
      exact h1.trans h2.symm
    change scaleFractionEquiv σ (t₀⁻¹ * t) z = z
    have hcomp_s : ∀ (a b : Kˣ) (y : L),
        scaleFractionEquiv σ (a * b) y = scaleFractionEquiv σ b (scaleFractionEquiv σ a y) := by
      intro a b y
      obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) y
      rw [map_div₀, map_div₀, map_div₀, scaleFractionEquiv_algebraMap,
        scaleFractionEquiv_algebraMap, scaleFractionEquiv_algebraMap,
        scaleFractionEquiv_algebraMap, scaleFractionEquiv_algebraMap,
        scaleFractionEquiv_algebraMap, rescale_rescale, rescale_rescale]
      rfl
    have hinv_s : ∀ y : L, scaleFractionEquiv σ t₀⁻¹ (scaleFractionEquiv σ t₀ y) = y := fun y ↦ by
      rw [← hcomp_s t₀ t₀⁻¹ y, mul_inv_cancel]
      obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) y
      rw [map_div₀, scaleFractionEquiv_algebraMap, scaleFractionEquiv_algebraMap]
      have h1 : (fun _ : σ ↦ ((1 : Kˣ) : K)) = 1 := rfl
      rw [h1, rescale_one, AlgHom.id_apply, AlgHom.id_apply]
    rw [mul_comm t₀⁻¹ t, hcomp_s t t₀⁻¹ z, ht_eq, hinv_s]
  obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr hu0
  let dz : ℕ := m₀.degree
  have hdiv_eq : ∀ s : Kˣ, scaleFractionEquiv σ s z = z →
      ∃ c : K, rescale (fun _ : σ ↦ (s : K)) u = C c * u ∧
        rescale (fun _ : σ ↦ (s : K)) v = C c * v := by
    intro s hs
    rw [hz_eq, map_div₀, scaleFractionEquiv_algebraMap, scaleFractionEquiv_algebraMap] at hs
    have hιv : ι v ≠ 0 := (map_ne_zero_iff _ hι_inj).mpr hv0
    have hιsv : ι (rescale (fun _ : σ ↦ (s : K)) v) ≠ 0 := by
      refine (map_ne_zero_iff _ hι_inj).mpr ?_
      rw [← rescaleEquiv_apply]
      exact (map_ne_zero_iff _ (rescaleEquiv (fun _ : σ ↦ s)).injective).mpr hv0
    have hcross_L : ι (rescale (fun _ : σ ↦ (s : K)) u * v) =
        ι (u * rescale (fun _ : σ ↦ (s : K)) v) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hιsv hιv).mp hs
    have hcross : rescale (fun _ : σ ↦ (s : K)) u * v = u * rescale (fun _ : σ ↦ (s : K)) v :=
      hι_inj hcross_L
    have hudvd : u ∣ rescale (fun _ : σ ↦ (s : K)) u :=
      huv.dvd_of_dvd_mul_right ⟨rescale (fun _ : σ ↦ (s : K)) v, by rw [← hcross, mul_comm]⟩
    have hvdvd : rescale (fun _ : σ ↦ (s : K)) u ∣ u := by
      let e := rescaleEquiv (fun _ : σ ↦ s)
      have hrel_s : IsRelPrime (rescale (fun _ : σ ↦ (s : K)) u)
          (rescale (fun _ : σ ↦ (s : K)) v) := by
        intro p hpu hpv
        have hpu' : p ∣ e u := by rwa [rescaleEquiv_apply]
        have hpv' : p ∣ e v := by rwa [rescaleEquiv_apply]
        have h1 : e.symm p ∣ u := by
          have hm := map_dvd e.symm hpu'
          rwa [e.symm_apply_apply] at hm
        have h2 : e.symm p ∣ v := by
          have hm := map_dvd e.symm hpv'
          rwa [e.symm_apply_apply] at hm
        simpa only [e.apply_symm_apply] using (huv h1 h2).map e
      exact hrel_s.dvd_of_dvd_mul_right ⟨v, by rw [hcross, mul_comm]⟩
    obtain ⟨unit_u, hunit_u⟩ := associated_of_dvd_dvd hudvd hvdvd
    have hdeg0 : (unit_u : MvPolynomial σ K).totalDegree = 0 :=
      (isUnit_iff_totalDegree_eq_zero unit_u.ne_zero).mp unit_u.isUnit
    have hc : (unit_u : MvPolynomial σ K) = C ((unit_u : MvPolynomial σ K).coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp hdeg0
    let c : K := (unit_u : MvPolynomial σ K).coeff 0
    have hsu : rescale (fun _ : σ ↦ (s : K)) u = C c * u := by
      rw [← hunit_u, hc, mul_comm]
    have hsv : rescale (fun _ : σ ↦ (s : K)) v = C c * v := by
      apply mul_left_cancel₀ hu0
      rw [← hcross, hsu]
      ring
    exact ⟨c, hsu, hsv⟩
  have hdeg_eq_dz : ∀ m : σ →₀ ℕ, (u.coeff m ≠ 0 ∨ v.coeff m ≠ 0) → m.degree = dz := by
    intro m hm
    by_contra hne
    let q : K[X] := Polynomial.X ^ m.degree - Polynomial.X ^ dz
    have hq0 : q ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun r : K[X] ↦ r.coeff m.degree) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_left rfl,
        Polynomial.coeff_X_pow, ite_eq_right hne, sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    have hroots_fin : ({s : Kˣ | q.IsRoot (s : K)}).Finite :=
      (Polynomial.finite_setOfPred_isRoot hq0).preimage fun _ _ _ _ hab ↦ Units.ext hab
    obtain ⟨s, hs_stab, hs_nroot⟩ := (hstab_inf.sdiff hroots_fin).nonempty
    obtain ⟨c, hsu, hsv⟩ := hdiv_eq s hs_stab
    have hprod_deg (n : σ →₀ ℕ) : (n.prod fun _ k ↦ (s : K) ^ k) = (s : K) ^ n.degree := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
    have hc_eq : c = (s : K) ^ dz := by
      have hc0 := congrArg (fun r : MvPolynomial σ K ↦ r.coeff m₀) hsu
      rw [coeff_rescale, coeff_C_mul, hprod_deg] at hc0
      exact (mul_right_cancel₀ (mem_support_iff.mp hm₀) hc0).symm
    have hm_eq : (s : K) ^ m.degree = c := by
      rcases hm with hmu | hmv
      · have hcm := congrArg (fun r : MvPolynomial σ K ↦ r.coeff m) hsu
        rw [coeff_rescale, coeff_C_mul, hprod_deg] at hcm
        exact mul_right_cancel₀ hmu hcm
      · have hcm := congrArg (fun r : MvPolynomial σ K ↦ r.coeff m) hsv
        rw [coeff_rescale, coeff_C_mul, hprod_deg] at hcm
        exact mul_right_cancel₀ hmv hcm
    apply hs_nroot
    change q.IsRoot (s : K)
    simp [q, Polynomial.IsRoot.def, hm_eq, hc_eq]
  have hu_hom : u.IsHomogeneous dz := fun m hm ↦ by
    rw [Finsupp.degree_eq_weight_one] at hdeg_eq_dz
    exact hdeg_eq_dz m (Or.inl hm)
  have hv_hom : v.IsHomogeneous dz := fun m hm ↦ by
    rw [Finsupp.degree_eq_weight_one] at hdeg_eq_dz
    exact hdeg_eq_dz m (Or.inr hm)
  have hdz_pos : 1 ≤ dz := by
    by_contra h0
    have hdz0 : dz = 0 := by omega
    rw [hdz0] at hu_hom hv_hom
    let cu : K := u.coeff 0
    let cv : K := v.coeff 0
    have hcu : u = C cu := totalDegree_eq_zero_iff_eq_C.mp (hu_hom.totalDegree hu0)
    have hcv : v = C cv := totalDegree_eq_zero_iff_eq_C.mp (hv_hom.totalDegree hv0)
    apply hz_tr
    have hz_const : z = algebraMap K L (cu / cv) := by
      rw [hz_eq, hcu, hcv, ← algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial σ K) L,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial σ K) L, ← map_div₀]
    rw [hz_const]
    exact isAlgebraic_algebraMap _
  exact ⟨dz, hdz_pos, hu_hom, hv_hom, hu0⟩

private lemma transcendental_pencil_ratio {K : Type*} [Field K]
    {n d : ℕ} {f g : MvPolynomial (Fin (n + 1)) K} (hg : g.IsHomogeneous d)
    (hg0 : g ≠ 0) (hfg : IsRelPrime f g) (hd : 1 ≤ d)
    {w : FractionRing (MvPolynomial (Fin (n + 1)) K)}
    (hw_eq : w = -(algebraMap (MvPolynomial (Fin (n + 1)) K) _ f /
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ g)) :
    Transcendental K w := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let ι : MvPolynomial (Fin (n + 1)) K →+* L := algebraMap _ L
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ L
  have hιg0 : ι g ≠ 0 := (map_ne_zero_iff _ hι_inj).mpr hg0
  intro hw_alg
  have hw_bot : w ∈ (⊥ : IntermediateField K L) := by
    rw [← algebraicClosure_fractionRing_eq_bot K (Fin (n + 1)),
      mem_algebraicClosure_iff]
    exact hw_alg
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hw_bot
  have hrel_L : ι (f + C c * g) = 0 := by
    rw [map_add, map_mul, ← algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (n + 1)) K) L, hc, hw_eq]
    change ι f + -(ι f / ι g) * ι g = 0
    rw [neg_mul, div_mul_cancel₀ _ hιg0, add_neg_cancel]
  have hfcg : f + C c * g = 0 := hι_inj (hrel_L.trans (map_zero _).symm)
  have hfeq : f = C (-c) * g := by
    rw [map_neg, neg_mul]
    exact eq_neg_of_add_eq_zero_left hfcg
  have hg_unit : IsUnit g := hfg ⟨C (-c), by rw [hfeq, mul_comm]⟩ dvd_rfl
  have hg_deg0 : g.totalDegree = 0 := (isUnit_iff_totalDegree_eq_zero hg0).mp hg_unit
  have hd0 : d = 0 := (hg.totalDegree hg0).symm.trans hg_deg0
  omega

private lemma algebraicIndependent_ratFunc_succAbove {K : Type*} [Field K] {n : ℕ}
    (i₀ : Fin (n + 1)) {w : FractionRing (MvPolynomial (Fin (n + 1)) K)}
    (hw_tr : Transcendental K w)
    (hw_tr_E₀ : Transcendental (IntermediateField.adjoin K
      (Set.range fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j))) w) :
    let _ : Algebra (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K)) :=
      TauCeti.ratFuncAlgebraOfTranscendental hw_tr
    AlgebraicIndependent (RatFunc K)
      (fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j)) := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let x : Fin (n + 1) → L := fractionRingX K (Fin (n + 1))
  let s : Set L := Set.range (fun j : Fin n ↦ x (i₀.succAbove j))
  let E₀ : IntermediateField K L := IntermediateField.adjoin K s
  have hsub_indep : AlgebraicIndependent K (fun j : Fin n ↦ x (i₀.succAbove j)) :=
    (algebraicIndependent_fractionRingX K (Fin (n + 1))).comp i₀.succAbove
      Fin.succAbove_right_injective
  have hw_indep_E₀ : AlgebraicIndependent E₀ (fun _ : Unit ↦ w) :=
    algebraicIndependent_unique_type_iff.mpr hw_tr_E₀
  have hsum_indep : AlgebraicIndependent K
      (Sum.elim (fun _ : Unit ↦ w) (fun j : Fin n ↦ x (i₀.succAbove j))) :=
    hsub_indep.sumElim_of_tower
      (fun _ ⟨j, hj⟩ ↦ ⟨⟨x (i₀.succAbove j), IntermediateField.subset_adjoin K s ⟨j, rfl⟩⟩, hj⟩)
      hw_indep_E₀
  have hcomp_Kw : AlgebraicIndependent K⟮w⟯ (fun j : Fin n ↦ x (i₀.succAbove j)) := by
    let g_sum : Unit ⊕ Fin n → L :=
      Sum.elim (fun _ : Unit ↦ w) (fun j : Fin n ↦ x (i₀.succAbove j))
    let S_inl : Set (Unit ⊕ Fin n) := Set.range Sum.inl
    have hsplit := (AlgebraicIndependent.iff_adjoin_image S_inl).mp hsum_indep
    have himg : g_sum '' S_inl = {w} := by
      ext z
      simp only [Set.mem_image, Set.mem_range, S_inl, Set.mem_singleton_iff, g_sum]
      exact ⟨fun ⟨_, ⟨_, rfl⟩, h⟩ ↦ h.symm, fun h ↦ ⟨Sum.inl (), ⟨(), rfl⟩, h.symm⟩⟩
    have h2 : AlgebraicIndepOn (Algebra.adjoin K (g_sum '' S_inl)) g_sum S_inlᶜ := hsplit.2
    have h2' : AlgebraicIndepOn (Algebra.adjoin K {w}) g_sum S_inlᶜ := by
      rwa [himg] at h2
    let f_inr : Fin n → ↥S_inlᶜ := fun j ↦ ⟨Sum.inr j, by simp [S_inl]⟩
    have hf_inr : Function.Injective f_inr := fun j₁ j₂ hj ↦
      Sum.inr_injective (congrArg Subtype.val hj)
    exact IntermediateField.algebraicIndependent_adjoin_iff.mpr (h2'.comp f_inr hf_inr)
  let _ : Algebra (RatFunc K) L := TauCeti.ratFuncAlgebraOfTranscendental hw_tr
  let e_rf : RatFunc K ≃ₐ[K] K⟮w⟯ := RatFunc.algEquivOfTranscendental w hw_tr
  rw [algebraicIndependent_iff] at hcomp_Kw ⊢
  intro p hp
  have hcomp_eq : (algebraMap K⟮w⟯ L).comp e_rf.toRingHom = algebraMap (RatFunc K) L := by
    ext r
    exact (TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_apply hw_tr r).symm
  have hp' : aeval (fun j : Fin n ↦ x (i₀.succAbove j)) (p.map e_rf.toRingHom) = 0 := by
    rw [aeval_def, eval₂_map, hcomp_eq]
    exact hp
  exact MvPolynomial.map_injective e_rf.toRingHom e_rf.injective
    ((hcomp_Kw (p.map e_rf.toRingHom) hp').trans (map_zero _).symm)

private lemma isPurelyTranscendental_ratFunc_adjoin {K : Type*} [Field K] {n : ℕ}
    (i₀ : Fin (n + 1)) {w : FractionRing (MvPolynomial (Fin (n + 1)) K)}
    (hw_tr : Transcendental K w)
    (hw_tr_E₀ : Transcendental (IntermediateField.adjoin K
      (Set.range fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j))) w) :
    let _ : Algebra (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K)) :=
      TauCeti.ratFuncAlgebraOfTranscendental hw_tr
    PaperLib.Algebra.IsPurelyTranscendental (RatFunc K) (IntermediateField.adjoin (RatFunc K)
      (Set.range fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j))) := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let _ : Algebra (RatFunc K) L := TauCeti.ratFuncAlgebraOfTranscendental hw_tr
  let x : Fin (n + 1) → L := fractionRingX K (Fin (n + 1))
  let s : Set L := Set.range (fun j : Fin n ↦ x (i₀.succAbove j))
  let F : IntermediateField (RatFunc K) L := IntermediateField.adjoin (RatFunc K) s
  let xF : Fin n → F := fun j ↦
    ⟨x (i₀.succAbove j), IntermediateField.subset_adjoin (RatFunc K) s ⟨j, rfl⟩⟩
  have hs_indep_rf : AlgebraicIndependent (RatFunc K) (fun j : Fin n ↦ x (i₀.succAbove j)) :=
    algebraicIndependent_ratFunc_succAbove i₀ hw_tr hw_tr_E₀
  have hs_indep_F : AlgebraicIndependent (RatFunc K) xF := by
    rw [algebraicIndependent_iff] at hs_indep_rf ⊢
    intro p hp
    apply hs_indep_rf p
    have hpL := congrArg (algebraMap F L) hp
    rw [map_zero] at hpL
    have hcomp : (algebraMap F L).comp (aeval (R := RatFunc K) xF).toRingHom =
        (aeval (R := RatFunc K) (fun j : Fin n ↦ x (i₀.succAbove j))).toRingHom := by
      apply ringHom_ext
      · intro r; simp
      · intro j; simp [xF]
    exact (DFunLike.congr_fun hcomp p).symm.trans hpL
  refine PaperLib.Algebra.IsPurelyTranscendental.of_algebraicIndependent hs_indep_F ?_
  rw [eq_top_iff]
  intro y _
  have hmap : (IntermediateField.adjoin (RatFunc K) (Set.range xF)).map F.val = F := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hy_map : y.val ∈ (IntermediateField.adjoin (RatFunc K) (Set.range xF)).map F.val := by
    rw [hmap]
    exact y.property
  rw [IntermediateField.mem_map] at hy_map
  obtain ⟨y', hy', hy'_eq⟩ := hy_map
  have hy_eq : y' = y := Subtype.ext hy'_eq
  exact hy_eq ▸ hy'

private lemma pderiv_linear_pencil_ne_zero_in_fractionRing {K : Type*} [Field K]
    {n d : ℕ} (hd : 1 ≤ d) {f g : MvPolynomial (Fin (n + 1)) K}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg : IsRelPrime f g)
    {i₀ : Fin (n + 1)} (hi₀ : pderiv i₀ f ≠ 0) :
    let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
    let ι : MvPolynomial (Fin (n + 1)) K →+* L := algebraMap _ L
    let w : L := -(ι f / ι g)
    ι (pderiv i₀ f) + w * ι (pderiv i₀ g) ≠ 0 := by
  intro L ι w hval
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ L
  have hιg0 : ι g ≠ 0 := (map_ne_zero_iff _ hι_inj).mpr hg0
  have hcross_L : ι (g * pderiv i₀ f - f * pderiv i₀ g) = 0 := by
    rw [map_sub, map_mul, map_mul]
    have hmul := congrArg (· * ι g) hval
    rw [zero_mul, add_mul] at hmul
    have hw_mul : w * ι (pderiv i₀ g) * ι g = -(ι f) * ι (pderiv i₀ g) := by
      dsimp only [w]
      rw [neg_mul, neg_mul, mul_right_comm, div_mul_cancel₀ _ hιg0, neg_mul]
    rw [hw_mul] at hmul
    linear_combination hmul
  have hcross : g * pderiv i₀ f = f * pderiv i₀ g :=
    sub_eq_zero.mp (hι_inj (hcross_L.trans (map_zero _).symm))
  have hfdvd : f ∣ pderiv i₀ f :=
    hfg.dvd_of_dvd_mul_left ⟨pderiv i₀ g, by rw [mul_comm, ← hcross, mul_comm]⟩
  have hf_deg_le : f.totalDegree ≤ (pderiv i₀ f).totalDegree := by
    obtain ⟨r, hr⟩ := hfdvd
    have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hi₀)
    rw [hr, totalDegree_mul_of_isDomain hf0 hr0]
    exact Nat.le_add_right _ _
  have hpderiv_lt : (pderiv i₀ f).totalDegree ≤ f.totalDegree - 1 :=
    totalDegree_pderiv_le i₀ f
  have hf_pos : 1 ≤ f.totalDegree := hf.totalDegree hf0 ▸ hd
  omega

private lemma isSeparable_fractionRing_over_ratFunc_adjoin {K : Type*} [Field K]
    {n d : ℕ} (hd : 1 ≤ d) {f g : MvPolynomial (Fin (n + 1)) K}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg : IsRelPrime f g)
    {i₀ : Fin (n + 1)} (hi₀ : pderiv i₀ f ≠ 0)
    {w : FractionRing (MvPolynomial (Fin (n + 1)) K)}
    (hw_eq : w = -(algebraMap (MvPolynomial (Fin (n + 1)) K) _ f /
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ g))
    [Algebra (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K))]
    [IsScalarTower K (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K))]
    (hw_algMap :
      algebraMap (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K)) RatFunc.X = w) :
    let F : IntermediateField (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K)) :=
      IntermediateField.adjoin (RatFunc K)
        (Set.range fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j))
    Algebra.IsSeparable F (FractionRing (MvPolynomial (Fin (n + 1)) K)) ∧
      IsAlgebraic F (fractionRingX K (Fin (n + 1)) i₀) := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let ι : MvPolynomial (Fin (n + 1)) K →+* L := algebraMap _ L
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ L
  have hιg0 : ι g ≠ 0 := (map_ne_zero_iff _ hι_inj).mpr hg0
  let x : Fin (n + 1) → L := fractionRingX K (Fin (n + 1))
  let s : Set L := Set.range (fun j : Fin n ↦ x (i₀.succAbove j))
  let F : IntermediateField (RatFunc K) L := IntermediateField.adjoin (RatFunc K) s
  let algKF : K →+* F := (algebraMap (RatFunc K) F).comp (algebraMap K (RatFunc K))
  have halgKF_L : (algebraMap F L).comp algKF = algebraMap K L := by
    ext c
    change (algebraMap (RatFunc K) L) ((algebraMap K (RatFunc K)) c) = algebraMap K L c
    exact (IsScalarTower.algebraMap_apply K (RatFunc K) L c).symm
  let P_F : MvPolynomial (Fin (n + 1)) F :=
    f.map algKF + C (algebraMap (RatFunc K) F RatFunc.X) * g.map algKF
  let xF : Fin n → F := fun j ↦
    ⟨x (i₀.succAbove j), IntermediateField.subset_adjoin (RatFunc K) s ⟨j, rfl⟩⟩
  let q : F[X] := (finSuccEquiv' F i₀ P_F).map (eval xF)
  have hPF_L : P_F.map (algebraMap F L) =
      f.map (algebraMap K L) + C w * g.map (algebraMap K L) := by
    simp only [P_F, map_add, map_mul, map_C, map_map, halgKF_L]
    have hXw : algebraMap F L (algebraMap (RatFunc K) F RatFunc.X) = w := by
      rw [← IsScalarTower.algebraMap_apply (RatFunc K) F L]
      exact hw_algMap
    rw [hXw]
  have hins : Fin.insertNth i₀ (x i₀) (fun j : Fin n ↦ x (i₀.succAbove j)) = x := by
    ext k
    exact Fin.succAboveCases i₀ (by simp) (fun j ↦ by simp) k
  have hcomp_eval : (algebraMap F L).comp (eval xF) =
      eval₂Hom (algebraMap F L) (fun j : Fin n ↦ x (i₀.succAbove j)) := by
    apply ringHom_ext
    · intro r; simp
    · intro j; simp [xF]
  have hq_eval : Polynomial.aeval (x i₀) q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map, hcomp_eval,
      polynomial_eval_map_finSuccEquiv', hins, ← eval_map, hPF_L, map_add, map_mul, eval_C,
      eval_map, eval_map, ← aeval_def, ← aeval_def, aeval_fractionRingX, aeval_fractionRingX,
      hw_eq]
    change ι f + -(ι f / ι g) * ι g = 0
    rw [neg_mul, div_mul_cancel₀ _ hιg0, add_neg_cancel]
  have hq_deriv : Polynomial.aeval (x i₀) q.derivative ≠ 0 := by
    intro hd0
    have hderiv_eq : q.derivative = (finSuccEquiv' F i₀ (pderiv i₀ P_F)).map (eval xF) := by
      rw [finSuccEquiv'_pderiv]
      exact Polynomial.derivative_map _ _
    have h1 : (eval x) ((pderiv i₀ P_F).map (algebraMap F L)) = 0 := by
      rw [hderiv_eq, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map, hcomp_eval,
        polynomial_eval_map_finSuccEquiv', hins, ← eval_map] at hd0
      exact hd0
    have hpd_map : (pderiv i₀ P_F).map (algebraMap F L) =
        pderiv i₀ (P_F.map (algebraMap F L)) := (pderiv_map (φ := algebraMap F L)).symm
    rw [hpd_map, hPF_L] at h1
    have hval : ι (pderiv i₀ f) + w * ι (pderiv i₀ g) = 0 := by
      rw [map_add, pderiv_C_mul, pderiv_map, pderiv_map, map_add, map_mul, eval_C, eval_map,
        eval_map, ← aeval_def, ← aeval_def, aeval_fractionRingX, aeval_fractionRingX] at h1
      exact h1
    rw [hw_eq] at hval
    exact pderiv_linear_pencil_ne_zero_in_fractionRing hd hf hf0 hg0 hfg hi₀ hval
  have hgen_F : F⟮x i₀⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    have hy_top : y ∈ (⊤ : IntermediateField K L) := trivial
    rw [← adjoin_range_fractionRingX_eq_top K (Fin (n + 1))] at hy_top
    have hle_sub : (IntermediateField.adjoin K (Set.range x)).toSubfield ≤
        F⟮x i₀⟯.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨k, rfl⟩)
      · have hc_eq : algebraMap K L c = (algebraMap F L) (algKF c) :=
          (RingHom.congr_fun halgKF_L c).symm
        rw [hc_eq]
        exact F⟮x i₀⟯.algebraMap_mem (algKF c)
      · refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) k
        · exact IntermediateField.mem_adjoin_simple_self F (x i₀)
        · exact F⟮x i₀⟯.algebraMap_mem (xF j)
    exact hle_sub hy_top
  have hsep_FL :=
    TauCeti.algebra_isSeparable_of_aeval_derivative_ne_zero hgen_F hq_eval hq_deriv
  exact ⟨hsep_FL, q, fun h0 ↦ hq_deriv (by rw [h0, Polynomial.derivative_zero, map_zero]),
    hq_eval⟩

private lemma subfield_le_of_ratFunc_adjoin {K : Type*} [Field K] {n : ℕ}
    (i₀ : Fin (n + 1)) {w : FractionRing (MvPolynomial (Fin (n + 1)) K)}
    [Algebra (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K))]
    [IsScalarTower K (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K))]
    (hw_algMap :
      algebraMap (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K)) RatFunc.X = w) :
    let s : Set (FractionRing (MvPolynomial (Fin (n + 1)) K)) :=
      Set.range fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j)
    (IntermediateField.adjoin (RatFunc K) s).toSubfield ≤
      (IntermediateField.adjoin K s)⟮w⟯.toSubfield := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let s : Set L := Set.range fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j)
  let E₀ : IntermediateField K L := IntermediateField.adjoin K s
  change (IntermediateField.adjoin (RatFunc K) s).toSubfield ≤ E₀⟮w⟯.toSubfield
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
  rintro _ (⟨r, rfl⟩ | ⟨j, rfl⟩)
  · have hr_mem : r ∈ (⊤ : IntermediateField K (RatFunc K)) := trivial
    rw [← RatFunc.adjoin_X] at hr_mem
    have hsub_map : Subfield.map (algebraMap (RatFunc K) L)
        (IntermediateField.adjoin K {(RatFunc.X : RatFunc K)}).toSubfield ≤
        E₀⟮w⟯.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.map_le_iff_le_comap, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | hxX)
      · change algebraMap (RatFunc K) L (algebraMap K (RatFunc K) c) ∈ E₀⟮w⟯
        rw [← IsScalarTower.algebraMap_apply K (RatFunc K) L,
          IsScalarTower.algebraMap_apply K E₀ L]
        exact E₀⟮w⟯.algebraMap_mem (algebraMap K E₀ c)
      · change algebraMap (RatFunc K) L _ ∈ E₀⟮w⟯
        rw [Set.mem_singleton_iff.mp hxX, hw_algMap]
        exact IntermediateField.mem_adjoin_simple_self E₀ w
    exact hsub_map ⟨r, hr_mem, rfl⟩
  · exact E₀⟮w⟯.algebraMap_mem ⟨_, IntermediateField.subset_adjoin K s ⟨j, rfl⟩⟩

private lemma isAlgebraic_of_mem_subfield_eq {L : Type*} [Field L]
    {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ L] [Algebra E₂ L]
    {x : L} (hx : IsAlgebraic E₁ x)
    (hmem : ∀ a : E₁, ∃ b : E₂, algebraMap E₂ L b = algebraMap E₁ L a) :
    IsAlgebraic E₂ x := by
  classical
  obtain ⟨r, hr0, hrev⟩ := hx
  let chooseE₂ : E₁ → E₂ := fun a ↦ Classical.choose (hmem a)
  have hchoose : ∀ a : E₁, algebraMap E₂ L (chooseE₂ a) = algebraMap E₁ L a :=
    fun a ↦ Classical.choose_spec (hmem a)
  let r' : E₂[X] := r.sum fun k a ↦ Polynomial.C (chooseE₂ a) * Polynomial.X ^ k
  have hr'_map : r'.map (algebraMap E₂ L) = r.map (algebraMap E₁ L) := by
    dsimp only [r', Polynomial.sum]
    rw [Polynomial.map_sum]
    simp_rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hchoose]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow r]
    rw [Polynomial.map_sum]
    simp_rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  have hr0' : r' ≠ 0 := fun h0 ↦
    Polynomial.map_ne_zero hr0 (by rw [← hr'_map, h0, Polynomial.map_zero])
  refine ⟨r', hr0', ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hr'_map, Polynomial.eval_map]
  exact hrev

private lemma transcendental_fractionRingX_compl {K : Type*} [Field K] {n : ℕ}
    (i₀ : Fin (n + 1)) :
    Transcendental (IntermediateField.adjoin K (Set.range fun j : Fin n ↦
      fractionRingX K (Fin (n + 1)) (i₀.succAbove j))) (fractionRingX K (Fin (n + 1)) i₀) := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let x : Fin (n + 1) → L := fractionRingX K (Fin (n + 1))
  let s : Set L := Set.range (fun j : Fin n ↦ x (i₀.succAbove j))
  have hcompl := algebraicIndependent_fractionRingX_compl K ({i₀}ᶜ : Set (Fin (n + 1)))
  have himg : fractionRingX K (Fin (n + 1)) '' ({i₀}ᶜ : Set (Fin (n + 1))) = s := by
    ext z
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, s, Set.mem_range, x]
    exact ⟨fun ⟨k, hk, hkz⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hk; ⟨j, hj ▸ hkz⟩,
      fun ⟨j, hjz⟩ ↦ ⟨i₀.succAbove j, Fin.succAbove_ne i₀ j, hjz⟩⟩
  rw [himg] at hcompl
  have hunit := hcompl.comp
    (fun _ : Unit ↦ (⟨i₀, by simp⟩ : ↥(({i₀}ᶜ : Set (Fin (n + 1)))ᶜ)))
    (Function.injective_of_subsingleton _)
  exact algebraicIndependent_unique_type_iff.mp hunit

private lemma isAlgebraic_of_adjoin_tower {K L : Type*} [Field K] [Field L] [Algebra K L]
    {w x : L} (hw : IsAlgebraic K w) (hx : IsAlgebraic K⟮w⟯ x) :
    IsAlgebraic K x := by
  have : Algebra.IsAlgebraic K K⟮w⟯ := IntermediateField.isAlgebraic_adjoin_simple hw.isIntegral
  have : Algebra.IsAlgebraic K⟮w⟯ K⟮w⟯⟮x⟯ :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have : Algebra.IsAlgebraic K K⟮w⟯⟮x⟯ := Algebra.IsAlgebraic.trans K K⟮w⟯ K⟮w⟯⟮x⟯
  obtain ⟨p, hp0, hpev⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K)
    (⟨x, IntermediateField.mem_adjoin_simple_self K⟮w⟯ x⟩ : K⟮w⟯⟮x⟯)
  refine ⟨p, hp0, ?_⟩
  have h1 := congrArg (K⟮w⟯⟮x⟯.val : K⟮w⟯⟮x⟯ →+* L) hpev
  rw [Polynomial.aeval_def, map_zero, Polynomial.hom_eval₂] at h1
  have hcomp : (K⟮w⟯⟮x⟯.val : K⟮w⟯⟮x⟯ →+* L).comp (algebraMap K K⟮w⟯⟮x⟯) = algebraMap K L := by
    ext a
    exact (IsScalarTower.algebraMap_apply K K⟮w⟯ L a).symm
  rw [Polynomial.aeval_def, ← hcomp]
  exact h1

private lemma transcendental_of_ratFunc_adjoin_base {K : Type*} [Field K] {n : ℕ}
    (i₀ : Fin (n + 1)) {w : FractionRing (MvPolynomial (Fin (n + 1)) K)}
    [Algebra (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K))]
    [IsScalarTower K (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K))]
    (hw_algMap :
      algebraMap (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K)) RatFunc.X = w)
    (hxi₀_alg_F : IsAlgebraic (IntermediateField.adjoin (RatFunc K)
      (Set.range fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j)))
      (fractionRingX K (Fin (n + 1)) i₀)) :
    Transcendental (IntermediateField.adjoin K
      (Set.range fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j))) w := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let x : Fin (n + 1) → L := fractionRingX K (Fin (n + 1))
  let s : Set L := Set.range (fun j : Fin n ↦ x (i₀.succAbove j))
  let F : IntermediateField (RatFunc K) L := IntermediateField.adjoin (RatFunc K) s
  let E₀ : IntermediateField K L := IntermediateField.adjoin K s
  have hxi₀_tr_E₀ : Transcendental E₀ (x i₀) := transcendental_fractionRingX_compl i₀
  intro hw_alg_E₀
  have hle := subfield_le_of_ratFunc_adjoin i₀ hw_algMap
  have hxi₀_alg_E₀w : IsAlgebraic E₀⟮w⟯ (x i₀) :=
    isAlgebraic_of_mem_subfield_eq (E₁ := F) (E₂ := E₀⟮w⟯) hxi₀_alg_F fun a ↦
      ⟨⟨a.val, hle a.property⟩, rfl⟩
  exact hxi₀_tr_E₀ (isAlgebraic_of_adjoin_tower hw_alg_E₀ hxi₀_alg_E₀w)

private lemma isTranscendentalSeparable_ratFunc_of_relPrime_pderiv_ne_zero {K : Type*} [Field K]
    {n d : ℕ} {f g : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg : IsRelPrime f g)
    {i₀ : Fin (n + 1)} (hi₀ : pderiv i₀ f ≠ 0)
    {w : FractionRing (MvPolynomial (Fin (n + 1)) K)} (hw_tr : Transcendental K w)
    (hw_eq : w = -(algebraMap (MvPolynomial (Fin (n + 1)) K) _ f /
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ g)) :
    let _ : Algebra (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K)) :=
      TauCeti.ratFuncAlgebraOfTranscendental hw_tr
    Algebra.IsTranscendentalSeparable (RatFunc K)
      (FractionRing (MvPolynomial (Fin (n + 1)) K)) := by
  have hd : 1 ≤ d := by
    by_contra hd0
    have hf_deg0 : f.totalDegree = 0 := (by omega : d = 0) ▸ hf.totalDegree hf0
    have hfc : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hf_deg0
    exact hi₀ (by rw [hfc, pderiv_C])
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let _ : Algebra (RatFunc K) L := TauCeti.ratFuncAlgebraOfTranscendental hw_tr
  have : IsScalarTower K (RatFunc K) L := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hw_tr
  have hw_algMap : algebraMap (RatFunc K) L RatFunc.X = w :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hw_tr
  let F : IntermediateField (RatFunc K) L := IntermediateField.adjoin (RatFunc K)
    (Set.range fun j : Fin n ↦ fractionRingX K (Fin (n + 1)) (i₀.succAbove j))
  obtain ⟨hsep_FL, hxi₀_alg_F⟩ :=
    isSeparable_fractionRing_over_ratFunc_adjoin hd hf hf0 hg0 hfg hi₀ hw_eq hw_algMap
  have hw_tr_E₀ := transcendental_of_ratFunc_adjoin_base i₀ hw_algMap hxi₀_alg_F
  have hF_pt : PaperLib.Algebra.IsPurelyTranscendental (RatFunc K) F :=
    isPurelyTranscendental_ratFunc_adjoin i₀ hw_tr hw_tr_E₀
  have : Algebra.IsTranscendentalSeparable (RatFunc K) F := hF_pt.isTranscendentalSeparable
  have : Algebra.IsTranscendentalSeparable F L := inferInstance
  exact Algebra.IsTranscendentalSeparable.trans (RatFunc K) F L

private lemma ker_aeval_pencil_ratFunc {K : Type*} [Field K] {n : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) K} (hg0 : g ≠ 0) (hfg : IsRelPrime f g)
    {w : FractionRing (MvPolynomial (Fin (n + 1)) K)} (hw_tr : Transcendental K w)
    (hw_eq : w = -(algebraMap (MvPolynomial (Fin (n + 1)) K) _ f /
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ g)) :
    let _ : Algebra (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K)) :=
      TauCeti.ratFuncAlgebraOfTranscendental hw_tr
    RingHom.ker (aeval (R := RatFunc K) (fractionRingX K (Fin (n + 1)))).toRingHom = Ideal.span
      {f.map (algebraMap K (RatFunc K)) + C RatFunc.X * g.map (algebraMap K (RatFunc K))} := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let _ : Algebra (RatFunc K) L := TauCeti.ratFuncAlgebraOfTranscendental hw_tr
  have : IsScalarTower K (RatFunc K) L := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hw_tr
  have hφ_X : algebraMap (RatFunc K) L RatFunc.X = w :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hw_tr
  let ev_rf : MvPolynomial (Fin (n + 1)) (RatFunc K) →ₐ[RatFunc K] L :=
    aeval (fractionRingX K (Fin (n + 1)))
  change RingHom.ker ev_rf.toRingHom = _
  let R := MvPolynomial (Fin (n + 1)) K
  let ιR : R →+* L := algebraMap R L
  have hιg0 : ιR g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hg0
  let P_rf : MvPolynomial (Fin (n + 1)) (RatFunc K) :=
    f.map (algebraMap K (RatFunc K)) + C RatFunc.X * g.map (algebraMap K (RatFunc K))
  have hev_P : ev_rf P_rf = 0 := by
    have hmap_R (p : R) : ev_rf (p.map (algebraMap K (RatFunc K))) = ιR p := by
      change aeval (fractionRingX K (Fin (n + 1))) (p.map (algebraMap K (RatFunc K))) = ιR p
      rw [aeval_map_algebraMap, aeval_fractionRingX]
    change ev_rf (f.map _ + C RatFunc.X * g.map _) = 0
    rw [map_add, map_mul, hmap_R f, hmap_R g, aeval_C, hφ_X, hw_eq, neg_mul,
      div_mul_cancel₀ _ hιg0, add_neg_cancel]
  refine le_antisymm (fun Q_rf hQ ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hev_P)
  rw [RingHom.mem_ker] at hQ
  let _ : Algebra (MvPolynomial (Fin (n + 1)) K[X]) (MvPolynomial (Fin (n + 1)) (RatFunc K)) :=
    MvPolynomial.algebraMvPolynomial
  have _ : IsLocalization
      ((nonZeroDivisors K[X]).map (C : K[X] →+* MvPolynomial (Fin (n + 1)) K[X]))
      (MvPolynomial (Fin (n + 1)) (RatFunc K)) :=
    MvPolynomial.isLocalization (nonZeroDivisors K[X]) (RatFunc K)
  obtain ⟨⟨Q_poly, D_sub⟩, hQ_sec⟩ :=
    IsLocalization.surj
      ((nonZeroDivisors K[X]).map (C : K[X] →+* MvPolynomial (Fin (n + 1)) K[X])) Q_rf
  obtain ⟨D, hD_mem, hD_eq⟩ := Submonoid.mem_map.mp D_sub.property
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hD_mem
  have hQ_rf_eq : Q_rf * (C D : MvPolynomial (Fin (n + 1)) K[X]).map (algebraMap K[X] (RatFunc K)) =
      Q_poly.map (algebraMap K[X] (RatFunc K)) := by
    have hsec : Q_rf * algebraMap (MvPolynomial (Fin (n + 1)) K[X])
        (MvPolynomial (Fin (n + 1)) (RatFunc K)) (D_sub : MvPolynomial (Fin (n + 1)) K[X]) =
        algebraMap (MvPolynomial (Fin (n + 1)) K[X])
        (MvPolynomial (Fin (n + 1)) (RatFunc K)) Q_poly := hQ_sec
    rw [← hD_eq] at hsec
    exact hsec
  let swapToRX : MvPolynomial (Fin (n + 1)) K[X] →+* Polynomial R :=
    eval₂Hom (Polynomial.mapRingHom (C : K →+* R)) (fun i ↦ Polynomial.C (X i))
  let swapFromRX : Polynomial R →+* MvPolynomial (Fin (n + 1)) K[X] :=
    Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (C Polynomial.X)
  have hswap_left : swapFromRX.comp swapToRX = RingHom.id _ := by
    apply ringHom_ext
    · intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add] at hp₁ hp₂ ⊢; rw [hp₁, hp₂]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        have hC_a : (MvPolynomial.map (σ := Fin (n + 1)) Polynomial.C) (C a) =
            C (Polynomial.C a) := map_C Polynomial.C a
        simp only [RingHom.comp_apply, RingHom.id_apply, swapToRX, eval₂Hom_C,
          Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X, swapFromRX,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul, map_pow,
          hC_a]
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply, swapToRX, eval₂Hom_X', swapFromRX,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact map_X Polynomial.C i
  let evalW : MvPolynomial (Fin (n + 1)) K[X] →+* L :=
    ev_rf.toRingHom.comp (MvPolynomial.map (algebraMap K[X] (RatFunc K)))
  have hevalW_Qpoly : evalW Q_poly = 0 := by
    have h1 : evalW Q_poly = ev_rf Q_rf * evalW (C D) := by
      dsimp only [evalW]
      rw [RingHom.comp_apply, RingHom.comp_apply, ← hQ_rf_eq, map_mul]
      rfl
    change ev_rf.toRingHom Q_rf = 0 at hQ
    rw [show ev_rf Q_rf = ev_rf.toRingHom Q_rf from rfl, hQ, zero_mul] at h1
    exact h1
  have hevalW_eq_aeval : Polynomial.eval₂ ιR w (swapToRX Q_poly) = evalW Q_poly := by
    have hhom : (Polynomial.eval₂RingHom ιR w).comp swapToRX = evalW := by
      apply ringHom_ext
      · intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add] at hp₁ hp₂ ⊢; rw [hp₁, hp₂]
        | monomial k a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [RingHom.comp_apply, swapToRX, eval₂Hom_C, Polynomial.coe_mapRingHom,
            Polynomial.map_C, Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            Polynomial.eval₂_X, evalW, map_mul, map_pow]
          congr 1
          · change ιR (C a) = ev_rf.toRingHom
                (MvPolynomial.map (algebraMap K[X] (RatFunc K)) (C (Polynomial.C a)))
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C, RatFunc.algebraMap_C,
              ← RatFunc.algebraMap_eq_C, aeval_C, ← IsScalarTower.algebraMap_apply K (RatFunc K) L,
              IsScalarTower.algebraMap_apply K R L, algebraMap_eq]
          · congr 1
            change w = ev_rf.toRingHom
                (MvPolynomial.map (algebraMap K[X] (RatFunc K)) (C Polynomial.X))
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C, RatFunc.algebraMap_X, aeval_C,
              hφ_X]
      · intro i
        change (Polynomial.eval₂RingHom ιR w) (eval₂Hom (Polynomial.mapRingHom (C : K →+* R))
            (fun j ↦ Polynomial.C (X j)) (X i)) =
            ev_rf.toRingHom (MvPolynomial.map (algebraMap K[X] (RatFunc K)) (X i))
        rw [eval₂Hom_X', Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, map_X]
        change ιR (X i) = aeval (fractionRingX K (Fin (n + 1))) (X i)
        rw [aeval_X, fractionRingX_apply]
    exact DFunLike.congr_fun hhom Q_poly
  have hroot_w : Polynomial.IsRoot ((swapToRX Q_poly).map ιR) w := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, hevalW_eq_aeval, hevalW_Qpoly]
  let L_lin : Polynomial R := Polynomial.C g * Polynomial.X + Polynomial.C f
  have hL_prim : L_lin.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨q, hq⟩
    have hrf : r ∣ f := ⟨q.coeff 0, by
      have hc0 := congrArg (fun p : Polynomial R ↦ p.coeff 0) hq
      simpa [L_lin] using hc0⟩
    have hrg : r ∣ g := ⟨q.coeff 1, by
      have hc1 := congrArg (fun p : Polynomial R ↦ p.coeff 1) hq
      simpa [L_lin] using hc1⟩
    exact hfg hrf hrg
  have hL_dvd_frac : L_lin.map ιR ∣ (swapToRX Q_poly).map ιR := by
    have hlin_eq : L_lin.map ιR = Polynomial.C (ιR g) * (Polynomial.X - Polynomial.C w) := by
      ext k
      simp only [L_lin, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs with hk1 hk0
      · omega
      · simp
      · change ιR g * 0 + ιR f = ιR g * (0 - w)
        rw [mul_zero, zero_add, zero_sub, mul_neg, hw_eq]
        change ιR f = -(ιR g * -(ιR f / ιR g))
        rw [mul_neg, neg_neg, mul_div_cancel₀ _ hιg0]
      · simp
    rw [hlin_eq]
    have hu : IsUnit (Polynomial.C (ιR g)) := (IsUnit.mk0 _ hιg0).map Polynomial.C
    exact hu.mul_left_dvd.mpr (Polynomial.dvd_iff_isRoot.mpr hroot_w)
  obtain ⟨H_RX, hH_RX⟩ := hL_prim.dvd_of_fraction_map_dvd_fraction_map hL_dvd_frac
  have hQpoly_eq : Q_poly =
      (f.map Polynomial.C + C Polynomial.X * g.map Polynomial.C) * swapFromRX H_RX := by
    have h1 := congrArg swapFromRX hH_RX
    have h2 : swapFromRX (swapToRX Q_poly) = Q_poly := DFunLike.congr_fun hswap_left Q_poly
    rw [h2, map_mul] at h1
    rw [h1]
    congr 1
    simp only [L_lin, swapFromRX, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    ring
  have hmap_P : (f.map Polynomial.C + C Polynomial.X * g.map Polynomial.C).map
      (algebraMap K[X] (RatFunc K)) = P_rf := by
    have hcomp_K : (algebraMap K[X] (RatFunc K)).comp Polynomial.C = algebraMap K (RatFunc K) := by
      ext c; rw [RingHom.comp_apply, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    simp only [P_rf, map_add, map_mul, map_C, map_map, hcomp_K, RatFunc.algebraMap_X]
  have hD_rf_ne : algebraMap K[X] (RatFunc K) D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  rw [hQpoly_eq, map_mul, hmap_P, map_C] at hQ_rf_eq
  rw [Ideal.mem_span_singleton]
  refine ⟨C (algebraMap K[X] (RatFunc K) D)⁻¹ *
      (swapFromRX H_RX).map (algebraMap K[X] (RatFunc K)), ?_⟩
  apply mul_right_cancel₀ ((map_ne_zero C).mpr hD_rf_ne)
  change Q_rf * C (algebraMap K[X] (RatFunc K) D) =
    P_rf * (C (algebraMap K[X] (RatFunc K) D)⁻¹ *
      (swapFromRX H_RX).map (algebraMap K[X] (RatFunc K))) * C (algebraMap K[X] (RatFunc K) D)
  rw [hQ_rf_eq]
  calc P_rf * (swapFromRX H_RX).map (algebraMap K[X] (RatFunc K))
      = P_rf * ((C (algebraMap K[X] (RatFunc K) D)⁻¹ * C (algebraMap K[X] (RatFunc K) D)) *
          (swapFromRX H_RX).map (algebraMap K[X] (RatFunc K))) := by
        rw [← map_mul, inv_mul_cancel₀ hD_rf_ne, map_one, one_mul]
    _ = P_rf * (C (algebraMap K[X] (RatFunc K) D)⁻¹ *
          (swapFromRX H_RX).map (algebraMap K[X] (RatFunc K))) *
          C (algebraMap K[X] (RatFunc K) D) := by ring

private lemma isAbsolutelyIrreducible_pencil_of_isIntegrallyClosedIn_and_pderiv_ne_zero
    {K : Type*} [Field K] {n d : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg : IsRelPrime f g)
    {i₀ : Fin (n + 1)} (hi₀ : pderiv i₀ f ≠ 0)
    {w : FractionRing (MvPolynomial (Fin (n + 1)) K)}
    (hw_eq : w = -(algebraMap (MvPolynomial (Fin (n + 1)) K) _ f /
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ g))
    (hw_tr : Transcendental K w)
    (hic : IsIntegrallyClosedIn K⟮w⟯ (FractionRing (MvPolynomial (Fin (n + 1)) K))) :
    let _ : Algebra (RatFunc K) (FractionRing (MvPolynomial (Fin (n + 1)) K)) :=
      TauCeti.ratFuncAlgebraOfTranscendental hw_tr
    (f.map (algebraMap K (RatFunc K)) +
      C RatFunc.X * g.map (algebraMap K (RatFunc K))).IsAbsolutelyIrreducible := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let _ : Algebra (RatFunc K) L := TauCeti.ratFuncAlgebraOfTranscendental hw_tr
  have htsep_rf : Algebra.IsTranscendentalSeparable (RatFunc K) L :=
    isTranscendentalSeparable_ratFunc_of_relPrime_pderiv_ne_zero hf hf0 hg0 hfg hi₀ hw_tr hw_eq
  let e_rf : RatFunc K ≃ₐ[K] K⟮w⟯ := RatFunc.algEquivOfTranscendental w hw_tr
  have hic_rf : IsIntegrallyClosedIn (RatFunc K) L := by
    rw [isIntegrallyClosedIn_iff] at hic ⊢
    refine ⟨(algebraMap (RatFunc K) L).injective, fun {x} hx ↦ ?_⟩
    obtain ⟨p, hp_monic, hp_eval⟩ := hx
    have hx_Kw : IsIntegral K⟮w⟯ x := by
      refine ⟨p.map e_rf.toRingHom, hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp_eq : (algebraMap K⟮w⟯ L).comp e_rf.toRingHom = algebraMap (RatFunc K) L := by
        ext r; exact (TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_apply hw_tr r).symm
      rw [hcomp_eq]; exact hp_eval
    obtain ⟨y, rfl⟩ := hic.2 hx_Kw
    exact ⟨e_rf.symm y, by
      rw [TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_apply hw_tr]
      exact congrArg (Subtype.val : K⟮w⟯ → L) (e_rf.apply_symm_apply y)⟩
  have : Algebra.IsRegularExtension (RatFunc K) L := ⟨htsep_rf, hic_rf⟩
  let P_rf : MvPolynomial (Fin (n + 1)) (RatFunc K) :=
    f.map (algebraMap K (RatFunc K)) + C RatFunc.X * g.map (algebraMap K (RatFunc K))
  let Ω := AlgebraicClosure (RatFunc K)
  have : IsDomain (Ω ⊗[RatFunc K] L) := Algebra.IsRegularExtension.isDomain_tensorProduct' Ω
  let ev_rf : MvPolynomial (Fin (n + 1)) (RatFunc K) →ₐ[RatFunc K] L :=
    aeval (fractionRingX K (Fin (n + 1)))
  have hker_ev : RingHom.ker ev_rf.toRingHom = Ideal.span {P_rf} :=
    ker_aeval_pencil_ratFunc hg0 hfg hw_tr hw_eq
  let j_sub : Ω ⊗[RatFunc K] ev_rf.range →ₐ[Ω] Ω ⊗[RatFunc K] L :=
    Algebra.TensorProduct.map (AlgHom.id Ω Ω) ev_rf.range.val
  have hj_inj : Function.Injective j_sub :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) ev_rf.range.val.toLinearMap
      Subtype.val_injective
  have : IsDomain (Ω ⊗[RatFunc K] ev_rf.range) := hj_inj.isDomain j_sub.toRingHom
  let g_surj := Algebra.TensorProduct.map (AlgHom.id (RatFunc K) Ω) ev_rf.rangeRestrict
  have hker_g : RingHom.ker g_surj.toRingHom = Ideal.span {(1 : Ω) ⊗ₜ[RatFunc K] P_rf} := by
    rw [AlgHom.toRingHom_eq_coe,
      Algebra.TensorProduct.lTensor_ker _ ev_rf.rangeRestrict_surjective,
      AlgHom.ker_rangeRestrict]
    change Ideal.map Algebra.TensorProduct.includeRightRingHom (RingHom.ker ev_rf.toRingHom) = _
    rw [hker_ev, Ideal.map_span, Set.image_singleton,
      Algebra.TensorProduct.includeRightRingHom_apply]
  have hPrf_ne : P_rf ≠ 0 := by
    intro h0
    obtain ⟨s₀, hs₀⟩ := exists_coeff_ne_zero hg0
    have hc := congrArg (fun r : MvPolynomial (Fin (n + 1)) (RatFunc K) ↦ r.coeff s₀) h0
    simp only [P_rf, AddMonoidAlgebra.coeff_add, add_apply, coeff_map, coeff_C_mul,
      AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hc
    have hgs₀ : algebraMap K (RatFunc K) (g.coeff s₀) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hs₀
    have hX_c : (RatFunc.X : RatFunc K) =
        algebraMap K (RatFunc K) (-f.coeff s₀ / g.coeff s₀) := by
      rw [map_div₀, map_neg]; exact eq_div_of_mul_eq hgs₀ (eq_neg_of_add_eq_zero_right hc)
    exact RatFunc.transcendental_X (hX_c ▸ isAlgebraic_algebraMap _)
  have htmul_ne : ((1 : Ω) ⊗ₜ[RatFunc K] P_rf) ≠ 0 := by
    rw [← map_ne_zero_iff (algebraTensorAlgEquiv (RatFunc K) Ω)
      (algebraTensorAlgEquiv (RatFunc K) Ω).injective, algebraTensorAlgEquiv_tmul, one_smul]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _
      (algebraMap (RatFunc K) Ω).injective)).mpr hPrf_ne
  have hker_prime : (RingHom.ker g_surj.toRingHom).IsPrime := RingHom.ker_isPrime g_surj.toRingHom
  rw [hker_g] at hker_prime
  have hprime_tmul : Prime ((1 : Ω) ⊗ₜ[RatFunc K] P_rf) :=
    (Ideal.span_singleton_prime htmul_ne).mp hker_prime
  rw [← MulEquiv.prime_iff (algebraTensorAlgEquiv (RatFunc K) Ω), algebraTensorAlgEquiv_tmul,
    one_smul] at hprime_tmul
  exact isAbsolutelyIrreducible_iff.mpr hprime_tmul.irreducible

private lemma not_isIntegrallyClosedIn_pencil_of_forall_reducible {K : Type*} [Field K]
    [Infinite K] {n d : ℕ} (hd : 2 ≤ d)
    {f g : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg : IsRelPrime f g)
    {i₀ : Fin (n + 1)} (hi₀ : pderiv i₀ f ≠ 0)
    (hred : ∀ c : K, ¬ Irreducible (f + C c * g))
    {w : FractionRing (MvPolynomial (Fin (n + 1)) K)}
    (hw_eq : w = -(algebraMap (MvPolynomial (Fin (n + 1)) K) _ f /
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ g)) :
    ¬ IsIntegrallyClosedIn K⟮w⟯ (FractionRing (MvPolynomial (Fin (n + 1)) K)) := by
  have hw_tr : Transcendental K w := transcendental_pencil_ratio hg hg0 hfg (by omega) hw_eq
  intro hic
  exact not_isAbsolutelyIrreducible_pencil_of_forall_reducible hd hf hg hred
    (isAbsolutelyIrreducible_pencil_of_isIntegrallyClosedIn_and_pderiv_ne_zero
      hf hf0 hg0 hfg hi₀ hw_eq hw_tr hic)

private lemma evalBinHomog_homogenize_eq {K σ : Type*} [Field K]
    {u v : MvPolynomial σ K} (hv0 : v ≠ 0) {p : K[X]} {m : ℕ} (hp : p.natDegree ≤ m) :
    let L := FractionRing (MvPolynomial σ K)
    let ι : MvPolynomial σ K →+* L := algebraMap _ L
    ι (evalBinHomog u v (p.homogenize m)) =
      (ι v) ^ m * Polynomial.aeval (ι u / ι v) p := by
  intro L ι
  have hιv0 : ι v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hv0
  have hcomp : ((IsScalarTower.toAlgHom K (MvPolynomial σ K) L).comp (evalBinHomog u v))
      (p.homogenize m) = aeval ![ι u, ι v] (p.homogenize m) := by
    congr 1
    apply algHom_ext
    intro j
    fin_cases j
    · simp [evalBinHomog, ι]
    · simp [evalBinHomog, ι]
  change ((IsScalarTower.toAlgHom K (MvPolynomial σ K) L).comp (evalBinHomog u v))
      (p.homogenize m) = _
  rw [hcomp, aeval_def, ← eval_map, ← Polynomial.homogenize_map,
    Polynomial.eval_homogenize (p.natDegree_map_le.trans hp) _ (by simpa using hιv0)]
  simp [Polynomial.eval_map, Polynomial.aeval_def, mul_comm]

private lemma isRelPrime_evalBinHomog_of_isCoprime {K σ : Type*} [Field K]
    {u v : MvPolynomial σ K} (hv0 : v ≠ 0) (huv : IsRelPrime u v)
    {A B : K[X]} {m : ℕ} (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m)
    (hmax : max A.natDegree B.natDegree = m) (hab : IsCoprime A B) :
    IsRelPrime (evalBinHomog u v (A.homogenize m)) (evalBinHomog u v (B.homogenize m)) := by
  obtain ⟨P, Q, hPQ⟩ := hab
  let N := max P.natDegree Q.natDegree
  have h1 : evalBinHomog u v (P.homogenize N) * evalBinHomog u v (A.homogenize m) +
      evalBinHomog u v (Q.homogenize N) * evalBinHomog u v (B.homogenize m) = v ^ (N + m) := by
    rw [← map_mul, ← map_mul, ← map_add,
      ← Polynomial.homogenize_mul P A (le_max_left _ _) hA,
      ← Polynomial.homogenize_mul Q B (le_max_right _ _) hB,
      ← Polynomial.homogenize_add, hPQ, Polynomial.homogenize_one, evalBinHomog, map_pow,
      aeval_X]
    simp [N]
  intro r hrA hrB
  by_contra hr_nu
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hvpow0 : v ^ (N + m) = 0 := by
      rw [← h1]
      rw [zero_dvd_iff] at hrA hrB
      rw [hrA, hrB, mul_zero, mul_zero, add_zero]
    exact hv0 (eq_zero_of_pow_eq_zero hvpow0)
  obtain ⟨q, hq_irr, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr0
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hqA : q ∣ evalBinHomog u v (A.homogenize m) := hqr.trans hrA
  have hqB : q ∣ evalBinHomog u v (B.homogenize m) := hqr.trans hrB
  have hqv_pow : q ∣ v ^ (N + m) := by
    rw [← h1]
    exact dvd_add (dvd_mul_of_dvd_right hqA _) (dvd_mul_of_dvd_right hqB _)
  have hqv : q ∣ v := hq_prime.dvd_of_dvd_pow hqv_pow
  have hmod_v (R_poly : K[X]) :
      v ∣ evalBinHomog u v (R_poly.homogenize m) - C (R_poly.coeff m) * u ^ m := by
    rw [Polynomial.homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, map_add, map_sum]
    have hlast : evalBinHomog u v
        (monomial (Finsupp.single 0 m + Finsupp.single 1 0) (R_poly.coeff m)) =
        C (R_poly.coeff m) * u ^ m := by
      simp [evalBinHomog, monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two]
    have hupd : (fun₀ | (0 : Fin 2) => m | 1 => 0) =
        Finsupp.single 0 m + Finsupp.single 1 0 := by
      ext j; fin_cases j <;> simp
    rw [hupd, hlast, add_sub_cancel_right]
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hku : (fun₀ | (0 : Fin 2) => k | 1 => m - k) =
        Finsupp.single 0 k + Finsupp.single 1 (m - k) := by
      ext j; fin_cases j <;> simp
    rw [hku, evalBinHomog, aeval_monomial, algebraMap_eq,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [add_apply, Finsupp.single_eq_same, Fin.isValue, ne_eq, zero_ne_one,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, one_ne_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - k ≠ 0)
    rw [hs, pow_succ]
    exact ⟨C (R_poly.coeff k) * u ^ k * v ^ s, by ring⟩
  have hcoeff_ne : A.coeff m ≠ 0 ∨ B.coeff m ≠ 0 := by
    rcases eq_or_ne m 0 with rfl | hm0
    · by_contra! h0
      have hA0 : A = 0 := by
        ext k; rcases eq_or_ne k 0 with rfl | hk0
        · simp [h0.1]
        · simpa using Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hB0 : B = 0 := by
        ext k; rcases eq_or_ne k 0 with rfl | hk0
        · simp [h0.2]
        · simpa using Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hA0, hB0, mul_zero, mul_zero, add_zero] at hPQ
      exact zero_ne_one hPQ
    · rcases le_total A.natDegree B.natDegree with hle | hle
      · right
        have hBm : B.natDegree = m := (max_eq_right hle).symm.trans hmax
        rw [← hBm]
        exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ hm0 (by simp [h0] at hBm; exact hBm.symm)
      · left
        have hAm : A.natDegree = m := (max_eq_left hle).symm.trans hmax
        rw [← hAm]
        exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ hm0 (by simp [h0] at hAm; exact hAm.symm)
  have hqu : q ∣ u := by
    rcases hcoeff_ne with hAm | hBm
    · have hq_sub := dvd_sub hqA (hqv.trans (hmod_v A))
      rw [sub_sub_cancel] at hq_sub
      exact hq_prime.dvd_of_dvd_pow (((IsUnit.mk0 _ hAm).map C).dvd_mul_left.mp hq_sub)
    · have hq_sub := dvd_sub hqB (hqv.trans (hmod_v B))
      rw [sub_sub_cancel] at hq_sub
      exact hq_prime.dvd_of_dvd_pow (((IsUnit.mk0 _ hBm).map C).dvd_mul_left.mp hq_sub)
  exact hq_prime.not_isUnit (huv hqu hqv)

private lemma finite_reducible_fibers_of_algebraicClosure_adjoin_eq {K : Type*} [Field K]
    {n dz : ℕ} (hdz : 1 ≤ dz)
    {u v : MvPolynomial (Fin (n + 1)) K} (hu : u.IsHomogeneous dz) (hv : v.IsHomogeneous dz)
    (hv0 : v ≠ 0) (huv : IsRelPrime u v)
    (hnot_all_pd : ¬ ∀ c : K, ∀ i : Fin (n + 1), pderiv i (u + C c * v) = 0)
    {z : FractionRing (MvPolynomial (Fin (n + 1)) K)}
    (hz_eq : z = algebraMap (MvPolynomial (Fin (n + 1)) K) _ u /
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ v)
    (hic_z : IsIntegrallyClosedIn K⟮z⟯ (FractionRing (MvPolynomial (Fin (n + 1)) K))) :
    ({c : K | ¬ Irreducible (u + C c * v)}).Finite := by
  rcases eq_or_ne dz 1 with rfl | hdz_ne1
  · refine Set.Finite.subset (Set.finite_empty : (∅ : Set K).Finite) fun c hc ↦ ?_
    have hucv_ne : u + C c * v ≠ 0 := by
      intro h0
      have hueq : u = C (-c) * v := by
        rw [map_neg, neg_mul]
        exact eq_neg_of_add_eq_zero_left h0
      have hv_unit : IsUnit v := huv ⟨C (-c), by rw [hueq, mul_comm]⟩ dvd_rfl
      have hv_deg0 : v.totalDegree = 0 := (isUnit_iff_totalDegree_eq_zero hv0).mp hv_unit
      have h10 : 1 = 0 := (hv.totalDegree hv0).symm.trans hv_deg0
      omega
    exact hc (irreducible_of_isHomogeneous_one (hu.add (hv.C_mul c)) hucv_ne)
  have hdz2 : 2 ≤ dz := by omega
  push Not at hnot_all_pd
  obtain ⟨c₁, i₀, hi₀⟩ := hnot_all_pd
  let u₁ : MvPolynomial (Fin (n + 1)) K := u + C c₁ * v
  have hu₁_hom : u₁.IsHomogeneous dz := hu.add (hv.C_mul c₁)
  have hu₁v_rel : IsRelPrime u₁ v := by
    intro p hpu₁ hpv
    have hpu : p ∣ u := by
      have hsub := dvd_sub hpu₁ (dvd_mul_of_dvd_right hpv (C c₁))
      rwa [add_sub_cancel_right] at hsub
    exact huv hpu hpv
  have hu₁0 : u₁ ≠ 0 := fun h0 ↦ hi₀ (by dsimp only [u₁] at h0; rw [h0, map_zero])
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let ι : MvPolynomial (Fin (n + 1)) K →+* L := algebraMap _ L
  have hιv0 : ι v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hv0
  let w₁ : L := -(ι u₁ / ι v)
  have hw₁_eq_z : w₁ = -(z + algebraMap K L c₁) := by
    rw [hz_eq]
    change -(ι (u + C c₁ * v) / ι v) = -(ι u / ι v + algebraMap K L c₁)
    rw [map_add, map_mul, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply K _ L, add_div,
      mul_div_cancel_right₀ _ hιv0]
  have hKw₁_eq_Kz : K⟮w₁⟯ = K⟮z⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr ?_)
      (IntermediateField.adjoin_simple_le_iff.mpr ?_)
    · rw [hw₁_eq_z]
      exact neg_mem (add_mem (IntermediateField.mem_adjoin_simple_self K z)
        (K⟮z⟯.algebraMap_mem c₁))
    · have hz_w₁ : z = -w₁ - algebraMap K L c₁ := by
        rw [hw₁_eq_z, neg_neg, add_sub_cancel_right]
      rw [hz_w₁]
      exact sub_mem (neg_mem (IntermediateField.mem_adjoin_simple_self K w₁))
        (K⟮w₁⟯.algebraMap_mem c₁)
  have hic_w₁ : IsIntegrallyClosedIn K⟮w₁⟯ L := by
    rw [isIntegrallyClosedIn_iff] at hic_z ⊢
    refine ⟨(algebraMap K⟮w₁⟯ L).injective, fun {x} hx ↦ ?_⟩
    let eqv : K⟮w₁⟯ ≃ₐ[K] K⟮z⟯ := IntermediateField.equivOfEq hKw₁_eq_Kz
    obtain ⟨p, hp_monic, hp_eval⟩ := hx
    have hcomp : (algebraMap K⟮z⟯ L).comp eqv.toRingHom = algebraMap K⟮w₁⟯ L := rfl
    have hx_z : IsIntegral K⟮z⟯ x := ⟨p.map eqv.toRingHom, hp_monic.map _, by
      rw [Polynomial.eval₂_map, hcomp]; exact hp_eval⟩
    obtain ⟨y, hy⟩ := hic_z.2 hx_z
    exact ⟨eqv.symm y, hy⟩
  by_contra hinf
  have hinf_u₁ : ({c : K | ¬ Irreducible (u₁ + C c * v)}).Infinite := by
    have hinj : Function.Injective (fun c : K ↦ c - c₁) := sub_left_injective
    refine ((Set.not_finite.mp hinf).image hinj.injOn).mono ?_
    rintro _ ⟨c, hc, rfl⟩
    change ¬ Irreducible (u₁ + C (c - c₁) * v)
    have heq : u₁ + C (c - c₁) * v = u + C c * v := by
      dsimp only [u₁]
      rw [map_sub]
      ring
    rw [heq]
    exact hc
  have hw₁_tr : Transcendental K w₁ :=
    transcendental_pencil_ratio hv hv0 hu₁v_rel hdz rfl
  exact not_isAbsolutelyIrreducible_pencil_of_infinite hdz2 hu₁_hom hv hinf_u₁
    (isAbsolutelyIrreducible_pencil_of_isIntegrallyClosedIn_and_pderiv_ne_zero
      hu₁_hom hu₁0 hv0 hu₁v_rel hi₀ rfl hw₁_tr hic_w₁)

/-- **Lüroth composite-pencil factorization**: over an algebraically closed field `K` and degree
`d ≥ 2`, if `f, g` are nonzero coprime homogeneous degree-`d` forms in `n + 1` variables such that
`f` has a nonzero partial derivative and every pencil member `f + C c * g` is reducible, then there
exist `m ≥ 2`, `dz ≥ 1` with `m * dz = d`, coprime nonzero homogeneous degree-`dz` forms `u, v`
whose pencil `u + C c * v` is reducible for only finitely many `c : K`, coprime polynomials
`A, B : K[X]` with `max A.natDegree B.natDegree = m` and `A.derivative * B - A * B.derivative ≠ 0`,
and a nonzero scalar `μ : K` such that `f = C μ * evalBinHomog u v (A.homogenize m)` and
`g = C μ * evalBinHomog u v (B.homogenize m)`. -/
theorem pencil_luroth_factorization {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    (hd : 2 ≤ d) {f g : MvPolynomial (Fin (n + 1)) K}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg : IsRelPrime f g)
    {i₀ : Fin (n + 1)} (hi₀ : pderiv i₀ f ≠ 0)
    (hred : ∀ c : K, ¬ Irreducible (f + C c * g)) :
    ∃ (m dz : ℕ) (u v : MvPolynomial (Fin (n + 1)) K) (A B : K[X]) (μ : K),
      2 ≤ m ∧ 1 ≤ dz ∧ m * dz = d ∧
      u.IsHomogeneous dz ∧ v.IsHomogeneous dz ∧ u ≠ 0 ∧ v ≠ 0 ∧ IsRelPrime u v ∧
      ({c : K | ¬ Irreducible (u + C c * v)}).Finite ∧
      A.natDegree ≤ m ∧ B.natDegree ≤ m ∧ max A.natDegree B.natDegree = m ∧
      IsCoprime A B ∧ B.Monic ∧ A.derivative * B - A * B.derivative ≠ 0 ∧ μ ≠ 0 ∧
      f = C μ * evalBinHomog u v (A.homogenize m) ∧
      g = C μ * evalBinHomog u v (B.homogenize m) := by
  let L := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let ι : MvPolynomial (Fin (n + 1)) K →+* L := algebraMap _ L
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ L
  have hιg0 : ι g ≠ 0 := (map_ne_zero_iff _ hι_inj).mpr hg0
  let w : L := -(ι f / ι g)
  have hw_tr : Transcendental K w := transcendental_pencil_ratio hg hg0 hfg (by omega) rfl
  let E_rel : IntermediateField K⟮w⟯ L := algebraicClosure K⟮w⟯ L
  let E_alg : IntermediateField K L := E_rel.restrictScalars K
  have hKw_le_E : K⟮w⟯ ≤ E_alg := fun x hx ↦
    show x ∈ E_rel from E_rel.algebraMap_mem ⟨x, hx⟩
  have halg_E : ∀ y ∈ E_alg, IsAlgebraic K⟮w⟯ y := fun y hy ↦
    mem_algebraicClosure_iff.mp hy
  obtain ⟨z, hE_eq_z⟩ := IntermediateField.exists_adjoin_eq_of_forall_isAlgebraic hw_tr E_alg halg_E
  have hKw_le_Kz : K⟮w⟯ ≤ K⟮z⟯ := hE_eq_z ▸ hKw_le_E
  have hz_tr : Transcendental K z := fun hz_alg_K ↦ hw_tr <| by
    have : Algebra.IsAlgebraic K K⟮z⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hz_alg_K.isIntegral
    exact (Algebra.IsAlgebraic.isAlgebraic (R := K)
      (⟨w, hKw_le_Kz (IntermediateField.mem_adjoin_simple_self K w)⟩ : K⟮z⟯)).algHom K⟮z⟯.val
  have hz_alg_Kw : IsAlgebraic K⟮w⟯ z :=
    halg_E z (hE_eq_z ▸ IntermediateField.mem_adjoin_simple_self K z)
  obtain ⟨u, v, hv0, huv, hz_eq⟩ := exists_relPrime_div_eq z
  obtain ⟨dz, hdz_pos, hu_hom, hv_hom, _hu0⟩ :=
    isHomogeneous_relPrime_of_div_isAlgebraic_over_homog_ratio hf hg rfl hz_alg_Kw hz_tr hv0 huv
      hz_eq
  have hic_Kz : IsIntegrallyClosedIn K⟮z⟯ L := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨(algebraMap K⟮z⟯ L).injective, fun {y} hy ↦ ?_⟩
    have : Algebra.IsAlgebraic K⟮w⟯ K⟮w⟯⟮z⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hz_alg_Kw.isIntegral
    have hKz_eq_Kwz : K⟮z⟯.toSubfield = (K⟮w⟯⟮z⟯).toSubfield := by
      have hres : (K⟮w⟯⟮z⟯).restrictScalars K = K⟮z⟯ := by
        rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_eq_right.mpr hKw_le_Kz]
      exact congrArg IntermediateField.toSubfield hres.symm
    have hmem_Kz : ∀ a : L, a ∈ K⟮z⟯ ↔ a ∈ K⟮w⟯⟮z⟯ := fun a ↦ by
      change a ∈ K⟮z⟯.toSubfield ↔ a ∈ (K⟮w⟯⟮z⟯).toSubfield
      rw [hKz_eq_Kwz]
    let eqv : K⟮z⟯ ≃+* K⟮w⟯⟮z⟯ :=
      { toFun := fun a ↦ ⟨a.val, (hmem_Kz a.val).mp a.property⟩
        invFun := fun b ↦ ⟨b.val, (hmem_Kz b.val).mpr b.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    obtain ⟨p, hp_monic, hp_eval⟩ := hy
    have hcomp : (algebraMap K⟮w⟯⟮z⟯ L).comp eqv.toRingHom = algebraMap K⟮z⟯ L := rfl
    have hy_Kwz : IsIntegral K⟮w⟯⟮z⟯ y := ⟨p.map eqv.toRingHom, hp_monic.map _, by
      rw [Polynomial.eval₂_map, hcomp]; exact hp_eval⟩
    have hy_Kw : IsIntegral K⟮w⟯ y := isIntegral_trans _ hy_Kwz
    have hy_Kz : y ∈ K⟮z⟯ := by
      rw [← hE_eq_z]
      exact mem_algebraicClosure_iff.mpr hy_Kw.isAlgebraic
    exact ⟨⟨y, hy_Kz⟩, rfl⟩
  let e_z : RatFunc K ≃ₐ[K] K⟮z⟯ := RatFunc.algEquivOfTranscendental z hz_tr
  let r : RatFunc K := e_z.symm ⟨w, hKw_le_Kz (IntermediateField.mem_adjoin_simple_self K w)⟩
  let A : K[X] := r.num
  let B : K[X] := r.denom
  let m : ℕ := max A.natDegree B.natDegree
  have hB_monic : B.Monic := r.monic_denom
  have hAB_coprime : IsCoprime A B := r.isCoprime_num_denom
  have hA_le : A.natDegree ≤ m := le_max_left _ _
  have hB_le : B.natDegree ≤ m := le_max_right _ _
  have hm_ge_two : 2 ≤ m := by
    have hfin_eq : Module.finrank K⟮r⟯ (RatFunc K) = m := RatFunc.finrank_eq_max_natDegree r
    have hm_ne_zero : m ≠ 0 := by
      intro hm0
      have hA0 : A.natDegree = 0 := le_antisymm (hm0 ▸ hA_le) (Nat.zero_le _)
      have hB0 : B.natDegree = 0 := le_antisymm (hm0 ▸ hB_le) (Nat.zero_le _)
      obtain ⟨c, hc⟩ := r.eq_C_iff.mpr ⟨hA0, hB0⟩
      have hw_c : w = algebraMap K L c := by
        have h1 : e_z r = ⟨w, hKw_le_Kz (IntermediateField.mem_adjoin_simple_self K w)⟩ :=
          e_z.apply_symm_apply _
        have h2 := congrArg (Subtype.val : K⟮z⟯ → L) h1
        rw [hc, ← RatFunc.algebraMap_eq_C, e_z.commutes] at h2
        exact h2.symm
      exact hw_tr (hw_c ▸ isAlgebraic_algebraMap c)
    by_contra hm_lt2
    have hm1 : m = 1 := by omega
    have htop_r : K⟮r⟯ = (⊤ : IntermediateField K (RatFunc K)) := by
      have hfin1 : Module.finrank K⟮r⟯ (RatFunc K) = 1 := hfin_eq.trans hm1
      have : FiniteDimensional K⟮r⟯ (RatFunc K) := Module.finite_of_finrank_pos (by omega)
      have hle_bot : (⊤ : IntermediateField K⟮r⟯ (RatFunc K)) ≤ ⊥ := by
        have hbot_lt : (⊥ : IntermediateField K⟮r⟯ (RatFunc K)) = ⊤ :=
          IntermediateField.eq_of_le_of_finrank_le bot_le (by
            have htop_fin : Module.finrank K⟮r⟯ (⊤ : IntermediateField K⟮r⟯ (RatFunc K)) = 1 := by
              rw [IntermediateField.finrank_top']
              exact hfin1
            rw [IntermediateField.finrank_bot, htop_fin])
        exact hbot_lt.symm.le
      ext y
      simp only [IntermediateField.mem_top, iff_true]
      have hy_bot : y ∈ (⊥ : IntermediateField K⟮r⟯ (RatFunc K)) := hle_bot (trivial : y ∈ ⊤)
      obtain ⟨⟨y', hy'⟩, rfl⟩ := IntermediateField.mem_bot.mp hy_bot
      exact hy'
    have hKw_eq_Kz : K⟮w⟯ = K⟮z⟯ := by
      have himg : (K⟮r⟯.map e_z.toAlgHom).map K⟮z⟯.val = K⟮z⟯ := by
        rw [htop_r]
        have htop_map : (⊤ : IntermediateField K (RatFunc K)).map e_z.toAlgHom = ⊤ := by
          ext y
          simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and, iff_true]
          exact ⟨e_z.symm y, e_z.apply_symm_apply y⟩
        rw [htop_map]
        ext y
        simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
        exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
      have himg_w : (K⟮r⟯.map e_z.toAlgHom).map K⟮z⟯.val = K⟮w⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton,
          IntermediateField.adjoin_map, Set.image_singleton]
        have her : K⟮z⟯.val (e_z r) = w :=
          congrArg Subtype.val (e_z.apply_symm_apply
            ⟨w, hKw_le_Kz (IntermediateField.mem_adjoin_simple_self K w)⟩)
        change K⟮K⟮z⟯.val (e_z r)⟯ = K⟮w⟯
        rw [her]
      exact himg_w.symm.trans himg
    have hic_Kw : IsIntegrallyClosedIn K⟮w⟯ L := by
      rw [isIntegrallyClosedIn_iff] at hic_Kz ⊢
      refine ⟨(algebraMap K⟮w⟯ L).injective, fun {y} hy ↦ ?_⟩
      let eqv : K⟮w⟯ ≃ₐ[K] K⟮z⟯ := IntermediateField.equivOfEq hKw_eq_Kz
      obtain ⟨p, hp_monic, hp_eval⟩ := hy
      have hcomp : (algebraMap K⟮z⟯ L).comp eqv.toRingHom = algebraMap K⟮w⟯ L := rfl
      have hy_z : IsIntegral K⟮z⟯ y := ⟨p.map eqv.toRingHom, hp_monic.map _, by
        rw [Polynomial.eval₂_map, hcomp]; exact hp_eval⟩
      obtain ⟨y', hy'⟩ := hic_Kz.2 hy_z
      exact ⟨eqv.symm y', hy'⟩
    exact not_isIntegrallyClosedIn_pencil_of_forall_reducible hd hf hg hf0 hg0 hfg hi₀ hred rfl
      hic_Kw
  have hw_AB : w = Polynomial.aeval z A / Polynomial.aeval z B := by
    have h1 : (e_z r : L) = w :=
      congrArg Subtype.val (e_z.apply_symm_apply
        ⟨w, hKw_le_Kz (IntermediateField.mem_adjoin_simple_self K w)⟩)
    rw [← h1, RatFunc.algEquivOfTranscendental_apply]
  have hB_z_ne : Polynomial.aeval z B ≠ 0 := fun h0 ↦
    hB_monic.ne_zero ((_root_.transcendental_iff_injective.mp hz_tr) (h0.trans (map_zero _).symm))
  have hιv0 : ι v ≠ 0 := (map_ne_zero_iff _ hι_inj).mpr hv0
  let A_uv : MvPolynomial (Fin (n + 1)) K := evalBinHomog u v (A.homogenize m)
  let B_uv : MvPolynomial (Fin (n + 1)) K := evalBinHomog u v (B.homogenize m)
  have hA_uv_L : ι A_uv = (ι v) ^ m * Polynomial.aeval z A := by
    rw [hz_eq]
    exact evalBinHomog_homogenize_eq hv0 hA_le
  have hB_uv_L : ι B_uv = (ι v) ^ m * Polynomial.aeval z B := by
    rw [hz_eq]
    exact evalBinHomog_homogenize_eq hv0 hB_le
  have hB_uv_ne : B_uv ≠ 0 := fun h0 ↦
    mul_ne_zero (pow_ne_zero m hιv0) hB_z_ne (hB_uv_L.symm.trans (by rw [h0, map_zero]))
  have hAB_uv_rel : IsRelPrime A_uv B_uv :=
    isRelPrime_evalBinHomog_of_isCoprime hv0 huv hA_le hB_le rfl hAB_coprime
  have hcross_L : ι (f * B_uv) = ι (-g * A_uv) := by
    rw [map_mul, map_mul, map_neg, hA_uv_L, hB_uv_L]
    have hw_div : -(ι f / ι g) = Polynomial.aeval z A / Polynomial.aeval z B := hw_AB
    have hcross_z : -(ι f) * Polynomial.aeval z B = Polynomial.aeval z A * ι g := by
      rw [← neg_div] at hw_div
      exact (div_eq_div_iff hιg0 hB_z_ne).mp hw_div
    calc ι f * (ι v ^ m * Polynomial.aeval z B)
        = -(ι v ^ m * (-(ι f) * Polynomial.aeval z B)) := by ring
      _ = -(ι v ^ m * (Polynomial.aeval z A * ι g)) := by rw [hcross_z]
      _ = -ι g * (ι v ^ m * Polynomial.aeval z A) := by ring
  have hcross : f * B_uv = -g * A_uv := hι_inj hcross_L
  have hA_uv_ne : A_uv ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcross
    exact mul_ne_zero hf0 hB_uv_ne hcross
  have hf_dvd_A : f ∣ A_uv := by
    have hfg_neg : IsRelPrime f (-g) := fun p hpf hpng ↦ hfg hpf (dvd_neg.mp hpng)
    exact hfg_neg.dvd_of_dvd_mul_left ⟨B_uv, hcross.symm⟩
  have hA_dvd_f : A_uv ∣ f :=
    hAB_uv_rel.dvd_of_dvd_mul_right ⟨-g, by rw [hcross, mul_comm]⟩
  obtain ⟨unit_f, hunit_f⟩ := associated_of_dvd_dvd hA_dvd_f hf_dvd_A
  have huf_deg0 : (unit_f : MvPolynomial (Fin (n + 1)) K).totalDegree = 0 :=
    (isUnit_iff_totalDegree_eq_zero unit_f.ne_zero).mp unit_f.isUnit
  let μ : K := (unit_f : MvPolynomial (Fin (n + 1)) K).coeff 0
  have huf_eq : (unit_f : MvPolynomial (Fin (n + 1)) K) = C μ :=
    totalDegree_eq_zero_iff_eq_C.mp huf_deg0
  have hμ0 : μ ≠ 0 := fun h0 ↦ unit_f.ne_zero (by rw [huf_eq, h0, map_zero])
  have hf_eq_A : f = C μ * A_uv := by
    rw [← hunit_f, huf_eq, mul_comm]
  have hg_eq_B : g = -(C μ * B_uv) := by
    have h1 : -g * A_uv = (C μ * B_uv) * A_uv := by
      rw [← hcross, hf_eq_A]
      ring
    have h2 : -g = C μ * B_uv := mul_right_cancel₀ hA_uv_ne h1
    rw [← neg_neg g, h2]
  have hA_uv_hom : A_uv.IsHomogeneous (m * dz) :=
    isHomogeneous_evalBinHomog hu_hom hv_hom (Polynomial.isHomogeneous_homogenize A)
  have hmdz_eq : m * dz = d := by
    have hd1 := hf.totalDegree hf0
    rw [hf_eq_A] at hd1
    have hd2 := (hA_uv_hom.C_mul μ).totalDegree (hf_eq_A ▸ hf0)
    exact hd2.symm.trans hd1
  have hpderiv_f : pderiv i₀ f =
      C μ * (aeval ![u, v] (pderiv 0 (A.homogenize m)) * pderiv i₀ u +
        aeval ![u, v] (pderiv 1 (A.homogenize m)) * pderiv i₀ v) := by
    rw [hf_eq_A, pderiv_C_mul]
    congr 1
    dsimp only [A_uv, evalBinHomog]
    rw [pderiv_aeval, Fin.sum_univ_two]
    simp
  have hnot_u_v_pderiv_zero : ¬ (pderiv i₀ u = 0 ∧ pderiv i₀ v = 0) := by
    rintro ⟨hu_pd, hv_pd⟩
    apply hi₀
    rw [hpderiv_f, hu_pd, hv_pd]
    simp
  have hnot_all_pd : ¬ ∀ c : K, ∀ i : Fin (n + 1), pderiv i (u + C c * v) = 0 := by
    intro hall
    apply hnot_u_v_pderiv_zero
    have h0 := hall 0 i₀
    simp only [map_zero, zero_mul, add_zero] at h0
    have h1 := hall 1 i₀
    simp only [map_one, one_mul, map_add, h0, zero_add] at h1
    exact ⟨h0, h1⟩
  have hWronsk : A * B.derivative - A.derivative * B ≠ 0 := by
    intro hW0
    have hAB' : A * B.derivative = A.derivative * B := sub_eq_zero.mp hW0
    have hB_dvd_B' : B ∣ B.derivative :=
      hAB_coprime.symm.dvd_of_dvd_mul_left ⟨A.derivative, by rw [mul_comm B, ← hAB']⟩
    have hB'_zero : B.derivative = 0 := by
      by_contra hB'0
      have hle := Polynomial.natDegree_le_of_dvd hB_dvd_B' hB'0
      have hlt := Polynomial.natDegree_derivative_lt (fun hB0 ↦ by
        have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB_monic hB0
        exact hB'0 (by rw [hB1, Polynomial.derivative_one]))
      omega
    have hA'_zero : A.derivative = 0 := by
      rw [hB'_zero, mul_zero] at hAB'
      exact (mul_eq_zero.mp hAB'.symm).resolve_right hB_monic.ne_zero
    have hm_cast0 : (m : K) = 0 := by
      have hm1 : m - 1 + 1 = m := by omega
      rcases le_total A.natDegree B.natDegree with hle | hle
      · have hBm : B.natDegree = m := (max_eq_right hle).symm.trans rfl
        have hlead : B.coeff m ≠ 0 := by
          rw [← hBm]
          exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hBm; omega
        have hd_coeff : B.derivative.coeff (m - 1) = 0 := by rw [hB'_zero]; simp
        rw [Polynomial.coeff_derivative, hm1] at hd_coeff
        have hcast0 : ((m - 1 : ℕ) : K) + 1 = 0 := (mul_eq_zero.mp hd_coeff).resolve_left hlead
        rw [← hm1, Nat.cast_add, Nat.cast_one]
        exact hcast0
      · have hAm : A.natDegree = m := (max_eq_left hle).symm.trans rfl
        have hlead : A.coeff m ≠ 0 := by
          rw [← hAm]
          exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hAm; omega
        have hd_coeff : A.derivative.coeff (m - 1) = 0 := by rw [hA'_zero]; simp
        rw [Polynomial.coeff_derivative, hm1] at hd_coeff
        have hcast0 : ((m - 1 : ℕ) : K) + 1 = 0 := (mul_eq_zero.mp hd_coeff).resolve_left hlead
        rw [← hm1, Nat.cast_add, Nat.cast_one]
        exact hcast0
    have hk_cast0 : ∀ k : ℕ, A.coeff k ≠ 0 → (k : K) = 0 := by
      intro k hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hd_coeff : A.derivative.coeff r = 0 := by rw [hA'_zero]; simp
        rw [Polynomial.coeff_derivative] at hd_coeff
        have hr0 : (r : K) + 1 = 0 := (mul_eq_zero.mp hd_coeff).resolve_left hk
        simpa [Nat.cast_succ] using hr0
    have hpderiv_Ahom : ∀ j : Fin 2, pderiv j (A.homogenize m) = 0 := by
      intro j
      rw [Polynomial.homogenize, map_sum]
      refine Finset.sum_eq_zero fun kl hkl ↦ ?_
      have hsum_kl : kl.1 + kl.2 = m := Finset.mem_antidiagonal.mp hkl
      by_cases hAk : A.coeff kl.1 = 0
      · simp [hAk]
      · have hk0 : (kl.1 : K) = 0 := hk_cast0 kl.1 hAk
        have hl0 : (kl.2 : K) = 0 := by
          have hadd : (kl.1 : K) + (kl.2 : K) = (m : K) := by
            rw [← Nat.cast_add, hsum_kl]
          rw [hk0, zero_add, hm_cast0] at hadd
          exact hadd
        have hupd : (fun₀ | (0 : Fin 2) => kl.1 | 1 => kl.2) =
            Finsupp.single 0 kl.1 + Finsupp.single 1 kl.2 := by
          ext i; fin_cases i <;> simp
        rw [hupd, pderiv_monomial]
        let exp : Fin 2 →₀ ℕ := Finsupp.single 0 kl.1 + Finsupp.single 1 kl.2
        have hj0 : (exp j : K) = 0 := by
          fin_cases j
          · simpa [exp] using hk0
          · simpa [exp] using hl0
        change monomial (exp - Finsupp.single j 1) (A.coeff kl.1 * (exp j : K)) = 0
        rw [hj0, mul_zero, monomial_zero]
    apply hi₀
    rw [hpderiv_f, hpderiv_Ahom 0, hpderiv_Ahom 1]
    simp
  have hfin_red : ({c : K | ¬ Irreducible (u + C c * v)}).Finite :=
    finite_reducible_fibers_of_algebraicClosure_adjoin_eq hdz_pos hu_hom hv_hom hv0 huv
      hnot_all_pd hz_eq hic_Kz
  exact ⟨m, dz, u, v, -A, B, -μ, hm_ge_two, hdz_pos, hmdz_eq, hu_hom, hv_hom, _hu0, hv0, huv,
    hfin_red, by rwa [Polynomial.natDegree_neg], hB_le, by rw [Polynomial.natDegree_neg],
    hAB_coprime.neg_left, hB_monic,
    by rwa [Polynomial.derivative_neg, show -(A.derivative) * B - -A * B.derivative =
      A * B.derivative - A.derivative * B by ring],
    neg_ne_zero.mpr hμ0, by rw [hf_eq_A, Polynomial.homogenize_neg, map_neg, map_neg, neg_mul_neg],
    by rw [hg_eq_B, map_neg, neg_mul]⟩
end PencilLuroth

end MvPolynomial
