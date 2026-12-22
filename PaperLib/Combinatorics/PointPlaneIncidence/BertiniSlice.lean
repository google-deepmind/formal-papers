/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.GenericPencil

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SeparableDegree
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.Nullstellensatz

/-!
# Bertini Plane Sections and Line-Surface Intersection Bounds

This module completes the Bertini irreducibility theorem for generic plane sections of an
irreducible projective surface `V(g) ⊂ ℙ³(K)` of degree `e ≥ 1` over an algebraically closed field
`K` (with `char K = 0` or `e < char K`), and deduces the projective Bézout bound on the number of
lines contained in the intersection of two surfaces `V(g) ∩ V(h)` when `g ∤ h`.

## Main results

* `Projectivization.isAbsolutelyIrreducible_pencilRatFunc`: the generic pencil section
  `pencilRatFunc g₁ ∈ K(λ)[X₀, X₁, X₂]` is absolutely irreducible.
* `Projectivization.exists_bertini_plane_section`: existence of an invertible linear coordinate
  change `N ∈ GL₄(K)` whose plane section `y₃ = 0` preserves irreducibility of `g`, preserves
  non-divisibility `¬ g ∣ h`, and avoids any prescribed finite set of nonzero vectors `V_bad`.
* `Projectivization.card_lines_on_surface_inter_le`: if `g` is irreducible homogeneous of degree
  `e ≥ 1` (`p = 0 ∨ e < p`), `h` is homogeneous of degree `d_h`, and `¬ g ∣ h`, then at most
  `e * d_h` lines in `ℙ³(K)` lie in `V(g) ∩ V(h)`.
-/

public section

namespace Projectivization

/-! ### 1. Absolute irreducibility of the generic pencil section -/

section AbsIrredPencil

private lemma eval_e0_eq_coeff_single {R : Type*} [CommSemiring R] {d : ℕ}
    {F : MvPolynomial (Fin 3) R} (hF : F.IsHomogeneous d) :
    MvPolynomial.eval ![1, 0, 0] F = F.coeff (Finsupp.single 0 d) := by
  classical
  rw [F.as_sum, map_sum]
  rw [Finset.sum_eq_single (Finsupp.single 0 d)]
  · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    simp
  · intro s hs hne
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    have hdeg : s.degree = d := by
      by_contra hne'
      exact MvPolynomial.mem_support_iff.mp hs
        (hF.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne'))
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdeg
    by_cases h1 : s 1 = 0
    · by_cases h2 : s 2 = 0
      · exfalso
        apply hne
        ext i; fin_cases i
        · simp; omega
        · simp [h1]
        · simp [h2]
      · simp [zero_pow h2]
    · simp [zero_pow h1]
  · intro hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.monomial_zero, map_zero]

private lemma eval_e0_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval ![1, 0, 0] (p.map f) = f (MvPolynomial.eval ![1, 0, 0] p) := by
  have hvec : (![1, 0, 0] : Fin 3 → S) = fun i ↦ f ((![1, 0, 0] : Fin 3 → R) i) := by
    ext i; fin_cases i <;> simp
  rw [MvPolynomial.eval_map, hvec]
  exact (MvPolynomial.hom_eval₂ p (RingHom.id R) f ![1, 0, 0]).symm

private lemma mulEquiv_irreducible {R S : Type*} [Monoid R] [Monoid S]
    (e : R ≃* S) {x : R} (hx : Irreducible x) : Irreducible (e x) :=
  ⟨fun hu ↦ hx.not_isUnit (by simpa using hu.map e.symm), fun a b hab ↦ by
    have h1 : x = e.symm a * e.symm b := by
      rw [← map_mul, ← hab, MulEquiv.symm_apply_apply]
    rcases hx.isUnit_or_isUnit h1 with ha | hb
    · exact Or.inl (by simpa using ha.map e)
    · exact Or.inr (by simpa using hb.map e)⟩

private lemma aeval_X_one_zero_hom {R : Type*} [CommRing R] {d : ℕ}
    {F : MvPolynomial (Fin 3) R} (hF : F.IsHomogeneous d) :
    let q : Polynomial R := MvPolynomial.aeval ![Polynomial.X, 1, 0] F
    q.natDegree ≤ d ∧ q.coeff d = MvPolynomial.eval ![1, 0, 0] F := by
  classical
  intro q
  have hterm : ∀ s ∈ F.support,
      (MvPolynomial.aeval (![Polynomial.X, 1, 0] : Fin 3 → Polynomial R)
        (MvPolynomial.monomial s (F.coeff s))) =
      if s 2 = 0 then Polynomial.C (F.coeff s) * Polynomial.X ^ s 0 else 0 := by
    intro s _
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
    by_cases h2 : s 2 = 0
    · simp [h2, Polynomial.algebraMap_eq]
    · simp [h2, zero_pow h2]
  have hq_sum : q = ∑ s ∈ F.support,
      if s 2 = 0 then Polynomial.C (F.coeff s) * Polynomial.X ^ s 0 else 0 := by
    change MvPolynomial.aeval ![Polynomial.X, 1, 0] F = _
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl hterm
  have hs_deg : ∀ s ∈ F.support, s 0 + s 1 + s 2 = d := by
    intro s hs
    have hdeg : s.degree = d := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hs
        (hF.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne))
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdeg
  refine ⟨?_, ?_⟩
  · rw [hq_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    dsimp only [Function.comp_def]
    split_ifs with h2
    · have := hs_deg s hs
      exact (Polynomial.natDegree_C_mul_X_pow_le (F.coeff s) (s 0)).trans (by omega)
    · simp
  · rw [hq_sum, ← Polynomial.lcoeff_apply, map_sum, eval_e0_eq_coeff_single hF]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single (Finsupp.single 0 d)]
    · simp
    · intro s hs hne
      split_ifs with h2
      · rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h0
        · exfalso
          have hsum := hs_deg s hs
          apply hne
          ext i; fin_cases i
          · simp [h0]
          · simp; omega
          · simp [h2]
        · rfl
      · simp
    · intro hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]

private lemma monic_dvd_map_fixed_by_gal {K k L : Type*} [Field K] [IsAlgClosed K]
    [Field k] [Field L] [IsAlgClosed L] [Algebra K k] [Algebra k L]
    {qK : Polynomial K} (hqK_ne : qK ≠ 0) {d : Polynomial L} (hd_mon : d.Monic)
    (hd_dvd : d ∣ qK.map ((algebraMap k L).comp (algebraMap K k)))
    (τ : L ≃ₐ[k] L) : d.map τ.toRingHom = d := by
  classical
  let ι : K →+* L := (algebraMap k L).comp (algebraMap K k)
  have hτ_ι : ∀ a : K, τ (ι a) = ι a := fun a ↦ by
    change τ (algebraMap k L (algebraMap K k a)) = algebraMap k L (algebraMap K k a)
    exact τ.commutes (algebraMap K k a)
  have hqK_splits : qK.Splits := IsAlgClosed.splits qK
  have hqK_prod : qK = Polynomial.C qK.leadingCoeff *
      (qK.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    hqK_splits.eq_prod_roots
  have hroot_mem : ∀ α ∈ d.roots, ∃ r : K, ι r = α := by
    intro α hα
    have hα_root : d.eval α = 0 := Polynomial.isRoot_of_mem_roots hα
    obtain ⟨Q, hQ⟩ := hd_dvd
    have hq_eval : (qK.map ι).eval α = 0 := by rw [hQ, Polynomial.eval_mul, hα_root, zero_mul]
    rw [hqK_prod, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map] at hq_eval
    simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hq_eval
    have hlc : ι qK.leadingCoeff ≠ 0 :=
      (map_ne_zero ι).mpr (Polynomial.leadingCoeff_ne_zero.mpr hqK_ne)
    have hprod0 : (qK.roots.map fun r ↦ α - ι r).prod = 0 := by
      have h1 := (mul_eq_zero.mp hq_eval).resolve_left hlc
      simpa [Multiset.map_map, Function.comp_def] using h1
    rw [Multiset.prod_eq_zero_iff] at hprod0
    obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp hprod0
    exact ⟨r, (sub_eq_zero.mp hr).symm⟩
  have hd_prod : d = (d.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod :=
    (IsAlgClosed.splits d).eq_prod_roots_of_monic hd_mon
  conv_lhs => rw [hd_prod]
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  conv_rhs => rw [hd_prod]
  congr 1
  refine Multiset.map_congr rfl fun α hα ↦ ?_
  obtain ⟨r, rfl⟩ := hroot_mem α hα
  simp [hτ_ι r]

private lemma coeff_pow_mem_range_of_gal_fixed {k : Type*} [Field k]
    (q : ℕ) [ExpChar k q] (x : AlgebraicClosure k)
    (hfix : ∀ τ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, τ x = x) :
    ∃ n : ℕ, x ^ q ^ n ∈ (algebraMap k (AlgebraicClosure k)).range := by
  classical
  let f : Polynomial k := minpoly k x
  have hx_alg : IsAlgebraic k x := (AlgebraicClosure.isAlgebraic k).isAlgebraic x
  have hf_ne : f ≠ 0 := minpoly.ne_zero hx_alg.isIntegral
  have hroots_eq : (f.aroots (AlgebraicClosure k)).toFinset = {x} := by
    ext y
    simp only [Multiset.mem_toFinset, Finset.mem_singleton, Polynomial.mem_aroots]
    constructor
    · rintro ⟨_, hy⟩
      obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' hx_alg hy
      rw [← hτ, hfix τ]
    · rintro rfl
      exact ⟨hf_ne, minpoly.aeval k y⟩
  have hsep : f.natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_splits f
        (IsAlgClosed.splits (f.map (algebraMap k (AlgebraicClosure k)))),
      hroots_eq, Finset.card_singleton]
  exact (minpoly.natSepDegree_eq_one_iff_pow_mem q).mp hsep

private lemma sum_pow_expChar_pow {R ι : Type*} [CommRing R] (q : ℕ) [ExpChar R q]
    (n : ℕ) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ q ^ n = ∑ i ∈ s, f i ^ q ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow (expChar_pow_pos R q n).ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_expChar_pow, ih]

private lemma mvPoly_pow_mem_range_of_gal_fixed {k σ : Type*} [Field k]
    (F : MvPolynomial σ (AlgebraicClosure k))
    (hfix : ∀ (τ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (s : σ →₀ ℕ),
      τ (F.coeff s) = F.coeff s) :
    ∃ (m : ℕ) (H : MvPolynomial σ k), 1 ≤ m ∧
      F ^ m = H.map (algebraMap k (AlgebraicClosure k)) := by
  classical
  let L := AlgebraicClosure k
  let φ : k →+* L := algebraMap k L
  obtain ⟨q, hqk⟩ := ExpChar.exists k
  have hex : ∀ s ∈ F.support, ∃ n : ℕ, F.coeff s ^ q ^ n ∈ φ.range := fun s _ ↦
    coeff_pow_mem_range_of_gal_fixed q (F.coeff s) (fun τ ↦ hfix τ s)
  choose nfn hnfn using hex
  let R : ℕ := F.support.attach.sup fun s ↦ nfn s.val s.property
  have hpow_mem : ∀ s ∈ F.support, ∃ c : k, φ c = F.coeff s ^ q ^ R := by
    intro s hs
    obtain ⟨c₀, hc₀⟩ := hnfn s hs
    have hle : nfn s hs ≤ R := Finset.le_sup (f := fun t : ↥F.support ↦ nfn t.val t.property)
      (Finset.mem_attach _ ⟨s, hs⟩)
    refine ⟨c₀ ^ q ^ (R - nfn s hs), ?_⟩
    rw [map_pow, hc₀, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
  choose cfn hcfn using hpow_mem
  cases hqk with
  | zero =>
    refine ⟨1, ∑ s ∈ F.support.attach, MvPolynomial.monomial s.val
        (cfn s.val s.property), le_rfl, ?_⟩
    rw [pow_one, map_sum]
    conv_lhs => rw [F.as_sum]
    rw [← Finset.sum_attach F.support]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.map_monomial, hcfn s.val s.property, one_pow, pow_one]
  | prime hqp =>
    have hq_pos : 1 ≤ q ^ R := Nat.one_le_pow R q hqp.pos
    have : ExpChar (MvPolynomial σ (AlgebraicClosure k)) q := ExpChar.prime hqp
    refine ⟨q ^ R, ∑ s ∈ F.support.attach,
      MvPolynomial.monomial (q ^ R • s.val) (cfn s.val s.property), hq_pos, ?_⟩
    conv_lhs => rw [F.as_sum]
    rw [sum_pow_expChar_pow q R, map_sum, ← Finset.sum_attach F.support]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.map_monomial, hcfn s.val s.property, MvPolynomial.monomial_pow]

/-- If `g₁ ∈ K[X₀, X₁, X₂, X₃]` is irreducible homogeneous of degree `e ≥ 1` with
`g₁(1, 0, 0, 0) ≠ 0` and separable axis restriction `qK = linePoly e₁ e₀ g₁` of degree `e`,
then the generic pencil section `pencilRatFunc g₁ ∈ K(λ)[X₀, X₁, X₂]` is absolutely
irreducible. -/
theorem isAbsolutelyIrreducible_pencilRatFunc {K : Type*} [Field K] [IsAlgClosed K]
    {e : ℕ} (he : 1 ≤ e) {g₁ : MvPolynomial (Fin 4) K}
    (hg₁_hom : g₁.IsHomogeneous e) (hg₁_irr : Irreducible g₁)
    (hg₁_e0 : MvPolynomial.eval ![1, 0, 0, 0] g₁ ≠ 0)
    (hqK_deg : (linePoly ![0, 1, 0, 0] ![1, 0, 0, 0] g₁).natDegree = e)
    (hqK_coprime : IsCoprime
      (linePoly ![0, 1, 0, 0] ![1, 0, 0, 0] g₁)
      (Polynomial.derivative (linePoly ![0, 1, 0, 0] ![1, 0, 0, 0] g₁))) :
    Irreducible
      ((pencilRatFunc g₁).map (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)))) := by
  classical
  let k := RatFunc K
  let L := AlgebraicClosure k
  let φ : k →+* L := algebraMap k L
  let ι : K →+* L := φ.comp (algebraMap K k)
  let G : MvPolynomial (Fin 3) k := pencilRatFunc g₁
  let G_L : MvPolynomial (Fin 3) L := G.map φ
  have hG_irr : Irreducible G := irreducible_pencilRatFunc he hg₁_hom hg₁_irr hg₁_e0
  have hG_hom : G.IsHomogeneous e := isHomogeneous_pencilRatFunc hg₁_hom
  have hGL_hom : G_L.IsHomogeneous e := hG_hom.map φ
  let qK : Polynomial K := linePoly ![0, 1, 0, 0] ![1, 0, 0, 0] g₁
  change qK.natDegree = e at hqK_deg
  change IsCoprime qK (Polynomial.derivative qK) at hqK_coprime
  have hqK_aeval : qK = MvPolynomial.aeval ![Polynomial.X, 1, 0, 0] g₁ := by
    apply Polynomial.funext
    intro t
    rw [eval_linePoly, MvPolynomial.aeval_def]
    change MvPolynomial.eval (fun i ↦ ![0, 1, 0, 0] i + t * ![1, 0, 0, 0] i) g₁ =
      Polynomial.evalRingHom t (MvPolynomial.eval₂ (algebraMap K (Polynomial K))
        ![Polynomial.X, 1, 0, 0] g₁)
    rw [MvPolynomial.hom_eval₂]
    have h1 : (Polynomial.evalRingHom t).comp (algebraMap K (Polynomial K)) = RingHom.id K := by
      ext a; simp
    rw [h1]
    change MvPolynomial.eval₂ (RingHom.id K) _ g₁ = MvPolynomial.eval₂ (RingHom.id K) _ g₁
    congr 1
    ext i; fin_cases i <;> simp
  let evalT10 : MvPolynomial (Fin 3) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![Polynomial.X, 1, 0]
  have hevalT10_GL : evalT10 G_L = qK.map ι := by
    rw [hqK_aeval]
    change evalT10 ((pencilRatFunc g₁).map φ) = _
    rw [pencilRatFunc_eq]
    have hring : evalT10.toRingHom.comp
        ((MvPolynomial.map φ).comp
          ((MvPolynomial.map (algebraMap (Polynomial K) k)).comp
            (pencilPoly (K := K)).toRingHom)) =
        (Polynomial.mapRingHom ι).comp
          (MvPolynomial.aeval (![Polynomial.X, 1, 0, 0] : Fin 4 → Polynomial K)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pencilPoly_C,
          MvPolynomial.map_C, MvPolynomial.aeval_C, Polynomial.coe_mapRingHom,
          evalT10, ι, φ]
        rw [Polynomial.algebraMap_eq, Polynomial.algebraMap_eq, Polynomial.map_C,
          RingHom.comp_apply, IsScalarTower.algebraMap_apply K (Polynomial K) k,
          Polynomial.algebraMap_eq]
      · intro i
        fin_cases i <;>
          simp [evalT10, Polynomial.coe_mapRingHom, Polynomial.map_X]
    exact RingHom.congr_fun hring g₁
  have hGL_e0 : MvPolynomial.eval ![1, 0, 0] G_L ≠ 0 := by
    have hcoeff := (aeval_X_one_zero_hom hGL_hom).2
    rw [← hcoeff]
    change (evalT10 G_L).coeff e ≠ 0
    rw [hevalT10_GL, Polynomial.coeff_map]
    have hlc : qK.coeff e ≠ 0 := by
      rw [← hqK_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hqK_deg; omega)
    exact (map_ne_zero ι).mpr hlc
  have hGL_ne : G_L ≠ 0 := fun h0 ↦ hGL_e0 (by simp [h0])
  have hGL_nunit : ¬ IsUnit G_L := by
    rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hGL_ne, hGL_hom.totalDegree hGL_ne]
    omega
  have hqK_ne : qK ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hqK_deg; omega
  have hqL_sqf : Squarefree (qK.map ι) := by
    have hsep : Polynomial.Separable (qK.map ι) := by
      rw [Polynomial.Separable, Polynomial.derivative_map]
      exact hqK_coprime.map (Polynomial.mapRingHom ι)
    exact hsep.squarefree
  obtain ⟨F₀, hF₀_irr, hF₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hGL_nunit hGL_ne
  obtain ⟨Q₀, hQ₀⟩ := hF₀_dvd
  have hF₀_hom : F₀.IsHomogeneous F₀.totalDegree :=
    (hQ₀ ▸ hGL_hom).of_mul_left (right_ne_zero_of_mul (hQ₀ ▸ hGL_ne))
  have hF₀_e0 : MvPolynomial.eval ![1, 0, 0] F₀ ≠ 0 := by
    intro h0
    apply hGL_e0
    rw [hQ₀, map_mul, h0, zero_mul]
  let cF : L := MvPolynomial.eval ![1, 0, 0] F₀
  let F : MvPolynomial (Fin 3) L := MvPolynomial.C cF⁻¹ * F₀
  have hF_irr : Irreducible F := by
    have hu : IsUnit (MvPolynomial.C cF⁻¹ : MvPolynomial (Fin 3) L) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hF₀_e0)).map MvPolynomial.C
    exact Associated.irreducible ⟨hu.unit, mul_comm F₀ (MvPolynomial.C cF⁻¹)⟩ hF₀_irr
  have hF_e0 : MvPolynomial.eval ![1, 0, 0] F = 1 := by
    simp [F, cF, inv_mul_cancel₀ hF₀_e0]
  have hF_dvd : F ∣ G_L :=
    ⟨MvPolynomial.C cF * Q₀, by
      rw [hQ₀]; simp only [F]
      calc F₀ * Q₀
          = (MvPolynomial.C cF * MvPolynomial.C cF⁻¹) * F₀ * Q₀ := by
              rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hF₀_e0, map_one, one_mul]
        _ = MvPolynomial.C cF⁻¹ * F₀ * (MvPolynomial.C cF * Q₀) := by ring⟩
  obtain ⟨Q, hQ⟩ := hF_dvd
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hGL_ne)
  have hF_hom : F.IsHomogeneous F.totalDegree := (hQ ▸ hGL_hom).of_mul_left hQ_ne
  have hQ_hom : Q.IsHomogeneous Q.totalDegree := (hQ ▸ hGL_hom).of_mul_right hF_irr.ne_zero
  set d := F.totalDegree
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have h0 : F.totalDegree = 0 := by omega
    exact hF_irr.not_isUnit ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hF_irr.ne_zero).mpr h0)
  have hdeg_sum : d + Q.totalDegree = e := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hF_irr.ne_zero hQ_ne
    rw [← hQ, hGL_hom.totalDegree hGL_ne] at hmul
    exact hmul.symm
  have hevalF_deg : (evalT10 F).natDegree = d := by
    have h1 := aeval_X_one_zero_hom hF_hom
    refine le_antisymm h1.1 (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [h1.2, hF_e0]; exact one_ne_zero
  have hevalF_mon : (evalT10 F).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hevalF_deg, (aeval_X_one_zero_hom hF_hom).2,
      hF_e0]
  have hevalF_dvd : evalT10 F ∣ qK.map ι := by
    rw [← hevalT10_GL]
    exact map_dvd evalT10 ⟨Q, hQ⟩
  have hF_gal_fix : ∀ (τ : L ≃ₐ[k] L) (s : Fin 3 →₀ ℕ), τ (F.coeff s) = F.coeff s := by
    intro τ
    let F' : MvPolynomial (Fin 3) L := F.map τ.toRingHom
    have hF'_irr : Irreducible F' :=
      mulEquiv_irreducible (MvPolynomial.mapAlgEquiv (R := k) (σ := Fin 3) τ).toMulEquiv hF_irr
    have hGL_map : G_L.map τ.toRingHom = G_L := by
      change (G.map φ).map τ.toRingHom = G.map φ
      rw [MvPolynomial.map_map]
      have hcomp : τ.toRingHom.comp φ = φ := RingHom.ext fun a ↦ τ.commutes a
      rw [hcomp]
    have hF'_dvd : F' ∣ G_L := by
      rw [← hGL_map]
      exact map_dvd (MvPolynomial.map τ.toRingHom) ⟨Q, hQ⟩
    have heval_F' : evalT10 F' = evalT10 F := by
      have hcomm : evalT10 (F.map τ.toRingHom) = (evalT10 F).map τ.toRingHom := by
        have hring : evalT10.toRingHom.comp (MvPolynomial.map τ.toRingHom) =
            (Polynomial.mapRingHom τ.toRingHom).comp evalT10.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [evalT10]
          · intro i; fin_cases i <;> simp [evalT10]
        exact RingHom.congr_fun hring F
      rw [hcomm]
      exact monic_dvd_map_fixed_by_gal hqK_ne hevalF_mon hevalF_dvd τ
    have hassoc : Associated F F' := by
      by_contra hna
      have hF'_dvd_Q : F' ∣ Q := by
        rcases hF'_irr.prime.dvd_or_dvd (hQ ▸ hF'_dvd) with hF'_dvd_F | hF'_dvd_Q
        · exfalso
          obtain ⟨R, hR⟩ := hF'_dvd_F
          rcases hF_irr.isUnit_or_isUnit hR with hu | hR_u
          · exact hF'_irr.not_isUnit hu
          · exact hna ⟨hR_u.unit⁻¹, by
              rw [hR, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
        · exact hF'_dvd_Q
      have hprod_dvd : F * F' ∣ G_L := by
        rw [hQ]; exact mul_dvd_mul_left F hF'_dvd_Q
      have hsq_dvd : evalT10 F * evalT10 F ∣ qK.map ι := by
        have hdvd := map_dvd evalT10 hprod_dvd
        rw [map_mul, heval_F', hevalT10_GL] at hdvd
        exact hdvd
      have hu : IsUnit (evalT10 F) := hqL_sqf (evalT10 F) hsq_dvd
      have hdeg0 : (evalT10 F).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨u, hu⟩ := hassoc
    have hu_unit : IsUnit (u : MvPolynomial (Fin 3) L) := u.isUnit
    have hu0 : (u : MvPolynomial (Fin 3) L) ≠ 0 := hu_unit.ne_zero
    have hu_deg : (u : MvPolynomial (Fin 3) L).totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_eq_zero hu0).mp hu_unit
    have hu_eq : (u : MvPolynomial (Fin 3) L) =
        MvPolynomial.C (MvPolynomial.eval ![1, 0, 0] (u : MvPolynomial (Fin 3) L)) := by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg]
      simp
    have hu_val : MvPolynomial.eval ![1, 0, 0] (u : MvPolynomial (Fin 3) L) = 1 := by
      have hF'_e0 : MvPolynomial.eval ![1, 0, 0] F' = 1 := by
        rw [eval_e0_map, hF_e0, map_one]
      have := congrArg (MvPolynomial.eval ![1, 0, 0]) hu
      rw [map_mul, hF_e0, one_mul, hF'_e0] at this
      exact this
    have hF'_eq : F' = F := by
      rw [← hu, hu_eq, hu_val, map_one, mul_one]
    intro s
    have hcs := congrArg (fun p : MvPolynomial (Fin 3) L ↦ p.coeff s) hF'_eq
    simpa [F', MvPolynomial.coeff_map] using hcs
  obtain ⟨m, H, hm_pos, hFm_eq⟩ := mvPoly_pow_mem_range_of_gal_fixed F hF_gal_fix
  have hH_hom : H.IsHomogeneous (m * d) := by
    have hFm_hom : (F ^ m).IsHomogeneous (m * d) := by
      simpa [mul_comm] using hF_hom.pow m
    intro s hs
    exact hFm_hom (by rw [hFm_eq, MvPolynomial.coeff_map]; exact (map_ne_zero φ).mpr hs)
  have hde_eq : d = e := by
    by_contra hne
    have hd_lt : d < e := by omega
    have hQ_nunit : ¬ IsUnit Q := by
      rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hQ_ne]; omega
    obtain ⟨F₂, hF₂_irr, hF₂_dvd_Q⟩ := WfDvdMonoid.exists_irreducible_factor hQ_nunit hQ_ne
    have hF₂_ndvd_F : ¬ F₂ ∣ F := by
      intro hdiv
      have hF_dvd_F₂ : F ∣ F₂ := by
        obtain ⟨R, hR⟩ := hdiv
        rcases hF_irr.isUnit_or_isUnit hR with hu | hRu
        · exact absurd hu hF₂_irr.not_isUnit
        · obtain ⟨R', hRR'⟩ := isUnit_iff_exists_inv.mp hRu
          exact ⟨R', by rw [hR, mul_assoc, hRR', mul_one]⟩
      have hsq : F * F ∣ G_L := by
        rw [hQ]; exact mul_dvd_mul_left F (hF_dvd_F₂.trans hF₂_dvd_Q)
      have hsq_eval : evalT10 F * evalT10 F ∣ qK.map ι := by
        rw [← hevalT10_GL, ← map_mul]; exact map_dvd evalT10 hsq
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (hqL_sqf (evalT10 F) hsq_eval)
      omega
    have hF₂_ndvd_Fm : ¬ F₂ ∣ F ^ m := fun hdiv ↦
      hF₂_ndvd_F (hF₂_irr.prime.dvd_of_dvd_pow hdiv)
    have hGL_ndvd_H : ¬ G_L ∣ H.map φ := by
      intro hdiv
      rw [← hFm_eq] at hdiv
      exact hF₂_ndvd_Fm ((hF₂_dvd_Q.trans (dvd_mul_left Q F)).trans (hQ ▸ hdiv))
    have hG_ndvd_H : ¬ G ∣ H := fun hdiv ↦ hGL_ndvd_H (map_dvd (MvPolynomial.map φ) hdiv)
    have hG_e0 : MvPolynomial.eval ![1, 0, 0] G ≠ 0 := by
      intro h0
      apply hGL_e0
      change MvPolynomial.eval ![1, 0, 0] (G.map φ) = 0
      rw [eval_e0_map, h0, map_zero]
    have hX1_ndvd_G : ¬ MvPolynomial.X 1 ∣ G := by
      rintro ⟨R, hR⟩
      apply hG_e0
      rw [hR, map_mul, MvPolynomial.eval_X]
      simp
    let g₂ := TauCeti.dehomogenize (1 : Fin 3) G
    let h₂ := TauCeti.dehomogenize (1 : Fin 3) H
    have hg₂_irr : Irreducible g₂ :=
      (MvPolynomial.irreducible_dehomogenize_iff hG_hom hX1_ndvd_G).mpr hG_irr
    have hg₂_ndvd_h₂ : ¬ g₂ ∣ h₂ := by
      rintro ⟨q₂, hq₂⟩
      have hH_e0 : MvPolynomial.eval ![1, 0, 0] H ≠ 0 := by
        intro h0
        have hev := eval_e0_map φ H
        rw [← hFm_eq, map_pow, hF_e0, one_pow, h0, map_zero] at hev
        exact one_ne_zero hev
      have hh₂_ne : h₂ ≠ 0 := by
        intro h0
        have hc := TauCeti.coeff_dehomogenize_single hH_hom (1 : Fin 3) 0
        change h₂.coeff _ = _ at hc
        rw [h0, AddMonoidAlgebra.coeff_zero] at hc
        have hsucc : (1 : Fin 3).succAbove 0 = 0 := by decide
        rw [hsucc, ← eval_e0_eq_coeff_single hH_hom] at hc
        exact hH_e0 hc.symm
      have hg₂_ne : g₂ ≠ 0 := hg₂_irr.ne_zero
      have hq₂_ne : q₂ ≠ 0 := right_ne_zero_of_mul (hq₂ ▸ hh₂_ne)
      have hg₂_deg : g₂.totalDegree = e := by
        refine le_antisymm ((TauCeti.totalDegree_dehomogenize_le 1 G).trans hG_hom.totalDegree_le)
          ?_
        have hc := TauCeti.coeff_dehomogenize_single hG_hom (1 : Fin 3) 0
        have hsucc : (1 : Fin 3).succAbove 0 = 0 := by decide
        rw [hsucc, ← eval_e0_eq_coeff_single hG_hom] at hc
        have hmem : Finsupp.single (0 : Fin 2) e ∈ g₂.support :=
          MvPolynomial.mem_support_iff.mpr (hc ▸ hG_e0)
        simpa [MvPolynomial.totalDegree, Finsupp.sum_single_index] using
          Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hmem
      have hh₂_deg_le : h₂.totalDegree ≤ m * d :=
        (TauCeti.totalDegree_dehomogenize_le 1 H).trans hH_hom.totalDegree_le
      have hmul_deg := MvPolynomial.totalDegree_mul_of_isDomain hg₂_ne hq₂_ne
      rw [← hq₂, hg₂_deg] at hmul_deg
      have hq₂_deg_le : q₂.totalDegree ≤ m * d - e := by omega
      obtain ⟨Q₂, hQ₂_hom, hQ₂_dehom⟩ :=
        TauCeti.exists_isHomogeneous_dehomogenize_eq (1 : Fin 3) hq₂_deg_le
      have hGQ₂_hom : (G * Q₂).IsHomogeneous (m * d) := by
        have hmul := hG_hom.mul hQ₂_hom
        have hadd : e + (m * d - e) = m * d := by omega
        rwa [hadd] at hmul
      have hH_eq : H = G * Q₂ :=
        TauCeti.dehomogenize_injOn (1 : Fin 3) (m * d) hH_hom hGQ₂_hom
          (by rw [map_mul, hQ₂_dehom]; exact hq₂)
      exact hG_ndvd_H ⟨Q₂, hH_eq⟩
    have hrel : IsRelPrime g₂ h₂ := fun w hwg hwh ↦ by
      rcases hg₂_irr.isUnit_or_isUnit (Classical.choose_spec hwg) with hu | hv
      · exact hu
      · exfalso
        obtain ⟨u, hu⟩ := hv
        have hg₂_dvd_w : g₂ ∣ w := ⟨↑u⁻¹, by
          rw [Classical.choose_spec hwg, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
        exact hg₂_ndvd_h₂ (hg₂_dvd_w.trans hwh)
    have hrel_L : IsRelPrime (g₂.map φ) (h₂.map φ) :=
      MvPolynomial.IsRelPrime.map_algebraMap hrel
    let f₂ := TauCeti.dehomogenize (1 : Fin 3) F
    have hf₂_dvd_g : f₂ ∣ g₂.map φ := by
      rw [TauCeti.map_dehomogenize]
      exact map_dvd (TauCeti.dehomogenize 1) ⟨Q, hQ⟩
    have hf₂_dvd_h : f₂ ∣ h₂.map φ := by
      rw [TauCeti.map_dehomogenize, ← hFm_eq, map_pow]
      exact dvd_pow_self f₂ (by omega)
    have hf₂_unit : IsUnit f₂ := hrel_L hf₂_dvd_g hf₂_dvd_h
    have hf₂_deg0 : f₂.totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_eq_zero hf₂_unit.ne_zero).mp hf₂_unit
    have hf₂_deg_ge : d ≤ f₂.totalDegree := by
      have hc := TauCeti.coeff_dehomogenize_single hF_hom (1 : Fin 3) 0
      have hsucc : (1 : Fin 3).succAbove 0 = 0 := by decide
      rw [hsucc, ← eval_e0_eq_coeff_single hF_hom, hF_e0] at hc
      have hmem : Finsupp.single (0 : Fin 2) d ∈ f₂.support :=
        MvPolynomial.mem_support_iff.mpr (hc ▸ one_ne_zero)
      simpa [MvPolynomial.totalDegree, Finsupp.sum_single_index] using
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hmem
    omega
  have hQ_unit : IsUnit Q :=
    (MvPolynomial.isUnit_iff_totalDegree_eq_zero hQ_ne).mpr (by omega)
  change Irreducible G_L
  rw [hQ]
  exact Associated.irreducible ⟨hQ_unit.unit, rfl⟩ hF_irr

end AbsIrredPencil

/-! ### 2. Weak Nullstellensatz specialization and Bertini plane sections -/

section BertiniSpecialization

private noncomputable def monoms3 (d : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun p ↦ p.1 + p.2 ≤ d).image
    fun p ↦ Finsupp.single 0 p.1 + Finsupp.single 1 p.2 + Finsupp.single 2 (d - p.1 - p.2)

private lemma mem_monoms3_iff {d : ℕ} {s : Fin 3 →₀ ℕ} :
    s ∈ monoms3 d ↔ s.degree = d := by
  classical
  simp only [monoms3, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    simp; omega
  · intro hdeg
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdeg
    refine ⟨(s 0, s 1), ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    ext i; fin_cases i
    · simp
    · simp
    · simp; omega

private lemma e0Mon_mem_monoms3 (d : ℕ) : Finsupp.single (0 : Fin 3) d ∈ monoms3 d :=
  mem_monoms3_iff.mpr (by simp [Finsupp.degree_single])

private lemma eq_sum_monoms3 {R : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    f = ∑ s ∈ monoms3 d, MvPolynomial.monomial s (f.coeff s) := by
  classical
  conv_lhs => rw [f.as_sum]
  refine Finset.sum_subset (fun s hs ↦ mem_monoms3_iff.mpr ?_) (fun s _ hns ↦ ?_)
  · by_contra hne
    exact MvPolynomial.mem_support_iff.mp hs
      (hf.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne))
  · rw [MvPolynomial.notMem_support_iff.mp hns, MvPolynomial.monomial_zero]

private lemma coeff_mul_of_isHomogeneous {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ}
    {A B : MvPolynomial (Fin 3) R} (hA : A.IsHomogeneous d₁) (hB : B.IsHomogeneous d₂)
    (m : Fin 3 →₀ ℕ) :
    (A * B).coeff m =
      ∑ a : ↥(monoms3 d₁), ∑ b : ↥(monoms3 d₂),
        if a.val + b.val = m then A.coeff a.val * B.coeff b.val else 0 := by
  classical
  conv_lhs => rw [eq_sum_monoms3 hA, eq_sum_monoms3 hB]
  rw [← Finset.sum_attach (monoms3 d₁), ← Finset.sum_attach (monoms3 d₂), Finset.sum_mul]
  simp only [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ if_congr eq_comm rfl rfl

private lemma clear_ratFunc_denom_any {K σ : Type*} [Field K]
    (P : MvPolynomial σ (RatFunc K)) :
    ∃ (c : Polynomial K) (A : MvPolynomial σ (Polynomial K)),
      c ≠ 0 ∧
      A.map (algebraMap (Polynomial K) (RatFunc K)) =
        MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) c) * P := by
  classical
  let φ : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let c : Polynomial K := ∏ s ∈ P.support, RatFunc.denom (P.coeff s)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ RatFunc.denom_ne_zero (P.coeff s)
  let A : MvPolynomial σ (Polynomial K) :=
    ∑ s ∈ P.support, MvPolynomial.monomial s
      (RatFunc.num (P.coeff s) * ∏ t ∈ P.support.erase s, RatFunc.denom (P.coeff t))
  refine ⟨c, A, hc, ?_⟩
  ext s
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  simp only [A, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts.symm]) (fun h ↦ absurd hs h)]
    simp only [↓reduceIte, map_mul]
    have hmul_c : c = RatFunc.denom (P.coeff s) *
        ∏ t ∈ P.support.erase s, RatFunc.denom (P.coeff t) :=
      (Finset.mul_prod_erase P.support (fun t ↦ RatFunc.denom (P.coeff t)) hs).symm
    have hden_ne : φ (RatFunc.denom (P.coeff s)) ≠ 0 :=
      (map_ne_zero_iff φ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr
        (RatFunc.denom_ne_zero (P.coeff s))
    have hfrac : φ (RatFunc.num (P.coeff s)) =
        φ (RatFunc.denom (P.coeff s)) * P.coeff s := by
      have hnd := RatFunc.num_div_denom (P.coeff s)
      calc φ (RatFunc.num (P.coeff s))
          = φ (RatFunc.denom (P.coeff s)) *
              (φ (RatFunc.num (P.coeff s)) / φ (RatFunc.denom (P.coeff s))) :=
            (mul_div_cancel₀ _ hden_ne).symm
        _ = φ (RatFunc.denom (P.coeff s)) * P.coeff s := by rw [hnd]
    rw [hmul_c, map_mul, hfrac]
    ring
  · rw [Finset.sum_eq_zero (fun t ht ↦ by simp [show s ≠ t from fun h ↦ hs (h.symm ▸ ht)]),
      MvPolynomial.notMem_support_iff.mp hs, map_zero, mul_zero]

private lemma exists_poly_ne_zero_of_no_common_zero {K σ ι : Type*} [Field K]
    [Finite σ] [Finite ι] (eqs : ι → MvPolynomial σ (Polynomial K))
    (hno : ∀ x : σ → AlgebraicClosure (RatFunc K),
      ∃ i : ι, MvPolynomial.aeval x ((eqs i).map (algebraMap (Polynomial K) (RatFunc K))) ≠ 0) :
    ∃ D : Polynomial K, D ≠ 0 ∧ ∀ lam : K, D.eval lam ≠ 0 →
      ∀ x : σ → K, ∃ i : ι, MvPolynomial.eval₂ (Polynomial.evalRingHom lam) x (eqs i) ≠ 0 := by
  classical
  cases nonempty_fintype ι with
  | intro _ =>
    let φ : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
    have htop : Ideal.span (Set.range fun i : ι ↦ (eqs i).map φ) = ⊤ := by
      rw [MvPolynomial.span_eq_top_iff_forall_exists_aeval_ne_zero
        (K := AlgebraicClosure (RatFunc K))]
      intro x
      obtain ⟨i, hi⟩ := hno x
      exact ⟨(eqs i).map φ, ⟨i, rfl⟩, hi⟩
    have h1_mem : (1 : MvPolynomial σ (RatFunc K)) ∈
        Ideal.span (Set.range fun i : ι ↦ (eqs i).map φ) := by rw [htop]; trivial
    obtain ⟨q, hq⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ (RatFunc K))).mp h1_mem
    have hclear : ∀ i : ι, ∃ (c : Polynomial K) (Q : MvPolynomial σ (Polynomial K)),
        c ≠ 0 ∧ Q.map φ = MvPolynomial.C (φ c) * q i :=
      fun i ↦ clear_ratFunc_denom_any (q i)
    choose c Q hc hQ using hclear
    let D : Polynomial K := ∏ i : ι, c i
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i
    let Q' : ι → MvPolynomial σ (Polynomial K) :=
      fun i ↦ MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * Q i
    have hident : ∑ i : ι, Q' i * eqs i = MvPolynomial.C D := by
      apply MvPolynomial.map_injective φ (IsFractionRing.injective (Polynomial K) (RatFunc K))
      rw [map_sum, MvPolynomial.map_C]
      have hsum : ∑ i : ι, (Q' i * eqs i).map φ =
          MvPolynomial.C (φ D) * ∑ i : ι, q i • (eqs i).map φ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Q', map_mul, MvPolynomial.map_C, hQ i, smul_eq_mul]
        have hD_split : D = c i * ∏ j ∈ Finset.univ.erase i, c j :=
          (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)).symm
        rw [hD_split, map_mul, MvPolynomial.C_mul]
        ring
      rw [hsum, hq, mul_one]
    refine ⟨D, hD_ne, fun lam hlam x ↦ ?_⟩
    by_contra! hall
    have hev := congrArg (MvPolynomial.eval₂Hom (Polynomial.evalRingHom lam) x) hident
    rw [map_sum, MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom] at hev
    have hzero :
        ∑ i : ι, MvPolynomial.eval₂Hom (Polynomial.evalRingHom lam) x (Q' i * eqs i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [map_mul]
        change MvPolynomial.eval₂ _ _ (Q' i) * MvPolynomial.eval₂ _ _ (eqs i) = 0
        rw [hall i, mul_zero]
    exact hlam (hev.symm.trans hzero)

private lemma exists_poly_no_factor_of_deg {K : Type*} [Field K] {e d : ℕ}
    (hd1 : 1 ≤ d) (hde : d < e)
    {F : MvPolynomial (Fin 3) (Polynomial K)} (hF_hom : F.IsHomogeneous e)
    (hF_abs : Irreducible ((F.map (algebraMap (Polynomial K) (RatFunc K))).map
      (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))))) :
    ∃ D : Polynomial K, D ≠ 0 ∧ ∀ lam : K, D.eval lam ≠ 0 →
      MvPolynomial.eval ![1, 0, 0] (F.map (Polynomial.evalRingHom lam)) ≠ 0 →
      ¬ ∃ (A B : MvPolynomial (Fin 3) K),
          A.IsHomogeneous d ∧ B.IsHomogeneous (e - d) ∧
          F.map (Polynomial.evalRingHom lam) = A * B := by
  classical
  let φ : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let L := AlgebraicClosure (RatFunc K)
  let ψ : RatFunc K →+* L := algebraMap (RatFunc K) L
  let σ := ↥(monoms3 d) ⊕ ↥(monoms3 (e - d))
  let ι := Option ↥(monoms3 e)
  let eqs : ι → MvPolynomial σ (Polynomial K) := fun i ↦
    match i with
    | none => MvPolynomial.X (Sum.inl ⟨Finsupp.single 0 d, e0Mon_mem_monoms3 d⟩) - 1
    | some m =>
        (∑ a : ↥(monoms3 d), ∑ b : ↥(monoms3 (e - d)),
          if a.val + b.val = m.val then
            MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)
          else 0) - MvPolynomial.C (F.coeff m.val)
  have hno : ∀ x : σ → L, ∃ i : ι, MvPolynomial.aeval x ((eqs i).map φ) ≠ 0 := by
    intro x
    by_contra! hall
    let A : MvPolynomial (Fin 3) L :=
      ∑ a : ↥(monoms3 d), MvPolynomial.monomial a.val (x (Sum.inl a))
    let B : MvPolynomial (Fin 3) L :=
      ∑ b : ↥(monoms3 (e - d)), MvPolynomial.monomial b.val (x (Sum.inr b))
    have hA_hom : A.IsHomogeneous d :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦
        MvPolynomial.isHomogeneous_monomial _ (mem_monoms3_iff.mp a.property)
    have hB_hom : B.IsHomogeneous (e - d) :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ ↦
        MvPolynomial.isHomogeneous_monomial _ (mem_monoms3_iff.mp b.property)
    have hAB_hom : (A * B).IsHomogeneous e := by
      have hmul := hA_hom.mul hB_hom
      rwa [Nat.add_sub_cancel' (by omega)] at hmul
    have hFL_hom : ((F.map φ).map ψ).IsHomogeneous e := (hF_hom.map φ).map ψ
    have hA_coeff : ∀ a : ↥(monoms3 d), A.coeff a.val = x (Sum.inl a) := fun a ↦ by
      simp only [A, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single a (fun a' _ hne ↦ by simp [hne.symm]) (by simp)]
      simp
    have hB_coeff : ∀ b : ↥(monoms3 (e - d)), B.coeff b.val = x (Sum.inr b) := fun b ↦ by
      simp only [B, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single b (fun b' _ hne ↦ by simp [hne.symm]) (by simp)]
      simp
    have hA_e0 : A.coeff (Finsupp.single 0 d) = 1 := by
      have h0 := hall none
      simp only [eqs, map_sub, MvPolynomial.map_X, map_one, MvPolynomial.aeval_X,
        sub_eq_zero] at h0
      rw [hA_coeff ⟨Finsupp.single 0 d, e0Mon_mem_monoms3 d⟩, h0]
    have hAB_eq : A * B = (F.map φ).map ψ := by
      ext m
      by_cases hm : m.degree = e
      · let m' : ↥(monoms3 e) := ⟨m, mem_monoms3_iff.mpr hm⟩
        have hm0 := hall (some m')
        simp only [eqs, map_sub, map_sum, MvPolynomial.map_C, MvPolynomial.aeval_C,
          sub_eq_zero] at hm0
        have hLHS : (A * B).coeff m =
            ∑ a : ↥(monoms3 d), ∑ b : ↥(monoms3 (e - d)),
              if a.val + b.val = m then x (Sum.inl a) * x (Sum.inr b) else 0 := by
          rw [coeff_mul_of_isHomogeneous hA_hom hB_hom]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hA_coeff a, hB_coeff b]
        have hev_sum : (∑ a : ↥(monoms3 d), ∑ b : ↥(monoms3 (e - d)),
            MvPolynomial.aeval x
              ((if a.val + b.val = m then
                  MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)
                else (0 : MvPolynomial σ (Polynomial K))).map φ)) =
            ∑ a : ↥(monoms3 d), ∑ b : ↥(monoms3 (e - d)),
              if a.val + b.val = m then x (Sum.inl a) * x (Sum.inr b) else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs <;> simp
        rw [hLHS, ← hev_sum]
        simpa [m', MvPolynomial.coeff_map, ψ] using hm0
      · rw [hAB_hom.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hm),
          hFL_hom.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hm)]
    have hA_ne : A ≠ 0 := fun h0 ↦ by
      rw [h0, AddMonoidAlgebra.coeff_zero] at hA_e0
      exact zero_ne_one hA_e0
    have hB_ne : B ≠ 0 := right_ne_zero_of_mul (hAB_eq ▸ hF_abs.ne_zero)
    rcases hF_abs.isUnit_or_isUnit hAB_eq.symm with huA | huB
    · have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hA_ne).mp huA
      rw [hA_hom.totalDegree hA_ne] at h0; omega
    · have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hB_ne).mp huB
      rw [hB_hom.totalDegree hB_ne] at h0; omega
  obtain ⟨D, hD_ne, hD_spec⟩ := exists_poly_ne_zero_of_no_common_zero eqs hno
  refine ⟨D, hD_ne, fun lam hlam hF₀_e0 ⟨A, B, hA_hom, hB_hom, hFAB⟩ ↦ ?_⟩
  let F₀ := F.map (Polynomial.evalRingHom lam)
  have hA_e0 : MvPolynomial.eval ![1, 0, 0] A ≠ 0 := by
    intro h0
    apply hF₀_e0
    rw [hFAB, map_mul, h0, zero_mul]
  let c : K := MvPolynomial.eval ![1, 0, 0] A
  let A' : MvPolynomial (Fin 3) K := MvPolynomial.C c⁻¹ * A
  let B' : MvPolynomial (Fin 3) K := MvPolynomial.C c * B
  have hA'_hom : A'.IsHomogeneous d := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c⁻¹).mul hA_hom
  have hB'_hom : B'.IsHomogeneous (e - d) := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul hB_hom
  have hA'B' : A' * B' = F₀ := by
    dsimp only [F₀, A', B']
    rw [hFAB]
    calc MvPolynomial.C c⁻¹ * A * (MvPolynomial.C c * B)
        = (MvPolynomial.C c⁻¹ * MvPolynomial.C c) * (A * B) := by ring
      _ = A * B := by rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hA_e0, map_one, one_mul]
  have hA'_e0 : A'.coeff (Finsupp.single 0 d) = 1 := by
    rw [← eval_e0_eq_coeff_single hA'_hom]
    simp [A', c, inv_mul_cancel₀ hA_e0]
  let x : σ → K := Sum.elim (fun a ↦ A'.coeff a.val) (fun b ↦ B'.coeff b.val)
  obtain ⟨i, hi⟩ := hD_spec lam hlam x
  rcases i with _ | m
  · apply hi
    simp [eqs, x, hA'_e0]
  · apply hi
    have hcoeff_AB : (A' * B').coeff m.val = F₀.coeff m.val :=
        congrArg (fun p ↦ p.coeff m.val) hA'B'
    have hprod_sum := coeff_mul_of_isHomogeneous hA'_hom hB'_hom m.val
    have hev_eq : MvPolynomial.eval₂ (Polynomial.evalRingHom lam) x (eqs (some m)) =
        (∑ a : ↥(monoms3 d), ∑ b : ↥(monoms3 (e - d)),
          if a.val + b.val = m.val then A'.coeff a.val * B'.coeff b.val else 0) -
          (F.coeff m.val).eval lam := by
      simp only [eqs, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_C,
        Polynomial.coe_evalRingHom]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp [x]
    rw [hev_eq, ← hprod_sum, hcoeff_AB]
    simp [F₀, MvPolynomial.coeff_map]

private lemma exists_poly_not_dvd {K : Type*} [Field K] {e d_h : ℕ}
    {F H : MvPolynomial (Fin 3) (Polynomial K)}
    (hF_hom : F.IsHomogeneous e) (hH_hom : H.IsHomogeneous d_h)
    (hF_irr : Irreducible (F.map (algebraMap (Polynomial K) (RatFunc K))))
    (hF_e0 : MvPolynomial.eval ![1, 0, 0] (F.map (algebraMap (Polynomial K) (RatFunc K))) ≠ 0)
    (hndvd : ¬ F.map (algebraMap (Polynomial K) (RatFunc K)) ∣
      H.map (algebraMap (Polynomial K) (RatFunc K))) :
    ∃ D : Polynomial K, D ≠ 0 ∧ ∀ lam : K, D.eval lam ≠ 0 →
      ¬ F.map (Polynomial.evalRingHom lam) ∣ H.map (Polynomial.evalRingHom lam) := by
  classical
  let φ : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let L := AlgebraicClosure (RatFunc K)
  let ψ : RatFunc K →+* L := algebraMap (RatFunc K) L
  have hH_ne : H ≠ 0 := fun h0 ↦ hndvd (by rw [h0, map_zero]; exact dvd_zero _)
  by_cases hlt : d_h < e
  · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hH_ne
    have hcm₀ : H.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
    have hFe0_ne : F.coeff (Finsupp.single 0 e) ≠ 0 := by
      intro h0
      apply hF_e0
      rw [eval_e0_eq_coeff_single (hF_hom.map φ), MvPolynomial.coeff_map, h0, map_zero]
    refine ⟨H.coeff m₀ * F.coeff (Finsupp.single 0 e), mul_ne_zero hcm₀ hFe0_ne,
      fun lam hlam ⟨Q, hQ⟩ ↦ ?_⟩
    rw [Polynomial.eval_mul] at hlam
    have hH0_ne : H.map (Polynomial.evalRingHom lam) ≠ 0 := fun h0 ↦
      (mul_ne_zero_iff.mp hlam).1 (by
        have hc := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff m₀) h0
        simpa [MvPolynomial.coeff_map] using hc)
    have hF0_ne : F.map (Polynomial.evalRingHom lam) ≠ 0 := fun h0 ↦
      (mul_ne_zero_iff.mp hlam).2 (by
        have hc := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (Finsupp.single 0 e)) h0
        simpa [MvPolynomial.coeff_map] using hc)
    have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hH0_ne)
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hF0_ne hQ_ne
    rw [← hQ, (hF_hom.map _).totalDegree hF0_ne, (hH_hom.map _).totalDegree hH0_ne] at hmul
    omega
  · push Not at hlt
    have hFL_ndvd : ¬ (F.map φ).map ψ ∣ (H.map φ).map ψ := by
      intro ⟨Q_L, hQL⟩
      have hX1_ndvd : ¬ MvPolynomial.X 1 ∣ F.map φ := by
        rintro ⟨R, hR⟩
        apply hF_e0
        rw [hR, map_mul, MvPolynomial.eval_X]; simp
      let f₂ := TauCeti.dehomogenize (1 : Fin 3) (F.map φ)
      let h₂ := TauCeti.dehomogenize (1 : Fin 3) (H.map φ)
      have hf₂_irr : Irreducible f₂ :=
        (MvPolynomial.irreducible_dehomogenize_iff (hF_hom.map φ) hX1_ndvd).mpr hF_irr
      have hf₂_ndvd : ¬ f₂ ∣ h₂ := by
        rintro ⟨q₂, hq₂⟩
        rcases eq_or_ne h₂ 0 with hh₂0 | hh₂_ne
        · have hH0 : H.map φ = 0 :=
            TauCeti.dehomogenize_injOn (1 : Fin 3) d_h (hH_hom.map φ)
              (MvPolynomial.isHomogeneous_zero _ _ d_h) (by simp [h₂, hh₂0])
          exact hndvd (by rw [hH0]; exact dvd_zero _)
        · have hq₂_ne : q₂ ≠ 0 := right_ne_zero_of_mul (hq₂ ▸ hh₂_ne)
          have hf₂_deg : f₂.totalDegree = e := by
            refine le_antisymm
              ((TauCeti.totalDegree_dehomogenize_le 1 _).trans (hF_hom.map φ).totalDegree_le) ?_
            have hc := TauCeti.coeff_dehomogenize_single (hF_hom.map φ) (1 : Fin 3) 0
            have hsucc : (1 : Fin 3).succAbove 0 = 0 := by decide
            rw [hsucc, ← eval_e0_eq_coeff_single (hF_hom.map φ)] at hc
            have hmem : Finsupp.single (0 : Fin 2) e ∈ f₂.support :=
              MvPolynomial.mem_support_iff.mpr (hc ▸ hF_e0)
            simpa [MvPolynomial.totalDegree, Finsupp.sum_single_index] using
              Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hmem
          have hh₂_deg_le : h₂.totalDegree ≤ d_h :=
            (TauCeti.totalDegree_dehomogenize_le 1 _).trans (hH_hom.map φ).totalDegree_le
          have hmul := MvPolynomial.totalDegree_mul_of_isDomain hf₂_irr.ne_zero hq₂_ne
          rw [← hq₂, hf₂_deg] at hmul
          obtain ⟨Q₂, hQ₂_hom, hQ₂_dehom⟩ :=
            TauCeti.exists_isHomogeneous_dehomogenize_eq (1 : Fin 3)
              (show q₂.totalDegree ≤ d_h - e by omega)
          have hFQ₂_hom : (F.map φ * Q₂).IsHomogeneous d_h := by
            have := (hF_hom.map φ).mul hQ₂_hom
            rwa [Nat.add_sub_cancel' hlt] at this
          exact hndvd ⟨Q₂, TauCeti.dehomogenize_injOn (1 : Fin 3) d_h (hH_hom.map φ) hFQ₂_hom
            (by rw [map_mul, hQ₂_dehom]; exact hq₂)⟩
      have hrel : IsRelPrime f₂ h₂ := fun w hwf hwh ↦ by
        rcases hf₂_irr.isUnit_or_isUnit (Classical.choose_spec hwf) with hu | hv
        · exact hu
        · exfalso
          obtain ⟨u, hu⟩ := hv
          have hf₂_dvd_w : f₂ ∣ w := ⟨↑u⁻¹, by
            rw [Classical.choose_spec hwf, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
          exact hf₂_ndvd (hf₂_dvd_w.trans hwh)
      have hrel_L : IsRelPrime (f₂.map ψ) (h₂.map ψ) := MvPolynomial.IsRelPrime.map_algebraMap hrel
      have hdvd_L : f₂.map ψ ∣ h₂.map ψ := by
        rw [TauCeti.map_dehomogenize, TauCeti.map_dehomogenize]
        exact map_dvd (TauCeti.dehomogenize 1) ⟨Q_L, hQL⟩
      have hu : IsUnit (f₂.map ψ) := hrel_L dvd_rfl hdvd_L
      exact hf₂_irr.not_isUnit (isUnit_of_map_unit (MvPolynomial.map ψ) f₂ hu)
    let σ := ↥(monoms3 (d_h - e))
    let ι := ↥(monoms3 d_h)
    let eqs : ι → MvPolynomial σ (Polynomial K) := fun m ↦
      (∑ f : ↥(monoms3 e), ∑ q : ↥(monoms3 (d_h - e)),
        if f.val + q.val = m.val then MvPolynomial.C (F.coeff f.val) * MvPolynomial.X q else 0) -
        MvPolynomial.C (H.coeff m.val)
    have hno : ∀ x : σ → L, ∃ i : ι, MvPolynomial.aeval x ((eqs i).map φ) ≠ 0 := by
      intro x
      by_contra! hall
      let Q : MvPolynomial (Fin 3) L :=
        ∑ q : ↥(monoms3 (d_h - e)), MvPolynomial.monomial q.val (x q)
      have hQ_hom : Q.IsHomogeneous (d_h - e) :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun q _ ↦
          MvPolynomial.isHomogeneous_monomial _ (mem_monoms3_iff.mp q.property)
      have hQ_coeff : ∀ q : ↥(monoms3 (d_h - e)), Q.coeff q.val = x q := fun q ↦ by
        simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single q (fun q' _ hne ↦ by simp [hne.symm]) (by simp)]
        simp
      have hFQ_hom : ((F.map φ).map ψ * Q).IsHomogeneous d_h := by
        have := ((hF_hom.map φ).map ψ).mul hQ_hom
        rwa [Nat.add_sub_cancel' hlt] at this
      have hHL_hom : ((H.map φ).map ψ).IsHomogeneous d_h := (hH_hom.map φ).map ψ
      apply hFL_ndvd
      refine ⟨Q, ?_⟩
      ext m
      by_cases hm : m.degree = d_h
      · let m' : ι := ⟨m, mem_monoms3_iff.mpr hm⟩
        have hm0 := hall m'
        simp only [eqs, map_sub, map_sum, MvPolynomial.map_C, MvPolynomial.aeval_C,
          sub_eq_zero] at hm0
        have hLHS : ((F.map φ).map ψ * Q).coeff m =
            ∑ f : ↥(monoms3 e), ∑ q : ↥(monoms3 (d_h - e)),
              if f.val + q.val = m then ψ (φ (F.coeff f.val)) * x q else 0 := by
          rw [coeff_mul_of_isHomogeneous ((hF_hom.map φ).map ψ) hQ_hom]
          refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hQ_coeff q, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
        have hev_sum : (∑ f : ↥(monoms3 e), ∑ q : ↥(monoms3 (d_h - e)),
            MvPolynomial.aeval x
              ((if f.val + q.val = m then
                  MvPolynomial.C (F.coeff f.val) * MvPolynomial.X q
                else (0 : MvPolynomial σ (Polynomial K))).map φ)) =
            ∑ f : ↥(monoms3 e), ∑ q : ↥(monoms3 (d_h - e)),
              if f.val + q.val = m then ψ (φ (F.coeff f.val)) * x q else 0 := by
          refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs <;> simp [ψ]
        rw [hLHS, ← hev_sum]
        simpa [m', MvPolynomial.coeff_map, ψ] using hm0.symm
      · rw [hHL_hom.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hm),
          hFQ_hom.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hm)]
    obtain ⟨D, hD_ne, hD_spec⟩ := exists_poly_ne_zero_of_no_common_zero eqs hno
    have hFe0_ne : F.coeff (Finsupp.single 0 e) ≠ 0 := by
      intro h0
      apply hF_e0
      rw [eval_e0_eq_coeff_single (hF_hom.map φ), MvPolynomial.coeff_map, h0, map_zero]
    refine ⟨D * F.coeff (Finsupp.single 0 e), mul_ne_zero hD_ne hFe0_ne,
      fun lam hlam ⟨Q, hQ⟩ ↦ ?_⟩
    rw [Polynomial.eval_mul] at hlam
    have hD_eval : D.eval lam ≠ 0 := (mul_ne_zero_iff.mp hlam).1
    have hF0_ne : F.map (Polynomial.evalRingHom lam) ≠ 0 := fun h0 ↦
      (mul_ne_zero_iff.mp hlam).2 (by
        have hc := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (Finsupp.single 0 e)) h0
        simpa [MvPolynomial.coeff_map] using hc)
    have hQ_hom : Q.IsHomogeneous (d_h - e) := by
      rcases eq_or_ne Q 0 with rfl | hQ_ne
      · exact MvPolynomial.isHomogeneous_zero _ _ _
      · have hH0_ne : H.map (Polynomial.evalRingHom lam) ≠ 0 := by
          rw [hQ]; exact mul_ne_zero hF0_ne hQ_ne
        have hQh := (hQ ▸ hH_hom.map (Polynomial.evalRingHom lam)).of_mul_right hF0_ne
        have hmul := MvPolynomial.totalDegree_mul_of_isDomain hF0_ne hQ_ne
        rw [← hQ, (hF_hom.map _).totalDegree hF0_ne, (hH_hom.map _).totalDegree hH0_ne] at hmul
        rwa [show Q.totalDegree = d_h - e by omega] at hQh
    let x : σ → K := fun q ↦ Q.coeff q.val
    obtain ⟨m, hm⟩ := hD_spec lam hD_eval x
    apply hm
    have hcoeff_FQ : (F.map (Polynomial.evalRingHom lam) * Q).coeff m.val =
        (H.map (Polynomial.evalRingHom lam)).coeff m.val :=
      congrArg (fun p ↦ p.coeff m.val) hQ.symm
    have hprod_sum : (F.map (Polynomial.evalRingHom lam) * Q).coeff m.val =
        ∑ f : ↥(monoms3 e), ∑ q : ↥(monoms3 (d_h - e)),
          if f.val + q.val = m.val then (F.coeff f.val).eval lam * Q.coeff q.val else 0 := by
      rw [coeff_mul_of_isHomogeneous (hF_hom.map (Polynomial.evalRingHom lam)) hQ_hom]
      refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp [MvPolynomial.coeff_map]
    have hev_eq : MvPolynomial.eval₂ (Polynomial.evalRingHom lam) x (eqs m) =
        (∑ f : ↥(monoms3 e), ∑ q : ↥(monoms3 (d_h - e)),
          if f.val + q.val = m.val then (F.coeff f.val).eval lam * Q.coeff q.val else 0) -
          (H.coeff m.val).eval lam := by
      simp only [eqs, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_C,
        Polynomial.coe_evalRingHom]
      congr 1
      refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp [x]
    rw [hev_eq, ← hprod_sum, hcoeff_FQ]
    simp [MvPolynomial.coeff_map]

/-- **Bertini plane section theorem**: given an irreducible homogeneous `g ∈ K[X₀, X₁, X₂, X₃]`
of degree `e ≥ 1` (`p = 0 ∨ e < p`) over an algebraically closed field `K`, a homogeneous
polynomial `h` not divisible by `g`, and a finite set `V_bad` of nonzero vectors in `K⁴`, there
exists `N ∈ GL₄(K)` such that the plane section `y₃ = 0` preserves irreducibility of `g`,
preserves `¬ g ∣ h`, and avoids every vector in `V_bad`. -/
theorem exists_bertini_plane_section {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] {e d_h : ℕ} (he : 1 ≤ e) (hp : p = 0 ∨ e < p)
    {g h : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (hh_hom : h.IsHomogeneous d_h) (hndvd : ¬ g ∣ h)
    (V_bad : Finset (Fin 4 → K)) (hV_bad : ∀ v ∈ V_bad, v ≠ 0) :
    ∃ N : Matrix (Fin 4) (Fin 4) K, IsUnit N.det ∧
      Irreducible (planeRestrict (MvPolynomial.linearSubst N g)) ∧
      ¬ planeRestrict (MvPolynomial.linearSubst N g) ∣
          planeRestrict (MvPolynomial.linearSubst N h) ∧
      ∀ v ∈ V_bad, (N⁻¹.mulVec v) 3 ≠ 0 := by
  classical
  obtain ⟨M, hM_unit, hg1_e0, _, hqK_deg, hqK_cop, hM_bad⟩ :=
    exists_generic_coord_change he hp hg_hom hg_irr V_bad hV_bad
  let g₁ := MvPolynomial.linearSubst M g
  let h₁ := MvPolynomial.linearSubst M h
  have hg₁_hom : g₁.IsHomogeneous e := hg_hom.linearSubst M
  have hh₁_hom : h₁.IsHomogeneous d_h := hh_hom.linearSubst M
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
  have hMinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_unit
  let eM : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K :=
    AlgEquiv.ofAlgHom (MvPolynomial.linearSubst M) (MvPolynomial.linearSubst M⁻¹)
      (by rw [← MvPolynomial.linearSubst_mul, hMinv_mul, MvPolynomial.linearSubst_one])
      (by rw [← MvPolynomial.linearSubst_mul, hM_mul_inv, MvPolynomial.linearSubst_one])
  have hg₁_irr : Irreducible g₁ := mulEquiv_irreducible eM.toMulEquiv hg_irr
  have hndvd₁ : ¬ g₁ ∣ h₁ := by
    rintro ⟨Q, hQ⟩
    apply hndvd
    refine ⟨eM.symm Q, ?_⟩
    have h1 : eM.symm (eM h) = eM.symm (eM g * Q) := congrArg eM.symm hQ
    simpa [map_mul] using h1
  have hF_abs : Irreducible ((pencilRatFunc g₁).map
      (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)))) :=
    isAbsolutelyIrreducible_pencilRatFunc he hg₁_hom hg₁_irr hg1_e0 hqK_deg hqK_cop
  have hF_irr : Irreducible (pencilRatFunc g₁) :=
    irreducible_pencilRatFunc he hg₁_hom hg₁_irr hg1_e0
  have hF_ndvd : ¬ pencilRatFunc g₁ ∣ pencilRatFunc h₁ :=
    not_dvd_pencilRatFunc he hg₁_hom hg₁_irr hg1_e0 hndvd₁
  have hF_e0 : MvPolynomial.eval ![1, 0, 0] (pencilRatFunc g₁) ≠ 0 := by
    have hev : MvPolynomial.eval ![1, 0, 0] (pencilRatFunc g₁) =
        algebraMap K (RatFunc K) (MvPolynomial.eval ![1, 0, 0, 0] g₁) := by
      rw [pencilRatFunc_eq]
      have hring : (MvPolynomial.eval ![1, 0, 0]).comp
          ((MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K))).comp
            (pencilPoly (K := K)).toRingHom) =
          (algebraMap K (RatFunc K)).comp (MvPolynomial.eval ![1, 0, 0, 0]) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pencilPoly_C,
            MvPolynomial.map_C, MvPolynomial.eval_C]
          rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
            Polynomial.algebraMap_eq]
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun hring g₁
    rw [hev]
    exact (map_ne_zero (algebraMap K (RatFunc K))).mpr hg1_e0
  simp only [pencilRatFunc_eq] at hF_abs hF_irr hF_e0 hF_ndvd
  have hfac : ∀ d ∈ Finset.Ico 1 e, ∃ D : Polynomial K, D ≠ 0 ∧ ∀ lam : K, D.eval lam ≠ 0 →
      MvPolynomial.eval ![1, 0, 0] ((pencilPoly g₁).map (Polynomial.evalRingHom lam)) ≠ 0 →
      ¬ ∃ (A B : MvPolynomial (Fin 3) K),
          A.IsHomogeneous d ∧ B.IsHomogeneous (e - d) ∧
          (pencilPoly g₁).map (Polynomial.evalRingHom lam) = A * B := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    exact exists_poly_no_factor_of_deg hd.1 hd.2 (isHomogeneous_pencilPoly hg₁_hom) hF_abs
  choose Dfac hDfac_ne hDfac_spec using hfac
  obtain ⟨Dndvd, hDndvd_ne, hDndvd_spec⟩ :=
    exists_poly_not_dvd (isHomogeneous_pencilPoly hg₁_hom) (isHomogeneous_pencilPoly hh₁_hom)
      hF_irr hF_e0 hF_ndvd
  let linV : (Fin 4 → K) → Polynomial K := fun v ↦
    Polynomial.C ((M⁻¹.mulVec v) 3) - Polynomial.C ((M⁻¹.mulVec v) 2) * Polynomial.X
  have hlinV_ne : ∀ v ∈ V_bad, linV v ≠ 0 := by
    intro v hv h0
    apply hM_bad v hv
    have hc0 : (M⁻¹.mulVec v) 3 = 0 := by
      simpa [linV] using congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
    have hc1 : (M⁻¹.mulVec v) 2 = 0 := by
      simpa [linV] using congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
    exact ⟨hc1, hc0⟩
  let bigPoly : Polynomial K :=
    Dndvd * (∏ d ∈ (Finset.Ico 1 e).attach, Dfac d.val d.property) * (∏ v ∈ V_bad, linV v)
  have hbig_ne : bigPoly ≠ 0 :=
    mul_ne_zero (mul_ne_zero hDndvd_ne
      (Finset.prod_ne_zero_iff.mpr fun d _ ↦ hDfac_ne d.val d.property))
      (Finset.prod_ne_zero_iff.mpr fun v hv ↦ hlinV_ne v hv)
  have hex_lam : ∃ lam : K, bigPoly.eval lam ≠ 0 := by
    by_contra! hall
    exact hbig_ne (Polynomial.funext fun lam ↦ by simp [hall lam])
  obtain ⟨lam, hlam⟩ := hex_lam
  simp only [bigPoly, Polynomial.eval_mul, Polynomial.eval_prod] at hlam
  have hlam_ndvd : Dndvd.eval lam ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hlam).1).1
  have hlam_fac : ∀ d (hd : d ∈ Finset.Ico 1 e), (Dfac d hd).eval lam ≠ 0 := by
    intro d hd
    have hprod := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hlam).1).2
    exact Finset.prod_ne_zero_iff.mp hprod ⟨d, hd⟩ (Finset.mem_attach _ _)
  have hlam_bad : ∀ v ∈ V_bad, (linV v).eval lam ≠ 0 := by
    intro v hv
    exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hlam).2 v hv
  let N : Matrix (Fin 4) (Fin 4) K := M * shearMatrix lam
  have hN_det : IsUnit N.det := by
    rw [Matrix.det_mul, shearMatrix_det, mul_one]; exact hM_unit
  have hN_inv : N⁻¹ = shearMatrix (-lam) * M⁻¹ := by
    have hmul : N * (shearMatrix (-lam) * M⁻¹) = 1 := by
      change M * shearMatrix lam * (shearMatrix (-lam) * M⁻¹) = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shearMatrix lam), ← shearMatrix_inv lam,
        Matrix.mul_nonsing_inv _ (by rw [shearMatrix_det]; exact isUnit_one), Matrix.one_mul,
        hM_mul_inv]
    exact Matrix.inv_eq_right_inv hmul
  have hsubst_g : planeRestrict (MvPolynomial.linearSubst N g) =
      (pencilPoly g₁).map (Polynomial.evalRingHom lam) := by
    rw [pencilPoly_map_eval, ← MvPolynomial.linearSubst_mul_apply]
  have hsubst_h : planeRestrict (MvPolynomial.linearSubst N h) =
      (pencilPoly h₁).map (Polynomial.evalRingHom lam) := by
    rw [pencilPoly_map_eval, ← MvPolynomial.linearSubst_mul_apply]
  have hg0_hom : (planeRestrict (MvPolynomial.linearSubst N g)).IsHomogeneous e :=
    isHomogeneous_planeRestrict (hg_hom.linearSubst N)
  have hg0_e0 :
      MvPolynomial.eval ![1, 0, 0] (planeRestrict (MvPolynomial.linearSubst N g)) ≠ 0 := by
    rw [eval_planeRestrict, MvPolynomial.eval_linearSubst]
    have hvec : N.mulVec ![![1, 0, 0] 0, ![1, 0, 0] 1, ![1, 0, 0] 2, 0] =
        M.mulVec ![1, 0, 0, 0] := by
      change (M * shearMatrix lam).mulVec _ = _
      rw [← Matrix.mulVec_mulVec, shearMatrix_mulVec]
      congr 1; ext i; fin_cases i <;> simp
    rw [hvec, ← MvPolynomial.eval_linearSubst]
    exact hg1_e0
  have hg0_ne : planeRestrict (MvPolynomial.linearSubst N g) ≠ 0 := fun h0 ↦
    hg0_e0 (by rw [h0, map_zero])
  refine ⟨N, hN_det, ?_, ?_, ?_⟩
  · refine ⟨?_, fun A B hAB ↦ ?_⟩
    · rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hg0_ne, hg0_hom.totalDegree hg0_ne]
      omega
    · by_contra! hnot
      have hA_ne : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hg0_ne)
      have hB_ne : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hg0_ne)
      have hA_hom : A.IsHomogeneous A.totalDegree := (hAB ▸ hg0_hom).of_mul_left hB_ne
      have hB_hom : B.IsHomogeneous B.totalDegree := (hAB ▸ hg0_hom).of_mul_right hA_ne
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hA_ne hB_ne
      rw [← hAB, hg0_hom.totalDegree hg0_ne] at hmul
      have hAd_pos : 1 ≤ A.totalDegree := by
        by_contra h0
        exact hnot.1 ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hA_ne).mpr (by omega))
      have hBd_pos : 1 ≤ B.totalDegree := by
        by_contra h0
        exact hnot.2 ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hB_ne).mpr (by omega))
      have hAd_lt : A.totalDegree < e := by omega
      have hBd_eq : B.totalDegree = e - A.totalDegree := by omega
      have hd_mem : A.totalDegree ∈ Finset.Ico 1 e := Finset.mem_Ico.mpr ⟨hAd_pos, hAd_lt⟩
      exact hDfac_spec A.totalDegree hd_mem lam (hlam_fac _ hd_mem)
        (hsubst_g ▸ hg0_e0) ⟨A, B, hA_hom, hBd_eq ▸ hB_hom, hsubst_g ▸ hAB⟩
  · rw [hsubst_g, hsubst_h]
    exact hDndvd_spec lam hlam_ndvd
  · intro v hv
    rw [hN_inv, ← Matrix.mulVec_mulVec]
    have hcalc : ((shearMatrix (-lam)).mulVec (M⁻¹.mulVec v)) 3 = (linV v).eval lam := by
      rw [shearMatrix_mulVec]
      simp only [Matrix.cons_val, linV, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hcalc]
    exact hlam_bad v hv

end BertiniSpecialization

/-! ### 3. Projective Bézout bound on lines in the intersection of two surfaces -/

section LinesOnInter

/-- **Projective Bézout bound for lines on two surfaces**: over an algebraically closed field `K`
of characteristic `p`, if `g` is irreducible homogeneous of degree `e ≥ 1` (`p = 0 ∨ e < p`),
`h` is homogeneous of degree `d_h`, and `¬ g ∣ h`, then any finite set `ℒ` of lines in `ℙ³(K)`
contained in `V(g) ∩ V(h)` satisfies `#ℒ ≤ e * d_h`. -/
theorem card_lines_on_surface_inter_le {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] {e d_h : ℕ} (he : 1 ≤ e) (hp : p = 0 ∨ e < p)
    {g h : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (hh_hom : h.IsHomogeneous d_h) (hndvd : ¬ g ∣ h)
    (ℒ : Finset (ProjLine K))
    (hℒ : ∀ L ∈ ℒ, VanishesOnLine g L ∧ VanishesOnLine h L) :
    ℒ.card ≤ e * d_h := by
  classical
  have hline_vec : ∀ L : ProjLine K, ∃ v : Fin 4 → K, v ∈ L.val ∧ v ≠ 0 := fun L ↦ by
    obtain ⟨u, v, hli, rfl⟩ := L.exists_basis
    refine ⟨u, (ProjLine.mem_ofBasis_iff hli).mpr ⟨1, 0, by simp⟩, ?_⟩
    exact hli.ne_zero (0 : Fin 2)
  choose vL hvL_mem hvL_ne using hline_vec
  let pairVec : ProjLine K × ProjLine K → Fin 4 → K := fun P ↦
    if h : ∃ v : Fin 4 → K, v ∈ P.1.val ∧ v ∈ P.2.val ∧ v ≠ 0 then
      Classical.choose h
    else ![1, 0, 0, 0]
  have hpairVec_ne : ∀ P : ProjLine K × ProjLine K, pairVec P ≠ 0 := fun P ↦ by
    simp only [pairVec]
    split_ifs with h
    · exact (Classical.choose_spec h).2.2
    · intro h0; exact one_ne_zero (congrFun h0 0)
  let V_bad : Finset (Fin 4 → K) :=
    ℒ.image vL ∪ (ℒ ×ˢ ℒ).image pairVec
  have hV_bad : ∀ v ∈ V_bad, v ≠ 0 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hv1
      exact hvL_ne L
    · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hv2
      exact hpairVec_ne P
  obtain ⟨N, hN_unit, hg0_irr, hg0_ndvd, hN_bad⟩ :=
    exists_bertini_plane_section he hp hg_hom hg_irr hh_hom hndvd V_bad hV_bad
  have hN_mul_inv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hN_unit
  have hNinv_mul : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hN_unit
  let g₀ := planeRestrict (MvPolynomial.linearSubst N g)
  let h₀ := planeRestrict (MvPolynomial.linearSubst N h)
  have hg0_hom : g₀.IsHomogeneous e := isHomogeneous_planeRestrict (hg_hom.linearSubst N)
  have hh0_hom : h₀.IsHomogeneous d_h := isHomogeneous_planeRestrict (hh_hom.linearSubst N)
  have hrel : IsRelPrime g₀ h₀ := fun w hwg hwh ↦ by
    rcases hg0_irr.isUnit_or_isUnit (Classical.choose_spec hwg) with hu | hv
    · exact hu
    · exfalso
      obtain ⟨u, hu⟩ := hv
      have hg0_dvd_w : g₀ ∣ w := ⟨↑u⁻¹, by
        rw [Classical.choose_spec hwg, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
      exact hg0_ndvd (hg0_dvd_w.trans hwh)
  have hhit : ∀ L ∈ ℒ, ∃ w : Fin 3 → K, w ≠ 0 ∧ N.mulVec (Fin.snoc w 0) ∈ L.val := by
    intro L hL
    obtain ⟨u, v, hli, hLeq⟩ := L.exists_basis
    have hu_mem : u ∈ L.val := by
        rw [hLeq]; exact (ProjLine.mem_ofBasis_iff hli).mpr ⟨1, 0, by simp⟩
    have hv_mem : v ∈ L.val := by
        rw [hLeq]; exact (ProjLine.mem_ofBasis_iff hli).mpr ⟨0, 1, by simp⟩
    let a : K := (N⁻¹.mulVec u) 3
    let b : K := (N⁻¹.mulVec v) 3
    let z : Fin 4 → K := b • u - a • v
    have hz_mem : z ∈ L.val :=
      Submodule.sub_mem _ (Submodule.smul_mem _ b hu_mem) (Submodule.smul_mem _ a hv_mem)
    have hz_ne : z ≠ 0 := by
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra! h0
        have hvL_in : vL L ∈ (ProjLine.ofBasis hli).val := hLeq ▸ hvL_mem L
        obtain ⟨c₁, c₂, hc⟩ := (ProjLine.mem_ofBasis_iff hli).mp hvL_in
        have hbad := hN_bad (vL L) (Finset.mem_union_left _ (Finset.mem_image_of_mem vL hL))
        rw [← hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hbad
        simp [a, b, h0.1, h0.2] at hbad
      intro hz0
      have hcomb : ∑ i : Fin 2, (![b, -a] i) • (![u, v] i) = 0 := by
        simpa [Fin.sum_univ_two, z, sub_eq_add_neg, neg_smul] using hz0
      have hzero := (Fintype.linearIndependent_iff.mp hli) ![b, -a] hcomb
      rcases hab with ha | hb
      · exact ha (neg_eq_zero.mp (hzero 1))
      · exact hb (hzero 0)
    let y : Fin 4 → K := N⁻¹.mulVec z
    have hy3 : y 3 = 0 := by
      simp only [y, z, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, a, b]
      ring
    let w : Fin 3 → K := fun i ↦ y i.castSucc
    have hy_snoc : y = Fin.snoc w 0 := by
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · exact hy3
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hz_ne
      have hy0 : y = 0 := by rw [hy_snoc, hw0]; ext i; fin_cases i <;> rfl
      calc z = (1 : Matrix (Fin 4) (Fin 4) K).mulVec z := (Matrix.one_mulVec z).symm
        _ = (N * N⁻¹).mulVec z := by rw [hN_mul_inv]
        _ = N.mulVec y := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hNw : N.mulVec (Fin.snoc w 0) = z := by
      rw [← hy_snoc]; simp only [y, Matrix.mulVec_mulVec, hN_mul_inv, Matrix.one_mulVec]
    exact ⟨w, hw_ne, hNw ▸ hz_mem⟩
  choose wL hwL_ne hwL_mem using hhit
  let fMap : ↥ℒ → Projectivization K (Fin 3 → K) :=
    fun L ↦ Projectivization.mk K (wL L.val L.property) (hwL_ne L.val L.property)
  have hfMap_mem : ∀ L : ↥ℒ, fMap L ∈ g₀.projectiveZeroSet K ∩ h₀.projectiveZeroSet K := by
    intro L
    rw [Set.mem_inter_iff, hg0_hom.mem_projectiveZeroSet_mk_iff (hwL_ne L.val L.property),
      hh0_hom.mem_projectiveZeroSet_mk_iff (hwL_ne L.val L.property)]
    have hsnoc : ![wL L.val L.property 0, wL L.val L.property 1, wL L.val L.property 2, 0] =
        Fin.snoc (wL L.val L.property) 0 := by
      ext i; fin_cases i <;> rfl
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.aeval_eq_eval, eval_planeRestrict, MvPolynomial.eval_linearSubst, hsnoc]
      exact (vanishesOnLine_iff.mp (hℒ L.val L.property).1) _ (hwL_mem L.val L.property)
    · rw [MvPolynomial.aeval_eq_eval, eval_planeRestrict, MvPolynomial.eval_linearSubst, hsnoc]
      exact (vanishesOnLine_iff.mp (hℒ L.val L.property).2) _ (hwL_mem L.val L.property)
  have hfMap_inj : Function.Injective fMap := by
    intro L₁ L₂ hEq
    by_contra hne
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hEq
    let z₁ := N.mulVec (Fin.snoc (wL L₁.val L₁.property) 0)
    have hz₁_ne : z₁ ≠ 0 := by
      intro h0
      apply hwL_ne L₁.val L₁.property
      have hsnoc0 : Fin.snoc (wL L₁.val L₁.property) 0 = (0 : Fin 4 → K) := by
        calc Fin.snoc (wL L₁.val L₁.property) 0
            = (N⁻¹ * N).mulVec (Fin.snoc (wL L₁.val L₁.property) 0) := by
                rw [hNinv_mul, Matrix.one_mulVec]
          _ = N⁻¹.mulVec z₁ := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      ext i
      have := congrFun hsnoc0 i.castSucc
      simpa using this
    have hsnoc3 : ∀ (w : Fin 3 → K), Fin.snoc (α := fun _ ↦ K) w 0 3 = 0 := fun _ ↦ rfl
    have hz₁_in_L₂ : z₁ ∈ L₂.val.val := by
      have hsnoc_eq : Fin.snoc (wL L₁.val L₁.property) 0 =
          c • Fin.snoc (wL L₂.val L₂.property) (0 : K) := by
        ext i; fin_cases i
        · exact congrFun hc.symm 0
        · exact congrFun hc.symm 1
        · exact congrFun hc.symm 2
        · simp [hsnoc3]
      change N.mulVec (Fin.snoc (wL L₁.val L₁.property) 0) ∈ L₂.val.val
      rw [hsnoc_eq, Matrix.mulVec_smul]
      exact Submodule.smul_mem _ c (hwL_mem L₂.val L₂.property)
    have hex_inter : ∃ v : Fin 4 → K, v ∈ L₁.val.val ∧ v ∈ L₂.val.val ∧ v ≠ 0 :=
      ⟨z₁, hwL_mem L₁.val L₁.property, hz₁_in_L₂, hz₁_ne⟩
    have hpv_mem : pairVec (L₁.val, L₂.val) ∈ V_bad :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem pairVec
        (Finset.mem_product.mpr ⟨L₁.property, L₂.property⟩))
    have hpv_spec : pairVec (L₁.val, L₂.val) ∈ L₁.val.val ∧
        pairVec (L₁.val, L₂.val) ∈ L₂.val.val ∧ pairVec (L₁.val, L₂.val) ≠ 0 := by
      simpa [pairVec, hex_inter] using Classical.choose_spec hex_inter
    have hdim_inter : Module.finrank K ↥(L₁.val.val ⊓ L₂.val.val) = 1 := by
      have hlt : L₁.val.val ⊓ L₂.val.val < L₁.val.val := by
        refine lt_of_le_of_ne inf_le_left fun heq ↦ hne (Subtype.ext ?_)
        have hle : L₁.val.val ≤ L₂.val.val := heq ▸ inf_le_right
        exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle
            (by rw [L₁.val.property, L₂.val.property]))
      have hle1 : Module.finrank K ↥(L₁.val.val ⊓ L₂.val.val) < 2 := by
        have h := Submodule.finrank_lt_finrank_of_lt hlt
        rwa [L₁.val.property] at h
      have hpos : 0 < Module.finrank K ↥(L₁.val.val ⊓ L₂.val.val) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨z₁, hwL_mem L₁.val L₁.property, hz₁_in_L₂⟩, fun h0 ↦ hz₁_ne (congrArg Subtype.val h0)⟩
      omega
    have hspan_eq : Submodule.span K ({⟨z₁, hwL_mem L₁.val L₁.property, hz₁_in_L₂⟩} :
        Set ↥(L₁.val.val ⊓ L₂.val.val)) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [hdim_inter, finrank_span_singleton (fun h0 ↦ hz₁_ne (congrArg Subtype.val h0))]
    have hpv_in_span : (⟨pairVec (L₁.val, L₂.val), hpv_spec.1, hpv_spec.2.1⟩ :
        ↥(L₁.val.val ⊓ L₂.val.val)) ∈
        Submodule.span K ({⟨z₁, hwL_mem L₁.val L₁.property, hz₁_in_L₂⟩} :
          Set ↥(L₁.val.val ⊓ L₂.val.val)) := by rw [hspan_eq]; trivial
    rw [Submodule.mem_span_singleton] at hpv_in_span
    obtain ⟨t, ht⟩ := hpv_in_span
    have hpv_eq : pairVec (L₁.val, L₂.val) = t • z₁ := (congrArg Subtype.val ht).symm
    have hbad := hN_bad (pairVec (L₁.val, L₂.val)) hpv_mem
    rw [hpv_eq, Matrix.mulVec_smul] at hbad
    have hz1_y3 : (N⁻¹.mulVec z₁) 3 = 0 := by
      have hmul : N⁻¹.mulVec z₁ = Fin.snoc (wL L₁.val L₁.property) 0 := by
        simp [z₁, Matrix.mulVec_mulVec, hNinv_mul]
      rw [hmul]
      exact hsnoc3 (wL L₁.val L₁.property)
    simp [hz1_y3] at hbad
  have hfin : (g₀.projectiveZeroSet K ∩ h₀.projectiveZeroSet K).Finite :=
    hg0_hom.finite_inter_projectiveZeroSet K hh0_hom hrel
  have hbound : Nat.card ↥(g₀.projectiveZeroSet K ∩ h₀.projectiveZeroSet K) ≤ e * d_h :=
    hg0_hom.natCard_inter_projectiveZeroSet_le K hh0_hom hrel
  let gMap : ↥ℒ → ↥(g₀.projectiveZeroSet K ∩ h₀.projectiveZeroSet K) :=
    fun L ↦ ⟨fMap L, hfMap_mem L⟩
  have hgMap_inj : Function.Injective gMap := fun L₁ L₂ hEq ↦
    hfMap_inj (congrArg Subtype.val hEq)
  have hcard_le : Nat.card ↥ℒ ≤ Nat.card ↥(g₀.projectiveZeroSet K ∩ h₀.projectiveZeroSet K) :=
    @Nat.card_le_card_of_injective _ _ hfin.to_subtype gMap hgMap_inj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard_le
  exact hcard_le.trans hbound

end LinesOnInter

end Projectivization
