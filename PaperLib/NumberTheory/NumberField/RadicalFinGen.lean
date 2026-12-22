/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Real.Irrational
import PaperLib.FieldTheory.IntermediateField.FinGenExtension
import TauCeti.FieldTheory.AlgebraicClosure

/-!
# Radicals in Finitely Generated Extensions of $\mathbb{Q}$

Given a finitely generated subfield $K \subseteq \mathbb{C}$ (or $K \subseteq \mathbb{R}$) and a
positive real number $r \ne 1$ with $r \in K$, only finitely many positive rational powers $r^q$
($0 < q < 1$) can generate extensions $K(r^q) / K$ of bounded degree. Equivalently, only finitely
many $n$-th roots $r^{1/n}$ belong to $K$ or generate extensions of fixed degree $t$ over $K$.

The proof reduces to the relative algebraic closure $\widetilde{L}$ of $L = \mathbb{Q}(r)$ inside
$K$, which is finite over $L$ because $K / \mathbb{Q}$ is essentially of finite type. When $r$ is
algebraic over $\mathbb{Q}$, $\widetilde{L}$ is a number field and exponents $n$ with
$r^{1/n} \in K$ are bounded either via Dirichlet's unit theorem
(`NumberField.Units.exist_unique_eq_mul_prod`) when $r \in \mathcal{O}_{\widetilde{L}}^\times$, or
via unique factorization of nonzero ideals in $\mathcal{O}_{\widetilde{L}}$ otherwise. When $r$ is
transcendental over $\mathbb{Q}$, $L \cong \mathbb{Q}(X)$ via `RatFunc.algEquivOfTranscendental`,
and Eisenstein's criterion at $(X)$ bounds $n$ by $[\widetilde{L} : L]$.

## Main results

- `Complex.exists_pow_eq_pow_of_finrank_adjoin_eq`: if `α ^ m ∈ K` (`m > 0`) and
  `[K(α) : K] = t`, then some `c ∈ K` satisfies `c ^ m = (α ^ m) ^ t`.
- `Complex.finite_exists_pow_eq_of_field_fg`: for `K : Subfield ℂ` with `Field.FG K` and
  `0 < r`, `r ≠ 1`, `(r : ℂ) ∈ K`, `{n : ℕ | ∃ c ∈ K, c ^ n = (r : ℂ)}.Finite`.
- `Complex.finite_root_mem_of_field_fg`: finiteness of
  `{n : ℕ | ((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) ∈ K}`.
- `Complex.finite_root_finrank_eq_of_field_fg`: finiteness of
  `{n : ℕ | Module.finrank K K⟮((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)⟯ = t}`.
- `Complex.finite_rpow_rat_finrank_le_of_field_fg`: finiteness of
  `{q : ℚ | 0 < q ∧ q < 1 ∧ Module.finrank K K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ ≤ t}`.
- `Complex.finite_rpow_rat_finrank_le_of_essFiniteType`: extension to an essentially finite-type
  field extension `K / F` embedded in `ℂ` with `Field.FG F`.
- `Real.finite_root_mem_of_field_fg`, `Real.finite_root_finrank_eq_of_field_fg`,
  `Real.finite_rpow_rat_finrank_le_of_field_fg`,
  `Real.finite_rpow_rat_finrank_le_of_essFiniteType`: real counterparts via embedding into `ℂ`.
- `Real.finite_root_mem_closure_sqrt_two`, `Real.two_rpow_half_mem_closure_sqrt_two`,
  `Real.two_rpow_third_notMem_closure_sqrt_two`, `Real.infinite_root_mem_one`,
  `Real.infinite_root_mem_top_subfield`: concrete examples on `ℚ(√2)`, `r = 1`, and
  `(⊤ : Subfield ℝ)`.

## References

- S. Lang, *Algebra*, Graduate Texts in Mathematics, vol. 211, Springer-Verlag, New York, 2002,
  DOI `10.1007/978-1-4613-0041-0`.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften, vol. 322,
  Springer-Verlag, Berlin, 1999, DOI `10.1007/978-3-662-03983-0`.
- A. S. Besicovitch, *On the Linear Independence of Fractional Powers of Integers*, J. London
  Math. Soc. s1-15 (1940), no. 1, 3–6, DOI `10.1112/jlms/s1-15.1.3`.
- L. J. Mordell, *On the linear independence of algebraic numbers*, Pacific J. Math. 3 (1953),
  625–630, DOI `10.2140/pjm.1953.3.625`.
- M. Kneser, *Lineare Abhängigkeit von Wurzeln*, Acta Arith. 26 (1975), no. 3, 307–308,
  DOI `10.4064/aa-26-3-307-308`.
* George Peterzil, Guy Sapire, *Irrationality of the Length Spectrum*, arXiv:2503.03461 (2025)
  (source licensed under CC BY 4.0).

## Tags

number field, finitely generated field, radicals, Dirichlet unit theorem, Eisenstein criterion
-/

public section

open scoped IntermediateField NumberField nonZeroDivisors

/-! ### 1. General transfer and algebraic helpers -/

section Helpers

private lemma field_fg_of_ringEquiv {A B : Type*} [Field A] [Field B] (e : A ≃+* B)
    (hA : Field.FG A) : Field.FG B := by
  classical
  obtain ⟨S, hS⟩ := (Field.fg_iff A).mp hA
  refine (Field.fg_iff B).mpr ⟨S.image e, eq_top_iff.mpr fun y _ ↦ ?_⟩
  have hle : (⊤ : Subfield A) ≤ (Subfield.closure ((S.image e : Finset B) : Set B)).comap
      e.toRingHom := by
    rw [← hS, Subfield.closure_le]
    intro x hx
    exact Subfield.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hx))
  simpa using hle (show e.symm y ∈ (⊤ : Subfield A) from trivial)

private noncomputable def subfieldMapRingEquiv {A B : Type*} [Field A] [Field B]
    (K : Subfield A) (f : A →+* B) : K ≃+* K.map f :=
  let g : K →+* K.map f :=
    { toFun := fun x ↦ ⟨f x, Subfield.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.val y.val)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val) }
  RingEquiv.ofBijective g
    ⟨fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)), fun ⟨_, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩⟩

private lemma finrank_adjoin_simple_eq_of_ringEquiv {A B C D : Type*} [Field A] [Field B]
    [Field C] [Field D] [Algebra A C] [Algebra B D] (e : A ≃+* B) (ι : C →+* D)
    (hcomm : ∀ a : A, ι (algebraMap A C a) = algebraMap B D (e a)) (α : C) :
    Module.finrank A A⟮α⟯ = Module.finrank B B⟮ι α⟯ := by
  have he_comm : (algebraMap B D).comp e.toRingHom = ι.comp (algebraMap A C) :=
    RingHom.ext fun a ↦ (hcomm a).symm
  have he_inv : ι.comp ((algebraMap A C).comp e.symm.toRingHom) = algebraMap B D := by
    ext b
    simp [hcomm]
  have hint_iff : IsIntegral A α ↔ IsIntegral B (ι α) := by
    constructor
    · rintro ⟨p, hp, hpa⟩
      refine ⟨p.map e.toRingHom, hp.map e.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map, he_comm]
      have hsub := Polynomial.hom_eval₂ p (algebraMap A C) ι α
      rw [hpa, map_zero] at hsub
      exact hsub.symm
    · rintro ⟨q, hq, hqa⟩
      refine ⟨q.map e.symm.toRingHom, hq.map e.symm.toRingHom, ?_⟩
      have hmap : ι (Polynomial.eval₂ (algebraMap A C) α (q.map e.symm.toRingHom)) = 0 := by
        rw [Polynomial.eval₂_map]
        have hsub := Polynomial.hom_eval₂ q ((algebraMap A C).comp e.symm.toRingHom) ι α
        rw [he_inv] at hsub
        rw [hsub, hqa]
      exact ι.injective (by simpa using hmap)
  by_cases hα : IsIntegral A α
  · have hα' : IsIntegral B (ι α) := hint_iff.mp hα
    have hirr : Irreducible ((minpoly A α).map e.toRingHom) :=
      (minpoly.irreducible hα).map (Polynomial.mapEquiv e).toMulEquiv
    have hmon : ((minpoly A α).map e.toRingHom).Monic :=
      (minpoly.monic hα).map e.toRingHom
    have hroot : Polynomial.aeval (ι α) ((minpoly A α).map e.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, he_comm]
      have hsub := Polynomial.hom_eval₂ (minpoly A α) (algebraMap A C) ι α
      rw [← Polynomial.aeval_def, minpoly.aeval A α, map_zero] at hsub
      exact hsub.symm
    have hmin : minpoly B (ι α) = (minpoly A α).map e.toRingHom :=
      (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
    rw [IntermediateField.adjoin.finrank hα, IntermediateField.adjoin.finrank hα', hmin,
      Polynomial.natDegree_map]
  · have hα' : ¬ IsIntegral B (ι α) := mt hint_iff.mpr hα
    have h1 : Module.finrank A A⟮α⟯ = 0 := Module.finrank_of_infinite_dimensional fun _ ↦
      hα ((IntermediateField.AdjoinSimple.isIntegral_gen A α).1 (IsIntegral.of_finite A _))
    have h2 : Module.finrank B B⟮ι α⟯ = 0 := Module.finrank_of_infinite_dimensional fun _ ↦
      hα' ((IntermediateField.AdjoinSimple.isIntegral_gen B (ι α)).1 (IsIntegral.of_finite B _))
    rw [h1, h2]

private lemma mem_subfield_closure_iff_mem_adjoin_rat {F : Type*} [Field F] [CharZero F]
    (r x : F) : x ∈ Subfield.closure ({r} : Set F) ↔ x ∈ (ℚ⟮r⟯ : IntermediateField ℚ F) := by
  constructor
  · intro hx
    have hle : Subfield.closure ({r} : Set F) ≤ (ℚ⟮r⟯ : IntermediateField ℚ F).toSubfield :=
      Subfield.closure_le.mpr
        (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ r))
    exact hle hx
  · intro hx
    let L : IntermediateField ℚ F :=
      { Subfield.closure ({r} : Set F) with
        algebraMap_mem' := fun q ↦ by
          change (q : F) ∈ Subfield.closure ({r} : Set F)
          exact SubfieldClass.ratCast_mem _ q }
    have hle : (ℚ⟮r⟯ : IntermediateField ℚ F) ≤ L :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (Subfield.subset_closure (Set.mem_singleton r)))
    exact hle hx

private noncomputable def subfieldClosureEquivAdjoinRat {F : Type*} [Field F] [CharZero F]
    (r : F) : ℚ⟮r⟯ ≃ₐ[ℚ] Subfield.closure ({r} : Set F) where
  toFun x := ⟨x.val, (mem_subfield_closure_iff_mem_adjoin_rat r x.val).mpr x.property⟩
  invFun x := ⟨x.val, (mem_subfield_closure_iff_mem_adjoin_rat r x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' q x := Subtype.ext (by simp [Algebra.smul_def])

private lemma irreducible_X_pow_sub_X_ratFunc {n : ℕ} (hn : 0 < n) :
    Irreducible (Polynomial.X ^ n - Polynomial.C (RatFunc.X : RatFunc ℚ)) := by
  let f : Polynomial (Polynomial ℚ) :=
    Polynomial.X ^ n - Polynomial.C (Polynomial.X : Polynomial ℚ)
  have hmon : f.Monic := Polynomial.monic_X_pow_sub_C _ hn.ne'
  have hdeg : f.natDegree = n := Polynomial.natDegree_X_pow_sub_C _
  let P : Ideal (Polynomial ℚ) := Ideal.span ({(Polynomial.X : Polynomial ℚ)} : Set (Polynomial ℚ))
  have hP : P.IsPrime := by
    rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
    exact Polynomial.prime_X
  have hirr_poly : Irreducible f := by
    refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmon.isPrimitive
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
      intro hdvd
      exact Polynomial.not_isUnit_X (isUnit_of_dvd_one hdvd)
    · intro k hk
      have hk' : k < n := by
        rw [← hdeg, ← Nat.cast_lt (α := WithBot ℕ), ← Polynomial.degree_eq_natDegree hmon.ne_zero]
        exact hk
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk'.ne)]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [P]
      · simp [hk0]
    · rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
      exact_mod_cast hn
    · simp only [f, P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne), zero_sub, dvd_neg]
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hle
      omega
  let : IsIntegrallyClosed (Polynomial ℚ) := GCDMonoid.toIsIntegrallyClosed
  have hmap : f.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) =
      Polynomial.X ^ n - Polynomial.C (RatFunc.X : RatFunc ℚ) := by
    simp [f, RatFunc.algebraMap_X]
  rw [← hmap]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hmon).mp hirr_poly

end Helpers

/-! ### 2. Complex radical finiteness in finitely generated extensions of `ℚ` -/

namespace Complex

/-- If `K : Subfield ℂ`, `α : ℂ`, `0 < m`, `α ^ m ∈ K`, and `Module.finrank K K⟮α⟯ = t`, then
there exists `c ∈ K` such that `c ^ m = (α ^ m) ^ t`. -/
theorem exists_pow_eq_pow_of_finrank_adjoin_eq {K : Subfield ℂ} {α : ℂ} {m t : ℕ}
    (hm : 0 < m) (hpow : α ^ m ∈ K) (hdeg : Module.finrank K K⟮α⟯ = t) :
    ∃ c ∈ K, c ^ m = (α ^ m) ^ t := by
  let c₀ : K := ⟨α ^ m, hpow⟩
  let f : Polynomial K := Polynomial.X ^ m - Polynomial.C c₀
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C c₀ hm.ne'
  have hf_root : Polynomial.aeval α f = 0 := by
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
    rfl
  have hα_int : IsIntegral K α := ⟨f, hf_mon, hf_root⟩
  have hmin_dvd : minpoly K α ∣ f := minpoly.dvd K α hf_root
  have hmin_deg : (minpoly K α).natDegree = t := by
    rw [← IntermediateField.adjoin.finrank hα_int, hdeg]
  let P : Polynomial ℂ := (minpoly K α).map K.subtype
  have hP_mon : P.Monic := (minpoly.monic hα_int).map K.subtype
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hP_deg : P.natDegree = t := by
    rw [← hmin_deg]
    exact (minpoly.monic hα_int).natDegree_map K.subtype
  have hcard : P.roots.card = t := by
    rw [← hP_deg, hP_splits.natDegree_eq_card_roots]
  have hcoeff0 : P.coeff 0 = (-1 : ℂ) ^ t * P.roots.prod := by
    rw [← hP_deg]
    exact hP_splits.coeff_zero_eq_prod_roots_of_monic hP_mon
  have hprod_eq : (-1 : ℂ) ^ t * P.coeff 0 = P.roots.prod := by
    rw [hcoeff0, ← mul_assoc, ← mul_pow]
    simp
  have hc_mem : (-1 : ℂ) ^ t * P.coeff 0 ∈ K := by
    refine K.mul_mem (K.pow_mem (K.neg_mem K.one_mem) t) ?_
    rw [Polynomial.coeff_map]
    exact ((minpoly K α).coeff 0).property
  have hzm : ∀ z ∈ P.roots, z ^ m = α ^ m := by
    intro z hz
    have hz_eval : P.eval z = 0 := (Polynomial.mem_roots hP_mon.ne_zero).mp hz
    have hdvdC : P ∣ f.map K.subtype := Polynomial.map_dvd K.subtype hmin_dvd
    have hfC_eval : (f.map K.subtype).eval z = 0 :=
      Polynomial.dvd_iff_isRoot.mp (dvd_trans (Polynomial.dvd_iff_isRoot.mpr hz_eval) hdvdC)
    have hfmap : f.map K.subtype = Polynomial.X ^ m - Polynomial.C (α ^ m) := by
      simp [f, c₀]
    rw [hfmap, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hfC_eval
    exact hfC_eval
  have hmap_pow : P.roots.map (fun z : ℂ ↦ z ^ m) = Multiset.replicate t (α ^ m) := by
    refine Multiset.eq_replicate.mpr ⟨by simp [hcard], fun w hw ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
    exact hzm z hz
  refine ⟨(-1 : ℂ) ^ t * P.coeff 0, hc_mem, ?_⟩
  calc ((-1 : ℂ) ^ t * P.coeff 0) ^ m
      = P.roots.prod ^ m := by rw [hprod_eq]
    _ = powMonoidHom m P.roots.prod := rfl
    _ = (P.roots.map (powMonoidHom m)).prod := map_multiset_prod (powMonoidHom m) P.roots
    _ = (Multiset.replicate t (α ^ m)).prod := by rw [← hmap_pow]; rfl
    _ = (α ^ m) ^ t := Multiset.prod_replicate t (α ^ m)

private lemma ofReal_rpow_inv_pow {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : n ≠ 0) :
    (((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)) ^ n = (r : ℂ) := by
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

private lemma finite_pow_eq_of_unit_lift {Ltilde : Type*} [Field Ltilde] [NumberField Ltilde]
    (φ : Ltilde →+* ℂ) {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) {r_lt : Ltilde}
    (hφr : φ r_lt = (r : ℂ)) (u : (𝓞 Ltilde)ˣ) (hu : (u : Ltilde) = r_lt) :
    {n : ℕ | 0 < n ∧ ∃ c_lt : Ltilde, c_lt ^ n = r_lt}.Finite := by
  -- Step 1: Show `u` is non-torsion via the infinite place induced by `φ`, so some fundamental-unit
  -- exponent `η i` in Dirichlet's unit decomposition is nonzero.
  have hu_not_tors : u ∉ NumberField.Units.torsion Ltilde := by
    intro hmem
    have hw := (NumberField.Units.mem_torsion Ltilde).mp hmem (NumberField.InfinitePlace.mk φ)
    rw [NumberField.InfinitePlace.apply, hu, hφr, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le] at hw
    exact hr_ne hw
  obtain ⟨⟨ζ, η⟩, hu_eq, hu_uniq⟩ := NumberField.Units.exist_unique_eq_mul_prod Ltilde u
  have hη_ne : η ≠ 0 := by
    intro h0
    apply hu_not_tors
    have hu_ζ : u = (ζ : (𝓞 Ltilde)ˣ) := by simpa [h0] using hu_eq
    exact hu_ζ ▸ ζ.property
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hη_ne
  -- Step 2: Any `n`-th root `c_lt` of `u` is a unit `v`, so uniqueness forces `n ∣ η i`.
  refine (Set.finite_Iic (η i).natAbs).subset ?_
  rintro n ⟨hn_pos, c_lt, hcn⟩
  have huint : IsIntegral ℤ (u : Ltilde) := NumberField.RingOfIntegers.isIntegral_coe u.val
  have hc_int : IsIntegral ℤ c_lt := IsIntegral.of_pow hn_pos (hcn ▸ hu ▸ huint)
  let c_ring : 𝓞 Ltilde := ⟨c_lt, hc_int⟩
  have hpow_ring : c_ring ^ n = u.val := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact hcn.trans hu.symm
  have hc_unit : IsUnit c_ring := (isUnit_pow_iff hn_pos.ne').mp (hpow_ring ▸ u.isUnit)
  let v : (𝓞 Ltilde)ˣ := hc_unit.unit
  have hvn_coe : ((v ^ n : (𝓞 Ltilde)ˣ) : Ltilde) = (u : Ltilde) := by
    rw [NumberField.Units.coe_pow]
    exact hcn.trans hu.symm
  have hvn : v ^ n = u := NumberField.Units.coe_injective Ltilde hvn_coe
  obtain ⟨⟨ζv, ηv⟩, hv_eq, -⟩ := NumberField.Units.exist_unique_eq_mul_prod Ltilde v
  have hv_pow_eq : u = ((ζv ^ n : NumberField.Units.torsion Ltilde) : (𝓞 Ltilde)ˣ) *
      ∏ j, NumberField.Units.fundSystem Ltilde j ^ ((n : ℤ) * ηv j) := by
    calc u = v ^ n := hvn.symm
      _ = ((ζv : (𝓞 Ltilde)ˣ) * ∏ j, NumberField.Units.fundSystem Ltilde j ^ ηv j) ^ n := by
        rw [← hv_eq]
      _ = (ζv : (𝓞 Ltilde)ˣ) ^ n *
          (∏ j, NumberField.Units.fundSystem Ltilde j ^ ηv j) ^ n := mul_pow _ _ n
      _ = ((ζv ^ n : NumberField.Units.torsion Ltilde) : (𝓞 Ltilde)ˣ) *
          ∏ j, (NumberField.Units.fundSystem Ltilde j ^ ηv j) ^ n := by
        rw [Finset.prod_pow]
        rfl
      _ = ((ζv ^ n : NumberField.Units.torsion Ltilde) : (𝓞 Ltilde)ˣ) *
          ∏ j, NumberField.Units.fundSystem Ltilde j ^ ((n : ℤ) * ηv j) := by
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have hpair := hu_uniq ⟨ζv ^ n, fun j ↦ (n : ℤ) * ηv j⟩ hv_pow_eq
  have hηi : η i = (n : ℤ) * ηv i := (congrFun (congrArg Prod.snd hpair) i).symm
  have hdvd : (n : ℤ) ∣ η i := ⟨ηv i, hηi⟩
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp hdvd)

private lemma finite_pow_eq_of_not_unit_lift {Ltilde : Type*} [Field Ltilde] [NumberField Ltilde]
    {r_lt : Ltilde} (hr0 : r_lt ≠ 0) (hnot : ¬ ∃ u : (𝓞 Ltilde)ˣ, (u : Ltilde) = r_lt) :
    {n : ℕ | 0 < n ∧ ∃ c_lt : Ltilde, c_lt ^ n = r_lt}.Finite := by
  -- Step 1: Write `r_lt = x / y` and pick a prime `P` with distinct exponents in `(x)` and `(y)`.
  obtain ⟨x, y, hy_nzd, hxy⟩ := IsFractionRing.div_surjective (𝓞 Ltilde) r_lt
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy_nzd
  have hx0 : x ≠ 0 := by
    intro hx
    apply hr0
    rw [← hxy, hx, map_zero, zero_div]
  let I : Ideal (𝓞 Ltilde) := Ideal.span ({x} : Set (𝓞 Ltilde))
  let J : Ideal (𝓞 Ltilde) := Ideal.span ({y} : Set (𝓞 Ltilde))
  have hI0 : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using hx0
  have hJ0 : J ≠ ⊥ := by simpa [J, Ideal.span_singleton_eq_bot] using hy0
  have hIJ : I ≠ J := by
    intro heq
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp heq
    apply hnot
    refine ⟨u⁻¹, ?_⟩
    have hu_coe : (u : Ltilde) ≠ 0 := NumberField.Units.coe_ne_zero u
    have hy_coe : (y : Ltilde) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hy0
    have hmul : (x : Ltilde) * (u : Ltilde) = (y : Ltilde) := by
      have := congrArg (algebraMap (𝓞 Ltilde) Ltilde) hu
      simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using this
    have hprod : ((u⁻¹ : (𝓞 Ltilde)ˣ) : Ltilde) * (u : Ltilde) = 1 := by
      rw [← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one]
    have hr_prod : r_lt * (u : Ltilde) = 1 := by
      rw [← hxy, div_mul_eq_mul_div, hmul, div_self hy_coe]
    exact mul_right_cancel₀ hu_coe (hprod.trans hr_prod.symm)
  have hnf_ne : UniqueFactorizationMonoid.normalizedFactors I ≠
      UniqueFactorizationMonoid.normalizedFactors J := by
    intro heq
    apply hIJ
    rw [← Ideal.prod_normalizedFactors_eq_self hI0, ← Ideal.prod_normalizedFactors_eq_self hJ0, heq]
  have hex_P : ∃ P : Ideal (𝓞 Ltilde),
      Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) ≠
        Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) := by
    by_contra hcon
    push Not at hcon
    exact hnf_ne (Multiset.ext.mpr hcon)
  obtain ⟨P, hP⟩ := hex_P
  let k₁ : ℕ := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)
  let k₂ : ℕ := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J)
  have hk_ne : (k₁ : ℤ) - (k₂ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hP)
  -- Step 2: Comparing `P`-adic multiplicities of `(a)^n J = I (b)^n` yields `n ∣ k₁ - k₂`.
  refine (Set.finite_Iic ((k₁ : ℤ) - (k₂ : ℤ)).natAbs).subset ?_
  rintro n ⟨-, c_lt, hcn⟩
  obtain ⟨a, b, hb_nzd, hab⟩ := IsFractionRing.div_surjective (𝓞 Ltilde) c_lt
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_nzd
  have ha0 : a ≠ 0 := by
    intro ha
    apply hr0
    rw [← hcn, ← hab, ha, map_zero, zero_div]
    exact zero_pow (by
      intro hn0
      subst hn0
      exact hnot ⟨1, by simp [← hcn]⟩)
  have hcoe_eq : (a : Ltilde) ^ n * (y : Ltilde) = (x : Ltilde) * (b : Ltilde) ^ n := by
    have hb_coe : (b : Ltilde) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hb0
    have hy_coe : (y : Ltilde) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hy0
    have hdiv : (a : Ltilde) ^ n / (b : Ltilde) ^ n = (x : Ltilde) / (y : Ltilde) := by
      calc (a : Ltilde) ^ n / (b : Ltilde) ^ n
          = ((a : Ltilde) / (b : Ltilde)) ^ n := (div_pow _ _ n).symm
        _ = c_lt ^ n := by rw [hab]
        _ = r_lt := hcn
        _ = (x : Ltilde) / (y : Ltilde) := hxy.symm
    exact (div_eq_div_iff (pow_ne_zero n hb_coe) hy_coe).mp hdiv
  have hring_eq : a ^ n * y = x * b ^ n :=
    NumberField.RingOfIntegers.coe_injective (by
      simpa only [map_mul, map_pow] using hcoe_eq)
  have hideal_eq : Ideal.span ({a} : Set (𝓞 Ltilde)) ^ n * J =
      I * Ideal.span ({b} : Set (𝓞 Ltilde)) ^ n := by
    simpa only [I, J, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton] using
      congrArg (fun z : 𝓞 Ltilde ↦ Ideal.span ({z} : Set (𝓞 Ltilde))) hring_eq
  have ha_id0 : Ideal.span ({a} : Set (𝓞 Ltilde)) ^ n ≠ 0 :=
    pow_ne_zero n (by simpa [Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot] using ha0)
  have hb_id0 : Ideal.span ({b} : Set (𝓞 Ltilde)) ^ n ≠ 0 :=
    pow_ne_zero n (by simpa [Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot] using hb0)
  have hI0' : I ≠ 0 := by simpa [Submodule.zero_eq_bot] using hI0
  have hJ0' : J ≠ 0 := by simpa [Submodule.zero_eq_bot] using hJ0
  have hcount_eq := congrArg (fun M : Ideal (𝓞 Ltilde) ↦
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors M)) hideal_eq
  rw [UniqueFactorizationMonoid.normalizedFactors_mul ha_id0 hJ0',
    UniqueFactorizationMonoid.normalizedFactors_mul hI0' hb_id0,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    Multiset.count_add, Multiset.count_add,
    Multiset.count_nsmul, Multiset.count_nsmul] at hcount_eq
  let ca := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
    (Ideal.span ({a} : Set (𝓞 Ltilde))))
  let cb := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
    (Ideal.span ({b} : Set (𝓞 Ltilde))))
  have hz_nat : (n : ℤ) * (ca : ℤ) + (k₂ : ℤ) = (k₁ : ℤ) + (n : ℤ) * (cb : ℤ) := by
    exact_mod_cast hcount_eq
  have hz_eq : (n : ℤ) * ((ca : ℤ) - (cb : ℤ)) = (k₁ : ℤ) - (k₂ : ℤ) := by
    calc (n : ℤ) * ((ca : ℤ) - (cb : ℤ))
        = (n : ℤ) * (ca : ℤ) - (n : ℤ) * (cb : ℤ) := by ring
      _ = (k₁ : ℤ) - (k₂ : ℤ) := by linarith [hz_nat]
  have hdvd : (n : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := ⟨_, hz_eq.symm⟩
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hk_ne) (Int.natCast_dvd.mp hdvd)

private lemma finite_pow_eq_in_algebraicClosure_of_isAlgebraic {Ltilde : Type*} [Field Ltilde]
    {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hr_alg : IsAlgebraic ℚ (r : ℂ))
    [Algebra (Subfield.closure ({(r : ℂ)} : Set ℂ)) Ltilde]
    [FiniteDimensional (Subfield.closure ({(r : ℂ)} : Set ℂ)) Ltilde]
    (φ : Ltilde →+* ℂ)
    (hφr : φ (algebraMap (Subfield.closure ({(r : ℂ)} : Set ℂ)) Ltilde
      ⟨(r : ℂ), Subfield.subset_closure (Set.mem_singleton _)⟩) = (r : ℂ)) :
    {n : ℕ | 0 < n ∧ ∃ c_lt : Ltilde, c_lt ^ n =
      algebraMap (Subfield.closure ({(r : ℂ)} : Set ℂ)) Ltilde
        ⟨(r : ℂ), Subfield.subset_closure (Set.mem_singleton _)⟩}.Finite := by
  let L : Subfield ℂ := Subfield.closure ({(r : ℂ)} : Set ℂ)
  let rL : L := ⟨(r : ℂ), Subfield.subset_closure (Set.mem_singleton _)⟩
  let r_lt : Ltilde := algebraMap L Ltilde rL
  have hfd_QL : FiniteDimensional ℚ L := by
    have : FiniteDimensional ℚ (ℚ⟮(r : ℂ)⟯ : IntermediateField ℚ ℂ) :=
      IntermediateField.adjoin.finiteDimensional hr_alg.isIntegral
    exact (subfieldClosureEquivAdjoinRat (r : ℂ)).toLinearEquiv.finiteDimensional
  let : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := hfd_QL }
  have : NumberField Ltilde := NumberField.of_module_finite L Ltilde
  have hr_lt0 : r_lt ≠ 0 := by
    intro h0
    have hval : (r : ℂ) = 0 := by
      have hφr' : φ r_lt = (r : ℂ) := hφr
      rw [← hφr', h0, map_zero]
    exact hr_pos.ne' (Complex.ofReal_eq_zero.mp hval)
  by_cases hunit : ∃ u : (𝓞 Ltilde)ˣ, (u : Ltilde) = r_lt
  · obtain ⟨u, hu⟩ := hunit
    exact finite_pow_eq_of_unit_lift φ hr_pos hr_ne hφr u hu
  · exact finite_pow_eq_of_not_unit_lift hr_lt0 hunit

private lemma finite_pow_eq_in_algebraicClosure_of_transcendental {Ltilde : Type*} [Field Ltilde]
    {r : ℝ} (hr_trans : Transcendental ℚ (r : ℂ))
    [Algebra (Subfield.closure ({(r : ℂ)} : Set ℂ)) Ltilde]
    [FiniteDimensional (Subfield.closure ({(r : ℂ)} : Set ℂ)) Ltilde] :
    {n : ℕ | 0 < n ∧ ∃ c_lt : Ltilde, c_lt ^ n =
      algebraMap (Subfield.closure ({(r : ℂ)} : Set ℂ)) Ltilde
        ⟨(r : ℂ), Subfield.subset_closure (Set.mem_singleton _)⟩}.Finite := by
  let L : Subfield ℂ := Subfield.closure ({(r : ℂ)} : Set ℂ)
  let rL : L := ⟨(r : ℂ), Subfield.subset_closure (Set.mem_singleton _)⟩
  let e₀ := RatFunc.algEquivOfTranscendental (r : ℂ) hr_trans
  let e₀_ring : RatFunc ℚ ≃+* ℚ⟮(r : ℂ)⟯ :=
    { toEquiv := EquivLike.toEquiv e₀
      map_mul' := map_mul e₀
      map_add' := map_add e₀ }
  let eL : RatFunc ℚ ≃+* L := e₀_ring.trans (subfieldClosureEquivAdjoinRat (r : ℂ)).toRingEquiv
  have heL_X : eL RatFunc.X = rL := by
    apply Subtype.ext
    change ((e₀ RatFunc.X : ℚ⟮(r : ℂ)⟯) : ℂ) = (r : ℂ)
    exact RatFunc.algEquivOfTranscendental_X (r : ℂ) hr_trans
  refine (Set.finite_Iic (Module.finrank L Ltilde)).subset ?_
  rintro n ⟨hn_pos, c_lt, hcn⟩
  have hirr : Irreducible (Polynomial.X ^ n - Polynomial.C rL) := by
    have hmap : Polynomial.mapEquiv eL
        (Polynomial.X ^ n - Polynomial.C (RatFunc.X : RatFunc ℚ)) =
        Polynomial.X ^ n - Polynomial.C rL := by
      simp [Polynomial.mapEquiv_apply, heL_X]
    rw [← hmap]
    exact (irreducible_X_pow_sub_X_ratFunc hn_pos).map (Polynomial.mapEquiv eL).toMulEquiv
  have hmon : (Polynomial.X ^ n - Polynomial.C rL).Monic :=
    Polynomial.monic_X_pow_sub_C rL hn_pos.ne'
  have hroot : Polynomial.aeval c_lt (Polynomial.X ^ n - Polynomial.C rL) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
    exact hcn
  have hmin : minpoly L c_lt = Polynomial.X ^ n - Polynomial.C rL :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have hc_int : IsIntegral L c_lt := ⟨_, hmon, hroot⟩
  have hdeg : Module.finrank L L⟮c_lt⟯ = n := by
    rw [IntermediateField.adjoin.finrank hc_int, hmin, Polynomial.natDegree_X_pow_sub_C]
  rw [Set.mem_Iic, ← hdeg]
  exact Submodule.finrank_le L⟮c_lt⟯.toSubmodule

/-- For any finitely generated subfield `K : Subfield ℂ` and any positive real `r ≠ 1` with
`(r : ℂ) ∈ K`, only finitely many `n : ℕ` satisfy `∃ c ∈ K, c ^ n = (r : ℂ)`. -/
theorem finite_exists_pow_eq_of_field_fg {K : Subfield ℂ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : (r : ℂ) ∈ K) :
    {n : ℕ | ∃ c ∈ K, c ^ n = (r : ℂ)}.Finite := by
  -- Step 1: Pass to the relative algebraic closure `Ltilde` of `L = ℚ(r)` in `K`, which is finite
  -- over `L` because `K` is essentially of finite type over `ℚ`.
  let L : Subfield ℂ := Subfield.closure ({(r : ℂ)} : Set ℂ)
  have hLK : L ≤ K := Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hrK)
  let : Algebra L K := (Subfield.inclusion hLK).toAlgebra
  have : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext (by simp)
  have : Algebra.EssFiniteType ℚ K := (Field.fg_iff_essFiniteType_rat K).mp inferInstance
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp ℚ L K
  let Ltilde := algebraicClosure L K
  have : FiniteDimensional L Ltilde := TauCeti.finiteDimensional_algebraicClosure
  let rL : L := ⟨(r : ℂ), Subfield.subset_closure (Set.mem_singleton _)⟩
  let r_lt : Ltilde := algebraMap L Ltilde rL
  have hfin_lt : {n : ℕ | 0 < n ∧ ∃ c_lt : Ltilde, c_lt ^ n = r_lt}.Finite := by
    by_cases hr_alg : IsAlgebraic ℚ (r : ℂ)
    · exact finite_pow_eq_in_algebraicClosure_of_isAlgebraic hr_pos hr_ne hr_alg
        (K.subtype.comp Ltilde.val.toRingHom) rfl
    · exact finite_pow_eq_in_algebraicClosure_of_transcendental hr_alg
  -- Step 2: Every `c ∈ K` with `c ^ n = r` has `n > 0` and lies in `Ltilde`.
  refine hfin_lt.subset ?_
  rintro n ⟨c, hcK, hcn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [pow_zero] at hcn
    exact absurd (Complex.ofReal_inj.mp hcn.symm) hr_ne
  have hc_alg : IsAlgebraic L (⟨c, hcK⟩ : K) := by
    refine ⟨Polynomial.X ^ n - Polynomial.C rL,
      (Polynomial.monic_X_pow_sub_C rL hn_pos.ne').ne_zero, ?_⟩
    apply Subtype.ext
    have hval : ((Polynomial.aeval (⟨c, hcK⟩ : K) (Polynomial.X ^ n - Polynomial.C rL) : K) : ℂ) =
        c ^ n - (r : ℂ) := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    rw [hval, ZeroMemClass.coe_zero]
    exact sub_eq_zero.mpr hcn
  refine ⟨hn_pos, ⟨⟨c, hcK⟩, mem_algebraicClosure_iff.mpr hc_alg⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hcn

/-- For any finitely generated subfield `K : Subfield ℂ` and any positive real `r ≠ 1` with
`(r : ℂ) ∈ K`, only finitely many `n : ℕ` satisfy `((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) ∈ K`. -/
theorem finite_root_mem_of_field_fg {K : Subfield ℂ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : (r : ℂ) ∈ K) :
    {n : ℕ | ((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) ∈ K}.Finite := by
  refine ((finite_exists_pow_eq_of_field_fg hr_pos hr_ne hrK).insert 0).subset ?_
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0
      ⟨((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ), hn, ofReal_rpow_inv_pow hr_pos hn_pos.ne'⟩

/-- For any finitely generated subfield `K : Subfield ℂ`, any positive real `r ≠ 1` with
`(r : ℂ) ∈ K`, and any `t : ℕ`, only finitely many `n : ℕ` satisfy
`Module.finrank K K⟮((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)⟯ = t`. -/
theorem finite_root_finrank_eq_of_field_fg {K : Subfield ℂ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : (r : ℂ) ∈ K) (t : ℕ) :
    {n : ℕ | Module.finrank K K⟮((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)⟯ = t}.Finite := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · refine Set.finite_empty.subset ?_
    intro n hn
    change Module.finrank K K⟮((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)⟯ = 0 at hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h1 : ((r ^ (((0 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) = 1 := by simp
      have hfd : FiniteDimensional K K⟮((r ^ (((0 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ)⟯ :=
        h1 ▸ IntermediateField.adjoin.finiteDimensional isIntegral_one
      exact (Module.finrank_pos (R := K) (M := K⟮((r ^ (((0 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ)⟯)).ne' hn
    · have hint : IsIntegral K ((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) :=
        ⟨Polynomial.X ^ n - Polynomial.C ⟨(r : ℂ), hrK⟩,
          Polynomial.monic_X_pow_sub_C _ hn_pos.ne', by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
          exact ofReal_rpow_inv_pow hr_pos hn_pos.ne'⟩
      have hfd : FiniteDimensional K K⟮((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)⟯ :=
        IntermediateField.adjoin.finiteDimensional hint
      exact (Module.finrank_pos (R := K) (M := K⟮((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)⟯)).ne' hn
  · have hr_t_pos : 0 < r ^ t := pow_pos hr_pos t
    have hr_t_ne : r ^ t ≠ 1 := fun h ↦
      hr_ne ((pow_left_inj₀ hr_pos.le zero_le_one ht_pos.ne').mp (h.trans (one_pow t).symm))
    have hr_t_K : ((r ^ t : ℝ) : ℂ) ∈ K := by
      rw [Complex.ofReal_pow]
      exact K.pow_mem hrK t
    refine ((finite_exists_pow_eq_of_field_fg hr_t_pos hr_t_ne hr_t_K).insert 0).subset ?_
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact Set.mem_insert 0 _
    · have hpow : (((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)) ^ n ∈ K := by
        rw [ofReal_rpow_inv_pow hr_pos hn_pos.ne']
        exact hrK
      obtain ⟨c, hcK, hcn⟩ := exists_pow_eq_pow_of_finrank_adjoin_eq hn_pos hpow hn
      refine Set.mem_insert_of_mem 0 ⟨c, hcK, ?_⟩
      rw [hcn, ofReal_rpow_inv_pow hr_pos hn_pos.ne', Complex.ofReal_pow]

/-- For any finitely generated subfield `K : Subfield ℂ`, any positive real `r ≠ 1` with
`(r : ℂ) ∈ K`, and any `t : ℕ`, only finitely many rational numbers `q ∈ (0, 1)` satisfy
`Module.finrank K K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ ≤ t`. -/
theorem finite_rpow_rat_finrank_le_of_field_fg {K : Subfield ℂ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : (r : ℂ) ∈ K) (t : ℕ) :
    {q : ℚ | 0 < q ∧ q < 1 ∧ Module.finrank K K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ ≤ t}.Finite := by
  -- Step 1: Bound the set `D` of admissible denominators `b` via root finrank finiteness.
  let D : Set ℕ := {n : ℕ | Module.finrank K K⟮((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)⟯ ≤ t}
  have hD : D.Finite := by
    have hEq : D = ⋃ k ∈ Finset.range (t + 1),
        {n : ℕ | Module.finrank K K⟮((r ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)⟯ = k} := by
      ext n
      simp [D]
    rw [hEq]
    exact (Finset.finite_toSet _).biUnion fun k _ ↦
      finite_root_finrank_eq_of_field_fg hr_pos hr_ne hrK k
  have hcov : (⋃ b ∈ D, (fun a : ℕ ↦ (a : ℚ) / (b : ℚ)) '' (Finset.range b : Set ℕ)).Finite :=
    hD.biUnion fun b _ ↦ (Finset.range b).finite_toSet.image _
  -- Step 2: For `q = a / b` in `(0, 1)`, Bézout's identity places `r^(1/b)` inside `K(r^q)`.
  refine hcov.subset ?_
  rintro q ⟨hq0, hq1, hqdeg⟩
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
  have ha_eq : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hden_pos : 0 < q.den := q.pos
  have ha_lt_b : q.num.natAbs < q.den := by
    have hnum_lt : q.num < (q.den : ℤ) := by
      have hdiv : (q.num : ℚ) / (q.den : ℚ) < 1 := by simpa [Rat.num_div_den] using hq1
      have hden_qpos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hden_pos
      exact_mod_cast (div_lt_one hden_qpos).mp hdiv
    omega
  have hq_rat : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    conv_rhs => rw [← Int.cast_natCast, ha_eq]
    exact (Rat.num_div_den q).symm
  have hq_real : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    conv_lhs => rw [hq_rat]
    push_cast
    rfl
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  let u : ℤ := Nat.gcdA q.num.natAbs q.den
  let v : ℤ := Nat.gcdB q.num.natAbs q.den
  have hbezout : u * (q.num.natAbs : ℤ) + v * (q.den : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab q.num.natAbs q.den
    rw [q.reduced, Nat.cast_one] at h
    linarith
  have hrat_eq : (u : ℝ) * (q : ℝ) + (v : ℝ) = ((q.den : ℝ)⁻¹) := by
    have hbez_r : (u : ℝ) * (q.num.natAbs : ℝ) + (v : ℝ) * (q.den : ℝ) = 1 := by
      have h' := congrArg ((↑) : ℤ → ℝ) hbezout
      simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using h'
    rw [hq_real]
    field_simp [hden_ne]
    linarith
  have hrpow_eq : ((r ^ ((q.den : ℝ)⁻¹) : ℝ) : ℂ) =
      (((r ^ (q : ℝ) : ℝ) : ℂ) ^ u) * ((r : ℂ) ^ v) := by
    have hrpow_r : r ^ ((q.den : ℝ)⁻¹) = (r ^ (q : ℝ)) ^ u * r ^ v := by
      calc r ^ ((q.den : ℝ)⁻¹)
          = r ^ ((q : ℝ) * (u : ℝ) + (v : ℝ)) := by rw [← hrat_eq, mul_comm]
        _ = r ^ ((q : ℝ) * (u : ℝ)) * r ^ (v : ℝ) := Real.rpow_add hr_pos _ _
        _ = (r ^ (q : ℝ)) ^ (u : ℝ) * r ^ (v : ℝ) := by rw [Real.rpow_mul hr_pos.le]
        _ = (r ^ (q : ℝ)) ^ u * r ^ v := by rw [Real.rpow_intCast, Real.rpow_intCast]
    rw [hrpow_r, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_zpow]
  have hmem_adjoin : ((r ^ ((q.den : ℝ)⁻¹) : ℝ) : ℂ) ∈ K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ := by
    rw [hrpow_eq]
    refine mul_mem (zpow_mem (IntermediateField.mem_adjoin_simple_self K _) u) ?_
    exact zpow_mem (IntermediateField.algebraMap_mem _ (⟨(r : ℂ), hrK⟩ : K)) v
  have hle : K⟮((r ^ ((q.den : ℝ)⁻¹) : ℝ) : ℂ)⟯ ≤ K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem_adjoin)
  have hq_pow : (((r ^ (q : ℝ) : ℝ) : ℂ)) ^ q.den = (r : ℂ) ^ q.num.natAbs := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    have hmul : (q : ℝ) * (q.den : ℝ) = (q.num.natAbs : ℝ) := by
      rw [hq_real, div_mul_cancel₀ _ hden_ne]
    rw [hmul, Real.rpow_natCast, Complex.ofReal_pow]
  have hq_int : IsIntegral K ((r ^ (q : ℝ) : ℝ) : ℂ) := by
    refine ⟨Polynomial.X ^ q.den - Polynomial.C ((⟨(r : ℂ), hrK⟩ : K) ^ q.num.natAbs),
      Polynomial.monic_X_pow_sub_C _ hden_pos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero, map_pow]
    exact hq_pow
  have hfd_q : FiniteDimensional K K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ :=
    IntermediateField.adjoin.finiteDimensional hq_int
  have hfinrank_le : Module.finrank K K⟮((r ^ ((q.den : ℝ)⁻¹) : ℝ) : ℂ)⟯ ≤
      Module.finrank K K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hle).toLinearMap)
      (IntermediateField.inclusion hle).injective
  have hden_mem : q.den ∈ D := hfinrank_le.trans hqdeg
  refine Set.mem_iUnion₂.mpr ⟨q.den, hden_mem, q.num.natAbs,
    Finset.mem_coe.mpr (Finset.mem_range.mpr ha_lt_b), ?_⟩
  exact hq_rat.symm

/-- Extension of `Complex.finite_rpow_rat_finrank_le_of_field_fg` to an essentially finite-type
field extension `K / F` embedded in `ℂ` with `Field.FG F` and `(r : ℂ)` in the image of `F`. -/
theorem finite_rpow_rat_finrank_le_of_essFiniteType {F K : Type*} [Field F] [Field K]
    [Field.FG F] [Algebra F K] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower F K ℂ]
    [Algebra.EssFiniteType F K] {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1)
    (hrF : ∃ x : F, algebraMap F ℂ x = (r : ℂ)) (t : ℕ) :
    {q : ℚ | 0 < q ∧ q < 1 ∧ Module.finrank K K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ ≤ t}.Finite := by
  have hFG_K : Field.FG K := Field.fg_of_essFiniteType_of_fg F K
  let K₀ : Subfield ℂ := (algebraMap K ℂ).fieldRange
  let e : K ≃+* K₀ := (algebraMap K ℂ).rangeRestrictFieldEquiv
  have : Field.FG K₀ := field_fg_of_ringEquiv e hFG_K
  have hrK₀ : (r : ℂ) ∈ K₀ := by
    obtain ⟨x, hx⟩ := hrF
    exact ⟨algebraMap F K x, by rw [← IsScalarTower.algebraMap_apply F K ℂ, hx]⟩
  have hfin := finite_rpow_rat_finrank_le_of_field_fg hr_pos hr_ne hrK₀ t
  refine hfin.subset ?_
  rintro q ⟨hq0, hq1, hqdeg⟩
  refine ⟨hq0, hq1, ?_⟩
  have hfr := finrank_adjoin_simple_eq_of_ringEquiv e (RingHom.id ℂ)
    (fun _ ↦ rfl) ((r ^ (q : ℝ) : ℝ) : ℂ)
  rw [RingHom.id_apply] at hfr
  rw [← hfr]
  exact hqdeg

end Complex

/-! ### 3. Real radical finiteness and concrete examples -/

namespace Real

private lemma field_fg_map_ofReal (K : Subfield ℝ) [Field.FG K] :
    Field.FG (K.map (algebraMap ℝ ℂ)) :=
  field_fg_of_ringEquiv (subfieldMapRingEquiv K (algebraMap ℝ ℂ)) inferInstance

private lemma finrank_adjoin_ofReal (K : Subfield ℝ) (α : ℝ) :
    Module.finrank K K⟮α⟯ =
      Module.finrank (K.map (algebraMap ℝ ℂ)) (K.map (algebraMap ℝ ℂ))⟮(α : ℂ)⟯ :=
  finrank_adjoin_simple_eq_of_ringEquiv
    (subfieldMapRingEquiv K (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ) (fun _ ↦ rfl) α

/-- For any finitely generated subfield `K : Subfield ℝ` and any positive real `r ≠ 1` with
`r ∈ K`, only finitely many `n : ℕ` satisfy `r ^ ((n : ℝ)⁻¹) ∈ K`. -/
theorem finite_root_mem_of_field_fg {K : Subfield ℝ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : r ∈ K) :
    {n : ℕ | r ^ ((n : ℝ)⁻¹) ∈ K}.Finite := by
  have : Field.FG (K.map (algebraMap ℝ ℂ)) := field_fg_map_ofReal K
  have hrKC : (r : ℂ) ∈ K.map (algebraMap ℝ ℂ) := Subfield.mem_map.mpr ⟨r, hrK, rfl⟩
  refine (Complex.finite_root_mem_of_field_fg hr_pos hr_ne hrKC).subset ?_
  intro n hn
  exact Subfield.mem_map.mpr ⟨r ^ ((n : ℝ)⁻¹), hn, rfl⟩

/-- For any finitely generated subfield `K : Subfield ℝ`, any positive real `r ≠ 1` with `r ∈ K`,
and any `t : ℕ`, only finitely many `n : ℕ` satisfy
`Module.finrank K K⟮r ^ ((n : ℝ)⁻¹)⟯ = t`. -/
theorem finite_root_finrank_eq_of_field_fg {K : Subfield ℝ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : r ∈ K) (t : ℕ) :
    {n : ℕ | Module.finrank K K⟮r ^ ((n : ℝ)⁻¹)⟯ = t}.Finite := by
  have : Field.FG (K.map (algebraMap ℝ ℂ)) := field_fg_map_ofReal K
  have hrKC : (r : ℂ) ∈ K.map (algebraMap ℝ ℂ) := Subfield.mem_map.mpr ⟨r, hrK, rfl⟩
  refine (Complex.finite_root_finrank_eq_of_field_fg hr_pos hr_ne hrKC t).subset ?_
  intro n hn
  exact (finrank_adjoin_ofReal K (r ^ ((n : ℝ)⁻¹))).symm.trans hn

/-- For any finitely generated subfield `K : Subfield ℝ`, any positive real `r ≠ 1` with `r ∈ K`,
and any `t : ℕ`, only finitely many rational numbers `q ∈ (0, 1)` satisfy
`Module.finrank K K⟮r ^ (q : ℝ)⟯ ≤ t`. -/
theorem finite_rpow_rat_finrank_le_of_field_fg {K : Subfield ℝ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : r ∈ K) (t : ℕ) :
    {q : ℚ | 0 < q ∧ q < 1 ∧ Module.finrank K K⟮r ^ (q : ℝ)⟯ ≤ t}.Finite := by
  have : Field.FG (K.map (algebraMap ℝ ℂ)) := field_fg_map_ofReal K
  have hrKC : (r : ℂ) ∈ K.map (algebraMap ℝ ℂ) := Subfield.mem_map.mpr ⟨r, hrK, rfl⟩
  refine (Complex.finite_rpow_rat_finrank_le_of_field_fg hr_pos hr_ne hrKC t).subset ?_
  rintro q ⟨hq0, hq1, hqdeg⟩
  exact ⟨hq0, hq1, (finrank_adjoin_ofReal K (r ^ (q : ℝ))).symm.trans_le hqdeg⟩

/-- Extension of `Real.finite_rpow_rat_finrank_le_of_field_fg` to an essentially finite-type
field extension `K / F` embedded in `ℝ` with `Field.FG F` and `r` in the image of `F`. -/
theorem finite_rpow_rat_finrank_le_of_essFiniteType {F K : Type*} [Field F] [Field K]
    [Field.FG F] [Algebra F K] [Algebra K ℝ] [Algebra F ℝ] [IsScalarTower F K ℝ]
    [Algebra.EssFiniteType F K] {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1)
    (hrF : ∃ x : F, algebraMap F ℝ x = r) (t : ℕ) :
    {q : ℚ | 0 < q ∧ q < 1 ∧ Module.finrank K K⟮r ^ (q : ℝ)⟯ ≤ t}.Finite := by
  have hFG_K : Field.FG K := Field.fg_of_essFiniteType_of_fg F K
  let K₀ : Subfield ℝ := (algebraMap K ℝ).fieldRange
  let e : K ≃+* K₀ := (algebraMap K ℝ).rangeRestrictFieldEquiv
  have : Field.FG K₀ := field_fg_of_ringEquiv e hFG_K
  have hrK₀ : r ∈ K₀ := by
    obtain ⟨x, hx⟩ := hrF
    exact ⟨algebraMap F K x, by rw [← IsScalarTower.algebraMap_apply F K ℝ, hx]⟩
  have hfin := finite_rpow_rat_finrank_le_of_field_fg hr_pos hr_ne hrK₀ t
  refine hfin.subset ?_
  rintro q ⟨hq0, hq1, hqdeg⟩
  refine ⟨hq0, hq1, ?_⟩
  have hfr := finrank_adjoin_simple_eq_of_ringEquiv e (RingHom.id ℝ)
    (fun _ ↦ rfl) (r ^ (q : ℝ))
  rw [RingHom.id_apply] at hfr
  rw [← hfr]
  exact hqdeg

/-- Example on `ℚ(√2)`: only finitely many `n : ℕ` satisfy
`(2 : ℝ) ^ ((n : ℝ)⁻¹) ∈ Subfield.closure ({Real.sqrt 2} : Set ℝ)`. -/
theorem finite_root_mem_closure_sqrt_two :
    {n : ℕ | (2 : ℝ) ^ ((n : ℝ)⁻¹) ∈ Subfield.closure ({Real.sqrt 2} : Set ℝ)}.Finite := by
  have : Field.FG (Subfield.closure ({Real.sqrt 2} : Set ℝ)) := Field.fg_closure_sqrt_two_real
  have h2 : (2 : ℝ) ∈ Subfield.closure ({Real.sqrt 2} : Set ℝ) := by
    have hmem : (Real.sqrt 2) ^ 2 ∈ Subfield.closure ({Real.sqrt 2} : Set ℝ) :=
      Subfield.pow_mem (Subfield.closure ({Real.sqrt 2} : Set ℝ))
        (Subfield.subset_closure (Set.mem_singleton _)) 2
    rwa [Real.sq_sqrt (by norm_num)] at hmem
  exact finite_root_mem_of_field_fg (by norm_num) (by norm_num) h2

/-- Membership example on `ℚ(√2)`: `(2 : ℝ) ^ ((2 : ℝ)⁻¹) = √2` belongs to
`Subfield.closure ({Real.sqrt 2} : Set ℝ)`. -/
theorem two_rpow_half_mem_closure_sqrt_two :
    (2 : ℝ) ^ ((2 : ℝ)⁻¹) ∈ Subfield.closure ({Real.sqrt 2} : Set ℝ) := by
  rw [← one_div, ← Real.sqrt_eq_rpow]
  exact Subfield.subset_closure (Set.mem_singleton (Real.sqrt 2))

/-- Non-membership example on `ℚ(√2)`: `(2 : ℝ) ^ ((3 : ℝ)⁻¹)` does not belong to
`Subfield.closure ({Real.sqrt 2} : Set ℝ)` since `[ℚ(2^(1/3)) : ℚ] = 3` while `[ℚ(√2) : ℚ] ≤ 2`.
-/
theorem two_rpow_third_notMem_closure_sqrt_two :
    (2 : ℝ) ^ ((3 : ℝ)⁻¹) ∉ Subfield.closure ({Real.sqrt 2} : Set ℝ) := by
  intro hmem
  -- Step 1: Membership in `ℚ(√2)` implies `[ℚ(2^(1/3)) : ℚ] ≤ [ℚ(√2) : ℚ] ≤ 2`.
  let α : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)
  have hmem_if : α ∈ (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) :=
    (mem_subfield_closure_iff_mem_adjoin_rat (Real.sqrt 2) α).mp hmem
  have hle : (ℚ⟮α⟯ : IntermediateField ℚ ℝ) ≤ ℚ⟮Real.sqrt 2⟯ :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem_if)
  have hsqrt_root : Polynomial.aeval (Real.sqrt 2)
      (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [Real.sq_sqrt (by norm_num), sub_self]
  have hsqrt_int : IsIntegral ℚ (Real.sqrt 2) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ), Polynomial.monic_X_pow_sub_C _ (by decide),
      hsqrt_root⟩
  have hfd_sqrt : FiniteDimensional ℚ ℚ⟮Real.sqrt 2⟯ :=
    IntermediateField.adjoin.finiteDimensional hsqrt_int
  have hfin_sqrt_le : Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hsqrt_int]
    have hdvd := minpoly.dvd ℚ (Real.sqrt 2) hsqrt_root
    have hnd := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide)).ne_zero
    simpa using hnd
  have hfin_le : Module.finrank ℚ ℚ⟮α⟯ ≤ 2 :=
    (LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hle).toLinearMap)
      (IntermediateField.inclusion hle).injective).trans hfin_sqrt_le
  -- Step 2: `X^3 - 2` has no rational root and is irreducible, forcing `[ℚ(2^(1/3)) : ℚ] = 3`.
  have hα3 : α ^ 3 = 2 := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  let p : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C (2 : ℚ)
  have hp_mon : p.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hp_deg : p.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C _
  have hp_root : Polynomial.aeval α p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [hα3, sub_self]
  have hp_irr : Irreducible p := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun q hq ↦ ?_
    · rw [hp_deg]
      decide
    · have hq3 : (q : ℝ) ^ 3 = ((2 : ℤ) : ℝ) := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hq
        exact_mod_cast hq
      have hnot_int : ¬ ∃ y : ℤ, (q : ℝ) = y := by
        rintro ⟨y, hy⟩
        have hy3 : y ^ 3 = 2 := by
          have hyr : (y : ℝ) ^ 3 = ((2 : ℤ) : ℝ) := by rw [← hy, hq3]
          exact_mod_cast hyr
        rcases le_or_gt y 0 with hy0 | hy1
        · have hy3_le : y ^ 3 ≤ 0 := by
            calc y ^ 3 = y * y ^ 2 := by ring
              _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy0 (sq_nonneg y)
          omega
        · rcases eq_or_ne y 1 with rfl | hy_ne1
          · norm_num at hy3
          · have hy2 : 2 ≤ y := by omega
            have hy_sq : 4 ≤ y ^ 2 := by nlinarith
            have hy_cube : 8 ≤ y ^ 3 := by nlinarith
            omega
      have hirr : Irrational (q : ℝ) :=
        irrational_nrt_of_notint_nrt 3 2 hq3 hnot_int (by decide)
      exact (Rat.not_irrational q) hirr
  have hmin_α : minpoly ℚ α = p := (minpoly.eq_of_irreducible_of_monic hp_irr hp_root hp_mon).symm
  have hα_int : IsIntegral ℚ α := ⟨p, hp_mon, hp_root⟩
  have hfin_α : Module.finrank ℚ ℚ⟮α⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hα_int, hmin_α, hp_deg]
  omega

/-- Sharpness example for `r ≠ 1`: for `r = 1`, `(1 : ℝ) ^ ((n : ℝ)⁻¹) ∈ (⊥ : Subfield ℝ)` for
every `n : ℕ`. -/
theorem infinite_root_mem_one :
    Set.Infinite {n : ℕ | (1 : ℝ) ^ ((n : ℝ)⁻¹) ∈ (⊥ : Subfield ℝ)} := by
  have huniv : {n : ℕ | (1 : ℝ) ^ ((n : ℝ)⁻¹) ∈ (⊥ : Subfield ℝ)} = Set.univ := by
    ext n
    simp
  rw [huniv]
  exact Set.infinite_univ

/-- Sharpness example for `Field.FG K`: for the non-finitely-generated field `(⊤ : Subfield ℝ)`,
`(2 : ℝ) ^ ((n : ℝ)⁻¹) ∈ (⊤ : Subfield ℝ)` for every `n : ℕ`. -/
theorem infinite_root_mem_top_subfield :
    Set.Infinite {n : ℕ | (2 : ℝ) ^ ((n : ℝ)⁻¹) ∈ (⊤ : Subfield ℝ)} := by
  have huniv : {n : ℕ | (2 : ℝ) ^ ((n : ℝ)⁻¹) ∈ (⊤ : Subfield ℝ)} = Set.univ := by
    ext n
    simp
  rw [huniv]
  exact Set.infinite_univ

end Real
