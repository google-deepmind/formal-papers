/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
public import PaperLib.Geometry.HyperplaneArrangement.Freeness
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.PowerSeries.Basic
/-!
# Terao's Factorization Theorem for Free Hyperplane Arrangements
Proves Terao's Factorization Theorem (Orlik–Terao Theorem 4.137) via the Solomon–Terao graded
chain complex of logarithmic `p`-forms and Hilbert-series divisibility in `ℤ[X]`, together with
the affine-cone factorization corollary and concrete positive/negative witnesses.

## Main declarations
* **Terao's Factorization Theorem**: `IsFreeCoord.charPolyCentral_eq`,
  `IsFreeCentral.charPolyCentral_eq`.
* **Affine-cone corollary**: `IsFreeCentral.charPolyAffine_eq_of_cone`,
  `IsFreeCentral.charPolyAffine_eq_of_coneCoord`.
* **Witnesses**: `charPolyCentral_eq_of_exponents_coordPlanesCentral`,
  `not_isFreeCentral_of_charPolyCentral_eq_irred`,
  `exists_four_planes_charPolyCentral_eq_irred`.
-/
public section
namespace HyperplaneArrangement
open scoped LinearAlgebra.Projectivization
open Finset
open Module (Dual finrank)
open MvPolynomial (C X pderiv homogeneousComponent IsHomogeneous)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep finrank_quotient_hyperplane)
private abbrev Poly (K : Type*) [Field K] (ℓ : ℕ) := MvPolynomial (Fin ℓ) K
private abbrev HomPoly (K : Type*) [Field K] (ℓ k : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin ℓ) K k
private abbrev Arr (K : Type*) [Field K] (ℓ : ℕ) := Finset (ℙ K (Dual K (Fin ℓ → K)))
private abbrev Der (K : Type*) [Field K] (ℓ : ℕ) := Derivation K (Poly K ℓ) (Poly K ℓ)
private abbrev RegForm (K : Type*) [Field K] (ℓ p : ℕ) :=
  AlternatingMap (Poly K ℓ) (Fin ℓ → Poly K ℓ) (Poly K ℓ) (Fin p)
private abbrev SubsetIdx (ℓ p : ℕ) := {s : Finset (Fin ℓ) // s.card = p}
private def ordIso {ℓ p : ℕ} (I : SubsetIdx ℓ p) := I.val.orderIsoOfFin I.property
/-! ### 1. Alternating forms, exact sequences, and Hilbert-series algebra -/
section Helpers
variable {K : Type*} [Field K] {ℓ p : ℕ}
private lemma regForm_sum_apply {ι : Type*} (s : Finset ι) (f : ι → RegForm K ℓ p) (v) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  s.cons_induction (by simp) fun _ _ _ ih ↦ by rw [sum_cons, sum_cons, add_apply, ih]
private noncomputable def stdTuple (I : SubsetIdx ℓ p) : Fin p → Fin ℓ → Poly K ℓ :=
  fun r ↦ Pi.single (ordIso I r).val 1
private noncomputable def basisForm (I : SubsetIdx ℓ p) : RegForm K ℓ p :=
  Matrix.detRowAlternating.compLinearMap
    { toFun := fun u r ↦ u (ordIso I r).val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma basisForm_stdTuple_self (I : SubsetIdx ℓ p) : basisForm (K := K) I (stdTuple I) = 1 :=
  (congrArg Matrix.det (Matrix.ext fun r s ↦ by
    by_cases h : r = s <;> simp [Matrix.one_apply, stdTuple, h, Ne.symm])).trans Matrix.det_one
private lemma basisForm_stdTuple_ne {I J : SubsetIdx ℓ p} (h : J ≠ I) :
    basisForm (K := K) I (stdTuple J) = 0 := by
  obtain ⟨j₀, hj₀J, hj₀I⟩ : ∃ j₀ ∈ J.val, j₀ ∉ I.val := by_contra fun hall ↦ by
    push Not at hall
    exact h (Subtype.ext (eq_of_subset_of_card_le hall (by rw [I.property, J.property])))
  let r₀ := (ordIso J).symm ⟨j₀, hj₀J⟩
  have hJr : (ordIso J r₀).val = j₀ := congrArg Subtype.val ((ordIso J).apply_symm_apply ⟨j₀, hj₀J⟩)
  refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun s ↦ Pi.single_eq_of_ne (fun heq ↦ ?_) _
  exact hj₀I (hJr ▸ heq ▸ (ordIso I s).property)
private lemma regForm_eq_of_eval_saitoCols {θ : Fin ℓ → Der K ℓ} (hdet : (saitoMatrix θ).det ≠ 0)
    {η₁ η₂ : RegForm K ℓ p} (heq : ∀ I : SubsetIdx ℓ p, η₁ (fun r i ↦ θ (ordIso I r).val (X i)) =
      η₂ (fun r i ↦ θ (ordIso I r).val (X i))) : η₁ = η₂ := by
  have hall (f : Fin p → Fin ℓ) : η₁ (fun r i ↦ θ (f r) (X i)) = η₂ (fun r i ↦ θ (f r) (X i)) := by
    by_cases hinj : Function.Injective f
    · let J := univ.image f; have hJ : J.card = p := by rw [card_image_of_injective _ hinj]; simp
      let eJ := J.orderIsoOfFin hJ
      let g : Fin p → Fin p := fun r ↦ eJ.symm ⟨f r, mem_image_of_mem f (mem_univ r)⟩
      have hg : Function.Bijective g := ⟨fun _ _ h ↦ hinj (congrArg Subtype.val (eJ.symm.injective
        h)), fun s ↦ let ⟨r, _, hr⟩ := mem_image.mp (eJ s).property
          ⟨r, eJ.injective (Subtype.ext (by simpa [g] using hr))⟩⟩
      let σ := (Equiv.ofBijective g hg).symm
      have hc : (fun r i ↦ θ (f r) (X i)) ∘ σ = fun r i ↦ θ (eJ r).val (X i) := funext fun r ↦
        funext fun i ↦ congrArg (fun k ↦ θ k (X i)) (by
          simpa [g] using congrArg (fun k ↦ (eJ k).val) (Equiv.ofBijective_apply_symm_apply g hg r))
      have hs := ((hc ▸ η₁.map_perm (fun r i ↦ θ (f r) (X i)) σ).symm.trans (heq ⟨J, hJ⟩)).trans
        (hc ▸ η₂.map_perm (fun r i ↦ θ (f r) (X i)) σ)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] at hs <;>
        [simpa using hs; simpa using congrArg Neg.neg hs]
    · unfold Function.Injective at hinj; push Not at hinj; obtain ⟨r, s, hrs, hne⟩ := hinj
      rw [η₁.map_eq_zero_of_eq _ (funext fun _ ↦ by rw [hrs]) hne,
        η₂.map_eq_zero_of_eq _ (funext fun _ ↦ by rw [hrs]) hne]
  refine AlternatingMap.ext fun v ↦ mul_left_cancel₀ (pow_ne_zero p hdet) ?_
  let M := saitoMatrix θ
  have hcol (r : Fin p) : M.det • v r = ∑ j, (M.adjugate.mulVec (v r) j) • fun i ↦ θ j (X i) := by
    have hm := congrArg (fun A ↦ A.mulVec (v r)) (Matrix.mul_adjugate M)
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hm
    funext i; rw [← hm, Matrix.mulVec, dotProduct, Finset.sum_apply]
    exact sum_congr rfl fun _ _ ↦ by
      simp [M, saitoMatrix_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hev (η : RegForm K ℓ p) : M.det ^ p * η v = ∑ f : Fin p → Fin ℓ,
      (∏ r, M.adjugate.mulVec (v r) (f r)) * η (fun r i ↦ θ (f r) (X i)) := by
    rw [show M.det ^ p * η v = η (fun r ↦ M.det • v r) by simpa [prod_const, smul_eq_mul]
      using (η.toMultilinearMap.map_smul_univ (fun _ : Fin p ↦ M.det) v).symm]
    conv_lhs => arg 2; ext r; rw [hcol r]
    rw [show η (fun r ↦ ∑ j, _) = η.toMultilinearMap (fun r ↦ ∑ j, _) from rfl,
      MultilinearMap.map_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [MultilinearMap.map_smul_univ, smul_eq_mul]; rfl
  rw [hev η₁, hev η₂]; exact sum_congr rfl fun f _ ↦ by rw [hall f]
private lemma regForm_ext_stdTuple {η₁ η₂ : RegForm K ℓ p}
    (h : ∀ I : SubsetIdx ℓ p, η₁ (stdTuple I) = η₂ (stdTuple I)) : η₁ = η₂ := by
  have h1 : saitoMatrix (fun j : Fin ℓ ↦ pderiv (R := K) j) = 1 := Matrix.ext fun _ _ ↦ by
    simp [saitoMatrix_apply, MvPolynomial.pderiv_X, Matrix.one_apply, Pi.single_apply]
  refine regForm_eq_of_eval_saitoCols (θ := fun j ↦ pderiv j) (by simp [h1]) fun I ↦ ?_
  rw [show (fun r i ↦ pderiv (R := K) (ordIso I r).val (X i)) = stdTuple I from funext fun _ ↦
    funext fun _ ↦ by simp [stdTuple, MvPolynomial.pderiv_X, Pi.single_apply]]; exact h I
private lemma sum_basisForm_stdTuple (f : SubsetIdx ℓ p → Poly K ℓ) (J : SubsetIdx ℓ p) :
    (∑ I : SubsetIdx ℓ p, f I • basisForm I) (stdTuple J) = f J := by
  rw [regForm_sum_apply]; change (∑ I : SubsetIdx ℓ p, f I * basisForm I (stdTuple J)) = f J
  rw [sum_eq_single J (fun I _ hIJ ↦ by rw [basisForm_stdTuple_ne hIJ.symm, mul_zero])
    (fun h ↦ (h (mem_univ J)).elim), basisForm_stdTuple_self, mul_one]
private noncomputable def regFormEquivFun :
    RegForm K ℓ p ≃ₗ[Poly K ℓ] (SubsetIdx ℓ p → Poly K ℓ) where
  toFun η I := η (stdTuple I); invFun f := ∑ I : SubsetIdx ℓ p, f I • basisForm I
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv η := regForm_ext_stdTuple fun J ↦ sum_basisForm_stdTuple (fun I ↦ η (stdTuple I)) J
  right_inv f := funext (sum_basisForm_stdTuple f)
private noncomputable def homogComponentForm (k : ℕ) : RegForm K ℓ p →ₗ[K] RegForm K ℓ p where
  toFun η := ∑ I : SubsetIdx ℓ p, homogeneousComponent k (η (stdTuple I)) • basisForm I
  map_add' _ _ := regForm_ext_stdTuple fun _ ↦ by
    simp only [add_apply, sum_basisForm_stdTuple, map_add]
  map_smul' c _ := regForm_ext_stdTuple fun I ↦ by
    have hsm (ξ : RegForm K ℓ p) : (c • ξ) (stdTuple I) = c • ξ (stdTuple I) := by
      simp [MvPolynomial.smul_eq_C_mul]
    rw [RingHom.id_apply, hsm, sum_basisForm_stdTuple, hsm, map_smul, sum_basisForm_stdTuple]
private lemma homogComponentForm_stdTuple (k : ℕ) (η : RegForm K ℓ p) (I : SubsetIdx ℓ p) :
    homogComponentForm k η (stdTuple I) = homogeneousComponent k (η (stdTuple I)) :=
  sum_basisForm_stdTuple _ I
private def IsHomogForm (k : ℕ) (η : RegForm K ℓ p) : Prop :=
  ∀ I : SubsetIdx ℓ p, (η (stdTuple I)).IsHomogeneous k
private lemma isHomogForm_homogComponentForm (k : ℕ) (η : RegForm K ℓ p) :
    IsHomogForm k (homogComponentForm k η) := fun I ↦
  (homogComponentForm_stdTuple k η I).symm ▸ MvPolynomial.homogeneousComponent_isHomogeneous k _
private lemma homogComponentForm_of_isHomogForm {k : ℕ} {η : RegForm K ℓ p}
    (hη : IsHomogForm k η) : homogComponentForm k η = η := regForm_ext_stdTuple fun I ↦ by
  rw [homogComponentForm_stdTuple, MvPolynomial.homogeneousComponent_of_mem (hη I), ite_eq_left rfl]
private lemma homogeneousComponent_mul_homog {q r : Poly K ℓ} {d : ℕ} (hr : r.IsHomogeneous d)
    (k : ℕ) : homogeneousComponent k (q * r) =
      if d ≤ k then homogeneousComponent (k - d) q * r else 0 := by
  (conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]); rw [sum_mul, map_sum]
  have ht (m) : homogeneousComponent k (homogeneousComponent m q * r) =
      if m + d = k then homogeneousComponent m q * r else 0 := by
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous m q).mul hr)]
    by_cases h : m + d = k <;> simp [h, Ne.symm]
  simp_rw [ht]; split_ifs with hdk
  · by_cases hlt : k - d < q.totalDegree + 1
    · rw [sum_eq_single (k - d) (fun _ _ hm ↦ ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hm)
        (fun hm ↦ absurd (mem_range.mpr hlt) hm), ite_eq_left (Nat.sub_add_cancel hdk)]
    · rw [MvPolynomial.homogeneousComponent_eq_zero (k - d) q (by omega), zero_mul]
      exact sum_eq_zero fun _ hm ↦ ite_eq_right_iff.mpr fun _ ↦
        absurd (by rw [mem_range] at hm; omega) hlt
  · exact sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hdk
private lemma homogComponentForm_smul_of_isHomogForm {d : ℕ} (k : ℕ) (q : Poly K ℓ)
    {η : RegForm K ℓ p} (hη : IsHomogForm d η) : homogComponentForm k (q • η) =
      if d ≤ k then homogeneousComponent (k - d) q • η else 0 := regForm_ext_stdTuple fun I ↦ by
  rw [homogComponentForm_stdTuple, show (q • η) (stdTuple I) = q * η (stdTuple I) from rfl,
    homogeneousComponent_mul_homog (hη I) k]; split_ifs <;> rfl
private lemma homogComponentForm_apply_homog {k : ℕ} (η : RegForm K ℓ p) {d : Fin p → ℕ}
    {v : Fin p → Fin ℓ → Poly K ℓ} (hv : ∀ r i, (v r i).IsHomogeneous (d r)) :
    homogComponentForm k η v = homogeneousComponent (k + ∑ r : Fin p, d r) (η v) := by
  have hb_hom (I : SubsetIdx ℓ p) : (basisForm I v).IsHomogeneous (∑ r, d r) := by
    change (Matrix.of fun r s : Fin p ↦ v r (ordIso I s).val).det.IsHomogeneous _
    rw [Matrix.det_apply]; refine IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
    have hp := IsHomogeneous.prod univ (fun r ↦ v (π r) (ordIso I r).val)
      (fun r ↦ d (π r)) fun r _ ↦ hv (π r) _; rw [Equiv.sum_comp π d] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;>
      [simpa using hp; simpa using hp.neg]
  conv_rhs => rw [(regFormEquivFun.left_inv η).symm]
  change (∑ I, homogeneousComponent k (η (stdTuple I)) • basisForm I) v =
    homogeneousComponent _ ((∑ I, η (stdTuple I) • basisForm I) v)
  rw [regForm_sum_apply, regForm_sum_apply, map_sum]; exact sum_congr rfl fun I _ ↦ by
    change _ = homogeneousComponent _ (η (stdTuple I) * basisForm I v)
    rw [homogeneousComponent_mul_homog (hb_hom I), ite_eq_left (Nat.le_add_left _ _),
      Nat.add_sub_cancel]; rfl
private lemma sum_homogComponentForm (η : RegForm K ℓ p) :
    ∑ k ∈ range ((univ.sup fun I : SubsetIdx ℓ p ↦ (η (stdTuple I)).totalDegree) + 1),
      homogComponentForm k η = η := regForm_ext_stdTuple fun I ↦ by
  rw [regForm_sum_apply]; simp_rw [homogComponentForm_stdTuple]
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := η (stdTuple I))]
  exact (sum_subset (range_mono (Nat.succ_le_succ (le_sup (f := fun J : SubsetIdx ℓ p ↦
    (η (stdTuple J)).totalDegree) (mem_univ I)))) fun k _ hk ↦
    MvPolynomial.homogeneousComponent_eq_zero k _ (by rw [mem_range] at hk; omega)).symm
private lemma exists_smul_eq_of_dvd_apply {f : Poly K ℓ} {η : RegForm K ℓ p}
    (hdiv : ∀ v, f ∣ η v) : ∃ η' : RegForm K ℓ p, η = f • η' := by
  choose q hq using fun I : SubsetIdx ℓ p ↦ hdiv (stdTuple I)
  exact ⟨∑ I, q I • basisForm I, regForm_ext_stdTuple fun J ↦
    show η (stdTuple J) = f * (∑ I, q I • basisForm I) (stdTuple J) by
      rw [sum_basisForm_stdTuple, hq J]⟩
private lemma dvd_homogeneousComponent_of_isHomogeneous_one {f g : Poly K ℓ}
    (hf : f.IsHomogeneous 1) (hdvd : f ∣ g) (k : ℕ) : f ∣ homogeneousComponent k g := by
  obtain ⟨q, rfl⟩ := hdvd; rw [mul_comm, homogeneousComponent_mul_homog hf k]
  split_ifs <;> [exact dvd_mul_left f _; exact dvd_zero f]
private lemma finset_prod_linearPoly_dvd_iff {B : Arr K ℓ} {g : Poly K ℓ} :
    definingPoly B ∣ g ↔ ∀ H ∈ B, linearPoly H.rep ∣ g := by
  classical induction B using Finset.induction_on generalizing g with
  | empty => simp
  | insert H B hHB ih =>
    rw [definingPoly_insert hHB]
    refine ⟨fun h J hJ ↦ (mem_insert.mp hJ).elim (fun h1 ↦ h1 ▸ dvd_trans (dvd_mul_right _ _) h)
        (fun h2 ↦ ih.mp (dvd_trans (dvd_mul_left _ _) h) J h2), fun h ↦ ?_⟩
    obtain ⟨q, hq⟩ := h H (mem_insert_self H B)
    obtain ⟨r, rfl⟩ := ih.mpr fun J hJB ↦ ((prime_linearPoly J.rep_ne_zero).dvd_or_dvd
      (hq ▸ h J (mem_insert_of_mem hJB))).resolve_left fun hd ↦ hHB <| by
        have heq := (dvd_linearPoly_iff_eq J.rep_ne_zero H.rep_ne_zero).mp hd
        rw [J.mk_rep, H.mk_rep] at heq; exact heq ▸ hJB
    exact ⟨r, by rw [hq]; ring⟩
private lemma exact_finrank_alt_sum {R : ℕ} (V : ℕ → Type*) [∀ n, AddCommGroup (V n)]
    [∀ n, Module K (V n)] [∀ n, Module.Finite K (V n)] (d : ∀ n, V (n + 1) →ₗ[K] V n)
    (hsurj : LinearMap.range (d 0) = ⊤) (hexact : ∀ n, LinearMap.range (d (n + 1)) =
      LinearMap.ker (d n)) (hzero : Subsingleton (V (R + 1))) :
    ∑ n ∈ range (R + 1), (-1 : ℤ) ^ n * (finrank K (V n) : ℤ) = 0 := by
  have htele (m) : ∑ n ∈ range (m + 1), (-1 : ℤ) ^ n * (finrank K (V n) : ℤ) =
      (-1 : ℤ) ^ m * (finrank K (LinearMap.range (d m)) : ℤ) := by
    induction m with
    | zero => rw [hsurj, finrank_top]; simp
    | succ k ih =>
      have hr := LinearMap.finrank_range_add_finrank_ker (d k); rw [← hexact k] at hr
      rw [sum_range_succ, ih, show (finrank K (V (k + 1)) : ℤ) = (finrank K
        (LinearMap.range (d (k + 1))) : ℤ) + (finrank K (LinearMap.range (d k)) : ℤ) by omega,
        pow_succ]; ring
  rw [htele R, (Submodule.eq_bot_iff (LinearMap.range (d R))).mpr fun _ ⟨y, hy⟩ ↦ by
    rw [Subsingleton.eq_zero y, map_zero] at hy; exact hy.symm, finrank_bot]; simp
private abbrev DegTuple (ℓ r : ℕ) := {d : Fin ℓ → Fin (r + 1) // ∑ i, (d i : ℕ) = r}
private lemma finrank_homPoly (ℓ r : ℕ) :
    finrank K (HomPoly K ℓ r) = Fintype.card (DegTuple ℓ r) := by
  let S : Set (Fin ℓ →₀ ℕ) := {d | d.degree = r}
  have heq : HomPoly K ℓ r = AddMonoidAlgebra.supported K K S :=
    MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin ℓ) K r
  have hdeg (m : Fin ℓ →₀ ℕ) : m.degree = ∑ j, m j := by
    change m.sum (fun _ n ↦ n) = _; exact Finsupp.sum_fintype m _ fun _ ↦ rfl
  let e : DegTuple ℓ r ≃ S :=
    { toFun := fun d ↦ ⟨Finsupp.equivFunOnFinite.symm fun i ↦ (d.val i).val,
        (hdeg _).trans d.property⟩
      invFun := fun m ↦ ⟨fun i ↦ ⟨m.val i, Nat.lt_succ_of_le (by
          have hs : ∑ j, m.val j = r := (hdeg m.val).symm.trans m.property
          exact hs ▸ single_le_sum (f := fun j ↦ m.val j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))⟩,
        (hdeg m.val).symm.trans m.property⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Finsupp.ext fun _ ↦ rfl) }
  have : Fintype S := Fintype.ofEquiv (DegTuple ℓ r) e
  rw [heq, (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) S).finrank_eq,
    (Finsupp.linearEquivFunOnFinite K K S).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_congr e.symm]
private lemma homPolyDim_generating (ℓ : ℕ) : (1 - PowerSeries.X : PowerSeries ℤ) ^ ℓ *
    PowerSeries.mk (fun r ↦ (finrank K (HomPoly K ℓ r) : ℤ)) = 1 := by
  have h1 : (1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk (fun _ ↦ (1 : ℤ)) = 1 := by
    ext k; rw [sub_mul, one_mul, map_sub]; cases k <;> simp [PowerSeries.coeff_one]
  induction ℓ with
  | zero =>
    rw [pow_zero, one_mul]; ext r; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, finrank_homPoly]
    cases r with
    | zero => exact congrArg Nat.cast (Fintype.card_eq_one_iff.mpr
        ⟨⟨fun i ↦ i.elim0, rfl⟩, fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩)
    | succ r =>
      have : IsEmpty (DegTuple 0 (r + 1)) := ⟨fun d ↦ by simpa using d.property⟩
      simp [Fintype.card_eq_zero]
  | succ n ih =>
    have hdim (r : ℕ) : finrank K (HomPoly K (n + 1) r) =
        ∑ i ∈ range (r + 1), finrank K (HomPoly K n (r - i)) := by
      simp_rw [finrank_homPoly]
      let e : DegTuple (n + 1) r ≃ Σ i : Fin (r + 1), DegTuple n (r - i.val) :=
        { toFun := fun d ↦
            have hs : (d.val 0 : ℕ) + ∑ j : Fin n, (d.val j.succ : ℕ) = r :=
              Fin.sum_univ_succ (fun i ↦ (d.val i : ℕ)) ▸ d.property
            ⟨d.val 0, fun j ↦ ⟨(d.val j.succ).val, by
              have := single_le_sum (f := fun j : Fin n ↦ (d.val j.succ).val)
                (fun _ _ ↦ Nat.zero_le _) (mem_univ j); omega⟩, by dsimp; omega⟩
          invFun := fun ⟨i, d⟩ ↦ ⟨Fin.cons i fun j ↦ ⟨(d.val j).val, by omega⟩, by
            simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; rw [d.property]; omega⟩
          left_inv := fun _ ↦ Subtype.ext (funext fun k ↦ Fin.cases rfl (fun _ ↦ Fin.ext rfl) k)
          right_inv := fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun _ ↦ rfl))) }
      rw [Fintype.card_congr e, Fintype.card_sigma,
        Fin.sum_univ_eq_sum_range (fun x ↦ Fintype.card (DegTuple n (r - x)))]
    have hm : PowerSeries.mk (fun r ↦ (finrank K (HomPoly K (n + 1) r) : ℤ)) =
        PowerSeries.mk (fun r ↦ (finrank K (HomPoly K n r) : ℤ)) * PowerSeries.mk fun _ ↦ 1 := by
      ext r; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, hdim, Nat.cast_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simpa [Nat.succ_sub_succ_eq_sub] using
        sum_range_reflect (fun i ↦ (finrank K (HomPoly K n i) : ℤ)) (r + 1)
    rw [hm, pow_succ, mul_assoc, ← mul_assoc (1 - PowerSeries.X : PowerSeries ℤ),
      mul_comm (1 - PowerSeries.X : PowerSeries ℤ), mul_assoc, h1, mul_one, ih]
private lemma poly_dvd_of_series_eventually_zero {ℓ : ℕ} {P : Polynomial ℤ} {H : PowerSeries ℤ}
    (hH : (1 - PowerSeries.X : PowerSeries ℤ) ^ ℓ * H = 1)
    (hev : ∃ K₀ : ℕ, ∀ k ≥ K₀, PowerSeries.coeff k ((P : PowerSeries ℤ) * H) = 0) :
    ∃ R : Polynomial ℤ, P = (1 - Polynomial.X) ^ ℓ * R := by
  obtain ⟨K₀, hK₀⟩ := hev; let F : PowerSeries ℤ := (P : PowerSeries ℤ) * H
  let R : Polynomial ℤ := ∑ k ∈ range K₀, Polynomial.C (PowerSeries.coeff k F) * Polynomial.X ^ k
  have hRF : (R : PowerSeries ℤ) = F := by
    ext k; rw [Polynomial.coeff_coe, show R.coeff k = (Polynomial.lcoeff ℤ k) R from rfl]
    simp only [R, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < K₀
    · rw [sum_eq_single k (fun _ _ h ↦ by simp [Ne.symm h]) (by simp [hk])]; simp
    · rw [hK₀ k (Nat.le_of_not_lt hk)]
      exact sum_eq_zero fun j hj ↦ by rw [mem_range] at hj; simp [show k ≠ j by omega]
  refine ⟨R, Polynomial.coe_injective (R := ℤ) ?_⟩
  push_cast; rw [hRF, show F = (P : PowerSeries ℤ) * H from rfl, ← mul_assoc,
    mul_comm _ (P : PowerSeries ℤ), mul_assoc, hH, mul_one]
private lemma bivariate_eval_const {ι : Type*} [Fintype ι] {ℓ m : ℕ} (w : ι → ℤ)
    (d : ι → Fin ℓ → ℕ) (hd : ∀ x, ∑ j : Fin ℓ, d x j ≤ m)
    (hdiv : ∀ p ≤ ℓ, ∃ R : Polynomial ℤ, (∑ x : ι, Polynomial.C (w x) *
      ∑ I ∈ univ.powersetCard p, Polynomial.X ^ (m - ∑ j ∈ I, d x j)) =
      (1 - Polynomial.X) ^ ℓ * R) : ∃ c : ℤ, ∑ x : ι, Polynomial.C (w x) *
        ∏ j, (Polynomial.X - Polynomial.C (d x j : ℤ)) = Polynomial.C c := by
  choose R hR using hdiv; let φ := Polynomial.mapRingHom (Polynomial.C (R := ℤ))
  let x : Polynomial (Polynomial ℤ) := Polynomial.X
  let t : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X
  let CC (a : ℤ) : Polynomial (Polynomial ℤ) := Polynomial.C (Polynomial.C a)
  have hfactor (n : ℕ) : x ^ n + (t * (1 - x) - 1) = (1 - x) * (t - ∑ r ∈ range n, x ^ r) := by
    have hgeom : (1 - x) * ∑ r ∈ range n, x ^ r = 1 - x ^ n :=
      Nat.rec (by simp) (fun k ih ↦ by rw [sum_range_succ, mul_add, ih, pow_succ]; ring) n
    rw [mul_sub (1 - x) t, hgeom]; ring
  have hprod_id (y : ι) : ∑ p ∈ range (ℓ + 1),
        (∑ I ∈ univ.powersetCard p, x ^ (m - ∑ j ∈ I, d y j)) * (t * (1 - x) - 1) ^ p =
      (1 - x) ^ ℓ * (x ^ (m - ∑ j, d y j) * ∏ j, (t - ∑ r ∈ range (d y j), x ^ r)) := by
    have h1 : ∑ p ∈ range (ℓ + 1), (∑ I ∈ univ.powersetCard p, x ^ (m - ∑ j ∈ I, d y j)) *
        (t * (1 - x) - 1) ^ p = ∑ I : Finset (Fin ℓ),
          x ^ (m - ∑ j ∈ I, d y j) * (t * (1 - x) - 1) ^ I.card := by
      simp_rw [sum_mul]
      rw [show ∑ p ∈ range (ℓ + 1), ∑ I ∈ univ.powersetCard p,
            x ^ (m - ∑ j ∈ I, d y j) * (t * (1 - x) - 1) ^ p =
          ∑ p ∈ range (ℓ + 1), ∑ I ∈ univ.powersetCard p,
            x ^ (m - ∑ j ∈ I, d y j) * (t * (1 - x) - 1) ^ I.card from
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ hI ↦ by rw [(mem_powersetCard.mp hI).2],
        ← sum_biUnion (fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
          hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2))]
      refine sum_congr (by ext I; simp only [mem_biUnion, mem_range, mem_powersetCard,
        subset_univ, true_and, mem_univ, iff_true]; exact
        ⟨I.card, Nat.lt_succ_of_le (by simpa using card_le_univ I), rfl⟩) fun _ _ ↦ rfl
    rw [h1, show ∑ I : Finset (Fin ℓ), x ^ (m - ∑ j ∈ I, d y j) * (t * (1 - x) - 1) ^ I.card =
        x ^ (m - ∑ j, d y j) * ∑ I ∈ (univ : Finset (Fin ℓ)).powerset,
          (∏ _ ∈ I, (t * (1 - x) - 1)) * (∏ j ∈ univ \ I, x ^ d y j) by
      rw [powerset_univ, mul_sum]; exact sum_congr rfl fun I _ ↦ by
        rw [show m - ∑ j ∈ I, d y j = (m - ∑ j, d y j) + ∑ j ∈ univ \ I, d y j by
          have := sum_sdiff (f := d y) (subset_univ I); have := hd y; omega,
          pow_add, prod_const, prod_pow_eq_pow_sum]; ring,
      ← prod_add, prod_congr rfl fun j _ ↦ by rw [add_comm, hfactor (d y j)],
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]; ring
  have hsum_eq : (1 - x) ^ ℓ * (∑ y : ι, CC (w y) *
        (x ^ (m - ∑ j, d y j) * ∏ j, (t - ∑ r ∈ range (d y j), x ^ r))) =
      (1 - x) ^ ℓ * (∑ p ∈ range (ℓ + 1),
        (if hp : p ≤ ℓ then φ (R p hp) else 0) * (t * (1 - x) - 1) ^ p) := by
    rw [mul_sum, mul_sum, sum_congr rfl fun y _ ↦ show (1 - x) ^ ℓ * (CC (w y) *
        (x ^ (m - ∑ j, d y j) * ∏ j, (t - ∑ r ∈ range (d y j), x ^ r))) = ∑ p ∈ range (ℓ + 1),
          CC (w y) * ((∑ I ∈ univ.powersetCard p, x ^ (m - ∑ j ∈ I, d y j)) *
            (t * (1 - x) - 1) ^ p) by rw [← mul_sum, hprod_id y]; ring, sum_comm]
    refine sum_congr rfl fun p hp ↦ ?_
    have hple : p ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hp); have hRp := congrArg φ (hR p hple)
    simp only [map_sum, map_mul, map_pow, map_sub, map_one,
      show φ Polynomial.X = x from Polynomial.map_X Polynomial.C,
      show ∀ a : ℤ, φ (Polynomial.C a) = CC a from fun _ ↦ Polynomial.map_C Polynomial.C] at hRp
    rw [dite_eq_left hple, ← mul_assoc, ← hRp, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  have hev := congrArg (Polynomial.evalRingHom (1 : Polynomial ℤ)) (mul_left_cancel₀
    (pow_ne_zero ℓ fun h0 ↦ by simpa [x] using congrArg (Polynomial.eval (0 : Polynomial ℤ)) h0)
    hsum_eq)
  simp only [map_sum, map_mul, map_pow, map_sub, map_one, map_prod, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, x, t, CC, sub_self, mul_zero, zero_sub, one_pow, one_mul,
    sum_const, card_range, nsmul_eq_mul, mul_one] at hev
  refine ⟨∑ p ∈ range (ℓ + 1), (if hp : p ≤ ℓ then (R p hp).eval 1 else 0) * (-1) ^ p, ?_⟩
  rw [show ∑ y : ι, Polynomial.C (w y) * ∏ j, (Polynomial.X - Polynomial.C (d y j : ℤ)) =
      ∑ y : ι, Polynomial.C (w y) * ∏ j, (Polynomial.X - (d y j : Polynomial ℤ)) from
    sum_congr rfl fun _ _ ↦ by simp, hev, map_sum]
  exact sum_congr rfl fun p hp ↦ by
    have hple : p ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hp)
    rw [dite_eq_left hple, dite_eq_left hple, map_mul, map_pow, map_neg, map_one]
    exact congrArg (· * _) (Polynomial.eval_map_apply (f := Polynomial.C) (p := R p hple) (x := 1))
end Helpers
/-! ### 2. Logarithmic `p`-forms and free graded basis -/
section LogForms
variable {K : Type*} [Field K] {ℓ p : ℕ}
private def memLogForm (H : ℙ K (Dual K (Fin ℓ → K))) (η : RegForm K ℓ p) : Prop :=
  ∀ v : Fin p → Fin ℓ → Poly K ℓ,
    (∀ r, linearPoly H.rep ∣ coordDeriv (v r) (linearPoly H.rep)) → linearPoly H.rep ∣ η v
private def logFormSubmodule (A B : Arr K ℓ) (p : ℕ) : Submodule (Poly K ℓ) (RegForm K ℓ p) where
  carrier := {η | (∀ H ∈ B, memLogForm H η) ∧ (∀ H ∈ A, H ∉ B → ∀ v, linearPoly H.rep ∣ η v)}
  add_mem' h₁ h₂ := ⟨fun H hH v hv ↦ dvd_add (h₁.1 H hH v hv) (h₂.1 H hH v hv),
    fun H hH hB v ↦ dvd_add (h₁.2 H hH hB v) (h₂.2 H hH hB v)⟩
  zero_mem' := ⟨fun _ _ _ _ ↦ dvd_zero _, fun _ _ _ _ ↦ dvd_zero _⟩
  smul_mem' f {_} h := ⟨fun H hH v hv ↦ dvd_mul_of_dvd_right (h.1 H hH v hv) f,
    fun H hH hB v ↦ dvd_mul_of_dvd_right (h.2 H hH hB v) f⟩
private lemma logFormSubmodule_mono {A B₁ B₂ : Arr K ℓ} (hB : B₁ ⊆ B₂) (hB₂ : B₂ ⊆ A) :
    logFormSubmodule A B₁ p ≤ logFormSubmodule A B₂ p := fun _ hη ↦
  ⟨fun H hHB₂ v hv ↦ by classical exact if h : H ∈ B₁ then hη.1 H h v hv else hη.2 H (hB₂ hHB₂) h v,
    fun H hHA hHB₂ ↦ hη.2 H hHA fun h ↦ hHB₂ (hB h)⟩
private lemma homogComponentForm_mem_logFormSubmodule {A B : Arr K ℓ} {η : RegForm K ℓ p}
    (hη : η ∈ logFormSubmodule A B p) (k : ℕ) :
    homogComponentForm k η ∈ logFormSubmodule A B p := by
  refine ⟨fun H hHB v hv ↦ ?_, fun H hHA hHB v ↦ show _ ∣ (∑ I, _ • basisForm I) v by
    rw [regForm_sum_apply]; exact dvd_sum fun I _ ↦ dvd_mul_of_dvd_left
      (dvd_homogeneousComponent_of_isHomogeneous_one (isHomogeneous_linearPoly H.rep)
        (hη.2 H hHA hHB (stdTuple I)) k) _⟩
  let D := univ.sup fun r : Fin p ↦ univ.sup fun i : Fin ℓ ↦ (v r i).totalDegree
  let vh : Fin p → Fin (D + 1) → Fin ℓ → Poly K ℓ := fun r d i ↦ homogeneousComponent d.val (v r i)
  have hv_sum : v = fun r ↦ ∑ d : Fin (D + 1), vh r d := funext fun r ↦ funext fun i ↦ by
    rw [Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun d ↦ homogeneousComponent d (v r i))]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := v r i)]
    exact sum_subset (range_mono (Nat.succ_le_succ ((le_sup (f := fun i ↦ (v r i).totalDegree)
      (mem_univ i)).trans (le_sup (f := fun r ↦ univ.sup fun i ↦ (v r i).totalDegree)
      (mem_univ r))))) fun d _ hd ↦ MvPolynomial.homogeneousComponent_eq_zero d _ (by
      rw [mem_range] at hd; omega)
  (conv_rhs => rw [hv_sum]); rw [show homogComponentForm k η (fun r ↦ ∑ d, vh r d) =
      (homogComponentForm k η).toMultilinearMap (fun r ↦ ∑ d, vh r d) from rfl,
    MultilinearMap.map_sum]; refine dvd_sum fun f _ ↦ ?_
  change linearPoly H.rep ∣ homogComponentForm k η (fun r ↦ vh r (f r))
  rw [homogComponentForm_apply_homog (d := fun r ↦ (f r : ℕ)) η
    (fun _ _ ↦ MvPolynomial.homogeneousComponent_isHomogeneous _ _)]
  refine dvd_homogeneousComponent_of_isHomogeneous_one (isHomogeneous_linearPoly H.rep)
    (hη.1 H hHB (fun r ↦ vh r (f r)) fun r ↦ ?_) _
  rw [← show homogComponentDeriv (f r : ℕ) (coordDeriv (v r)) = coordDeriv (vh r (f r)) from
    deriv_ext_X fun _ ↦ by simp [vh, homogComponentDeriv_X]]
  exact (mem_logDerSubmodule_iff.mp (homogComponentDeriv_mem_logDerSubmodule
    (mem_logDerSubmodule_iff.mpr fun _ hJ ↦ mem_singleton.mp hJ ▸ hv r) (f r : ℕ))) H (by simp)
private lemma logFormBasisMatrix_updateCol [DecidableEq (Fin p)] (θ : Fin ℓ → Der K ℓ)
    (I : SubsetIdx ℓ p) (v : Fin p → Fin ℓ → Poly K ℓ) (r : Fin p) (u : Fin ℓ → Poly K ℓ) :
    (Matrix.of fun i j : Fin ℓ ↦ if hj : j ∈ I.val then
      Function.update v r u ((ordIso I).symm ⟨j, hj⟩) i else θ j (X i)) =
    (Matrix.of fun i j : Fin ℓ ↦ if hj : j ∈ I.val then
      Function.update v r 0 ((ordIso I).symm ⟨j, hj⟩) i else θ j (X i)).updateCol
      (ordIso I r).val u := Matrix.ext fun i j ↦ by
  by_cases hjj : j = (ordIso I r).val
  · subst hjj
    simp only [Matrix.updateCol_self, Matrix.of_apply, dite_eq_left (ordIso I r).property]
    rw [(ordIso I).symm_apply_apply r, Function.update_self]
  · simp only [Matrix.updateCol_ne hjj, Matrix.of_apply]; split_ifs with hj
    · have hne : (ordIso I).symm ⟨j, hj⟩ ≠ r :=
        fun h ↦ hjj (by simpa using congrArg (fun k ↦ (ordIso I k).val) h)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    · rfl
private noncomputable def logFormBasisElem (θ : Fin ℓ → Der K ℓ) (I : SubsetIdx ℓ p) :
    RegForm K ℓ p where
  toFun v := (Matrix.of fun i j : Fin ℓ ↦
    if hj : j ∈ I.val then v ((ordIso I).symm ⟨j, hj⟩) i else θ j (X i)).det
  map_update_add' v r x y := by
    rw [logFormBasisMatrix_updateCol θ I v r (x + y), logFormBasisMatrix_updateCol θ I v r x,
      logFormBasisMatrix_updateCol θ I v r y, Matrix.det_updateCol_add]
  map_update_smul' v r a x := by
    rw [logFormBasisMatrix_updateCol θ I v r (a • x), logFormBasisMatrix_updateCol θ I v r x,
      Matrix.det_updateCol_smul, smul_eq_mul, RingHom.id_apply]
  map_eq_zero_of_eq' v r s hrs hne := Matrix.det_zero_of_column_eq (i := (ordIso I r).val)
    (j := (ordIso I s).val) (fun h ↦ hne ((ordIso I).injective (Subtype.ext h))) fun _ ↦ by
      simp only [Matrix.of_apply, dite_eq_left (ordIso I r).property,
        dite_eq_left (ordIso I s).property]
      rw [(ordIso I).symm_apply_apply r, (ordIso I).symm_apply_apply s, hrs]
private lemma logFormBasisElem_homog {θ : Fin ℓ → Der K ℓ} {d : Fin ℓ → ℕ}
    (hθ : ∀ j, IsHomogeneousDeriv (θ j) (d j)) (I : SubsetIdx ℓ p) :
    IsHomogForm (∑ j ∈ univ \ I.val, d j) (logFormBasisElem θ I) := fun J ↦ by
  change (Matrix.of fun i j : Fin ℓ ↦ if hj : j ∈ I.val then
    stdTuple J ((ordIso I).symm ⟨j, hj⟩) i else θ j (X i)).det.IsHomogeneous _
  rw [Matrix.det_apply]; refine IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
  have hprod := IsHomogeneous.prod univ (fun j : Fin ℓ ↦ if hj : j ∈ I.val then
      stdTuple J ((ordIso I).symm ⟨j, hj⟩) (π j) else θ j (X (π j)))
    (fun j ↦ if j ∈ I.val then 0 else d j) fun j _ ↦ by
      split_ifs with hj
      · simp only [stdTuple, Pi.single_apply]
        split_ifs <;> [exact MvPolynomial.isHomogeneous_one _ K;
          exact MvPolynomial.isHomogeneous_zero _ K 0]
      · exact isHomogeneousDeriv_iff.mp (hθ j) (π j)
  rw [show (∑ j : Fin ℓ, if j ∈ I.val then 0 else d j) = ∑ j ∈ univ \ I.val, d j by
    rw [sum_ite, sum_const_zero, zero_add]; exact sum_congr (by ext j; simp) fun _ _ ↦ rfl] at hprod
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;>
    [simpa using hprod; simpa using hprod.neg]
private lemma logFormBasisElem_memLogForm {B : Arr K ℓ} {θ : Fin ℓ → Der K ℓ}
    (hθ : ∀ j, θ j ∈ logDerSubmodule B) (I : SubsetIdx ℓ p)
    {H : ℙ K (Dual K (Fin ℓ → K))} (hHB : H ∈ B) :
    memLogForm H (logFormBasisElem θ I) := fun v hv ↦ by
  let ξ (j : Fin ℓ) : Der K ℓ :=
    if hj : j ∈ I.val then coordDeriv (v ((ordIso I).symm ⟨j, hj⟩)) else θ j
  have hdvd := definingPoly_dvd_det_saitoMatrix (A := ({H} : Finset _)) (θ := ξ) fun j ↦ by
    dsimp only [ξ]; split_ifs
    · exact mem_logDerSubmodule_iff.mpr fun _ hJ ↦ mem_singleton.mp hJ ▸ hv _
    · exact logDerSubmodule_antitone (singleton_subset_iff.mpr hHB) (hθ j)
  rwa [show saitoMatrix ξ = Matrix.of (fun i j : Fin ℓ ↦
      if hj : j ∈ I.val then v ((ordIso I).symm ⟨j, hj⟩) i else θ j (X i)) from
    Matrix.ext fun _ _ ↦ by simp only [saitoMatrix_apply, Matrix.of_apply, ξ]; split_ifs <;> simp,
    definingPoly_def, prod_singleton] at hdvd
private lemma logFormBasisElem_eval_self (θ : Fin ℓ → Der K ℓ) (I : SubsetIdx ℓ p) :
    logFormBasisElem θ I (fun r i ↦ θ (ordIso I r).val (X i)) = (saitoMatrix θ).det := by
  change (Matrix.of _).det = (saitoMatrix θ).det; congr 1; ext _ _
  simp only [Matrix.of_apply, saitoMatrix_apply]; split_ifs <;> simp
private lemma logFormBasisElem_eval_ne (θ : Fin ℓ → Der K ℓ) {I J : SubsetIdx ℓ p} (hIJ : J ≠ I) :
    logFormBasisElem θ I (fun r i ↦ θ (ordIso J r).val (X i)) = 0 := by
  obtain ⟨j₀, hj₀J, hj₀I⟩ : ∃ j₀ ∈ J.val, j₀ ∉ I.val := by_contra fun h ↦ by
    push Not at h
    exact hIJ (Subtype.ext (eq_of_subset_of_card_le h (by rw [I.property, J.property])))
  let r₀ := (ordIso J).symm ⟨j₀, hj₀J⟩
  refine Matrix.det_zero_of_column_eq (i := (ordIso I r₀).val) (j := j₀)
    (fun h ↦ hj₀I (h ▸ (ordIso I r₀).property)) fun _ ↦ by
      simp only [Matrix.of_apply, dite_eq_left (ordIso I r₀).property, dite_eq_right hj₀I]
      rw [(ordIso I).symm_apply_apply r₀,
        congrArg Subtype.val ((ordIso J).apply_symm_apply ⟨j₀, hj₀J⟩)]
private def homogLogFormSubmodule (A B : Arr K ℓ) (p k : ℕ) : Submodule K (RegForm K ℓ p) where
  carrier := {η | η ∈ logFormSubmodule A B p ∧ IsHomogForm k η}
  add_mem' h₁ h₂ := ⟨(logFormSubmodule A B p).add_mem h₁.1 h₂.1, fun u ↦ (h₁.2 u).add (h₂.2 u)⟩
  zero_mem' := ⟨(logFormSubmodule A B p).zero_mem, fun _ ↦ MvPolynomial.isHomogeneous_zero _ _ k⟩
  smul_mem' c {η} h := ⟨(show c • η = (C c : Poly K ℓ) • η from AlternatingMap.ext fun _ ↦ by
      simp [MvPolynomial.smul_eq_C_mul]) ▸ (logFormSubmodule A B p).smul_mem (C c) h.1, fun I ↦ by
    rw [show (c • η) (stdTuple I) = C c * η (stdTuple I) by simp [MvPolynomial.smul_eq_C_mul]]
    simpa using (MvPolynomial.isHomogeneous_C (Fin ℓ) c).mul (h.2 I)⟩
private lemma finite_homogLogFormSubmodule (A B : Arr K ℓ) (k : ℕ) :
    Module.Finite K (homogLogFormSubmodule A B p k) := by
  have : Module.Finite K (HomPoly K ℓ k) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin ℓ) (R := K) k)
  let f : ↥(homogLogFormSubmodule A B p k) →ₗ[K] (SubsetIdx ℓ p → ↥(HomPoly K ℓ k)) :=
    { toFun := fun η I ↦ ⟨η.val (stdTuple I), η.property.2 I⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl }
  exact Module.Finite.of_injective f fun _ _ h ↦
    Subtype.ext (regForm_ext_stdTuple fun I ↦ congrArg Subtype.val (congrFun h I))
private lemma finrank_homogLogFormSubmodule_of_saito {A B : Arr K ℓ} (hBA : B ⊆ A)
    {θ : Fin ℓ → Der K ℓ} {d : Fin ℓ → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule B ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (definingPoly B)) {k : ℕ} (hk : A.card ≤ k) :
    finrank K (homogLogFormSubmodule A B p k) = ∑ I ∈ univ.powersetCard p,
      finrank K (HomPoly K ℓ (k - (A.card - ∑ j ∈ I, d j))) := by
  classical
  let Qrest := definingPoly (A \ B)
  have ⟨hdet_ne, hsum_d⟩ := (associated_det_saitoMatrix_iff_of_homogeneous
    (fun j ↦ (hθd j).1) (fun j ↦ (hθd j).2)).mp hdet
  let b (I : SubsetIdx ℓ p) : RegForm K ℓ p := Qrest • logFormBasisElem θ I
  let degb (I : SubsetIdx ℓ p) : ℕ := A.card - ∑ j ∈ I.val, d j
  have hb_hom (I : SubsetIdx ℓ p) : IsHomogForm (degb I) (b I) := fun J ↦
    (show (A \ B).card + ∑ j ∈ univ \ I.val, d j = degb I by
      have := card_sdiff_add_card_eq_card hBA; have := sum_sdiff (f := d) (subset_univ I.val)
      dsimp only [degb]; omega) ▸ (isHomogeneous_definingPoly (A \ B)).mul
        (logFormBasisElem_homog (fun j ↦ (hθd j).2) I J)
  have hb_mem (I : SubsetIdx ℓ p) : b I ∈ logFormSubmodule A B p :=
    ⟨fun H hHB v hv ↦ dvd_mul_of_dvd_right (logFormBasisElem_memLogForm
        (fun j ↦ (hθd j).1) I hHB v hv) Qrest, fun H hHA hHB _ ↦ dvd_mul_of_dvd_left
        (finset_prod_linearPoly_dvd_iff.mp dvd_rfl H (mem_sdiff.mpr ⟨hHA, hHB⟩)) _⟩
  have hspan (η) (hη : η ∈ logFormSubmodule A B p) :
      ∃ f : SubsetIdx ℓ p → Poly K ℓ, η = ∑ I, f I • b I := by
    obtain ⟨η₀, hη₀eq⟩ := exists_smul_eq_of_dvd_apply fun v ↦ finset_prod_linearPoly_dvd_iff.mpr
      fun H hH ↦ hη.2 H (mem_sdiff.mp hH).1 (mem_sdiff.mp hH).2 v
    have hη₀ (H) (hHB : H ∈ B) : memLogForm H η₀ := fun v hv ↦
      ((prime_linearPoly H.rep_ne_zero).dvd_or_dvd (hη₀eq ▸ hη.1 H hHB v hv)).resolve_left
        fun hQ ↦ by
        have hp := (Ideal.span_singleton_prime (prime_linearPoly H.rep_ne_zero).ne_zero).mpr
          (prime_linearPoly H.rep_ne_zero)
        obtain ⟨J, hJ, hHJ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hp)).mp
          (definingPoly_def (A \ B) ▸ Ideal.mem_span_singleton.mpr hQ)
        have heq := (dvd_linearPoly_iff_eq H.rep_ne_zero J.rep_ne_zero).mp
          (Ideal.mem_span_singleton.mp hHJ)
        rw [H.mk_rep, J.mk_rep] at heq; exact (mem_sdiff.mp hJ).2 (heq ▸ hHB)
    choose f hf using fun I : SubsetIdx ℓ p ↦ hdet.dvd.trans (finset_prod_linearPoly_dvd_iff.mpr
      fun H hHB ↦ hη₀ H hHB _ fun r ↦ by
        rw [show coordDeriv (fun i ↦ θ (ordIso I r).val (X i)) = θ (ordIso I r).val from
          deriv_ext_X fun _ ↦ by simp]
        exact (mem_logDerSubmodule_iff.mp (hθd _).1) H hHB)
    refine ⟨f, ?_⟩
    rw [hη₀eq, show η₀ = ∑ I, f I • logFormBasisElem θ I from regForm_eq_of_eval_saitoCols hdet_ne
      fun J ↦ by
        rw [regForm_sum_apply]; change η₀ _ = ∑ I, f I * logFormBasisElem θ I _
        rw [sum_eq_single_of_mem J (mem_univ J) fun I _ hIJ ↦ by
          rw [logFormBasisElem_eval_ne θ hIJ.symm, mul_zero],
          logFormBasisElem_eval_self, mul_comm, ← hf J], smul_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_comm, ← smul_smul]
  have hli (f : SubsetIdx ℓ p → Poly K ℓ) (hf : ∑ I, f I • b I = 0) (J) : f J = 0 := by
    have hev := congrArg (fun η : RegForm K ℓ p ↦ η (fun r i ↦ θ (ordIso J r).val (X i))) hf
    rw [regForm_sum_apply, zero_apply] at hev
    change (∑ I, f I * (Qrest * logFormBasisElem θ I _)) = 0 at hev
    rw [sum_eq_single_of_mem J (mem_univ J) fun I _ hIJ ↦ by
        rw [logFormBasisElem_eval_ne θ hIJ.symm, mul_zero, mul_zero],
      logFormBasisElem_eval_self] at hev
    exact (mul_eq_zero.mp hev).resolve_right (mul_ne_zero (definingPoly_ne_zero (A \ B)) hdet_ne)
  have hdeg_le (I : SubsetIdx ℓ p) : degb I ≤ k := (Nat.sub_le _ _).trans hk
  let Φ : (∀ I : SubsetIdx ℓ p, ↥(HomPoly K ℓ (k - degb I))) →ₗ[K]
      ↥(homogLogFormSubmodule A B p k) :=
    { toFun := fun g ↦ ⟨∑ I, (g I).val • b I,
        ⟨Submodule.sum_mem _ fun I _ ↦ (logFormSubmodule A B p).smul_mem _ (hb_mem I), fun J ↦ by
          rw [regForm_sum_apply]; refine IsHomogeneous.sum _ _ _ fun I _ ↦ ?_
          simpa [Nat.sub_add_cancel (hdeg_le I)] using (g I).property.mul (hb_hom I J)⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (show ∑ I, (_ + _) • b I = _ + _ by
        simp_rw [add_smul, sum_add_distrib])
      map_smul' := fun c g ↦ Subtype.ext (AlternatingMap.ext fun v ↦
        show (∑ I, (c • (g I).val) • b I) v = c • (∑ I, (g I).val • b I) v by
          rw [regForm_sum_apply, regForm_sum_apply, smul_sum]
          exact sum_congr rfl fun _ _ ↦ by simp [MvPolynomial.smul_eq_C_mul, mul_assoc]) }
  have hΦ_bij : Function.Bijective Φ :=
    ⟨fun g₁ g₂ h ↦ funext fun I ↦ Subtype.ext <| sub_eq_zero.mp <| hli (fun J ↦ (g₁ J).val -
        (g₂ J).val)
        (by simp_rw [sub_smul, sum_sub_distrib]; exact sub_eq_zero.mpr (congrArg Subtype.val h)) I,
      fun η ↦ by
        obtain ⟨f, hf⟩ := hspan η.val η.property.1
        refine ⟨fun I ↦ ⟨homogeneousComponent (k - degb I) (f I),
          MvPolynomial.homogeneousComponent_isHomogeneous _ _⟩, Subtype.ext ?_⟩
        have hcomp := congrArg (homogComponentForm k) hf
        rw [homogComponentForm_of_isHomogForm η.property.2, map_sum] at hcomp
        exact show ∑ I, homogeneousComponent (k - degb I) (f I) • b I = η.val by
          rw [hcomp]; exact sum_congr rfl fun I _ ↦ by
            rw [homogComponentForm_smul_of_isHomogForm k (f I) (hb_hom I), ite_eq_left (hdeg_le I)]⟩
  have (I : SubsetIdx ℓ p) : Module.Finite K (HomPoly K ℓ (k - degb I)) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin ℓ) (R := K) _)
  rw [← (LinearEquiv.ofBijective Φ hΦ_bij).finrank_eq, Module.finrank_pi_fintype]
  exact sum_bij (fun I _ ↦ I.val) (fun I _ ↦ mem_powersetCard.mpr ⟨subset_univ _, I.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun I hI ↦ ⟨⟨I, (mem_powersetCard.mp hI).2⟩, mem_univ _, rfl⟩) fun _ _ ↦ rfl
end LogForms
/-! ### 3. Solomon–Terao graded chain complex and high-degree exactness -/
section SolomonTeraoComplex
private noncomputable abbrev sgn (K : Type*) [Field K] (ℓ n : ℕ) : Poly K ℓ :=
  ((-1 : ℤ) ^ n : Poly K ℓ)
variable {K : Type*} [Field K] {ℓ p q : ℕ}
private lemma sgn_succ (n : ℕ) : sgn K ℓ (n + 1) = -sgn K ℓ n := by
  simp only [sgn, Int.cast_neg, Int.cast_one, pow_succ]; ring
private lemma sgn_add (a b : ℕ) : sgn K ℓ a * sgn K ℓ b = sgn K ℓ (a + b) := by
  simp only [sgn]; norm_cast; rw [pow_add]
private lemma val_succAbove {n : ℕ} (j : Fin (n + 1)) (r : Fin n) :
    (j.succAbove r : ℕ) = if r.val < j.val then r.val else r.val + 1 := by
  by_cases h : r.val < j.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h), ite_eq_left h]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega)), ite_eq_right h]; rfl
private abbrev TopChain (A : Arr K ℓ) (q : ℕ) :=
  {c : Fin (q + 1) → Flat A // StrictMono c ∧ c (Fin.last q) = ⊤}
private noncomputable instance instFintypeTopChain (A : Arr K ℓ) (q : ℕ) : Fintype (TopChain A q) :=
  by classical exact Subtype.fintype _
private noncomputable abbrev flatLogMod (A : Arr K ℓ) (p : ℕ) (X : Flat A) :=
  logFormSubmodule A (localize A X.subspace) p
private noncomputable abbrev ChainMod (A : Arr K ℓ) (p q : ℕ) :=
  (c : TopChain A q) → ↥(flatLogMod A p (c.val 0))
private abbrev PrismHyp (A : Arr K ℓ) (p : ℕ) (Y : Flat A) (s : Poly K ℓ) : Prop :=
  ∀ (X : Flat A) (η : RegForm K ℓ p), η ∈ flatLogMod A p X → s • η ∈ flatLogMod A p (X ⊓ Y)
variable {A : Finset (ℙ K (Dual K (Fin ℓ → K)))}
private noncomputable def monoGen (A : Arr K ℓ) (p q : ℕ) (u : Fin (q + 1) → Flat A)
    (η : RegForm K ℓ p) : ChainMod A p q := fun c ↦ by
  classical exact if h : c.val = u ∧ η ∈ flatLogMod A p (u 0) then ⟨η, h.1.symm ▸ h.2⟩ else 0
private lemma monoGen_apply_self {u : Fin (q + 1) → Flat A} {η : RegForm K ℓ p} {c : TopChain A q}
    (hc : c.val = u) (hη : η ∈ flatLogMod A p (u 0)) : (monoGen A p q u η c).val = η := by
  simp only [monoGen, dite_eq_left (⟨hc, hη⟩ : c.val = u ∧ η ∈ flatLogMod A p (u 0))]
private lemma monoGen_apply_ne {u : Fin (q + 1) → Flat A} (η : RegForm K ℓ p) {c : TopChain A q}
    (hc : c.val ≠ u) : (monoGen A p q u η c).val = 0 := by
  simp only [monoGen, dite_eq_right (fun h : c.val = u ∧ _ ↦ hc h.1)]; rfl
private lemma monoGen_eq_zero_of_not_strictMono {u : Fin (q + 1) → Flat A} (hu : ¬ StrictMono u)
    (η : RegForm K ℓ p) : monoGen A p q u η = 0 :=
  funext fun c ↦ Subtype.ext (monoGen_apply_ne η fun h ↦ hu (h ▸ c.property.1))
private lemma monoGen_zero (u : Fin (q + 1) → Flat A) : monoGen A p q u 0 = 0 := funext fun c ↦ by
  classical exact Subtype.ext (if hc : c.val = u then
    monoGen_apply_self hc (flatLogMod A p (u 0)).zero_mem else monoGen_apply_ne 0 hc)
private lemma monoGen_add {u : Fin (q + 1) → Flat A} {η₁ η₂ : RegForm K ℓ p}
    (h₁ : η₁ ∈ flatLogMod A p (u 0)) (h₂ : η₂ ∈ flatLogMod A p (u 0)) :
    monoGen A p q u (η₁ + η₂) = monoGen A p q u η₁ + monoGen A p q u η₂ := funext fun c ↦
  Subtype.ext (show (monoGen A p q u (η₁ + η₂) c).val = _ + _ by
    by_cases hc : c.val = u <;>
      [rw [monoGen_apply_self hc ((flatLogMod A p (u 0)).add_mem h₁ h₂),
        monoGen_apply_self hc h₁, monoGen_apply_self hc h₂];
       rw [monoGen_apply_ne _ hc, monoGen_apply_ne _ hc, monoGen_apply_ne _ hc, add_zero]])
private lemma monoGen_smul {u : Fin (q + 1) → Flat A} (f : Poly K ℓ) {η : RegForm K ℓ p}
    (hη : η ∈ flatLogMod A p (u 0)) : monoGen A p q u (f • η) = f • monoGen A p q u η :=
  funext fun c ↦ Subtype.ext (show (monoGen A p q u (f • η) c).val = f • _ by
    by_cases hc : c.val = u <;>
      [rw [monoGen_apply_self hc ((flatLogMod A p (u 0)).smul_mem f hη), monoGen_apply_self hc hη];
       rw [monoGen_apply_ne _ hc, monoGen_apply_ne _ hc, smul_zero]])
private lemma chainMod_eq_sum_monoGen (z : ChainMod A p q) :
    z = ∑ c : TopChain A q, monoGen A p q c.val (z c).val := funext fun c ↦ Subtype.ext (by
  rw [Finset.sum_apply, Submodule.coe_sum, sum_eq_single c
    (fun d _ hdc ↦ monoGen_apply_ne _ fun h ↦ hdc (Subtype.ext h.symm))
    (fun h ↦ (h (mem_univ c)).elim), monoGen_apply_self rfl (z c).property])
private def faceChain (c : TopChain A (q + 1)) (j : Fin (q + 1)) : TopChain A q :=
  ⟨c.val ∘ j.castSucc.succAbove, c.property.1.comp (Fin.strictMono_succAbove _),
    show c.val (j.castSucc.succAbove (Fin.last q)) = ⊤ by
      rw [show j.castSucc.succAbove (Fin.last q) =
          Fin.last (q + 1) from Fin.ext (by simp), c.property.2]⟩
private lemma flatLogMod_face (c : TopChain A (q + 1)) (j : Fin (q + 1)) :
    flatLogMod A p (c.val 0) ≤ flatLogMod A p ((c.val ∘ j.castSucc.succAbove) 0) :=
  logFormSubmodule_mono (localize_antitone A (c.property.1.monotone (Fin.zero_le _)))
      (localize_subset A _)
private lemma topChain_last_castSucc_lt (c : TopChain A (q + 1)) :
    c.val (Fin.last q).castSucc < ⊤ := lt_of_lt_of_eq (c.property.1 (by simp)) c.property.2
private noncomputable def chainBoundary (A : Arr K ℓ) (p q : ℕ) :
    ChainMod A p (q + 1) →ₗ[Poly K ℓ] ChainMod A p q where
  toFun z := ∑ c : TopChain A (q + 1), ∑ j : Fin (q + 1),
    sgn K ℓ j.val • monoGen A p q (c.val ∘ j.castSucc.succAbove) (z c).val
  map_add' z₁ z₂ := by
    simp only [Pi.add_apply, Submodule.coe_add]
    simp_rw [fun c j ↦ monoGen_add (flatLogMod_face c j (z₁ c).property)
      (flatLogMod_face c j (z₂ c).property), smul_add, sum_add_distrib]
  map_smul' f z := by
    simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun c _ ↦ sum_congr rfl fun j _ ↦ by
      rw [monoGen_smul f (flatLogMod_face c j (z c).property), smul_smul, mul_comm, ← smul_smul]
private lemma chainBoundary_monoGen {u : Fin (q + 2) → Flat A} (hu_mono : Monotone u)
    (hu_lt : u (Fin.last q).castSucc < ⊤) (hu_top : u (Fin.last (q + 1)) = ⊤)
    {η : RegForm K ℓ p} (hη : η ∈ flatLogMod A p (u 0)) :
    chainBoundary A p q (monoGen A p (q + 1) u η) =
      ∑ j : Fin (q + 1), sgn K ℓ j.val • monoGen A p q (u ∘ j.castSucc.succAbove) η := by
  classical by_cases hsm : StrictMono u
  · let c₀ : TopChain A (q + 1) := ⟨u, hsm, hu_top⟩; change ∑ c : TopChain A (q + 1), _ = _
    rw [sum_eq_single c₀ (fun c _ hne ↦ sum_eq_zero fun _ _ ↦ by
        rw [monoGen_apply_ne _ (fun h ↦ hne (Subtype.ext h)), monoGen_zero, smul_zero])
      (fun h ↦ (h (mem_univ c₀)).elim)]
    exact sum_congr rfl fun _ _ ↦ by rw [monoGen_apply_self (c := c₀) rfl hη]
  · rw [monoGen_eq_zero_of_not_strictMono hsm, map_zero]
    obtain ⟨k, hk⟩ : ∃ k : Fin (q + 1), u k.castSucc = u k.succ := by_contra fun hall ↦ by
      push Not at hall; exact hsm fun a b hab ↦ lt_of_lt_of_le (lt_of_le_of_ne
        (hu_mono (Fin.le_def.mpr (show a.val ≤ a.val + 1 by omega))) (hall ⟨a.val, by omega⟩))
        (hu_mono (Fin.le_def.mpr (show a.val + 1 ≤ b.val by omega)))
    have hklt : k.val < q := by_contra fun _ ↦ ne_of_lt hu_lt <| by
      rwa [show k = Fin.last q from Fin.ext (by simp; omega),
        show (Fin.last q).succ = Fin.last (q + 1) from rfl, hu_top] at hk
    let k' : Fin (q + 1) := ⟨k.val + 1, by omega⟩
    have hface_eq : u ∘ k.castSucc.succAbove = u ∘ k'.castSucc.succAbove := funext fun r ↦ by
      dsimp only [Function.comp]; by_cases hr : r.val = k.val
      · rw [show k.castSucc.succAbove r = k.succ from Fin.ext (by simp [val_succAbove, hr]),
          show k'.castSucc.succAbove r = k.castSucc from Fin.ext (by simp [val_succAbove, k', hr]),
          hk]
      · exact congrArg u (Fin.ext (by
          simp only [val_succAbove, Fin.val_castSucc, k']; split_ifs <;> omega))
    symm; rw [← sum_subset (subset_univ ({k, k'} : Finset (Fin (q + 1))))]
    · rw [sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [k'] at this; omega), hface_eq,
        ← add_smul, show (k' : ℕ) = (k : ℕ) + 1 from rfl, sgn_succ, add_neg_cancel, zero_smul]
    · intro j _ hj; simp only [mem_insert, mem_singleton, not_or] at hj
      have : j.val ≠ k.val := fun h ↦ hj.1 (Fin.ext h); have : j.val ≠ k.val + 1 :=
          fun h ↦ hj.2 (Fin.ext h)
      refine (monoGen_eq_zero_of_not_strictMono (fun h ↦ ?_) η).symm ▸ smul_zero _
      let r₁ : Fin (q + 1) := ⟨if j.val < k.val then k.val - 1 else k.val, by split_ifs <;> omega⟩
      let r₂ : Fin (q + 1) := ⟨r₁.val + 1, by dsimp [r₁]; split_ifs <;> omega⟩
      have hlt := h (Fin.lt_def.mpr (show r₁.val < r₂.val by simp [r₂])); dsimp at hlt
      rw [show j.castSucc.succAbove r₁ = k.castSucc from Fin.ext (by
            simp only [val_succAbove, Fin.val_castSucc, r₁]; split_ifs <;> omega),
        show j.castSucc.succAbove r₂ = k.succ from Fin.ext (by
            simp only [val_succAbove, Fin.val_castSucc, Fin.val_succ, r₂, r₁]; split_ifs <;> omega),
        hk] at hlt; exact lt_irrefl _ hlt
private lemma chainBoundary_comp_self (A : Arr K ℓ) (p q : ℕ) (z : ChainMod A p (q + 2)) :
    chainBoundary A p q (chainBoundary A p (q + 1) z) = 0 := by
  classical rw [chainMod_eq_sum_monoGen z, map_sum, map_sum]; refine sum_eq_zero fun c _ ↦ ?_
  rw [chainBoundary_monoGen c.property.1.monotone (topChain_last_castSucc_lt c) c.property.2
      (z c).property, map_sum]
  let G : Fin (q + 2) × Fin (q + 1) → ChainMod A p q := fun x ↦ sgn K ℓ (x.1.val + x.2.val) •
    monoGen A p q (c.val ∘ x.1.castSucc.succAbove ∘ x.2.castSucc.succAbove) (z c).val
  have hterm (j : Fin (q + 2)) : chainBoundary A p q (sgn K ℓ j.val •
      monoGen A p (q + 1) (c.val ∘ j.castSucc.succAbove) (z c).val) = ∑ i, G (j, i) := by
    let cj := faceChain c j
    rw [map_smul, show monoGen A p (q + 1) (c.val ∘ j.castSucc.succAbove) (z c).val =
        monoGen A p (q + 1) cj.val (z c).val from rfl,
      chainBoundary_monoGen cj.property.1.monotone (topChain_last_castSucc_lt cj) cj.property.2
        (flatLogMod_face c j (z c).property), smul_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [smul_smul, sgn_add]; rfl
  simp_rw [hterm]; rw [← Fintype.sum_prod_type', ← sum_filter_add_sum_filter_not univ
    (fun x : Fin (q + 2) × Fin (q +
        1) ↦ x.2.val < x.1.val), add_eq_zero_iff_eq_neg, ← sum_neg_distrib]
  refine sum_bij (fun x hx ↦ (x.2.castSucc, ⟨x.1.val - 1, by have := (mem_filter.mp hx).2; omega⟩))
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; simp; omega⟩)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      have := (mem_filter.mp hx₁).2; have := (mem_filter.mp hx₂).2
      have hf := congrArg (fun y ↦ y.1.val) h; have hs := congrArg (fun y ↦ y.2.val) h
      simp only [Fin.val_castSucc] at hf hs; exact Prod.ext (Fin.ext (by omega)) (Fin.ext hf))
    (fun y hy ↦ ⟨(y.2.succ, ⟨y.1.val, by have := (mem_filter.mp hy).2; simp at this; omega⟩),
      mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hy).2; simp at this ⊢; omega⟩,
      Prod.ext (Fin.ext rfl) (Fin.ext (by simp))⟩)
    (fun x hx ↦ by
      have hlt := (mem_filter.mp hx).2; dsimp only [G]
      let k : Fin (q + 1) := ⟨x.1.val - 1, by omega⟩
      rw [show c.val ∘ x.1.castSucc.succAbove ∘ x.2.castSucc.succAbove =
          c.val ∘ x.2.castSucc.castSucc.succAbove ∘ k.castSucc.succAbove
        from funext fun r ↦ congrArg c.val (Fin.ext (by
          simp only [Function.comp, val_succAbove, Fin.val_castSucc, k]; split_ifs <;> omega)),
        ← neg_smul]; congr 1; simp only [Fin.val_castSucc]
      rw [show x.1.val + x.2.val = (x.2.val + (x.1.val - 1)) + 1 by omega, sgn_succ])
private noncomputable def prism (c : TopChain A q) (Y : Flat A) (j : Fin (q + 1)) :
    Fin (q + 2) → Flat A :=
  fun r ↦ if h : r.val ≤ j.val then c.val ⟨r.val, by omega⟩ ⊓ Y else c.val ⟨r.val - 1, by omega⟩
private lemma prism_mono (c : TopChain A q) (Y : Flat A) (j : Fin (q + 1)) :
    Monotone (prism c Y j) := fun r₁ r₂ h ↦ by
  have hle : r₁.val ≤ r₂.val := h; dsimp only [prism]; split_ifs with h1 h2 h2
  · exact inf_le_inf_right Y (c.property.1.monotone (Fin.le_def.mpr hle))
  · exact inf_le_left.trans (c.property.1.monotone (Fin.le_def.mpr (show r₁.val ≤
      r₂.val - 1 by omega)))
  · omega
  · exact c.property.1.monotone (Fin.le_def.mpr (show r₁.val - 1 ≤ r₂.val - 1 by omega))
private lemma prism_last_castSucc_lt (c : TopChain A q) {Y : Flat A} (hY : Y < ⊤)
    (j : Fin (q + 1)) : prism c Y j (Fin.last q).castSucc < ⊤ := by
  dsimp only [prism]; split_ifs with h
  · rw [show (⟨((Fin.last q).castSucc : ℕ), _⟩ : Fin (q + 1)) = Fin.last q from Fin.ext (by simp),
      c.property.2, top_inf_eq]; exact hY
  · exact lt_of_lt_of_eq (c.property.1 (Fin.lt_def.mpr (show ((Fin.last q).castSucc : ℕ) - 1 <
      (Fin.last q : ℕ) by simp only [Fin.val_castSucc, Fin.val_last] at h ⊢; omega))) c.property.2
private lemma prism_last (c : TopChain A q) (Y : Flat A) (j : Fin (q + 1)) :
    prism c Y j (Fin.last (q + 1)) = ⊤ := by
  dsimp only [prism]; rw [dite_eq_right (by simp; omega),
    show (⟨(Fin.last (q + 1) : ℕ) - 1, _⟩ : Fin (q + 1)) =
        Fin.last q from Fin.ext (by simp), c.property.2]
private noncomputable def prismHomotopy (A : Arr K ℓ) (p q : ℕ) (Y : Flat A) (s : Poly K ℓ)
    (hs : PrismHyp A p Y s) : ChainMod A p q →ₗ[Poly K ℓ] ChainMod A p (q + 1) where
  toFun z := ∑ c : TopChain A q, ∑ j : Fin (q + 1),
    sgn K ℓ j.val • monoGen A p (q + 1) (prism c Y j) (s • (z c).val)
  map_add' z₁ z₂ := by
    simp only [Pi.add_apply, Submodule.coe_add, smul_add]
    have hp0 (c : TopChain A q) (j : Fin (q + 1)) : prism c Y j 0 = c.val 0 ⊓ Y := by simp [prism]
    simp_rw [fun c j ↦ monoGen_add (hp0 c j ▸ hs _ _ (z₁ c).property)
      (hp0 c j ▸ hs _ _ (z₂ c).property), smul_add, sum_add_distrib]
  map_smul' f z := by
    simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun c _ ↦ sum_congr rfl fun j _ ↦ by
      rw [smul_smul, mul_comm s f, ← smul_smul,
        monoGen_smul f ((show prism c Y j 0 = c.val 0 ⊓ Y by simp [prism]) ▸ hs _ _ (z c).property),
        smul_smul, mul_comm, ← smul_smul]
private lemma prismHomotopy_monoGen {Y : Flat A} {s : Poly K ℓ} (hs : PrismHyp A p Y s)
    (c : TopChain A q) {η : RegForm K ℓ p} (hη : η ∈ flatLogMod A p (c.val 0)) :
    prismHomotopy A p q Y s hs (monoGen A p q c.val η) =
      ∑ j : Fin (q + 1), sgn K ℓ j.val • monoGen A p (q + 1) (prism c Y j) (s • η) := by
  change ∑ d : TopChain A q, _ = _
  rw [sum_eq_single c (fun d _ hne ↦ sum_eq_zero fun _ _ ↦ by
      rw [monoGen_apply_ne _ (fun h ↦ hne (Subtype.ext h)), smul_zero, monoGen_zero, smul_zero])
    (fun h ↦ (h (mem_univ c)).elim)]
  exact sum_congr rfl fun _ _ ↦ by rw [monoGen_apply_self rfl hη]
private lemma prismHomotopy_zero {Y : Flat A} (hY : Y < ⊤) {s : Poly K ℓ} (hs : PrismHyp A p Y s)
    (z : ChainMod A p 0) : chainBoundary A p 0 (prismHomotopy A p 0 Y s hs z) = s • z := by
  conv_lhs => rw [chainMod_eq_sum_monoGen z]
  conv_rhs => rw [chainMod_eq_sum_monoGen z, smul_sum]
  rw [map_sum, map_sum]; refine sum_congr rfl fun c _ ↦ ?_
  rw [prismHomotopy_monoGen hs c (z c).property, Fin.sum_univ_one]
  simp only [sgn, Fin.val_zero, pow_zero, one_smul]
  rw [chainBoundary_monoGen (prism_mono c Y 0) (prism_last_castSucc_lt c hY 0) (prism_last c Y 0)
    (by simpa [prism] using hs _ _ (z c).property), Fin.sum_univ_one]
  simp only [sgn, Fin.val_zero, pow_zero, one_smul,
    show prism c Y 0 ∘ (0 : Fin 1).castSucc.succAbove = c.val from funext fun r ↦ by
      rw [Fin.eq_zero r]; simp [prism], monoGen_smul s (z c).property]
private lemma prismHomotopy_succ {Y : Flat A} (hY : Y < ⊤) {s : Poly K ℓ} (hs : PrismHyp A p Y s)
    (z : ChainMod A p (q + 1)) : chainBoundary A p (q + 1) (prismHomotopy A p (q + 1) Y s hs z) +
      prismHomotopy A p q Y s hs (chainBoundary A p q z) = s • z := by
  classical
  conv_lhs => rw [chainMod_eq_sum_monoGen z]
  conv_rhs => rw [chainMod_eq_sum_monoGen z, smul_sum]
  rw [map_sum, map_sum, map_sum, map_sum, ← sum_add_distrib]; refine sum_congr rfl fun c _ ↦ ?_
  let η := (z c).val; have hη : η ∈ flatLogMod A p (c.val 0) := (z c).property
  let F : Fin (q + 2) × Fin (q + 2) → ChainMod A p (q + 1) := fun x ↦
    sgn K ℓ (x.1.val + x.2.val) • monoGen A p (q +
        1) (prism c Y x.1 ∘ x.2.castSucc.succAbove) (s • η)
  have h1 : chainBoundary A p (q + 1)
      (prismHomotopy A p (q + 1) Y s hs (monoGen A p (q + 1) c.val η)) = ∑ x, F x := by
    rw [prismHomotopy_monoGen hs c hη, map_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ ↦ by
      rw [map_smul, chainBoundary_monoGen (prism_mono c Y j) (prism_last_castSucc_lt c hY j)
        (prism_last c Y j) (by simpa [prism] using hs _ _ hη), smul_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [smul_smul, sgn_add]
  have h2 : prismHomotopy A p q Y s hs (chainBoundary A p q (monoGen A p (q + 1) c.val η)) =
      ∑ y : Fin (q + 1) × Fin (q + 1), sgn K ℓ (y.1.val + y.2.val) •
        monoGen A p (q + 1) (prism (faceChain c y.1) Y y.2) (s • η) := by
    rw [chainBoundary_monoGen c.property.1.monotone (topChain_last_castSucc_lt c) c.property.2 hη,
      map_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun f _ ↦ by
      rw [map_smul, show monoGen A p q (c.val ∘ f.castSucc.succAbove) η =
          monoGen A p q (faceChain c f).val η from rfl,
        prismHomotopy_monoGen hs (faceChain c f) (flatLogMod_face c f hη), smul_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [smul_smul, sgn_add]
  let p_off : Fin (q + 2) × Fin (q + 2) → Prop := fun x ↦ x.2.val < x.1.val ∨ x.1.val + 1 < x.2.val
  let S_off := univ.filter p_off; let S_diag := univ.filter fun x ↦ ¬ p_off x
  have hoff : ∑ x ∈ S_off, F x = -∑ y : Fin (q + 1) × Fin (q + 1), sgn K ℓ (y.1.val + y.2.val) •
      monoGen A p (q + 1) (prism (faceChain c y.1) Y y.2) (s • η) := by
    rw [← sum_neg_distrib]; symm
    refine sum_bij (fun y _ ↦
        if y.1.val ≤ y.2.val then (y.2.succ, y.1.castSucc) else (y.2.castSucc, y.1.succ))
      (fun _ _ ↦ by split_ifs <;> exact mem_filter.mpr ⟨mem_univ _, by simp [p_off]; omega⟩)
      (fun y₁ _ y₂ _ h ↦ by
        have hf := congrArg (fun x ↦ x.1.val) h; have hs := congrArg (fun x ↦ x.2.val) h
        split_ifs at h hf hs <;> simp at hf hs <;>
          first | omega | exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun x hx ↦ (mem_filter.mp hx).2.elim
        (fun hlt ↦ ⟨(⟨x.2.val, by omega⟩, ⟨x.1.val - 1, by omega⟩), mem_univ _, by
          rw [ite_eq_left (by simp; omega)]
          exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext rfl)⟩)
        fun hgt ↦ ⟨(⟨x.2.val - 1, by omega⟩, ⟨x.1.val, by omega⟩), mem_univ _, by
          rw [ite_eq_right (by simp; omega)]
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp; omega))⟩)
      (fun y _ ↦ by
        dsimp only [F]; split_ifs with h
        · rw [show prism (faceChain c y.1) Y y.2 =
              prism c Y y.2.succ ∘ y.1.castSucc.castSucc.succAbove from funext fun r ↦ by
            dsimp only [Function.comp, prism, faceChain]
            have hv := val_succAbove y.1.castSucc.castSucc r; simp only [Fin.val_castSucc] at hv
            split_ifs with h1 h2 h2
            · congr 1; exact congrArg c.val (Fin.ext
                (by simp only [val_succAbove, Fin.val_castSucc]))
            · simp only [hv, Fin.val_succ] at h2; split_ifs at h2 <;> omega
            · simp only [hv, Fin.val_succ] at h2; split_ifs at h2 <;> omega
            · exact congrArg c.val (Fin.ext (by
                simp only [val_succAbove, Fin.val_castSucc]; split_ifs <;> omega)),
            ← neg_smul]; congr 1; simp only [Fin.val_succ, Fin.val_castSucc]
          rw [show y.2.val + 1 + y.1.val = (y.1.val + y.2.val) + 1 by omega, sgn_succ]
        · rw [show prism (faceChain c y.1) Y y.2 =
              prism c Y y.2.castSucc ∘ y.1.succ.castSucc.succAbove from funext fun r ↦ by
            dsimp only [Function.comp, prism, faceChain]
            have hv := val_succAbove y.1.succ.castSucc r
            simp only [Fin.val_castSucc, Fin.val_succ] at hv
            split_ifs with h1 h2 h2
            · congr 1; exact congrArg c.val (Fin.ext (by
                simp only [val_succAbove, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega))
            · simp only [hv, Fin.val_castSucc] at h2; split_ifs at h2 <;> omega
            · simp only [hv, Fin.val_castSucc] at h2; split_ifs at h2 <;> omega
            · exact congrArg c.val (Fin.ext (by
                simp only [val_succAbove, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)),
            ← neg_smul]; congr 1; simp only [Fin.val_succ, Fin.val_castSucc]
          rw [show y.2.val + (y.1.val + 1) = (y.1.val + y.2.val) + 1 by omega, sgn_succ])
  have hdiag : ∑ x ∈ S_diag, F x = s • monoGen A p (q + 1) c.val η := by
    rw [← sum_filter_add_sum_filter_not S_diag (fun x ↦ x.1 = x.2),
      show ∑ x ∈ S_diag.filter (fun x ↦ x.1 = x.2), F x = ∑ i : Fin (q + 2), F (i, i) from
        (sum_bij (fun i _ ↦ (i, i)) (fun _ _ ↦ mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, by simp [p_off]⟩, rfl⟩) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
          (fun x hx ↦ ⟨x.1, mem_univ _, Prod.ext rfl (mem_filter.mp hx).2⟩) fun _ _ ↦ rfl).symm,
      show ∑ x ∈ S_diag.filter (fun x ↦ ¬ x.1 = x.2), F x =
          ∑ k : Fin (q + 1), F (k.castSucc, k.succ) from
        (sum_bij (fun k _ ↦ (k.castSucc, k.succ)) (fun _ _ ↦ mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, by simp [p_off, Fin.castSucc_le_succ]⟩,
            fun h ↦ by have := congrArg Fin.val h; simp at this⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective _ (Prod.mk.inj h).1)
          (fun x hx ↦ by
            have hsd := (mem_filter.mp (mem_filter.mp hx).1).2
            have : x.1.val ≠ x.2.val := fun h ↦ (mem_filter.mp hx).2 (Fin.ext h)
            exact ⟨⟨x.1.val, by simp [p_off] at hsd; omega⟩, mem_univ _,
              Prod.ext (Fin.ext rfl) (Fin.ext (by simp [p_off] at hsd ⊢; omega))⟩)
          fun _ _ ↦ rfl).symm, Fin.sum_univ_succ, add_assoc, ← sum_add_distrib]
    have h0 : F (0, 0) = s • monoGen A p (q + 1) c.val η := by
      simp only [F, sgn, Fin.val_zero, add_zero, pow_zero, one_smul, monoGen_smul s hη,
        show prism c Y 0 ∘ (0 : Fin (q + 2)).castSucc.succAbove = c.val from funext fun r ↦ by
          dsimp only [Function.comp, prism]
          rw [dite_eq_right (show ¬ ((0 : Fin (q + 2)).castSucc.succAbove r : ℕ) ≤
            (0 : Fin (q + 2)).val by simp)]; exact congrArg c.val (Fin.ext (by simp))]
    have hcancel (k : Fin (q + 1)) : F (k.succ, k.succ) + F (k.castSucc, k.succ) = 0 := by
      dsimp only [F]; rw [show prism c Y k.succ ∘ k.succ.castSucc.succAbove =
          prism c Y k.castSucc ∘ k.succ.castSucc.succAbove from funext fun r ↦ by
        dsimp only [Function.comp, prism]
        have hv := val_succAbove k.succ.castSucc r; simp only [Fin.val_castSucc, Fin.val_succ] at hv
        split_ifs with h1 h2 h2 <;> try rfl
        all_goals
          simp only [hv, Fin.val_succ, Fin.val_castSucc] at h1 h2; split_ifs at h1 h2 <;> omega,
        ← add_smul, show k.succ.val + k.succ.val = (k.castSucc.val + k.succ.val) + 1 by simp; omega,
        sgn_succ, neg_add_cancel, zero_smul]
    simp [h0, hcancel]
  rw [h1, h2, ← sum_filter_add_sum_filter_not univ p_off F, hoff, hdiag]; abel
private lemma exists_primeFlat_homotopy (hEss : IsEssentialCentral A)
    (𝔭 : Ideal (Poly K ℓ)) (h𝔭 : 𝔭.IsPrime) {i : Fin ℓ} (hi : (X i : Poly K ℓ) ∉ 𝔭) :
    ∃ (Y : Flat A) (s : Poly K ℓ), Y < ⊤ ∧ s ∉ 𝔭 ∧ ∀ (X : Flat A) (η : RegForm K ℓ p),
      η ∈ flatLogMod A p X → s • η ∈ flatLogMod A p (X ⊓ Y) := by
  classical
  let B := A.filter fun H ↦ linearPoly H.rep ∈ 𝔭
  let W : Subspace K (Dual K (Fin ℓ → K)) := Submodule.span K (B.image (fun J ↦ J.rep) : Set _)
  have hco : W.dualCoannihilator = center B := by
    ext v; simp only [Submodule.mem_dualCoannihilator, mem_center_iff, W]
    refine ⟨fun hv J hJ ↦ mem_hyperplane_iff_rep.mpr
      (hv J.rep (Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ hJ)))),
      fun hv φ hφ ↦ Submodule.span_induction (fun _ h ↦ by
        obtain ⟨J, hJB, rfl⟩ := mem_image.mp (mem_coe.mp h)
        exact mem_hyperplane_iff_rep.mp (hv J hJB)) (by simp)
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hφ⟩
  have hda : W = W.dualCoannihilator.dualAnnihilator := Submodule.eq_of_le_of_finrank_eq
    (Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mpr le_rfl) (by
      have := Subspace.finrank_add_finrank_dualCoannihilator_eq W
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq W.dualCoannihilator; omega)
  have hW_mem (φ) (hφ : φ ∈ W) : linearPoly φ ∈ 𝔭 := Submodule.span_induction
    (fun _ h ↦ by obtain ⟨J, hJB, rfl⟩ := mem_image.mp (mem_coe.mp h); exact (mem_filter.mp hJB).2)
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [linearPoly_add]; exact 𝔭.add_mem ha hb)
    (fun _ _ _ ha ↦ by rw [linearPoly_smul]; exact 𝔭.mul_mem_left _ ha) hφ
  let Y : Flat A :=
    ⟨OrderDual.toDual (center B), mem_flatFinset_iff.mpr ⟨B, filter_subset _ A, rfl⟩⟩
  have hlocY : localize A Y.subspace = B := by
    ext H; rw [mem_localize_iff]
    exact ⟨fun ⟨hHA, hle⟩ ↦ mem_filter.mpr ⟨hHA, hW_mem H.rep (by
        rw [hda, Submodule.mem_dualAnnihilator, hco]
        exact fun v hv ↦ mem_hyperplane_iff_rep.mp (hle hv))⟩,
      fun hHB ↦ ⟨(mem_filter.mp hHB).1, center_le_hyperplane hHB⟩⟩
  have hYlt : Y < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hi <| by
    simpa [linearPoly_proj] using hW_mem (LinearMap.proj i) ((show W = ⊤ by
      rw [hda, hco, show center B = Y.subspace from rfl, htop, Flat.subspace_top,
        (isEssentialCentral_def A).mp hEss, Submodule.dualAnnihilator_bot]) ▸ trivial)
  have hs : definingPoly (A \ B) ∉ 𝔭 := fun hm ↦ by
    rw [definingPoly_def (A \ B)] at hm
    obtain ⟨H, hH, hH𝔭⟩ := (Ideal.IsPrime.prod_mem_iff (hp := h𝔭)).mp hm
    exact (mem_sdiff.mp hH).2 (mem_filter.mpr ⟨(mem_sdiff.mp hH).1, hH𝔭⟩)
  refine ⟨Y, definingPoly (A \ B), hYlt, hs, fun X η hη ↦ ⟨fun H hH v hv ↦ ?_, fun H hHA hH v ↦ ?_⟩⟩
  · rw [Flat.localize_inf, mem_inter] at hH; exact dvd_mul_of_dvd_right (hη.1 H hH.1 v hv) _
  · rw [Flat.localize_inf, hlocY, mem_inter, not_and_or] at hH
    exact hH.elim (fun hX ↦ dvd_mul_of_dvd_right (hη.2 H hHA hX v) _) fun hB ↦ dvd_mul_of_dvd_left
      (finset_prod_linearPoly_dvd_iff.mp dvd_rfl H (mem_sdiff.mpr ⟨hHA, hB⟩)) _
private noncomputable def homogComponentChain (k : ℕ) : ChainMod A p q →+ ChainMod A p q where
  toFun z c := ⟨homogComponentForm k (z c).val, homogComponentForm_mem_logFormSubmodule
      (z c).property k⟩
  map_zero' := funext fun _ ↦ Subtype.ext (map_zero _)
  map_add' _ _ := funext fun _ ↦ Subtype.ext (map_add _ _ _)
private def IsHomogChain (k : ℕ) (z : ChainMod A p q) : Prop := ∀ c, IsHomogForm k (z c).val
private lemma homogComponentChain_chainBoundary (k : ℕ) (z : ChainMod A p (q + 1)) :
    homogComponentChain k (chainBoundary A p q z) =
      chainBoundary A p q (homogComponentChain k z) := by
  change homogComponentChain k (∑ c : TopChain A (q + 1), ∑ j : Fin (q + 1), _) =
    ∑ c : TopChain A (q + 1), ∑ j : Fin (q + 1), _
  simp_rw [map_sum]; refine sum_congr rfl fun c _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← monoGen_smul _ (flatLogMod_face c j (z c).property)]
  have hmono (u : Fin (q + 1) → Flat A) {η : RegForm K ℓ p} (hη : η ∈ flatLogMod A p (u 0)) :
      homogComponentChain k (monoGen A p q u η) = monoGen A p q u (homogComponentForm k η) :=
    funext fun c' ↦ Subtype.ext (show homogComponentForm k (monoGen A p q u η c').val = _ by
      by_cases hc : c'.val = u <;>
        [rw [monoGen_apply_self hc hη, monoGen_apply_self hc
          (homogComponentForm_mem_logFormSubmodule hη k)];
         rw [monoGen_apply_ne _ hc, monoGen_apply_ne _ hc, map_zero]])
  have hC (a : K) (ξ : RegForm K ℓ p) : (C a : Poly K ℓ) • ξ = a • ξ :=
    AlternatingMap.ext fun _ ↦ by simp [MvPolynomial.smul_eq_C_mul]
  rw [hmono _ ((flatLogMod A p _).smul_mem _ (flatLogMod_face c j (z c).property)),
    show sgn K ℓ j.val = C ((-1 : K) ^ (j : ℕ)) by simp [sgn, map_pow], hC, map_smul, ← hC,
    monoGen_smul _ (homogComponentForm_mem_logFormSubmodule (flatLogMod_face c j
        (z c).property) k)]; rfl
private lemma exists_deg_bound_mem_of_prime_annihilator (hℓ : 0 < ℓ)
    {M N : Submodule (Poly K ℓ) (ChainMod A p q)}
    (hM_hom : ∀ z ∈ M, ∀ k, homogComponentChain k z ∈ M)
    (hloc : ∀ z ∈ M, ∀ (𝔭 : Ideal (Poly K ℓ)), 𝔭.IsPrime →
      ∀ i : Fin ℓ, (X i : Poly K ℓ) ∉ 𝔭 → ∃ s ∉ 𝔭, s • z ∈ N) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ z ∈ M, IsHomogChain k z → z ∈ N := by
  classical
  have : IsNoetherian (Poly K ℓ) (RegForm K ℓ p) :=
    isNoetherian_of_linearEquiv (regFormEquivFun (K := K) (ℓ := ℓ) (p := p)).symm
  have : IsNoetherian (Poly K ℓ) (ChainMod A p q) := isNoetherian_pi
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian M
  let maxDeg : ChainMod A p q → ℕ := fun g ↦ univ.sup fun c : TopChain A q ↦
    univ.sup fun I : SubsetIdx ℓ p ↦ ((g c).val (stdTuple I)).totalDegree
  let H : Finset (ℕ × ChainMod A p q) :=
    G.biUnion fun g ↦ (range (maxDeg g + 1)).image fun d ↦ (d, homogComponentChain d g)
  have hH_mem (x) (hx : x ∈ H) : x.2 ∈ M ∧ IsHomogChain x.1 x.2 := by
    obtain ⟨g, hgG, hx'⟩ := mem_biUnion.mp hx; obtain ⟨d, _, rfl⟩ := mem_image.mp hx'
    exact ⟨hM_hom g (hG ▸ Submodule.subset_span hgG) d, fun _ ↦ isHomogForm_homogComponentForm d _⟩
  have hspanH : M ≤ Submodule.span (Poly K ℓ) (Set.range fun y : {y // y ∈ H} ↦ y.val.2) := by
    rw [← hG, Submodule.span_le]; intro g hgG
    rw [show g = ∑ d ∈ range (maxDeg g + 1), homogComponentChain d g from funext fun c ↦
      Subtype.ext (by
        rw [Finset.sum_apply, Submodule.coe_sum, ← sum_homogComponentForm (g c).val]
        refine sum_subset (f :=
            fun d ↦ homogComponentForm d (g c).val) (range_mono (Nat.succ_le_succ
          (le_sup (f := fun c : TopChain A q ↦ univ.sup fun I : SubsetIdx ℓ p ↦
            ((g c).val (stdTuple I)).totalDegree) (mem_univ c)))) fun d _ hd ↦ regForm_ext_stdTuple
          fun I ↦ by
            rw [homogComponentForm_stdTuple, zero_apply]
            have := le_sup (f := fun J : SubsetIdx ℓ p ↦ ((g c).val (stdTuple J)).totalDegree)
              (mem_univ I)
            exact MvPolynomial.homogeneousComponent_eq_zero d _ (by rw [mem_range] at hd; omega))]
    exact Submodule.sum_mem _ fun d hd ↦ Submodule.subset_span
      ⟨⟨(d, homogComponentChain d g), mem_biUnion.mpr ⟨g, hgG, mem_image.mpr ⟨d, hd, rfl⟩⟩⟩, rfl⟩
  have hpow (x) (hx : x ∈ H) (i : Fin ℓ) : ∃ n : ℕ, (X i : Poly K ℓ) ^ n • x.2 ∈ N := by
    let I : Ideal (Poly K ℓ) :=
      { carrier := {f | f • x.2 ∈ N}
        add_mem' := fun h₁ h₂ ↦ show (_ + _) • x.2 ∈ N by rw [add_smul]; exact N.add_mem h₁ h₂
        zero_mem' := show (0 : Poly K ℓ) • x.2 ∈ N by simp
        smul_mem' := fun c _ h ↦ show (c * _) • x.2 ∈ N by rw [mul_smul]; exact N.smul_mem c h }
    change (X i : Poly K ℓ) ∈ I.radical; rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.mpr fun 𝔭 ⟨hI𝔭, h𝔭⟩ ↦ by_contra fun hXi ↦ by
      obtain ⟨s, hs𝔭, hsN⟩ := hloc x.2 (hH_mem x hx).1 𝔭 h𝔭 i hXi; exact hs𝔭 (hI𝔭 hsN)
  choose n hn using fun (x : {y // y ∈ H}) (i : Fin ℓ) ↦ hpow x.val x.property i
  let N₀ := 1 + univ.sup fun y : {y // y ∈ H} × Fin ℓ ↦ n y.1 y.2
  let D := H.sup Prod.fst; refine ⟨D + ℓ * N₀, fun k hk z hzM hzk ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspanH hzM)
  rw [show z = ∑ y ∈ c.support, homogeneousComponent (k - y.val.1) (c y) • y.val.2 by
    have hcomp := congrArg (homogComponentChain k) hc.symm
    rw [show homogComponentChain k z = z from funext fun a ↦ Subtype.ext
      (homogComponentForm_of_isHomogForm (hzk a)), Finsupp.sum, map_sum] at hcomp
    rw [hcomp]; exact sum_congr rfl fun y _ ↦ funext fun a ↦ Subtype.ext (by
      change homogComponentForm k (c y • (y.val.2 a).val) = _
      rw [homogComponentForm_smul_of_isHomogForm k (c y) ((hH_mem y.val y.property).2 a),
        ite_eq_left ((le_sup (f := Prod.fst) y.property).trans (by omega))]; rfl)]
  refine Submodule.sum_mem _ fun y _ ↦ ?_; set f := homogeneousComponent (k - y.val.1) (c y)
  have hyle : y.val.1 ≤ D := le_sup (f := Prod.fst) y.property
  rw [f.as_sum, sum_smul]; refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hwt : ∑ i : Fin ℓ, m i = k - y.val.1 := by
    have hd := MvPolynomial.homogeneousComponent_isHomogeneous (k - y.val.1) (c y)
      (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd
  obtain ⟨i, hi⟩ : ∃ i : Fin ℓ, N₀ ≤ m i := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin ℓ, m i ≤ ℓ * (N₀ - 1) := by
      simpa [smul_eq_mul] using sum_le_sum (s := (univ : Finset (Fin ℓ))) fun i _ ↦
        (by have := hall i; omega : m i ≤ N₀ - 1)
    have : ℓ * (N₀ - 1) + ℓ = ℓ * N₀ := by rw [← mul_add_one]; congr 1; omega
    omega
  have hnle : n y i ≤ m i :=
    (le_sup (f := fun z : {y // y ∈ H} × Fin ℓ ↦ n z.1 z.2) (mem_univ (y, i))).trans (by omega)
  let r : Poly K ℓ := MvPolynomial.monomial (m - Finsupp.single i (n y i)) (f.coeff m)
  rw [show MvPolynomial.monomial m (f.coeff m) = (X i : Poly K ℓ) ^ (n y i) * r by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      show Finsupp.single i (n y i) + (m - Finsupp.single i (n y i)) = m from Finsupp.ext fun j ↦ by
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h <;> [subst h; skip] <;> omega], mul_comm, mul_smul]
  exact N.smul_mem r (hn y i)
private lemma philip_hall_topChain [DecidableEq (Flat A)] (X : Flat A) :
    ∑ q ∈ range (Fintype.card (Flat A) + 1),
      (-1 : ℤ) ^ q * ((univ.filter fun c : TopChain A q ↦ c.val 0 = X).card : ℤ) =
          mobius A X ⊤ := by
  set R := Fintype.card (Flat A)
  let N (q : ℕ) (Y : Flat A) := (univ.filter fun c : TopChain A q ↦ c.val 0 = Y).card
  have hvanish (Y : Flat A) : N R Y = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c _ _ ↦ by
    have := Fintype.card_le_of_injective c.val c.property.1.injective; simp at this; omega)
  suffices haux : ∀ n, ∀ X : Flat A, (Icc X ⊤).card = n →
      ∑ q ∈ range (R + 1), (-1 : ℤ) ^ q * (N q X : ℤ) = mobius A X ⊤ from haux _ X rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hcard; by_cases hX : X = ⊤
    · subst hX
      have h0 : N 0 ⊤ = 1 := card_eq_one.mpr ⟨⟨fun _ ↦ ⊤, fun a b hab ↦
          ((ne_of_lt hab) (Fin.eq_zero a ▸ (Fin.eq_zero b).symm)).elim, rfl⟩, by
            ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun _ ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact c.property.2),
              fun h ↦ by rw [h]⟩⟩
      have hpos (q) (hq : 0 < q) : N q ⊤ = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr
        fun c _ hc0 ↦ lt_irrefl ⊤ (hc0 ▸ c.property.2 ▸ c.property.1
          (Fin.lt_def.mpr (show (0 : Fin (q + 1)).val < (Fin.last q).val by simpa using hq))))
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos R))
        (fun q _ hq ↦ by rw [hpos q (Nat.pos_of_ne_zero hq)]; simp), h0, mobius_self]; simp
    · have hXlt : X < ⊤ := lt_of_le_of_ne le_top hX
      have h0 : N 0 X = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr
        fun c _ hc0 ↦ hX (hc0.symm.trans c.property.2))
      have hsucc (q) : N (q + 1) X = ∑ Y ∈ Ioc X ⊤, N q Y := by
        rw [← card_biUnion (fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
        exact card_bij (fun c _ ↦ faceChain c 0)
          (fun c hc ↦ mem_biUnion.mpr ⟨c.val 1, mem_Ioc.mpr
            ⟨(mem_filter.mp hc).2 ▸ c.property.1 (Fin.lt_def.mpr (by simp)), le_top⟩,
            mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
          (fun c₁ hc₁ c₂ hc₂ heq ↦ Subtype.ext (funext fun i ↦ Fin.cases
            ((mem_filter.mp hc₁).2.trans (mem_filter.mp hc₂).2.symm)
            (fun j ↦ congrFun (congrArg Subtype.val heq) j) i))
          (fun c' hc' ↦ by
            obtain ⟨Y, hY, hc'Y⟩ := mem_biUnion.mp hc'
            exact ⟨⟨Fin.cons X c'.val, Fin.strictMono_iff_lt_succ.mpr fun i ↦ Fin.cases
              (by simpa using (mem_filter.mp hc'Y).2 ▸ (mem_Ioc.mp hY).1)
              (fun j ↦ by simpa [Fin.castSucc_succ] using c'.property.1 (Fin.castSucc_lt_succ
                  (i := j))) i,
              c'.property.2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, Subtype.ext (funext fun _ ↦ rfl)⟩)
      rw [sum_range_succ', h0, Nat.cast_zero, mul_zero, add_zero,
        show ∑ q ∈ range R, (-1 : ℤ) ^ (q + 1) * (N (q + 1) X : ℤ) =
            -∑ Y ∈ Ioc X ⊤, ∑ q ∈ range (R + 1), (-1 : ℤ) ^ q * (N q Y : ℤ) by
          simp_rw [hsucc, Nat.cast_sum, mul_sum]; rw [sum_comm, ← sum_neg_distrib]
          exact sum_congr rfl fun Y _ ↦ by
            rw [sum_range_succ, hvanish Y, Nat.cast_zero, mul_zero, add_zero, ← sum_neg_distrib]
            exact sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring,
        mobius_eq_neg_sum_Ioc hXlt]; congr 1
      refine sum_congr rfl fun Y hY ↦ ih (Icc Y ⊤).card (hcard ▸ card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun Z hZ ↦ mem_Icc.mpr ⟨(mem_Ioc.mp hY).1.le.trans (mem_Icc.mp hZ).1, le_top⟩,
            fun heq ↦ not_le_of_gt (mem_Ioc.mp hY).1 (mem_Icc.mp (heq ▸ mem_Icc.mpr
              (show X ≤ X ∧ X ≤ ⊤ from ⟨le_rfl, le_top⟩))).1⟩)) Y rfl
private lemma sum_mobius_finrank_homogLogForm_eq_zero (hEss : IsEssentialCentral A)
    (hℓ : 0 < ℓ) (p : ℕ) : ∃ K₀ : ℕ, ∀ k ≥ K₀, ∑ X : Flat A, mobius A X ⊤ *
      (finrank K (homogLogFormSubmodule A (localize A X.subspace) p k) : ℤ) = 0 := by
  classical
  obtain ⟨K0, hK0⟩ := exists_deg_bound_mem_of_prime_annihilator (A := A) (p := p) (q := 0) hℓ
    (M := ⊤) (N := LinearMap.range (chainBoundary A p 0)) (fun _ _ _ ↦ trivial)
    (fun z _ 𝔭 h𝔭 i hi ↦ by
      obtain ⟨Y, s, hYlt, hs𝔭, hs⟩ := exists_primeFlat_homotopy (p := p) hEss 𝔭 h𝔭 hi
      exact ⟨s, hs𝔭, prismHomotopy A p 0 Y s hs z, prismHomotopy_zero hYlt hs z⟩)
  choose Kq hKq using fun q ↦ exists_deg_bound_mem_of_prime_annihilator (A := A) (p := p)
    (q := q + 1) hℓ (M := LinearMap.ker (chainBoundary A p q))
    (N := LinearMap.range (chainBoundary A p (q + 1)))
    (fun z hz k ↦ by
      rw [LinearMap.mem_ker] at hz ⊢; rw [← homogComponentChain_chainBoundary, hz, map_zero])
    (fun z hz 𝔭 h𝔭 i hi ↦ by
      obtain ⟨Y, s, hYlt, hs𝔭, hs⟩ := exists_primeFlat_homotopy (p := p) hEss 𝔭 h𝔭 hi
      have hspec := prismHomotopy_succ hYlt hs z
      rw [LinearMap.mem_ker.mp hz, map_zero, add_zero] at hspec
      exact ⟨s, hs𝔭, prismHomotopy A p (q + 1) Y s hs z, hspec⟩)
  set R := Fintype.card (Flat A); refine ⟨max K0 ((range R).sup Kq), fun k hk ↦ ?_⟩
  let V (q : ℕ) :=
      (c : TopChain A q) → ↥(homogLogFormSubmodule A (localize A (c.val 0).subspace) p k)
  have _ (q) (c : TopChain A q) :
      Module.Finite K (homogLogFormSubmodule A (localize A (c.val 0).subspace) p k) :=
    finite_homogLogFormSubmodule A (localize A (c.val 0).subspace) k
  have _ (q) : Module.Finite K (V q) := Module.Finite.pi
  let toC (q) : V q → ChainMod A p q := fun v c ↦ ⟨(v c).val, (v c).property.1⟩
  have htoC_hom (q) (v : V q) : IsHomogChain k (toC q v) := fun c ↦ (v c).property.2
  have htoC_inj (q) : Function.Injective (toC q) := fun _ _ h ↦ funext fun c ↦
    Subtype.ext (congrArg (fun x : ↥(flatLogMod A p (c.val 0)) ↦ x.val) (congrFun h c))
  let d (q) : V (q + 1) →ₗ[K] V q :=
    { toFun := fun v c ↦ ⟨(chainBoundary A p q (toC (q + 1) v) c).val,
        ⟨(chainBoundary A p q (toC (q + 1) v) c).property, by
          have hc := congrArg (fun z : ChainMod A p q ↦ (z c).val)
            (homogComponentChain_chainBoundary k (toC (q + 1) v))
          rw [show homogComponentChain k (toC (q + 1) v) = toC (q + 1) v from funext fun a ↦
            Subtype.ext (homogComponentForm_of_isHomogForm (htoC_hom (q + 1) v a))] at hc
          exact hc ▸ isHomogForm_homogComponentForm k _⟩⟩
      map_add' := fun v₁ v₂ ↦ funext fun c ↦ Subtype.ext (show (chainBoundary A p q _ c).val = _ by
        rw [show toC (q + 1) (v₁ + v₂) = toC (q + 1) v₁ + toC (q + 1) v₂ from rfl, map_add]; rfl)
      map_smul' := fun a v ↦ funext fun c ↦ Subtype.ext (show (chainBoundary A p q _ c).val =
          a • _ by
        rw [show toC (q + 1) (a • v) = (C a : Poly K ℓ) • toC (q + 1) v from funext fun c' ↦
          Subtype.ext (AlternatingMap.ext fun _ ↦ show (a • (v c').val) _ = C a * (v c').val _ by
            simp [MvPolynomial.smul_eq_C_mul]), map_smul]
        exact AlternatingMap.ext fun _ ↦ by simp [MvPolynomial.smul_eq_C_mul]) }
  have htoC_d (q) (v : V (q + 1)) : toC q (d q v) = chainBoundary A p q (toC (q + 1) v) := rfl
  have hlift {q} (v : V q) (w : ChainMod A p (q + 1)) (hw : chainBoundary A p q w = toC q v) :
      v ∈ LinearMap.range (d q) :=
    ⟨fun c ↦ ⟨homogComponentForm k (w c).val, homogComponentForm_mem_logFormSubmodule
        (w c).property k, isHomogForm_homogComponentForm k _⟩, htoC_inj q <| by
      rw [htoC_d, show toC (q + 1) _ = homogComponentChain k w from rfl,
        ← homogComponentChain_chainBoundary, hw]
      exact funext fun a ↦ Subtype.ext (homogComponentForm_of_isHomogForm (htoC_hom q v a))⟩
  have hzero (q) (hqR : R ≤ q) : Subsingleton (V q) := ⟨fun _ _ ↦ funext fun c ↦ by
    exfalso; have := Fintype.card_le_of_injective c.val c.property.1.injective; simp at this; omega⟩
  have hexact_all (q) : LinearMap.range (d (q + 1)) = LinearMap.ker (d q) := by
    by_cases hqR : q < R
    · ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker]
      refine ⟨fun ⟨w, hw⟩ ↦ htoC_inj q (by rw [← hw, htoC_d, htoC_d, chainBoundary_comp_self]; rfl),
        fun hv ↦ ?_⟩
      obtain ⟨w, hw⟩ := hKq q k (((le_sup (f := Kq) (mem_range.mpr hqR)).trans
        (le_max_right _ _)).trans hk) (toC (q + 1) v)
        (LinearMap.mem_ker.mpr (by rw [← htoC_d, hv]; rfl)) (htoC_hom (q + 1) v)
      exact hlift v w hw
    · have := hzero (q + 1) (by omega); ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker]
      exact ⟨fun _ ↦ by rw [Subsingleton.eq_zero v, map_zero], fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hsurj0 : LinearMap.range (d 0) = ⊤ := top_unique fun v _ ↦ by
    obtain ⟨w, hw⟩ := hK0 k ((le_max_left _ _).trans hk) (toC 0 v) trivial (htoC_hom 0 v)
    exact hlift v w hw
  rw [← exact_finrank_alt_sum V d hsurj0 hexact_all (hzero (R + 1) (by omega)),
    sum_congr rfl fun X _ ↦ by rw [← philip_hall_topChain X]]
  simp_rw [sum_mul]; rw [sum_comm]; exact sum_congr rfl fun q _ ↦ by
    rw [show (finrank K (V q) : ℤ) = ∑ X : Flat A, ((univ.filter fun c : TopChain A q ↦
          c.val 0 = X).card : ℤ) * (finrank K (homogLogFormSubmodule A
          (localize A X.subspace) p k) : ℤ) by
        rw [Module.finrank_pi_fintype, Nat.cast_sum, ← sum_fiberwise_of_maps_to
          (t := (univ : Finset (Flat A))) (g := fun c : TopChain A q ↦ c.val 0)
          (fun _ _ ↦ mem_univ _)]
        exact sum_congr rfl fun _ _ ↦ by
          rw [sum_congr rfl fun _ hc ↦ by rw [(mem_filter.mp hc).2], sum_const, nsmul_eq_mul],
      mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
end SolomonTeraoComplex
/-! ### 4. Terao's Factorization Theorem and affine-cone corollary -/
section TeraoFactorization
private lemma charPolyCentral_eq_of_isFreeCoord_aux {K : Type*} [Field K] [Infinite K] :
    ∀ r : ℕ, ∀ {ℓ : ℕ} {A : Arr K ℓ}, rank A = r → IsFreeCoord A → charPolyCentral A =
      ((coordExponents A).map fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)).prod := by
  intro r; induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro ℓ A hrk hA
    suffices hess : ∀ {ℓ' : ℕ} {B : Arr K ℓ'}, rank B = r → IsEssentialCentral B → IsFreeCoord B →
        charPolyCentral B =
          ((coordExponents B).map fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)).prod by
      have hAc : IsFreeCentral A := (isFreeCentral_coord_iff A).mpr hA
      rw [← exponents_coord A, charPolyCentral_essentialize A,
        exponents_eq_replicate_zero_add_essentialize hAc, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate]
      simp only [Nat.cast_zero, map_zero, sub_zero]; congr 1
      let e := (Module.finBasis K ((Fin ℓ → K) ⧸ center A)).equivFun
      rw [← charPolyCentral_mapCentral e, ← exponents_mapCentral e, exponents_coord]
      exact hess (by rw [rank_mapCentral, rank_essentialize, hrk])
        ((isEssentialCentral_mapCentral_iff e _).mpr (isEssentialCentral_essentialize A))
        ((isFreeCentral_coord_iff _).mp
          ((isFreeCentral_mapCentral_iff e _).mpr ((isFreeCentral_essentialize_iff A).mpr hAc)))
    intro ℓ' B hBrk hBess hBfree
    by_cases hℓ0 : ℓ' = 0
    · subst hℓ0; have : B = ∅ := eq_empty_iff_forall_notMem.mpr fun H _ ↦
        H.rep_ne_zero (LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero]; rfl)
      subst this; rw [charPolyCentral_empty, coordExponents_empty, Multiset.map_replicate,
        Multiset.prod_replicate, Module.finrank_fin_fun]; simp
    · have hℓ : 0 < ℓ' := Nat.pos_of_ne_zero hℓ0
      have hBne : B.Nonempty := ne_empty_iff_nonempty.mp fun h ↦ by
        subst h; have hbot : (⊤ : Submodule K (Fin ℓ' → K)) = ⊥ := by
          simpa [center_empty] using (isEssentialCentral_def _).mp hBess
        have := congrArg (fun S : Submodule K (Fin ℓ' → K) ↦ finrank K S) hbot; simp at this; omega
      choose θ d hθd hdet using fun X : Flat B ↦ (isFreeCoord_def _).mp (hBfree.localize X.subspace)
      have hexp_loc (X : Flat B) : ((coordExponents (localize B X.subspace)).map fun a : ℕ ↦
          Polynomial.X - Polynomial.C (a : ℤ)).prod =
          ∏ j : Fin ℓ', (Polynomial.X - Polynomial.C (d X j : ℤ)) := by
        rw [coordExponents_eq_of_saito (hθd X) (hdet X), Multiset.map_map]; rfl
      have hsum_le (X : Flat B) : ∑ j : Fin ℓ', d X j ≤ B.card := by
        rw [((associated_det_saitoMatrix_iff_of_homogeneous
          (fun j ↦ (hθd X j).1) (fun j ↦ (hθd X j).2)).mp (hdet X)).2]
        exact card_le_card (localize_subset B X.subspace)
      have hdvd : ∀ p ≤ ℓ', ((1 - Polynomial.X : Polynomial ℤ) ^ ℓ') ∣
          ∑ X : Flat B, Polynomial.C (mobius B X ⊤) *
            ∑ I ∈ univ.powersetCard p, Polynomial.X ^ (B.card - ∑ j ∈ I, d X j) := fun p _ ↦ by
        obtain ⟨K₀, hK₀⟩ := sum_mobius_finrank_homogLogForm_eq_zero hBess hℓ p
        let H : PowerSeries ℤ := PowerSeries.mk fun n ↦ (finrank K (HomPoly K ℓ' n) : ℤ)
        refine poly_dvd_of_series_eventually_zero (H := H) (homPolyDim_generating (K := K) ℓ')
          ⟨max K₀ B.card, fun k hk ↦ ?_⟩
        have hkB : B.card ≤ k := (le_max_right K₀ B.card).trans hk
        let coePS : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
        change PowerSeries.coeff k (coePS _ * H) = 0
        rw [show PowerSeries.coeff k (coePS _ * H) = ∑ X : Flat B, mobius B X ⊤ *
              (finrank K (homogLogFormSubmodule B (localize B X.subspace) p k) : ℤ) by
          rw [map_sum coePS, sum_mul, map_sum]; refine sum_congr rfl fun X _ ↦ ?_
          rw [map_mul coePS, map_sum coePS, mul_sum, sum_mul, map_sum,
            finrank_homogLogFormSubmodule_of_saito (localize_subset B X.subspace)
              (hθd X) (hdet X) hkB, Nat.cast_sum, mul_sum]
          refine sum_congr rfl fun I _ ↦ ?_
          change PowerSeries.coeff k (((Polynomial.C (mobius B X ⊤) : Polynomial ℤ) : PowerSeries ℤ)
            * ((Polynomial.X ^ (B.card - ∑ j ∈ I, d X j) : Polynomial ℤ) : PowerSeries ℤ) * H) = _
          rw [Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
            ite_eq_left ((Nat.sub_le _ _).trans hkB)]; simp [H]]
        exact hK₀ k ((le_max_left K₀ B.card).trans hk)
      obtain ⟨c, hc⟩ := bivariate_eval_const (w := fun X : Flat B ↦ mobius B X ⊤)
        (d := d) (m := B.card) hsum_le hdvd
      have hchar := sum_mobius_charPolyCentral_localize B
      rw [(isEssentialCentral_def B).mp hBess, finrank_bot, pow_zero, mul_one] at hchar
      have htop_loc : localize B (⊤ : Flat B).subspace = B := (localize_eq_self_iff B _).mpr le_rfl
      have hdiff_eq : (∏ j : Fin ℓ', (Polynomial.X - Polynomial.C (d ⊤ j : ℤ))) -
          charPolyCentral B = Polynomial.C (c - mobius B ⊥ ⊤) := by
        have hsub : ∑ X : Flat B, Polynomial.C (mobius B X ⊤) *
              ((∏ j : Fin ℓ', (Polynomial.X - Polynomial.C (d X j : ℤ))) -
                charPolyCentral (localize B X.subspace)) = Polynomial.C (c - mobius B ⊥ ⊤) := by
          simp_rw [mul_sub, sum_sub_distrib, hc, hchar, map_sub]
        rw [sum_eq_single_of_mem (⊤ : Flat B) (mem_univ _) fun X _ hXne ↦ by
            have hXrk : rank (localize B X.subspace) < r := by
              rw [← hBrk, rank_def, center_localize_flat X, ← Flat.rank_def]
              simpa [Flat.rank_top] using Flat.rank_lt_of_lt (lt_of_le_of_ne le_top hXne)
            rw [ih _ hXrk rfl (hBfree.localize X.subspace), hexp_loc X, sub_self, mul_zero],
          mobius_self, map_one, one_mul, htop_loc] at hsub; exact hsub
      have hev1 := congrArg (Polynomial.eval (1 : ℤ)) hdiff_eq
      rw [Polynomial.eval_sub, show Polynomial.eval 1
          (∏ j : Fin ℓ', (Polynomial.X - Polynomial.C (d ⊤ j : ℤ))) = 0 by
            rw [← hexp_loc ⊤, htop_loc]
            obtain ⟨E, hE⟩ := Multiset.exists_cons_of_mem (exponents_coord B ▸
              ((isFreeCentral_coord_iff B).mpr hBfree).one_mem_exponents_of_nonempty hBne)
            rw [hE, Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul]; simp,
        eval_one_charPolyCentral_of_nonempty hBne, sub_zero, Polynomial.eval_C] at hev1
      rw [← hev1, map_zero, sub_eq_zero] at hdiff_eq; rw [← hdiff_eq, ← hexp_loc ⊤, htop_loc]
/-- **Terao's Factorization Theorem** (coordinate-free form): if a finite central hyperplane
arrangement `A` in a finite-dimensional vector space over an infinite field `K` is free, then
`charPolyCentral A = ∏_{d ∈ exponents A} (t - d)`. -/
theorem IsFreeCentral.charPolyCentral_eq {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {A : Finset (ℙ K (Dual K V))} (hA : IsFreeCentral A) : charPolyCentral A =
      ((exponents A).map fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)).prod := by
  let e := (Module.finBasis K V).equivFun
  rw [← charPolyCentral_mapCentral e A, ← exponents_mapCentral e A, exponents_coord]
  exact charPolyCentral_eq_of_isFreeCoord_aux (rank (mapCentral e A)) rfl
    ((isFreeCentral_coord_iff _).mp ((isFreeCentral_mapCentral_iff e A).mpr hA))
/-- **Terao's Factorization Theorem** (coordinate form): if a central coordinate arrangement `A`
over an infinite field `K` is free, then its characteristic polynomial factors over `ℤ` as
`∏_{d ∈ coordExponents A} (t - d)`. -/
theorem IsFreeCoord.charPolyCentral_eq {K σ : Type*} [Field K] [Infinite K]
    [Fintype σ] [DecidableEq σ] {A : Finset (ℙ K (Dual K (σ → K)))} (hA : IsFreeCoord A) :
    charPolyCentral A =
      ((coordExponents A).map fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)).prod := by
  rw [← exponents_coord A]; exact ((isFreeCentral_coord_iff A).mpr hA).charPolyCentral_eq
/-- **Affine-Cone Factorization Corollary** (coordinate-free): if the cone `cone A` of a finite
affine hyperplane arrangement `A` over an infinite field `K` is free, then `charPolyAffine A`
factors as `∏_{d ∈ (exponents (cone A)).erase 1} (t - d)`. -/
theorem IsFreeCentral.charPolyAffine_eq_of_cone {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Fintype ι]
    {A : ι → (V →ₗ[K] K) × K} (hcone : IsFreeCentral (cone A)) :
    charPolyAffine A = (((exponents (cone A)).erase 1).map fun d : ℕ ↦
      Polynomial.X - Polynomial.C (d : ℤ)).prod := by
  have h1 : 1 ∈ exponents (cone A) :=
    hcone.one_mem_exponents_of_nonempty ⟨infHyperplane K V, infHyperplane_mem_cone A⟩
  have hfac := hcone.charPolyCentral_eq
  rw [charPolyCentral_cone A, ← Multiset.cons_erase h1, Multiset.map_cons, Multiset.prod_cons,
    Nat.cast_one, map_one] at hfac
  exact mul_left_cancel₀ (fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; simp at this) hfac
/-- **Affine-Cone Factorization Corollary** (coordinate form): if the coordinate cone `coneCoord A`
of a finite affine arrangement `A` in `Fin ℓ → K` over an infinite field `K` is free, then
`charPolyAffine A` factors as `∏_{d ∈ (exponents (coneCoord A)).erase 1} (t - d)`. -/
theorem IsFreeCentral.charPolyAffine_eq_of_coneCoord {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] {ℓ : ℕ} {A : ι → ((Fin ℓ → K) →ₗ[K] K) × K}
    (hcone : IsFreeCentral (coneCoord A)) :
    charPolyAffine A = (((exponents (coneCoord A)).erase 1).map fun d : ℕ ↦
      Polynomial.X - Polynomial.C (d : ℤ)).prod := by
  have hcone' : IsFreeCentral (cone A) :=
    (isFreeCentral_mapCentral_iff (snocLinearEquiv K ℓ) (cone A)).mp (coneCoord_def A ▸ hcone)
  rw [hcone'.charPolyAffine_eq_of_cone, coneCoord_def, exponents_mapCentral]
end TeraoFactorization
/-! ### 5. Positive and negative witnesses -/
section Witnesses
/-- Positive witness: Terao's Factorization Theorem recovers `charPolyCentral (coordPlanesCentral K)
= (X - 1) ^ 2` from `exponents (coordPlanesCentral K) = {1, 1}` over every infinite field `K`. -/
theorem charPolyCentral_eq_of_exponents_coordPlanesCentral (K : Type*) [Field K] [Infinite K] :
    charPolyCentral (coordPlanesCentral K) = ((exponents (coordPlanesCentral K)).map fun d : ℕ ↦
      Polynomial.X - Polynomial.C (d : ℤ)).prod ∧
      charPolyCentral (coordPlanesCentral K) = (Polynomial.X - 1) ^ 2 := by
  refine ⟨(isFreeCentral_coordPlanesCentral K).charPolyCentral_eq, ?_⟩
  rw [(isFreeCentral_coordPlanesCentral K).charPolyCentral_eq, exponents_coordPlanesCentral]
  change (Multiset.map (fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)) (1 ::ₘ {1})).prod = _
  simp [sq]
/-- Negative witness (irreducibility obstruction): `(X - 1) * (X ^ 2 - 3 * X + 3)` does not factor
into linear factors `∏_{d ∈ E} (X - d)` over `ℤ`, so any central arrangement with this
characteristic polynomial over an infinite field is non-free by Terao's Factorization Theorem. -/
theorem not_isFreeCentral_of_charPolyCentral_eq_irred {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {A : Finset (ℙ K (Dual K V))}
    (hchar : charPolyCentral A = (Polynomial.X - 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X + 3)) :
    ¬ IsFreeCentral A := by
  intro hfree; have heq := hchar.symm.trans hfree.charPolyCentral_eq
  have h1 : 1 ∈ exponents A := by
    have h0 := congrArg (Polynomial.evalRingHom (1 : ℤ)) heq
    rw [show Polynomial.evalRingHom (1 : ℤ)
        ((Polynomial.X - 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X + 3)) = 0 by simp,
      eq_comm, map_multiset_prod, Multiset.prod_eq_zero_iff] at h0
    obtain ⟨_, hp, hp0⟩ := Multiset.mem_map.mp h0; obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hp
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hp0; exact (show d = 1 by omega) ▸ hd
  rw [← Multiset.cons_erase h1, Multiset.map_cons, Multiset.prod_cons, Nat.cast_one, map_one] at heq
  have hquad : (Polynomial.X ^ 2 - 3 * Polynomial.X + 3 : Polynomial ℤ) =
      (((exponents A).erase 1).map fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)).prod :=
    mul_left_cancel₀ (fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; simp at this) heq
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := (exponents A).erase 1) fun h0 ↦ by
    rw [h0, Multiset.map_zero, Multiset.prod_zero] at hquad
    have := congrArg (Polynomial.eval 0) hquad; simp at this
  obtain ⟨E'', hE''⟩ := Multiset.exists_cons_of_mem ha
  have heva := congrArg (Polynomial.eval (a : ℤ)) hquad
  rw [hE'', Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul] at heva
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at heva
  nlinarith [sq_nonneg (2 * (a : ℤ) - 3)]
/-- Non-vacuity witness for the factorization obstruction: over every field `K`, the four generic
planes `{x₀ = 0, x₁ = 0, x₂ = 0, x₀ + x₁ + x₂ = 0}` in `Fin 3 → K` have characteristic
polynomial `(X - 1) * (X ^ 2 - 3 * X + 3)`. -/
theorem exists_four_planes_charPolyCentral_eq_irred (K : Type*) [Field K] :
    ∃ A : Finset (ℙ K (Dual K (Fin 3 → K))), A.card = 4 ∧
      charPolyCentral A = (Polynomial.X - 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X + 3) := by
  classical
  let p (i : Fin 3) : Dual K (Fin 3 → K) := LinearMap.proj (R := K) i
  have hp0 (i : Fin 3) : p i ≠ 0 := fun h ↦ by
    simpa [p] using LinearMap.congr_fun h (Pi.single i (1 : K))
  let s : Dual K (Fin 3 → K) := p 0 + p 1 + p 2
  have hs0 : s ≠ 0 := fun h ↦ by simpa [s, p] using LinearMap.congr_fun h (Pi.single (0 : Fin 3) 1)
  let H (i : Fin 3) := Projectivization.mk K (p i) (hp0 i); let Hs := Projectivization.mk K s hs0
  have hne (i j : Fin 3) (hij : i ≠ j) : H i ≠ H j := fun heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
    have h0 := LinearMap.congr_fun hc (Pi.single i (1 : K))
    have h1 := LinearMap.congr_fun hc (Pi.single j (1 : K)); simp [p, hij.symm] at h0 h1
  have hnes (i : Fin 3) : H i ≠ Hs := fun heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
    have h0 : c = 1 := by
      have := LinearMap.congr_fun hc (Pi.single i (1 : K)); fin_cases i <;> simpa [s, p] using this
    have h1 : c = 0 := by
      have := LinearMap.congr_fun hc (Pi.single (i + 1) 1); fin_cases i <;> simpa [s, p] using this
    exact one_ne_zero (h0.symm.trans h1)
  have hHs : Hs ∉ ({H 0, H 1, H 2} : Finset _) := by
    simp [(hnes 0).symm, (hnes 1).symm, (hnes 2).symm]
  have hdim (P : ℙ K (Dual K (Fin 3 → K))) : finrank K (hyperplane P) = 2 := by
    have := Submodule.finrank_quotient_add_finrank (hyperplane P)
    rw [finrank_quotient_hyperplane P, Module.finrank_fin_fun] at this; omega
  have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide); have h12 := hne 1 2 (by decide)
  refine ⟨insert Hs {H 0, H 1, H 2}, by
    rw [card_insert_of_notMem hHs, card_insert_of_notMem (by simp [h01, h02]), card_pair h12], ?_⟩
  have hsub := charPolyCentral_eq_sub (A := insert Hs {H 0, H 1, H 2}) (mem_insert_self _ _)
  rw [erase_insert hHs] at hsub
  have hchar3 : charPolyCentral ({H 0, H 1, H 2} : Finset _) = (Polynomial.X - 1) ^ 3 := by
    have hsub3 := charPolyCentral_eq_sub (A := insert (H 2) {H 0, H 1}) (mem_insert_self _ _)
    rw [erase_insert (by simp [h02.symm, h12.symm]),
      show insert (H 2) ({H 0, H 1} : Finset _) = {H 0, H 1, H 2} by ext; simp; tauto] at hsub3
    have hrest3 : restrictCentral ({H 0, H 1, H 2} : Finset _) (H 2) =
        {restrictPoint h02, restrictPoint h12} := by
      ext P; simp only [mem_restrictCentral_iff, mem_insert, mem_singleton]
      exact ⟨fun ⟨_, hQ, hn, hP⟩ ↦ hQ.elim (fun h ↦ Or.inl (h ▸ hP.symm)) fun h ↦
          h.elim (fun h ↦ Or.inr (h ▸ hP.symm)) fun h ↦ (hn h).elim,
        fun h ↦ h.elim (fun h ↦ ⟨H 0, Or.inl rfl, h02, h.symm⟩) fun h ↦
          ⟨H 1, Or.inr (Or.inl rfl), h12, h.symm⟩⟩
    have hcard3 : (restrictCentral ({H 0, H 1, H 2} : Finset _) (H 2)).card = 2 := by
      rw [hrest3]; refine card_pair fun heq' ↦ ?_
      have hm : (⟨Pi.single (1 : Fin 3) (1 : K), by simp [H, p, hyperplane_mk]⟩
          : ↥(hyperplane (H 2))) ∈ hyperplane (restrictPoint h02) := by
        simp [hyperplane_restrictPoint, H, p, hyperplane_mk]
      rw [heq'] at hm; simp [hyperplane_restrictPoint, H, p, hyperplane_mk] at hm
    rw [charPolyCentral_of_card_two (card_pair h01), charPolyCentral_of_card_two hcard3,
      Module.finrank_fin_fun, hdim (H 2)] at hsub3; rw [hsub3]; ring
  let R (i : Fin 3) := restrictPoint (hnes i)
  have hRne (i j : Fin 3) (hij : i ≠ j) : R i ≠ R j := fun heq ↦ by
    let u : Fin 3 → K := fun k ↦ if k = i then 1 else if k = j then 0 else -1
    have huHs : u ∈ hyperplane Hs := by
      rw [show hyperplane Hs = LinearMap.ker s from hyperplane_mk hs0]
      simp only [LinearMap.mem_ker, s, p, u, LinearMap.add_apply, LinearMap.proj_apply]
      fin_cases i <;> fin_cases j <;> simp_all
    have hu_i : (⟨u, huHs⟩ : ↥(hyperplane Hs)) ∈ hyperplane (R i) :=
      heq ▸ (show _ ∈ hyperplane (R j)
        by simp [R, hyperplane_restrictPoint, H, p, hyperplane_mk, u, hij.symm])
    simp [R, hyperplane_restrictPoint, H, p, hyperplane_mk, u] at hu_i
  have hrestHs : restrictCentral (insert Hs {H 0, H 1, H 2}) Hs = {R 0, R 1, R 2} := by
    ext P; simp only [mem_restrictCentral_iff, mem_insert, mem_singleton]; refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl | rfl | rfl | rfl, hn, rfl⟩ <;> [exact (hn rfl).elim; exact Or.inl rfl;
        exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl) <;> [exact ⟨H 0, by simp, hnes 0, rfl⟩;
        exact ⟨H 1, by simp, hnes 1, rfl⟩; exact ⟨H 2, by simp, hnes 2, rfl⟩]
  have hR01 := hRne 0 1 (by decide); have hR02 := hRne 0 2 (by decide)
  have hR12 := hRne 1 2 (by decide)
  have hsubR := charPolyCentral_eq_sub (A := insert (R 0) {R 1, R 2}) (mem_insert_self _ _)
  have hdim0 : finrank K (hyperplane (R 0)) = 1 := by
    have := Submodule.finrank_quotient_add_finrank (hyperplane (R 0))
    rw [finrank_quotient_hyperplane (R 0), hdim Hs] at this; omega
  have hrestR : restrictCentral (insert (R 0) {R 1, R 2}) (R 0) = {restrictPoint hR01.symm} := by
    ext Q; simp only [mem_restrictCentral_iff, mem_singleton]
    refine ⟨fun _ ↦ hyperplane_injective ?_, fun h ↦ ⟨R 1, by simp, hR01.symm, h.symm⟩⟩
    have h0 (U : ℙ K (Dual K ↥(hyperplane (R 0)))) : hyperplane U = ⊥ :=
      Submodule.finrank_eq_zero.mp
        (by have := Submodule.finrank_quotient_add_finrank (hyperplane U)
            rw [finrank_quotient_hyperplane U, hdim0] at this; omega)
    rw [h0 Q, h0 _]
  rw [erase_insert (by simp [hR01, hR02]), charPolyCentral_of_card_two (card_pair hR12), hdim Hs,
    hrestR, charPolyCentral_singleton, hdim0] at hsubR
  rw [hsub, hchar3, hrestHs, show ({R 0, R 1, R 2} : Finset _) = insert (R 0) {R 1, R 2} from rfl,
    hsubR]; ring
end Witnesses
end HyperplaneArrangement
