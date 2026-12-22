module

public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.FieldTheory.Galois.CurveDomination

import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.TensorProduct.Maps
import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
import PaperLib.FieldTheory.Separable.Regular

/-!
# Bivariate Affine Models of Geometrically Integral Curve Covers

Given a geometrically integral regular proper curve $C$ over a field $K$ and a separable cover
$\pi \colon C \to \mathbb{P}^1_K$ of degree $d$, this module constructs a monic bivariate
polynomial $F \in K[X][Y]$ of $Y$-degree $d$ and a nonzero denominator polynomial $Q \in K[X]$
such that:
1. For every field extension $M / K$, $F$ remains irreducible as a polynomial in $M(X)[Y]$
   (deduced from Weil regularity of $K(C) / K$ and Gauss's lemma).
2. For every $K$-algebra field $L$ and every root $(a, b) \in L^2$ with $Q(a) \neq 0$ and
   $F(a, b) = 0$, there exists an $L$-rational point in $C(L)$ (obtained by lifting the
   coordinate ring of a nonempty affine open chart $U \subseteq C$ into
   $K[X]_Q[Y] / (F)$).

## Main declarations

- `PaperLib.FieldTheory.Galois.exists_bivariate_model_of_geometricallyIntegral_cover`:
  existence of the monic geometrically irreducible bivariate model $(F, Q)$ with the rational-point
  lifting property.

## References

- M. D. Fried and M. Jarden, *Field Arithmetic*, 3rd ed., Ergebnisse der Mathematik und ihrer
  Grenzgebiete 3. Folge, Vol. 11, Springer, 2008, §10.2 & Lemma 16.2.6,
  DOI `10.1007/b138352`.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.RegularProperCurveCat
open scoped TensorProduct

namespace PaperLib.FieldTheory.Galois

universe u

private lemma adjoinRoot_lift_injective_of_monic_map
    {R S : Type u} [CommRing R] [Field S] [Algebra R S]
    (hRS : Function.Injective (algebraMap R S))
    {F : Polynomial R} {F_S : Polynomial S} (hF : F.Monic)
    (hF_eq : F.map (algebraMap R S) = F_S)
    (hF_S : Irreducible F_S) :
    Function.Injective
      (AdjoinRoot.lift
        ((algebraMap S (AdjoinRoot F_S)).comp (algebraMap R S))
        (AdjoinRoot.root F_S)
        (by
          rw [← Polynomial.eval₂_map, hF_eq]
          exact AdjoinRoot.eval₂_root F_S)) := by
  let _ : Fact (Irreducible F_S) := ⟨hF_S⟩
  let j : AdjoinRoot F →+* AdjoinRoot F_S :=
    AdjoinRoot.lift ((algebraMap S (AdjoinRoot F_S)).comp (algebraMap R S))
      (AdjoinRoot.root F_S)
      (by rw [← Polynomial.eval₂_map, hF_eq]; exact AdjoinRoot.eval₂_root F_S)
  rw [injective_iff_map_eq_zero]
  intro z hz
  let pbF := AdjoinRoot.powerBasis' hF
  let pbS := AdjoinRoot.powerBasis hF_S.ne_zero
  have hdim : pbF.dim = pbS.dim := by
    rw [AdjoinRoot.powerBasis'_dim, AdjoinRoot.powerBasis_dim, ← hF_eq, hF.natDegree_map]
  have hz_sum : z = ∑ i : Fin pbF.dim, pbF.basis.repr z i • AdjoinRoot.root F ^ i.val := by
    conv_lhs => rw [← pbF.basis.sum_repr z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pbF.coe_basis, AdjoinRoot.powerBasis'_gen]
  have hj_sum : j z = ∑ i : Fin pbS.dim,
      algebraMap R S (pbF.basis.repr z (i.cast hdim.symm)) • pbS.basis i := by
    conv_lhs => rw [hz_sum]
    rw [map_sum]
    refine Finset.sum_equiv (finCongr hdim) (fun _ ↦ by simp) fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    have hroot : j (AdjoinRoot.root F) = AdjoinRoot.root F_S := AdjoinRoot.lift_root _
    have hcoeff : j (algebraMap R (AdjoinRoot F) (pbF.basis.repr z i)) =
        algebraMap S (AdjoinRoot F_S) (algebraMap R S (pbF.basis.repr z i)) := by
      change j (AdjoinRoot.of F (pbF.basis.repr z i)) = _
      exact AdjoinRoot.lift_of _
    rw [hroot, hcoeff, Algebra.smul_def, pbS.coe_basis, AdjoinRoot.powerBasis_gen]
    simp
  rw [hj_sum] at hz
  have hzero := Fintype.linearIndependent_iff.mp pbS.basis.linearIndependent
    (fun i ↦ algebraMap R S (pbF.basis.repr z (i.cast hdim.symm))) hz
  rw [hz_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := hzero (i.cast hdim)
  have hri : pbF.basis.repr z i = 0 := hRS (by simpa using hi)
  rw [hri, zero_smul]

private noncomputable def scalePolyAlgEquiv {F : Type u} [Field F] {c : F} (hc : c ≠ 0) :
    Polynomial F ≃ₐ[F] Polynomial F :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (Polynomial.C c * Polynomial.X))
    (Polynomial.aeval (Polynomial.C c⁻¹ * Polynomial.X))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X, map_mul,
        aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul])
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X, map_mul,
        aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul])

private lemma coeff_scalePolyAlgEquiv {F : Type u} [Field F] {c : F} (hc : c ≠ 0)
    (P : Polynomial F) (j : ℕ) :
    (scalePolyAlgEquiv hc P).coeff j = c ^ j * P.coeff j := by
  change (Polynomial.aeval (Polynomial.C c * Polynomial.X) P).coeff j = c ^ j * P.coeff j
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases hkj : k = j
    · subst hkj; simp [mul_comm]
    · simp [Ne.symm hkj]

private lemma irreducible_map_ratFunc_of_isDomain_tensorProduct
    {K M : Type u} [Field K] [Field M] [Algebra K M]
    {F : Polynomial (Polynomial K)} (hF : F.Monic)
    (hF_irr : Irreducible (F.map (algebraMap (Polynomial K) (RatFunc K))))
    [IsDomain (AdjoinRoot (F.map (algebraMap (Polynomial K) (RatFunc K))) ⊗[K] M)] :
    Irreducible ((F.map (Polynomial.mapRingHom (algebraMap K M))).map
      (algebraMap (Polynomial M) (RatFunc M))) := by
  let F_RF := F.map (algebraMap (Polynomial K) (RatFunc K))
  let _ : Fact (Irreducible F_RF) := ⟨hF_irr⟩
  let j_ring : AdjoinRoot F →+* AdjoinRoot F_RF :=
    AdjoinRoot.lift
      ((algebraMap (RatFunc K) (AdjoinRoot F_RF)).comp (algebraMap (Polynomial K) (RatFunc K)))
      (AdjoinRoot.root F_RF)
      (by rw [← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root F_RF)
  have hj_inj : Function.Injective j_ring :=
    adjoinRoot_lift_injective_of_monic_map
      (IsFractionRing.injective (Polynomial K) (RatFunc K)) hF rfl hF_irr
  have _ : IsDomain (AdjoinRoot F) := hj_inj.isDomain j_ring
  let j : AdjoinRoot F →ₐ[K] AdjoinRoot F_RF :=
    { toRingHom := j_ring
      commutes' := fun c ↦ by
        change j_ring (AdjoinRoot.of F (Polynomial.C c)) = _
        rw [AdjoinRoot.lift_of]
        change (AdjoinRoot.of F_RF) (algebraMap K (RatFunc K) c) = _
        exact (IsScalarTower.algebraMap_apply K (RatFunc K) (AdjoinRoot F_RF) c).symm }
  let φ : AdjoinRoot F ⊗[K] M →ₐ[K] AdjoinRoot F_RF ⊗[K] M :=
    Algebra.TensorProduct.map j (AlgHom.id K M)
  have hφ_inj : Function.Injective φ :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hj_inj
  have _ : Nontrivial (AdjoinRoot F ⊗[K] M) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K (AdjoinRoot F) M
      (algebraMap K (AdjoinRoot F)).injective (algebraMap K M).injective
  have _ : IsDomain (AdjoinRoot F ⊗[K] M) := hφ_inj.isDomain φ.toRingHom
  -- Build a left-invertible `K`-algebra hom `AdjoinRoot F_M →ₐ[K] AdjoinRoot F ⊗[K] M`
  let F_M : Polynomial (Polynomial M) := F.map (Polynomial.mapRingHom (algebraMap K M))
  have hF_M_monic : F_M.Monic := hF.map _
  let ι_MX : Polynomial M →ₐ[K] AdjoinRoot F ⊗[K] M :=
    { toRingHom := Polynomial.eval₂RingHom
        Algebra.TensorProduct.includeRight.toRingHom
        (AdjoinRoot.of F Polynomial.X ⊗ₜ[K] (1 : M))
      commutes' := fun c ↦ by
        change Polynomial.eval₂ Algebra.TensorProduct.includeRight.toRingHom
          (AdjoinRoot.of F Polynomial.X ⊗ₜ[K] (1 : M)) (Polynomial.C (algebraMap K M c)) = _
        rw [Polynomial.eval₂_C]
        change (1 : AdjoinRoot F) ⊗ₜ[K] algebraMap K M c = algebraMap K (AdjoinRoot F ⊗[K] M) c
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
  have hι_MX_map : ∀ p : Polynomial K,
      ι_MX (p.map (algebraMap K M)) = AdjoinRoot.of F p ⊗ₜ[K] (1 : M) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.map_add, map_add, hp, hq, map_add, TensorProduct.add_tmul]
    | monomial n c =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      have hC : ι_MX (Polynomial.C (algebraMap K M c)) =
          AdjoinRoot.of F (Polynomial.C c) ⊗ₜ[K] (1 : M) := by
        have h1 := ι_MX.commutes c
        have h2 : algebraMap K (Polynomial M) c = Polynomial.C (algebraMap K M c) := rfl
        rw [h2] at h1
        rw [h1, Algebra.TensorProduct.algebraMap_apply]
        rfl
      have hX : ι_MX Polynomial.X = AdjoinRoot.of F Polynomial.X ⊗ₜ[K] (1 : M) :=
        Polynomial.eval₂_X _ _
      rw [hC, hX, Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]
  have hFM_ev : F_M.eval₂ ι_MX.toRingHom (AdjoinRoot.root F ⊗ₜ[K] (1 : M)) = 0 := by
    dsimp only [F_M]
    rw [Polynomial.eval₂_map]
    let incL : AdjoinRoot F →ₐ[K] AdjoinRoot F ⊗[K] M := Algebra.TensorProduct.includeLeft
    have hcomp : ι_MX.toRingHom.comp (Polynomial.mapRingHom (algebraMap K M)) =
        incL.toRingHom.comp (AdjoinRoot.of F) :=
      RingHom.ext hι_MX_map
    rw [hcomp]
    change F.eval₂ (incL.toRingHom.comp (AdjoinRoot.of F))
      (incL.toRingHom (AdjoinRoot.root F)) = 0
    rw [← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  let toFun : AdjoinRoot F_M →ₐ[K] AdjoinRoot F ⊗[K] M :=
    AdjoinRoot.liftAlgHom F_M ι_MX (AdjoinRoot.root F ⊗ₜ[K] (1 : M)) hFM_ev
  have hf_left_ev : F.eval₂
      ((IsScalarTower.toAlgHom K (Polynomial M) (AdjoinRoot F_M)).comp
        (Polynomial.mapAlgHom (Algebra.ofId K M))).toRingHom
      (AdjoinRoot.root F_M) = 0 := by
    change F.eval₂ ((AdjoinRoot.of F_M).comp (Polynomial.mapRingHom (algebraMap K M)))
      (AdjoinRoot.root F_M) = 0
    rw [← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root F_M
  let f_left : AdjoinRoot F →ₐ[K] AdjoinRoot F_M :=
    AdjoinRoot.liftAlgHom F
      ((IsScalarTower.toAlgHom K (Polynomial M) (AdjoinRoot F_M)).comp
        (Polynomial.mapAlgHom (Algebra.ofId K M)))
      (AdjoinRoot.root F_M) hf_left_ev
  let g_right : M →ₐ[K] AdjoinRoot F_M := IsScalarTower.toAlgHom K M (AdjoinRoot F_M)
  let invFun : AdjoinRoot F ⊗[K] M →ₐ[K] AdjoinRoot F_M :=
    Algebra.TensorProduct.lift f_left g_right fun _ _ ↦ Commute.all _ _
  have hinv_ι : ∀ a : Polynomial M, invFun (ι_MX a) = AdjoinRoot.of F_M a := by
    intro a
    induction a using Polynomial.induction_on' with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow]
      have hX_a : invFun (ι_MX Polynomial.X) = AdjoinRoot.of F_M Polynomial.X := by
        have h1 : ι_MX Polynomial.X = AdjoinRoot.of F Polynomial.X ⊗ₜ[K] (1 : M) :=
          Polynomial.eval₂_X _ _
        rw [h1]
        change f_left (AdjoinRoot.of F Polynomial.X) * g_right 1 = _
        rw [map_one, mul_one]
        change AdjoinRoot.lift _ _ hf_left_ev (AdjoinRoot.of F Polynomial.X) = _
        rw [AdjoinRoot.lift_of hf_left_ev]
        change AdjoinRoot.of F_M (Polynomial.X.map (algebraMap K M)) =
          AdjoinRoot.of F_M Polynomial.X
        rw [Polynomial.map_X]
      have hC_a : invFun (ι_MX (Polynomial.C c)) = AdjoinRoot.of F_M (Polynomial.C c) := by
        have h1 : ι_MX (Polynomial.C c) = (1 : AdjoinRoot F) ⊗ₜ[K] c :=
          Polynomial.eval₂_C _ _
        rw [h1]
        change f_left 1 * g_right c = _
        rw [map_one, one_mul]
        rfl
      rw [hC_a, hX_a]
  have hleft_inv : ∀ z : AdjoinRoot F_M, invFun (toFun z) = z := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih q =>
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, map_add, hp₁, hp₂]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          map_mul, map_pow]
        have hroot : invFun (toFun (AdjoinRoot.mk F_M Polynomial.X)) =
            AdjoinRoot.mk F_M Polynomial.X := by
          rw [AdjoinRoot.mk_X]
          have hto_root : toFun (AdjoinRoot.root F_M) = AdjoinRoot.root F ⊗ₜ[K] (1 : M) :=
            AdjoinRoot.lift_root hFM_ev
          rw [hto_root]
          change f_left (AdjoinRoot.root F) * g_right 1 = AdjoinRoot.root F_M
          rw [map_one, mul_one]
          exact AdjoinRoot.lift_root hf_left_ev
        have hC : invFun (toFun (AdjoinRoot.mk F_M (Polynomial.C a))) =
            AdjoinRoot.mk F_M (Polynomial.C a) := by
          have hto : toFun (AdjoinRoot.mk F_M (Polynomial.C a)) = ι_MX a := by
            change AdjoinRoot.lift ι_MX.toRingHom _ hFM_ev (AdjoinRoot.of F_M a) = ι_MX a
            exact AdjoinRoot.lift_of hFM_ev
          rw [hto]
          exact hinv_ι a
        rw [hC, hroot]
  have htoFun_inj : Function.Injective toFun := Function.LeftInverse.injective hleft_inv
  have _ : Nontrivial (AdjoinRoot F_M) :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (by rw [← map_zero toFun, h01, map_one])⟩⟩
  have hdom : IsDomain (Polynomial (Polynomial M) ⧸
      Ideal.span ({F_M} : Set (Polynomial (Polynomial M)))) :=
    htoFun_inj.isDomain toFun.toRingHom
  have hprime_ideal : (Ideal.span ({F_M} : Set (Polynomial (Polynomial M)))).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  have hprime : Prime F_M :=
    (Ideal.span_singleton_prime hF_M_monic.ne_zero).mp hprime_ideal
  exact hF_M_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp hprime.irreducible

/-- **Bivariate Affine Model of a Geometrically Integral Separable Curve Cover**:
every separable cover `π : C ⟶ projectiveLineCurve K` of a geometrically integral regular proper
curve `C` over `K` admits a monic bivariate polynomial `F : K[X][Y]` of `Y`-degree `π.degree` and
a nonzero polynomial `Q : K[X]` such that `F` stays irreducible in `M(X)[Y]` for every field
extension `M / K`, and every root `(a, b) ∈ L²` of `F` with `Q(a) ≠ 0` lifts to an `L`-rational
point of `C`. -/
theorem exists_bivariate_model_of_geometricallyIntegral_cover
    {K : Type u} [Field K] (C : RegularProperCurveCat K)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))]
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)
    (hπ : PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable π) :
    ∃ (F : Polynomial (Polynomial K)) (Q : Polynomial K),
      F.Monic ∧ F.natDegree = PaperLib.AlgebraicGeometry.Curves.Hom.degree π ∧ Q ≠ 0 ∧
      (∀ {M : Type u} [Field M] [Algebra K M],
        Irreducible ((F.map (Polynomial.mapRingHom (algebraMap K M))).map
          (algebraMap (Polynomial M) (RatFunc M)))) ∧
      (∀ {L : Type u} [Field L] [Algebra K L] (a b : L),
        Polynomial.aeval a Q ≠ 0 →
        (F.map (Polynomial.aeval a).toRingHom).eval b = 0 →
        Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L)) := by
  obtain ⟨P, hP_monic, hP_irr, -, hP_deg, ψ, -⟩ :=
    exists_ratFunc_adjoinRoot_algEquiv_of_isSeparable π hπ
  let d : ℕ := P.natDegree
  let φ : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial K) (RatFunc K)
  -- Clear denominators of `P` to get monic `F : K[X][Y]`
  let cP : Polynomial K := ∏ j ∈ Finset.range (d + 1), (P.coeff j).denom
  have hcP_ne : cP ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ RatFunc.denom_ne_zero (P.coeff j)
  have hcP_RF : φ cP ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hcP_ne
  have hg_ex : ∀ j : ℕ, j ≤ d → ∃ g : Polynomial K, φ g = φ cP ^ (d - j) * P.coeff j := by
    intro j hj
    by_cases hjd : j = d
    · refine ⟨1, ?_⟩
      subst hjd
      simp [d, hP_monic.coeff_natDegree]
    · have hj_mem : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have hdvd : (P.coeff j).denom ∣ cP := Finset.dvd_prod_of_mem _ hj_mem
      obtain ⟨r, hr⟩ := hdvd
      refine ⟨cP ^ (d - j - 1) * r * (P.coeff j).num, ?_⟩
      have hsub : d - j = (d - j - 1) + 1 := by omega
      have hden0 : φ (P.coeff j).denom ≠ 0 :=
        (map_ne_zero_iff φ hφ_inj).mpr (RatFunc.denom_ne_zero _)
      have hmul : φ (P.coeff j).denom * P.coeff j = φ (P.coeff j).num := by
        conv_lhs => arg 2; rw [← RatFunc.num_div_denom (P.coeff j)]
        exact mul_div_cancel₀ _ hden0
      have hcP_eq : φ cP = φ (P.coeff j).denom * φ r := by rw [hr, map_mul]
      rw [map_mul, map_mul, map_pow, ← hmul, hsub, pow_succ]
      calc φ cP ^ (d - j - 1) * φ r * (φ (P.coeff j).denom * P.coeff j)
          = φ cP ^ (d - j - 1) * (φ (P.coeff j).denom * φ r) * P.coeff j := by ring
        _ = φ cP ^ (d - j - 1) * φ cP * P.coeff j := by rw [← hcP_eq]
  choose gPoly hgPoly using hg_ex
  let F : Polynomial (Polynomial K) :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (if h : j ≤ d then gPoly j h else 0)
  have hF_coeff : ∀ j, F.coeff j = if h : j ≤ d then gPoly j h else 0 := by
    intro j
    dsimp only [F]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hjd : j ≤ d
    · rw [Finset.sum_eq_single j]
      · simp [hjd]
      · intro k _ hkj; simp [coeff_monomial, hkj]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hjd, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [coeff_monomial, show k ≠ j by omega]
  have hF_coeff_d : F.coeff d = 1 := by
    rw [hF_coeff d]
    simp only [le_refl, ↓reduceDIte]
    apply hφ_inj
    rw [hgPoly d le_rfl]
    simp [d, hP_monic.coeff_natDegree]
  have hF_deg : F.natDegree = d := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hF_coeff_d]; exact one_ne_zero))
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [hF_coeff k]
    simp [show ¬ k ≤ d by omega]
  have hF_monic : F.Monic := by rw [Monic, leadingCoeff, hF_deg, hF_coeff_d]
  let F_RF : Polynomial (RatFunc K) := F.map φ
  have hF_RF_coeff : ∀ j, F_RF.coeff j = φ cP ^ (d - j) * P.coeff j := by
    intro j
    dsimp only [F_RF]
    rw [coeff_map, hF_coeff]
    by_cases hjd : j ≤ d
    · simp [hjd, hgPoly j hjd]
    · simp [hjd, coeff_eq_zero_of_natDegree_lt (by omega : d < j)]
  have hF_RF_monic : F_RF.Monic := hF_monic.map φ
  have hF_RF_deg : F_RF.natDegree = d := (hF_monic.natDegree_map φ).trans hF_deg
  -- Relate `F_RF` to `P` by scaling `X ↦ (φ cP)⁻¹ * X`
  let σ := scalePolyAlgEquiv (inv_ne_zero hcP_RF)
  have hF_RF_eq : F_RF = Polynomial.C (φ cP ^ d) * σ P := by
    ext j
    rw [hF_RF_coeff j, coeff_C_mul, coeff_scalePolyAlgEquiv]
    by_cases hjd : j ≤ d
    · have hpow : φ cP ^ d = φ cP ^ (d - j) * φ cP ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjd]
      rw [hpow, inv_pow]
      have hne : φ cP ^ j ≠ 0 := pow_ne_zero j hcP_RF
      field_simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : d < j), mul_zero, mul_zero, mul_zero]
  have hF_RF_irr : Irreducible F_RF := by
    rw [hF_RF_eq]
    have hu : IsUnit (Polynomial.C (φ cP ^ d)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero d hcP_RF))
    have hσirr : Irreducible (σ P) :=
      (MulEquiv.irreducible_iff σ.toMulEquiv).mpr hP_irr
    rw [mul_comm]
    exact (associated_mul_unit_left (σ P) _ hu).symm.irreducible hσirr
  let _ : Fact (Irreducible P) := ⟨hP_irr⟩
  let _ : Fact (Irreducible F_RF) := ⟨hF_RF_irr⟩
  -- Build `ePF : AdjoinRoot P ≃ₐ[RatFunc K] AdjoinRoot F_RF`
  have hF_RF_ev_P : F_RF.eval₂ (algebraMap (RatFunc K) (AdjoinRoot P))
      (algebraMap (RatFunc K) (AdjoinRoot P) (φ cP) * AdjoinRoot.root P) = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, hF_RF_deg]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        algebraMap (RatFunc K) (AdjoinRoot P) (F_RF.coeff j) *
          (algebraMap (RatFunc K) (AdjoinRoot P) (φ cP) * AdjoinRoot.root P) ^ j =
        algebraMap (RatFunc K) (AdjoinRoot P) (φ cP) ^ d *
          (algebraMap (RatFunc K) (AdjoinRoot P) (P.coeff j) * AdjoinRoot.root P ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hF_RF_coeff j, map_mul, map_pow, mul_pow]
      have hpow : algebraMap (RatFunc K) (AdjoinRoot P) (φ cP) ^ d =
          algebraMap (RatFunc K) (AdjoinRoot P) (φ cP) ^ (d - j) *
            algebraMap (RatFunc K) (AdjoinRoot P) (φ cP) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Polynomial.eval₂_eq_sum_range]
    change _ * P.eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) = 0
    rw [AdjoinRoot.eval₂_root, mul_zero]
  have hP_ev_F : P.eval₂ (algebraMap (RatFunc K) (AdjoinRoot F_RF))
      (algebraMap (RatFunc K) (AdjoinRoot F_RF) (φ cP)⁻¹ * AdjoinRoot.root F_RF) = 0 := by
    have h0 : F_RF.eval₂ (algebraMap (RatFunc K) (AdjoinRoot F_RF)) (AdjoinRoot.root F_RF) = 0 :=
      AdjoinRoot.eval₂_root F_RF
    rw [Polynomial.eval₂_eq_sum_range, hF_RF_deg] at h0
    rw [Polynomial.eval₂_eq_sum_range]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        algebraMap (RatFunc K) (AdjoinRoot F_RF) (P.coeff j) *
          (algebraMap (RatFunc K) (AdjoinRoot F_RF) (φ cP)⁻¹ * AdjoinRoot.root F_RF) ^ j =
        (algebraMap (RatFunc K) (AdjoinRoot F_RF) (φ cP)⁻¹) ^ d *
          (algebraMap (RatFunc K) (AdjoinRoot F_RF) (F_RF.coeff j) * AdjoinRoot.root F_RF ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hF_RF_coeff j, map_mul, map_pow, mul_pow]
      have hne : algebraMap (RatFunc K) (AdjoinRoot F_RF) (φ cP) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (RatFunc K) (AdjoinRoot F_RF)).injective).mpr hcP_RF
      have hpow : algebraMap (RatFunc K) (AdjoinRoot F_RF) (φ cP) ^ d =
          algebraMap (RatFunc K) (AdjoinRoot F_RF) (φ cP) ^ (d - j) *
            algebraMap (RatFunc K) (AdjoinRoot F_RF) (φ cP) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [map_inv₀, inv_pow, inv_pow, hpow]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, h0, mul_zero]
  let ePF_to : AdjoinRoot P →ₐ[RatFunc K] AdjoinRoot F_RF :=
    AdjoinRoot.liftAlgHom P (Algebra.ofId (RatFunc K) (AdjoinRoot F_RF))
      (algebraMap (RatFunc K) (AdjoinRoot F_RF) (φ cP)⁻¹ * AdjoinRoot.root F_RF) hP_ev_F
  let ePF_inv : AdjoinRoot F_RF →ₐ[RatFunc K] AdjoinRoot P :=
    AdjoinRoot.liftAlgHom F_RF (Algebra.ofId (RatFunc K) (AdjoinRoot P))
      (algebraMap (RatFunc K) (AdjoinRoot P) (φ cP) * AdjoinRoot.root P) hF_RF_ev_P
  have hePF_to_root : ePF_to (AdjoinRoot.root P) =
      algebraMap (RatFunc K) (AdjoinRoot F_RF) (φ cP)⁻¹ * AdjoinRoot.root F_RF :=
    AdjoinRoot.lift_root hP_ev_F
  have hePF_inv_root : ePF_inv (AdjoinRoot.root F_RF) =
      algebraMap (RatFunc K) (AdjoinRoot P) (φ cP) * AdjoinRoot.root P :=
    AdjoinRoot.lift_root hF_RF_ev_P
  let ePF : AdjoinRoot P ≃ₐ[RatFunc K] AdjoinRoot F_RF :=
    AlgEquiv.ofAlgHom ePF_to ePF_inv
      (by
        apply AdjoinRoot.algHom_ext
        change ePF_to (ePF_inv (AdjoinRoot.root F_RF)) = AdjoinRoot.root F_RF
        rw [hePF_inv_root, map_mul, ePF_to.commutes, hePF_to_root, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hcP_RF, map_one, one_mul])
      (by
        apply AdjoinRoot.algHom_ext
        change ePF_inv (ePF_to (AdjoinRoot.root P)) = AdjoinRoot.root P
        rw [hePF_to_root, map_mul, ePF_inv.commutes, hePF_inv_root, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hcP_RF, map_one, one_mul])
  let eFC : AdjoinRoot F_RF ≃ₐ[K] C.toScheme.functionField :=
    (ePF.restrictScalars K).symm.trans ψ
  -- Construct `Q : K[X]` by clearing denominators of generators of an affine chart `Γ(C, U)`
  obtain ⟨U, hU, _, _, _, _, hw⟩ :=
    TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := K) (X := C.toScheme)
  have hLFT : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(C.toScheme, U)))) :=
    hw ▸ inferInstance
  have hFT : Algebra.FiniteType K Γ(C.toScheme, U) :=
    RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLFT)
  obtain ⟨s, hs⟩ := hFT.out
  let ιU : Γ(C.toScheme, U) →ₐ[K] AdjoinRoot F_RF :=
    eFC.symm.toAlgHom.comp (IsScalarTower.toAlgHom K Γ(C.toScheme, U) C.toScheme.functionField)
  let pbRF := AdjoinRoot.powerBasis hF_RF_irr.ne_zero
  let coeffU : Γ(C.toScheme, U) → Fin pbRF.dim → RatFunc K := fun g i ↦ pbRF.basis.repr (ιU g) i
  let Q : Polynomial K := ∏ g ∈ s, ∏ i : Fin pbRF.dim, (coeffU g i).denom
  have hQ_ne : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g _ ↦
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (coeffU g i)
  have hQ_RF_ne : φ Q ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hQ_ne
  -- Factor `ιU` through `B := AdjoinRoot (F.map (algebraMap K[X] (Localization.Away Q)))`
  let R_Q := Localization.Away Q
  let j_Q : R_Q →ₐ[K] RatFunc K :=
    IsLocalization.Away.liftAlgHom Q (f := IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K))
      (isUnit_iff_ne_zero.mpr hQ_RF_ne)
  have hj_Q_inj : Function.Injective j_Q := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨p, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers Q) z
    rcases t with ⟨q, k, rfl⟩
    let s_k : Submonoid.powers Q := ⟨Q ^ k, ⟨k, rfl⟩⟩
    have hmul : j_Q (IsLocalization.mk' R_Q p s_k) * φ (Q ^ k) = φ p := by
      have h1 : j_Q (algebraMap (Polynomial K) R_Q (Q ^ k)) = φ (Q ^ k) :=
        IsLocalization.Away.lift_eq Q (isUnit_iff_ne_zero.mpr hQ_RF_ne) (Q ^ k)
      rw [← h1, ← map_mul]
      change j_Q (IsLocalization.mk' R_Q p s_k * algebraMap (Polynomial K) R_Q s_k.val) = _
      rw [IsLocalization.mk'_spec]
      exact IsLocalization.Away.lift_eq Q (isUnit_iff_ne_zero.mpr hQ_RF_ne) p
    rw [hz, zero_mul] at hmul
    have hp0 : p = 0 := hφ_inj (hmul.symm.trans (map_zero φ).symm)
    subst hp0
    exact IsLocalization.mk'_zero _
  let F_Q : Polynomial R_Q := F.map (algebraMap (Polynomial K) R_Q)
  have hF_Q_monic : F_Q.Monic := hF_monic.map _
  let B := AdjoinRoot F_Q
  let _ : Algebra R_Q (RatFunc K) := j_Q.toRingHom.toAlgebra
  have hF_Q_map : F_Q.map (algebraMap R_Q (RatFunc K)) = F_RF := by
    dsimp only [F_Q, F_RF]
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext fun p ↦
      IsLocalization.Away.lift_eq Q (isUnit_iff_ne_zero.mpr hQ_RF_ne) p
  have hF_Q_ev : F_Q.eval₂
      ((IsScalarTower.toAlgHom K (RatFunc K) (AdjoinRoot F_RF)).comp j_Q).toRingHom
      (AdjoinRoot.root F_RF) = 0 := by
    have hcomp : ((IsScalarTower.toAlgHom K (RatFunc K) (AdjoinRoot F_RF)).comp j_Q).toRingHom =
        (AdjoinRoot.of F_RF).comp (algebraMap R_Q (RatFunc K)) := rfl
    rw [hcomp, ← Polynomial.eval₂_map, hF_Q_map]
    exact AdjoinRoot.eval₂_root F_RF
  let j_B : B →ₐ[K] AdjoinRoot F_RF :=
    AdjoinRoot.liftAlgHom F_Q
      ((IsScalarTower.toAlgHom K (RatFunc K) (AdjoinRoot F_RF)).comp j_Q)
      (AdjoinRoot.root F_RF) hF_Q_ev
  have hj_B_inj : Function.Injective j_B :=
    adjoinRoot_lift_injective_of_monic_map (R := R_Q) (S := RatFunc K)
      hj_Q_inj hF_Q_monic hF_Q_map hF_RF_irr
  have hmem_jB : ∀ x : Γ(C.toScheme, U), ∃ b : B, j_B b = ιU x := by
    have hgen : ∀ g ∈ s, ιU g ∈ j_B.range := by
      intro g hg
      have hdecomp : ιU g = ∑ i : Fin pbRF.dim, coeffU g i • pbRF.basis i :=
        (pbRF.basis.sum_repr (ιU g)).symm
      rw [hdecomp]
      refine sum_mem fun i _ ↦ ?_
      have hdvd : (coeffU g i).denom ∣ Q :=
        dvd_trans (Finset.dvd_prod_of_mem (fun k ↦ (coeffU g k).denom) (Finset.mem_univ i))
          (Finset.dvd_prod_of_mem (fun x ↦ ∏ k : Fin pbRF.dim, (coeffU x k).denom) hg)
      obtain ⟨r, hr⟩ := hdvd
      let s_Q : Submonoid.powers Q := ⟨Q, ⟨1, pow_one Q⟩⟩
      let c_Q : R_Q := IsLocalization.mk' R_Q ((coeffU g i).num * r) s_Q
      have hc_Q : j_Q c_Q = coeffU g i := by
        have hmul : j_Q c_Q * φ Q = φ ((coeffU g i).num * r) := by
          have h1 : j_Q (algebraMap (Polynomial K) R_Q Q) = φ Q :=
            IsLocalization.Away.lift_eq Q (isUnit_iff_ne_zero.mpr hQ_RF_ne) Q
          rw [← h1, ← map_mul]
          change j_Q (IsLocalization.mk' R_Q ((coeffU g i).num * r) s_Q *
            algebraMap (Polynomial K) R_Q s_Q.val) = _
          rw [IsLocalization.mk'_spec]
          exact IsLocalization.Away.lift_eq Q (isUnit_iff_ne_zero.mpr hQ_RF_ne) _
        have hden0 : φ (coeffU g i).denom ≠ 0 :=
          (map_ne_zero_iff φ hφ_inj).mpr (RatFunc.denom_ne_zero _)
        have hr0 : φ r ≠ 0 := by
          intro hr0; apply hQ_RF_ne; rw [hr, map_mul, hr0, mul_zero]
        apply mul_right_cancel₀ hQ_RF_ne
        rw [hmul, hr, map_mul, map_mul]
        conv_rhs => arg 1; rw [← RatFunc.num_div_denom (coeffU g i)]
        dsimp only [φ] at hden0 hr0 ⊢
        field_simp
      refine ⟨AdjoinRoot.of F_Q c_Q * AdjoinRoot.root F_Q ^ i.val, ?_⟩
      rw [map_mul, map_pow]
      change AdjoinRoot.lift _ _ hF_Q_ev (AdjoinRoot.of F_Q c_Q) *
        AdjoinRoot.lift _ _ hF_Q_ev (AdjoinRoot.root F_Q) ^ i.val = _
      rw [AdjoinRoot.lift_of, AdjoinRoot.lift_root]
      change algebraMap (RatFunc K) (AdjoinRoot F_RF) (j_Q c_Q) * AdjoinRoot.root F_RF ^ i.val = _
      rw [hc_Q, Algebra.smul_def, pbRF.coe_basis, AdjoinRoot.powerBasis_gen]
    intro x
    have hx_mem : x ∈ Algebra.adjoin K (s : Set Γ(C.toScheme, U)) := by rw [hs]; trivial
    have hsub : Algebra.adjoin K (s : Set Γ(C.toScheme, U)) ≤ j_B.range.comap ιU :=
      Algebra.adjoin_le fun g hg ↦ hgen g hg
    exact hsub hx_mem
  choose liftU_fun hliftU_fun using hmem_jB
  let liftU : Γ(C.toScheme, U) →ₐ[K] B :=
    { toFun := liftU_fun
      map_one' := hj_B_inj (by rw [hliftU_fun 1, map_one, map_one])
      map_mul' := fun x y ↦ hj_B_inj (by
        rw [hliftU_fun (x * y), map_mul, map_mul, hliftU_fun x, hliftU_fun y])
      map_zero' := hj_B_inj (by rw [hliftU_fun 0, map_zero, map_zero])
      map_add' := fun x y ↦ hj_B_inj (by
        rw [hliftU_fun (x + y), map_add, map_add, hliftU_fun x, hliftU_fun y])
      commutes' := fun c ↦ hj_B_inj (by
        rw [hliftU_fun (algebraMap K _ c), AlgHom.commutes, AlgHom.commutes]) }
  refine ⟨F, Q, hF_monic, hF_deg.trans hP_deg, hQ_ne, ?_, ?_⟩
  · -- Geometric irreducibility over every field extension `M / K`
    intro M _ _
    have _ : Algebra.IsRegularExtension K C.toScheme.functionField :=
      (Scheme.geometricallyIntegral_iff_isRegularExtension_functionField K C.toScheme).mp
        inferInstance
    have _ : IsDomain (C.toScheme.functionField ⊗[K] M) :=
      Algebra.IsRegularExtension.isDomain_tensorProduct M
    let eTM : AdjoinRoot F_RF ⊗[K] M ≃ₐ[K] C.toScheme.functionField ⊗[K] M :=
      Algebra.TensorProduct.congr eFC (AlgEquiv.refl : M ≃ₐ[K] M)
    have _ : IsDomain (AdjoinRoot F_RF ⊗[K] M) := eTM.injective.isDomain eTM.toRingHom
    exact irreducible_map_ratFunc_of_isDomain_tensorProduct hF_monic hF_RF_irr
  · -- Lifting rational roots `(a, b)` with `Q(a) ≠ 0` and `F(a, b) = 0` to `C(L)`
    intro L _ _ a b haQ hFab
    let ev_Q : R_Q →ₐ[K] L :=
      IsLocalization.Away.liftAlgHom Q (f := Polynomial.aeval a)
        (isUnit_iff_ne_zero.mpr haQ)
    have hFQ_b : F_Q.eval₂ ev_Q.toRingHom b = 0 := by
      dsimp only [F_Q]
      rw [Polynomial.eval₂_map]
      have hcomp : ev_Q.toRingHom.comp (algebraMap (Polynomial K) R_Q) =
          (Polynomial.aeval a).toRingHom :=
        RingHom.ext fun p ↦
          IsLocalization.Away.lift_eq Q (isUnit_iff_ne_zero.mpr haQ) p
      rw [hcomp, ← Polynomial.eval_map]
      exact hFab
    let ev_B : B →ₐ[K] L := AdjoinRoot.liftAlgHom F_Q ev_Q b hFQ_b
    let ev_U : Γ(C.toScheme, U) →ₐ[K] L := ev_B.comp liftU
    exact ⟨Scheme.Hom.RationalPoint.map hw
      ((Scheme.Hom.rationalPointSpecEquivAlgHom (k := K) (A := Γ(C.toScheme, U)) (L := L)).symm
        ev_U)⟩

end PaperLib.FieldTheory.Galois
