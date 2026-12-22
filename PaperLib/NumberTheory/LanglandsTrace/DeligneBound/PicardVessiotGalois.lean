module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.PicardVessiotRing
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Unramified.Field

/-!
# Picard–Vessiot Differential Galois Group, Torsor, and Fixed-Field Theorem

This file establishes the Galois theory of a Picard–Vessiot extension `PVRing D A` / `PVFrac D A`
over a differential field `(L, D)` with algebraically closed constant field `K` of characteristic
zero:
1. Reducedness of `R ⊗[L] R` for any finitely generated domain `R` over a characteristic-zero
   field `L` (`Dwork.isReduced_tensorProduct_self_of_charZero`).
2. The differential Galois group `Dwork.PVGal`, its faithful matrix representation
   `Dwork.pvGalToGL`, and its extension `Dwork.pvGalFrac` to `PVFrac D A`.
3. The Hopf algebra `Dwork.pvHopfAlg`, torsor isomorphism `Dwork.pvTorsorEquiv`, finite
   generation and reducedness of `pvHopfAlg`, weak Nullstellensatz, and the Galois fixed-field
   theorem `Dwork.pvFrac_fixed_eq_L`.
-/

public section

open scoped TensorProduct Matrix

namespace Dwork

/-! ### Section 1: Reducedness of `R ⊗[L] R` in characteristic zero -/

section ReducedTensor

/-- Opaque field copy used to avoid an `E`-algebra instance diamond in
`isReduced_tensorProduct_self_of_charZero`. -/
private structure FreshCopy (α : Type*) where
  val : α

private def freshCopyEquiv (α : Type*) : FreshCopy α ≃ α where
  toFun := FreshCopy.val
  invFun := FreshCopy.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance freshCopyField (α : Type*) [Field α] : Field (FreshCopy α) :=
  (freshCopyEquiv α).field

private instance freshCopyAlgebra (L α : Type*) [CommSemiring L] [Field α] [Algebra L α] :
    Algebra L (FreshCopy α) where
  algebraMap :=
    { toFun := fun l => ⟨algebraMap L α l⟩
      map_one' := congrArg FreshCopy.mk (map_one _)
      map_mul' := fun _ _ => congrArg FreshCopy.mk (map_mul _ _ _)
      map_zero' := congrArg FreshCopy.mk (map_zero _)
      map_add' := fun _ _ => congrArg FreshCopy.mk (map_add _ _ _) }
  smul l x := ⟨l • x.val⟩
  commutes' l x := congrArg FreshCopy.mk (Algebra.commutes l x.val)
  smul_def' l x := congrArg FreshCopy.mk (Algebra.smul_def l x.val)

private lemma isReduced_of_field_baseChange {L E F F' : Type*} [Field L] [Field E] [Field F]
    [Field F'] [Algebra L E] [Algebra L F] [Algebra E F] [IsScalarTower L E F] [Algebra L F']
    [Algebra.Unramified E F] (jE : E →ₐ[L] F') (jF : F →ₐ[L] F')
    (hinj : Function.Injective (Algebra.TensorProduct.lift jE jF fun _ _ => Commute.all _ _)) :
    IsReduced (F ⊗[L] F) := by
  let : Algebra E F' := jE.toRingHom.toAlgebra
  have : IsScalarTower L E F' := IsScalarTower.of_algebraMap_eq' jE.comp_algebraMap.symm
  let jEF_E : (E ⊗[L] F) →ₐ[E] F' :=
    { toRingHom := (Algebra.TensorProduct.lift jE jF fun _ _ => Commute.all _ _).toRingHom
      commutes' := fun e => by
        change Algebra.TensorProduct.lift jE jF (fun _ _ => Commute.all _ _) (e ⊗ₜ[L] 1) = jE e
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one] }
  have : IsReduced (F' ⊗[E] F) := Algebra.FormallyUnramified.isReduced_of_field F' (F' ⊗[E] F)
  have hmap_E_inj : Function.Injective (Algebra.TensorProduct.map jEF_E (AlgHom.id E F)) :=
    Module.Flat.rTensor_preserves_injective_linearMap jEF_E.toLinearMap hinj
  let eCancel : F ⊗[L] F ≃ₐ[E] (E ⊗[L] F) ⊗[E] F :=
    (Algebra.TensorProduct.cancelBaseChange L E E F F).symm.trans
      (Algebra.TensorProduct.comm E F (E ⊗[L] F))
  exact isReduced_of_injective
    ((Algebra.TensorProduct.map jEF_E (AlgHom.id E F)).comp eCancel.toAlgHom)
    (hmap_E_inj.comp eCancel.injective)

/-- For any finitely generated integral domain `R` over a characteristic-zero field `L`,
`R ⊗[L] R` is reduced. -/
theorem isReduced_tensorProduct_self_of_charZero {L R : Type*} [Field L] [CharZero L]
    [CommRing R] [IsDomain R] [Algebra L R] [Algebra.FiniteType L R] :
    IsReduced (R ⊗[L] R) := by
  classical
  let F := FractionRing R
  have hinjRF : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hmap_inj : Function.Injective
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom L R F)
        (IsScalarTower.toAlgHom L R F)) := by
    have hcomp : (Algebra.TensorProduct.map (IsScalarTower.toAlgHom L R F)
        (IsScalarTower.toAlgHom L R F)).toLinearMap =
        (LinearMap.rTensor F (IsScalarTower.toAlgHom L R F).toLinearMap).comp
          (LinearMap.lTensor R (IsScalarTower.toAlgHom L R F).toLinearMap) := by
      ext r₁ r₂; rfl
    change Function.Injective (Algebra.TensorProduct.map _ _).toLinearMap
    rw [hcomp]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ hinjRF).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ hinjRF)
  suffices hF : IsReduced (F ⊗[L] F) from isReduced_of_injective _ hmap_inj
  obtain ⟨s₀, hs₀⟩ := ‹Algebra.FiniteType L R›.out
  let t₀ : Set F := algebraMap R F '' (s₀ : Set R)
  have hmem_adj : ∀ r : R, algebraMap R F r ∈ Algebra.adjoin L t₀ := fun r => by
    have hr : r ∈ Algebra.adjoin L (s₀ : Set R) := hs₀ ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
    | algebraMap l =>
      rw [← IsScalarTower.algebraMap_apply L R F]; exact Subalgebra.algebraMap_mem _ l
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | mul u v _ _ hu hv => rw [map_mul]; exact mul_mem hu hv
  have ht₀_alg : Algebra.IsAlgebraic (Algebra.adjoin L t₀) F := by
    rw [Algebra.isAlgebraic_def]
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have hbF : algebraMap R F b ≠ 0 :=
      (map_ne_zero_iff _ hinjRF).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    let p_x : Polynomial (Algebra.adjoin L t₀) :=
      Polynomial.C ⟨algebraMap R F b, hmem_adj b⟩ * Polynomial.X -
        Polynomial.C ⟨algebraMap R F a, hmem_adj a⟩
    refine ⟨p_x, fun h0 => ?_, by simp [p_x, mul_div_cancel₀ _ hbF]⟩
    have h1 : (p_x.coeff 1 : F) = 0 := by rw [h0, Polynomial.coeff_zero]; rfl
    simp only [p_x, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ,
      sub_zero] at h1
    exact hbF h1
  obtain ⟨s, -, hs_tb⟩ := exists_isTranscendenceBasis_subset (R := L) t₀
  let E : IntermediateField L F := IntermediateField.adjoin L (Set.range ((↑) : s → F))
  have hE_alg : Algebra.IsAlgebraic E F := by
    have hsub : Algebra.adjoin L (Set.range ((↑) : s → F)) ≤ E.toSubalgebra :=
      Algebra.adjoin_le fun x hx => IntermediateField.subset_adjoin L _ hx
    have halg_adj : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range ((↑) : s → F))) F :=
      hs_tb.isAlgebraic
    rw [Algebra.isAlgebraic_def] at halg_adj ⊢
    intro x
    obtain ⟨p, hp0, hpx⟩ := halg_adj x
    let inc : Algebra.adjoin L (Set.range ((↑) : s → F)) →+* E :=
      (Subalgebra.inclusion hsub).toRingHom
    have hinc_inj : Function.Injective inc := Subalgebra.inclusion_injective hsub
    refine ⟨p.map inc, fun h0 => hp0 (Polynomial.map_injective inc hinc_inj
      (by rwa [Polynomial.map_zero])), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpx
  have hF_fin : Module.Finite E F := by
    have htop : IntermediateField.adjoin E t₀ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) x
      have hmem : ∀ r : R, algebraMap R F r ∈ IntermediateField.adjoin E t₀ := fun r =>
        (Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin E t₀ hy :
          Algebra.adjoin L t₀ ≤ (IntermediateField.adjoin E t₀).toSubalgebra.restrictScalars L)
          (hmem_adj r)
      exact div_mem (hmem a) (hmem b)
    have : Finite t₀ := (s₀.finite_toSet.image _).to_subtype
    have hfd : FiniteDimensional E (IntermediateField.adjoin E t₀) :=
      IntermediateField.finiteDimensional_adjoin fun y _ =>
        (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    exact Module.Finite.equiv (htop ▸ IntermediateField.topEquiv).toLinearEquiv
  have hE_char0 : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Algebra.FormallyEtale E F := Algebra.FormallyEtale.of_isSeparable E F
  have : Algebra.Unramified E F := {}
  let Fcopy := FreshCopy F
  let eCopy : F ≃ₐ[L] Fcopy :=
    { toEquiv := (freshCopyEquiv F).symm
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F' := FractionRing (MvPolynomial s Fcopy)
  let eE : FractionRing (MvPolynomial s L) ≃ₐ[L] E := hs_tb.1.aevalEquivField
  let mLF : MvPolynomial s L →ₐ[L] MvPolynomial s Fcopy :=
    MvPolynomial.mapAlgHom (Algebra.ofId L Fcopy)
  have hmLF_inj : Function.Injective mLF :=
    MvPolynomial.map_injective _ (algebraMap L Fcopy).injective
  let jFrac : FractionRing (MvPolynomial s L) →ₐ[L] F' :=
    IsFractionRing.liftAlgHom (g := (IsScalarTower.toAlgHom L (MvPolynomial s Fcopy) F').comp mLF)
      (fun a b h => hmLF_inj (IsFractionRing.injective (MvPolynomial s Fcopy) F' h))
  let jE : E →ₐ[L] F' := jFrac.comp eE.symm.toAlgHom
  let jF : F →ₐ[L] F' := ((IsScalarTower.toAlgHom L (MvPolynomial s Fcopy) F').comp
    { toRingHom := MvPolynomial.C, commutes' := fun _ => rfl }).comp eCopy.toAlgHom
  let jEF : E ⊗[L] F →ₐ[L] F' := Algebra.TensorProduct.lift jE jF (fun _ _ => Commute.all _ _)
  have hjEF_inj : Function.Injective jEF := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let eSwap : E ⊗[L] F ≃ₐ[L] Fcopy ⊗[L] FractionRing (MvPolynomial s L) :=
      (Algebra.TensorProduct.comm L E F).trans (Algebra.TensorProduct.congr eCopy eE.symm)
    let jFcopy : Fcopy →ₐ[L] F' := (IsScalarTower.toAlgHom L (MvPolynomial s Fcopy) F').comp
      { toRingHom := MvPolynomial.C, commutes' := fun _ => rfl }
    let z' := eSwap z
    suffices hz' : z' = 0 from eSwap.injective (by simpa [z'] using hz')
    have hmap_z' : (Algebra.TensorProduct.lift jFcopy jFrac
        (fun _ _ => Commute.all _ _)) z' = 0 := by
      have hcomp : (Algebra.TensorProduct.lift jFcopy jFrac (fun _ _ => Commute.all _ _)).comp
          eSwap.toAlgHom = jEF := by
        apply Algebra.TensorProduct.ext'
        intro e f
        change Algebra.TensorProduct.lift jFcopy jFrac (fun _ _ => Commute.all _ _)
            (eCopy f ⊗ₜ[L] eE.symm e) =
          Algebra.TensorProduct.lift jE jF (fun _ _ => Commute.all _ _) (e ⊗ₜ[L] f)
        rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, mul_comm]; rfl
      simpa [z', hz] using AlgHom.congr_fun hcomp z
    have hclear : ∀ u : Fcopy ⊗[L] FractionRing (MvPolynomial s L),
        ∃ (d : MvPolynomial s L) (w : Fcopy ⊗[L] MvPolynomial s L), d ≠ 0 ∧
          ((1 : Fcopy) ⊗ₜ[L]
            algebraMap (MvPolynomial s L) (FractionRing (MvPolynomial s L)) d) * u =
            Algebra.TensorProduct.map (AlgHom.id L Fcopy)
              (IsScalarTower.toAlgHom L (MvPolynomial s L) _) w := fun u => by
      induction u using TensorProduct.inductionOn with
      | tmul y q =>
        obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial s L) q
        have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
        have hdF : algebraMap (MvPolynomial s L) (FractionRing (MvPolynomial s L)) d ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial s L) _)).mpr hd0
        refine ⟨d, y ⊗ₜ[L] a, hd0, ?_⟩
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
        congr 1; exact mul_div_cancel₀ _ hdF
      | add u₁ u₂ hu₁ hu₂ =>
        rcases hu₁ with ⟨d₁, w₁, hd₁, h₁⟩; rcases hu₂ with ⟨d₂, w₂, hd₂, h₂⟩
        refine ⟨d₁ * d₂, ((1 : Fcopy) ⊗ₜ[L] d₂) * w₁ + ((1 : Fcopy) ⊗ₜ[L] d₁) * w₂,
          mul_ne_zero hd₁ hd₂, ?_⟩
        have h11 : ((1 : Fcopy) ⊗ₜ[L]
            algebraMap (MvPolynomial s L) (FractionRing (MvPolynomial s L)) (d₁ * d₂)) =
            ((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₁) *
              ((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₂) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
        rw [h11, mul_add]
        calc ((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₁) *
              ((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₂) * u₁ +
              ((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₁) *
              ((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₂) * u₂
            = ((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₂) *
                (((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₁) * u₁) +
              ((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₁) *
                (((1 : Fcopy) ⊗ₜ[L] algebraMap (MvPolynomial s L) _ d₂) * u₂) := by ring
          _ = _ := by rw [h₁, h₂, map_add, map_mul, map_mul]; simp
    obtain ⟨d, w, hd0, hw⟩ := hclear z'
    have hw0 : w = 0 := by
      apply (MvPolynomial.algebraTensorAlgEquiv L Fcopy (σ := s)).injective
      apply IsFractionRing.injective (MvPolynomial s Fcopy) F'
      rw [map_zero, map_zero]
      have h1 := congrArg (Algebra.TensorProduct.lift jFcopy jFrac
        (fun _ _ => Commute.all _ _)) hw
      rw [map_mul, hmap_z', mul_zero] at h1
      have h2 : (Algebra.TensorProduct.lift jFcopy jFrac (fun _ _ => Commute.all _ _)).comp
          (Algebra.TensorProduct.map (AlgHom.id L Fcopy)
            (IsScalarTower.toAlgHom L (MvPolynomial s L) _)) =
          (IsScalarTower.toAlgHom L (MvPolynomial s Fcopy) F').comp
            ((MvPolynomial.algebraTensorAlgEquiv L Fcopy (σ := s)).restrictScalars L).toAlgHom := by
        have hjFrac_alg : ∀ p : MvPolynomial s L,
            jFrac (algebraMap (MvPolynomial s L) (FractionRing (MvPolynomial s L)) p) =
              algebraMap (MvPolynomial s Fcopy) F' (mLF p) := fun p =>
          IsLocalization.lift_eq _ p
        apply Algebra.TensorProduct.ext'
        intro y p
        change (Algebra.TensorProduct.lift jFcopy jFrac (fun _ _ => Commute.all _ _))
            (y ⊗ₜ[L] algebraMap (MvPolynomial s L) (FractionRing (MvPolynomial s L)) p) =
          algebraMap (MvPolynomial s Fcopy) F'
            (MvPolynomial.algebraTensorAlgEquiv L Fcopy (y ⊗ₜ[L] p))
        rw [Algebra.TensorProduct.lift_tmul, hjFrac_alg, MvPolynomial.algebraTensorAlgEquiv_tmul,
          MvPolynomial.smul_eq_C_mul, map_mul]; rfl
      simpa [← h1] using (AlgHom.congr_fun h2 w).symm
    rw [hw0, map_zero] at hw
    have hdF : algebraMap (MvPolynomial s L) (FractionRing (MvPolynomial s L)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial s L) _)).mpr hd0
    have hd_unit : IsUnit ((1 : Fcopy) ⊗ₜ[L]
        algebraMap (MvPolynomial s L) (FractionRing (MvPolynomial s L)) d) :=
      IsUnit.of_mul_eq_one ((1 : Fcopy) ⊗ₜ[L] (algebraMap (MvPolynomial s L) _ d)⁻¹) (by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ hdF]; rfl)
    exact hd_unit.mul_right_eq_zero.mp hw
  exact isReduced_of_field_baseChange jE jF hjEF_inj

end ReducedTensor

/-! ### Section 2: Abstract Hopf Algebra, Torsor, and Nullstellensatz Engine -/

section AbstractHopf

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Weak Nullstellensatz: on any reduced finitely generated algebra `H` over an algebraically
closed field `K`, every nonzero `h : H` has a `K`-point `χ : H →ₐ[K] K` with `χ h ≠ 0`. -/
private lemma exists_algHom_ne_zero_of_isReduced [IsAlgClosed K] {H : Type*} [CommRing H]
    [Algebra K H] [Algebra.FiniteType K H] [IsReduced H] {h : H} (hh : h ≠ 0) :
    ∃ χ : H →ₐ[K] K, χ h ≠ 0 := by
  classical
  let I : Ideal (Polynomial H) := Ideal.span {Polynomial.C h * Polynomial.X - 1}
  have hI_ne : I ≠ ⊤ := fun htop => by
    rcases Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : Polynomial H) ∈ I) with
      ⟨q, hq⟩
    rw [mul_comm] at hq
    have hcoeff : ∀ k : ℕ, q.coeff k = -(h ^ k) := fun k => by
      induction k with
      | zero =>
        have h0 := congrArg (fun p : Polynomial H => p.coeff 0) hq
        rw [mul_sub, mul_one, Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X_zero,
          (AddMonoidAlgebra.coeff_one_zero (M := ℕ)), zero_sub] at h0
        calc q.coeff 0 = -(-q.coeff 0) := (neg_neg _).symm
          _ = -1 := by rw [← h0]
          _ = -(h ^ 0) := by rw [pow_zero]
      | succ k ih =>
        have hk := congrArg (fun p : Polynomial H => p.coeff (k + 1)) hq
        rw [mul_sub, mul_one, Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C] at hk
        have hone : (1 : Polynomial H).coeff (k + 1) = 0 := by simp [Polynomial.coeff_one]
        rw [hone] at hk
        calc q.coeff (k + 1) = q.coeff k * h := (sub_eq_zero.mp hk.symm).symm
          _ = -(h ^ k) * h := by rw [ih]
          _ = -(h ^ (k + 1)) := by rw [pow_succ, neg_mul]
    have hgt : q.coeff (q.natDegree + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
    rw [hcoeff (q.natDegree + 1), neg_eq_zero] at hgt
    exact hh (IsReduced.eq_zero h ⟨q.natDegree + 1, hgt⟩)
  obtain ⟨𝔪, h𝔪_max, hI_le⟩ := Ideal.exists_le_maximal I hI_ne
  let F := Polynomial H ⧸ 𝔪
  let : Field F := Ideal.Quotient.field 𝔪
  have hPoly_fg : Algebra.FiniteType K (Polynomial H) := by
    obtain ⟨s, hs⟩ := ‹Algebra.FiniteType K H›.out
    let gens : Finset (Polynomial H) := insert Polynomial.X (s.image Polynomial.C)
    let T : Subalgebra K (Polynomial H) := Algebra.adjoin K (gens : Set (Polynomial H))
    have hC_mem : ∀ a : H, Polynomial.C a ∈ T := fun a => by
      have ha : a ∈ Algebra.adjoin K (s : Set H) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem y hy => exact Algebra.subset_adjoin (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)))
      | algebraMap c =>
        have : Polynomial.C (algebraMap K H c) = algebraMap K (Polynomial H) c := rfl
        rw [this]; exact T.algebraMap_mem c
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
      | mul u v _ _ hu hv => rw [map_mul]; exact mul_mem hu hv
    have htop : ∀ p : Polynomial H, p ∈ T := fun p => by
      induction p using Polynomial.induction_on with
      | C a => exact hC_mem a
      | add p q hp hq => exact add_mem hp hq
      | monomial m a _ =>
        exact mul_mem (hC_mem a) (pow_mem (Algebra.subset_adjoin
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) _)
    exact ⟨⟨gens, eq_top_iff.mpr fun p _ => htop p⟩⟩
  have hF_fg : Algebra.FiniteType K F :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K 𝔪) Ideal.Quotient.mk_surjective
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg K F
  let B := MvPolynomial (Fin s) K
  let : Algebra B F := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral B F := ⟨hg_int⟩
  have hB_field : IsField B :=
    (Algebra.IsIntegral.isField_iff_isField (R := B) (S := F) hg_inj).mpr (Field.toIsField F)
  have hs0 : IsEmpty (Fin s) := ⟨fun i => by
    have hX0 : (MvPolynomial.X i : B) ≠ 0 := MvPolynomial.X_ne_zero i
    obtain ⟨u, hu⟩ := hB_field.mul_inv_cancel hX0
    have hev := congrArg (MvPolynomial.aeval (0 : Fin s → K)) hu
    simp at hev⟩
  have hF_int : Algebra.IsIntegral K F := ⟨fun x => by
    obtain ⟨P, hP_mon, hP_eval⟩ := hg_int x
    let eBK : B →ₐ[K] K := MvPolynomial.aeval fun i => isEmptyElim i
    have hBK_inv : (Algebra.ofId K B).comp eBK = AlgHom.id K B := by
      apply MvPolynomial.algHom_ext; intro i; exact isEmptyElim i
    refine ⟨P.map eBK.toRingHom, hP_mon.map eBK.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap K F).comp eBK.toRingHom = g.toRingHom := by
      apply RingHom.ext; intro b
      change algebraMap K F (eBK b) = g b
      rw [← g.commutes (eBK b)]
      exact congrArg g (AlgHom.congr_fun hBK_inv b)
    rw [hcomp]; exact hP_eval⟩
  let eKF : K ≃ₐ[K] F := AlgEquiv.ofBijective (Algebra.ofId K F)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := F))
  let χ : H →ₐ[K] K := eKF.symm.toAlgHom.comp ((Ideal.Quotient.mkₐ K 𝔪).comp
    (Polynomial.CAlgHom))
  refine ⟨χ, fun h0 => ?_⟩
  have h1 : Ideal.Quotient.mk 𝔪 (Polynomial.C h * Polynomial.X - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le (Ideal.subset_span (Set.mem_singleton _)))
  have hch : Ideal.Quotient.mk 𝔪 (Polynomial.C h) = 0 := by
    have h2 : (Ideal.Quotient.mkₐ K 𝔪) (Polynomial.C h) = (0 : F) :=
      eKF.symm.injective (by simpa [χ] using h0)
    simpa [F] using h2
  rw [map_sub, map_mul, map_one, hch, zero_mul, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

/-- Tensor-product derivation `D_R ⊗ 1 + 1 ⊗ D_R` on `R ⊗[L] R` for any differential `L`-algebra
`R` extending `(L, D)`. -/
private noncomputable def tensorDeriv {R : Type*} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (D : Derivation K L L) (DR : Derivation K R R)
    (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l)) :
    Derivation K (R ⊗[L] R) (R ⊗[L] R) := by
  let f : R ⊗[L] R →+ R ⊗[L] R := TensorProduct.liftAddHom
    { toFun := fun a =>
        { toFun := fun b => DR a ⊗ₜ[L] b + a ⊗ₜ[L] DR b
          map_zero' := by simp
          map_add' := fun x y => by simp only [map_add, TensorProduct.tmul_add]; abel }
      map_zero' := by ext b; simp
      map_add' := fun x y => by
        ext b
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, map_add,
          TensorProduct.add_tmul]
        abel }
    (fun l a b => by
      change DR (l • a) ⊗ₜ[L] b + (l • a) ⊗ₜ[L] DR b = DR a ⊗ₜ[L] (l • b) + a ⊗ₜ[L] DR (l • b)
      rw [Algebra.smul_def l a, Algebra.smul_def l b, DR.leibniz, DR.leibniz, hDR_alg,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have h1 : (algebraMap L R l * DR a + a * algebraMap L R (D l)) ⊗ₜ[L] b =
          (l • DR a) ⊗ₜ[L] b + (D l • a) ⊗ₜ[L] b := by
        rw [TensorProduct.add_tmul, Algebra.smul_def, Algebra.smul_def, mul_comm a]
      have h2 : a ⊗ₜ[L] (algebraMap L R l * DR b + b * algebraMap L R (D l)) =
          a ⊗ₜ[L] (l • DR b) + a ⊗ₜ[L] (D l • b) := by
        rw [TensorProduct.tmul_add, Algebra.smul_def, Algebra.smul_def, mul_comm b]
      have h3 : (algebraMap L R l * a) ⊗ₜ[L] DR b = a ⊗ₜ[L] (l • DR b) := by
        rw [← Algebra.smul_def, TensorProduct.smul_tmul]
      have h4 : (l • DR a) ⊗ₜ[L] b = DR a ⊗ₜ[L] (algebraMap L R l * b) := by
        rw [← Algebra.smul_def, TensorProduct.smul_tmul]
      have h5 : (D l • a) ⊗ₜ[L] b = a ⊗ₜ[L] (D l • b) := TensorProduct.smul_tmul _ _ _
      rw [h1, h2, h3, h4, h5]; abel)
  refine Derivation.mk'
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c z => by
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          change f (c • (a ⊗ₜ[L] b)) = c • f (a ⊗ₜ[L] b)
          rw [TensorProduct.smul_tmul']
          change DR (c • a) ⊗ₜ[L] b + (c • a) ⊗ₜ[L] DR b = c • (DR a ⊗ₜ[L] b + a ⊗ₜ[L] DR b)
          rw [DR.map_smul, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
    (fun z₁ z₂ => by
      have hleib : ∀ u v : R ⊗[L] R, f (u * v) = u * f v + v * f u := fun u v => by
        induction u using TensorProduct.inductionOn with
        | tmul a₁ b₁ =>
          induction v using TensorProduct.inductionOn with
          | tmul a₂ b₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change DR (a₁ * a₂) ⊗ₜ[L] (b₁ * b₂) + (a₁ * a₂) ⊗ₜ[L] DR (b₁ * b₂) =
              (a₁ ⊗ₜ[L] b₁) * (DR a₂ ⊗ₜ[L] b₂ + a₂ ⊗ₜ[L] DR b₂) +
                (a₂ ⊗ₜ[L] b₂) * (DR a₁ ⊗ₜ[L] b₁ + a₁ ⊗ₜ[L] DR b₁)
            simp only [DR.leibniz, smul_eq_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
              TensorProduct.add_tmul, TensorProduct.tmul_add]
            rw [mul_comm a₂ a₁, mul_comm b₂ b₁]; abel
          | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add, add_mul]; abel
        | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul, mul_add]; abel
      exact hleib z₁ z₂)

private lemma tensorDeriv_tmul {R : Type*} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (D : Derivation K L L) (DR : Derivation K R R)
    (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l)) (a b : R) :
    tensorDeriv D DR hDR_alg (a ⊗ₜ[L] b) = DR a ⊗ₜ[L] b + a ⊗ₜ[L] DR b := by rfl

private noncomputable def hopfSubalg {R : Type*} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (D : Derivation K L L) (DR : Derivation K R R)
    (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l)) :
    Subalgebra K (R ⊗[L] R) where
  carrier := {z | tensorDeriv D DR hDR_alg z = 0}
  mul_mem' {x y} hx hy := by
    change tensorDeriv D DR hDR_alg (x * y) = 0
    rw [(tensorDeriv D DR hDR_alg).leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  one_mem' := (tensorDeriv D DR hDR_alg).map_one_eq_zero
  add_mem' {x y} hx hy := by
    change tensorDeriv D DR hDR_alg (x + y) = 0; rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero _
  algebraMap_mem' c := (tensorDeriv D DR hDR_alg).map_algebraMap c

private lemma eq_of_fundMat_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra L R]
    (Φ : Matrix (Fin n) (Fin n) R) (detInv : R) (hdet : Φ.det * detInv = 1)
    (hgen : Algebra.adjoin L (Set.range (fun p : Fin n × Fin n => Φ p.1 p.2) ∪ {detInv}) = ⊤)
    (f g : R →ₐ[L] R) (hmat : ∀ i j, f (Φ i j) = g (Φ i j)) : f = g := by
  have hdet_eq : f Φ.det = g Φ.det := by
    change f.toRingHom Φ.det = g.toRingHom Φ.det
    rw [RingHom.map_det, RingHom.map_det]
    congr 1; ext i j; exact hmat i j
  have hinv : f detInv = g detInv := by
    have hf : f Φ.det * f detInv = 1 := by rw [← map_mul, hdet, map_one]
    have hg : g detInv * g Φ.det = 1 := by rw [mul_comm, ← map_mul, hdet, map_one]
    calc f detInv = (g detInv * g Φ.det) * f detInv := by rw [hg, one_mul]
      _ = g detInv * (f Φ.det * f detInv) := by rw [hdet_eq, mul_assoc]
      _ = g detInv := by rw [hf, mul_one]
  apply AlgHom.ext
  intro x
  have hx : x ∈ Algebra.adjoin L (Set.range (fun p : Fin n × Fin n => Φ p.1 p.2) ∪ {detInv}) :=
    hgen ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨⟨i, j⟩, rfl⟩ | rfl
    · exact hmat i j
    · exact hinv
  | algebraMap l => rw [f.commutes, g.commutes]
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | mul u v _ _ hu hv => rw [map_mul, map_mul, hu, hv]

private noncomputable def hopfZ {n : ℕ} {R : Type*} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (DR : Derivation K R R) (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l))
    (Φ ΦInv : Matrix (Fin n) (Fin n) R)
    (hΦ : ∀ i j, DR (Φ i j) = ∑ k : Fin n, algebraMap L R (A i k) * Φ k j)
    (hΦInv : ∀ i j, DR (ΦInv i j) = -∑ k : Fin n, ΦInv i k * algebraMap L R (A k j))
    (i j : Fin n) : hopfSubalg D DR hDR_alg :=
  ⟨∑ k : Fin n, ΦInv i k ⊗ₜ[L] Φ k j, by
    change tensorDeriv D DR hDR_alg _ = 0
    rw [map_sum]
    simp only [tensorDeriv_tmul, hΦInv, hΦ, TensorProduct.neg_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin n, -(∑ r : Fin n, (ΦInv i r * algebraMap L R (A r k)) ⊗ₜ[L] Φ k j) =
        -∑ k : Fin n, ∑ r : Fin n, ΦInv i r ⊗ₜ[L] (algebraMap L R (A r k) * Φ k j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => congrArg Neg.neg ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm (ΦInv i r), ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]
    rw [h1, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), neg_add_cancel]⟩

private noncomputable def hopfZInv {n : ℕ} {R : Type*} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (DR : Derivation K R R) (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l))
    (Φ ΦInv : Matrix (Fin n) (Fin n) R)
    (hΦ : ∀ i j, DR (Φ i j) = ∑ k : Fin n, algebraMap L R (A i k) * Φ k j)
    (hΦInv : ∀ i j, DR (ΦInv i j) = -∑ k : Fin n, ΦInv i k * algebraMap L R (A k j))
    (i j : Fin n) : hopfSubalg D DR hDR_alg :=
  ⟨∑ k : Fin n, Φ k j ⊗ₜ[L] ΦInv i k, by
    change tensorDeriv D DR hDR_alg _ = 0
    rw [map_sum]
    simp only [tensorDeriv_tmul, hΦInv, hΦ, TensorProduct.tmul_neg, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin n, -(∑ r : Fin n, Φ k j ⊗ₜ[L] (ΦInv i r * algebraMap L R (A r k))) =
        -∑ k : Fin n, ∑ r : Fin n, (algebraMap L R (A r k) * Φ k j) ⊗ₜ[L] ΦInv i r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => congrArg Neg.neg ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm (ΦInv i r), ← Algebra.smul_def, ← Algebra.smul_def, ← TensorProduct.smul_tmul]
    rw [h1, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), add_neg_cancel]⟩

private noncomputable def abstractTorsorHom {R : Type*} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (D : Derivation K L L) (DR : Derivation K R R)
    (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l)) :
    R ⊗[K] hopfSubalg D DR hDR_alg →ₐ[K] R ⊗[L] R :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := R) (B := R)).restrictScalars K)
    (hopfSubalg D DR hDR_alg).val (fun _ _ => mul_comm _ _)

private lemma abstractTorsorHom_tmul {R : Type*} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (D : Derivation K L L) (DR : Derivation K R R)
    (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l))
    (r : R) (h : hopfSubalg D DR hDR_alg) :
    abstractTorsorHom D DR hDR_alg (r ⊗ₜ[K] h) = (r ⊗ₜ[L] 1) * h.val :=
  Algebra.TensorProduct.lift_tmul _ _ _ r h

private lemma abstractTorsorHom_injective {R : Type*} [CommRing R] [Algebra L R]
    [Algebra K R] [IsScalarTower K L R] (D : Derivation K L L) (DR : Derivation K R R)
    (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l))
    (hsimple : IsSimpleDiffRing DR)
    (hconstR : ∀ r : R, DR r = 0 → r ∈ Set.range (algebraMap K R)) :
    Function.Injective (abstractTorsorHom D DR hDR_alg) := by
  classical
  let H := hopfSubalg D DR hDR_alg
  let b := Module.Basis.ofVectorSpace K H
  let bR : Module.Basis (Module.Basis.ofVectorSpaceIndex K H) R (R ⊗[K] H) := b.baseChange R
  let : Algebra R (R ⊗[L] R) := Algebra.TensorProduct.leftAlgebra
  have : IsScalarTower K R (R ⊗[L] R) := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K (R ⊗[L] R) c = algebraMap K R c ⊗ₜ[L] (1 : R)
    rw [IsScalarTower.algebraMap_apply K L (R ⊗[L] R), IsScalarTower.algebraMap_apply K L R,
      Algebra.TensorProduct.algebraMap_apply]
  have hleib : ∀ (r : R) (z : R ⊗[L] R),
      tensorDeriv D DR hDR_alg (r • z) = DR r • z + r • tensorDeriv D DR hDR_alg z := fun r z => by
    rw [Algebra.smul_def (R := R), Algebra.smul_def (R := R), Algebra.smul_def (R := R)]
    change tensorDeriv D DR hDR_alg ((r ⊗ₜ[L] 1) * z) =
      (DR r ⊗ₜ[L] 1) * z + (r ⊗ₜ[L] 1) * tensorDeriv D DR hDR_alg z
    rw [(tensorDeriv D DR hDR_alg).leibniz, tensorDeriv_tmul, DR.map_one_eq_zero,
      TensorProduct.tmul_zero, add_zero, smul_eq_mul, smul_eq_mul, mul_comm z, add_comm]
  have hindep_K : LinearIndependent K (fun i => (b i).val) :=
    b.linearIndependent.map' H.toSubmodule.subtype (Submodule.ker_subtype _)
  have hindep_R : LinearIndependent R (fun i => (b i).val) :=
    wronskian_linearIndep DR hsimple hconstR (tensorDeriv D DR hDR_alg).toAddMonoidHom
      hleib (fun i => (b i).property) hindep_K
  rw [injective_iff_map_eq_zero]
  intro t ht
  have hrepr : t = ∑ i ∈ (bR.repr t).support, bR.repr t i • bR i := by
    conv_lhs => rw [← bR.linearCombination_repr t]
    rfl
  have hsum : ∑ i ∈ (bR.repr t).support, bR.repr t i • (b i).val = 0 := by
    have h0 := ht
    rw [hrepr, map_sum] at h0
    refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans h0
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      abstractTorsorHom_tmul, Algebra.smul_def (R := R)]; rfl
  rw [hrepr]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [(linearIndependent_iff'.mp hindep_R) (bR.repr t).support (fun i => bR.repr t i) hsum j hj,
    zero_smul]

private lemma abstractTorsorHom_surjective_adjoin {n : ℕ} {R : Type*} [CommRing R] [Algebra L R]
    [Algebra K R] [IsScalarTower K L R] (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (DR : Derivation K R R) (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l))
    (Φ ΦInv : Matrix (Fin n) (Fin n) R) (detInv : R)
    (hdet : Φ.det * detInv = 1) (hmul1 : Φ * ΦInv = 1)
    (hΦ : ∀ i j, DR (Φ i j) = ∑ k : Fin n, algebraMap L R (A i k) * Φ k j)
    (hΦInv : ∀ i j, DR (ΦInv i j) = -∑ k : Fin n, ΦInv i k * algebraMap L R (A k j))
    (hgen : Algebra.adjoin L (Set.range (fun p : Fin n × Fin n => Φ p.1 p.2) ∪ {detInv}) = ⊤) :
    let Z := hopfZ D A DR hDR_alg Φ ΦInv hΦ hΦInv
    let ZInv := hopfZInv D A DR hDR_alg Φ ΦInv hΦ hΦInv
    let H₀ : Subalgebra K (hopfSubalg D DR hDR_alg) :=
      Algebra.adjoin K (Set.range (fun p : Fin n × Fin n => Z p.1 p.2) ∪
        Set.range (fun p : Fin n × Fin n => ZInv p.1 p.2))
    Function.Surjective ((abstractTorsorHom D DR hDR_alg).comp
      (Algebra.TensorProduct.map (AlgHom.id K R) H₀.val)) := by
  intro Z ZInv H₀
  let ψ := (abstractTorsorHom D DR hDR_alg).comp (Algebra.TensorProduct.map (AlgHom.id K R) H₀.val)
  intro z
  change z ∈ ψ.range
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have ha : (a ⊗ₜ[L] (1 : R)) ∈ ψ.range := ⟨a ⊗ₜ[K] 1, by simp [ψ, abstractTorsorHom_tmul]⟩
    have hb : ((1 : R) ⊗ₜ[L] b) ∈ ψ.range := by
      have hmem : b ∈ Algebra.adjoin L
          (Set.range (fun p : Fin n × Fin n => Φ p.1 p.2) ∪ {detInv}) :=
        hgen ▸ Algebra.mem_top
      induction hmem using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨⟨i, j⟩, rfl⟩ | hy_det
        · refine ⟨∑ k : Fin n, Φ i k ⊗ₜ[K]
              ⟨Z k j, Algebra.subset_adjoin (Or.inl ⟨(k, j), rfl⟩)⟩, ?_⟩
          rw [map_sum]
          have hterm : ∀ k : Fin n,
              ψ.toRingHom (Φ i k ⊗ₜ[K] ⟨Z k j, Algebra.subset_adjoin (Or.inl ⟨(k, j), rfl⟩)⟩) =
                ∑ m : Fin n, (Φ i k * ΦInv k m) ⊗ₜ[L] Φ m j := fun k => by
            change abstractTorsorHom D DR hDR_alg (Φ i k ⊗ₜ[K] Z k j) = _
            rw [abstractTorsorHom_tmul]
            simp only [Z, hopfZ, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          have hinner : ∀ m : Fin n,
              ∑ k : Fin n, (Φ i k * ΦInv k m) ⊗ₜ[L] Φ m j =
                ((1 : Matrix (Fin n) (Fin n) R) i m) ⊗ₜ[L] Φ m j := fun m => by
            rw [← TensorProduct.sum_tmul]
            congr 1
            have h := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i m) hmul1
            rw [Matrix.mul_apply] at h
            exact h
          rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm,
            Finset.sum_congr rfl fun m _ => hinner m, Finset.sum_eq_single i
              (fun m _ hmi => by rw [Matrix.one_apply_ne (Ne.symm hmi), TensorProduct.zero_tmul])
              (fun h => absurd (Finset.mem_univ i) h), Matrix.one_apply_eq]
        · rw [Set.mem_singleton_iff.mp hy_det]
          let MZi : Matrix (Fin n) (Fin n) H₀ :=
            Matrix.of fun i j => ⟨ZInv i j, Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)⟩
          refine ⟨detInv ⊗ₜ[K] MZi.det, ?_⟩
          have hdet_val : (MZi.det.val : hopfSubalg D DR hDR_alg).val = Φ.det ⊗ₜ[L] detInv := by
            have h1 : (MZi.det.val : hopfSubalg D DR hDR_alg).val =
                (Matrix.of fun i j => (ZInv i j).val).det :=
              RingHom.map_det ((hopfSubalg D DR hDR_alg).val.comp H₀.val).toRingHom MZi
            rw [h1]
            let Φ₁ : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
              Φ.map (Algebra.TensorProduct.includeLeft (R := L) (S := L)
                (A := R) (B := R)).toRingHom
            let Φ₂i : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
              ΦInv.map (Algebra.TensorProduct.includeRight (R := L) (A := R) (B := R)).toRingHom
            have hZi : Matrix.of (fun i j => (ZInv i j).val) = Φ₂i * Φ₁ := by
              ext i j; simp [ZInv, hopfZInv, Φ₂i, Φ₁, Matrix.mul_apply,
                Algebra.TensorProduct.tmul_mul_tmul]
            rw [hZi, Matrix.det_mul]
            have hd1 : Φ₁.det = Φ.det ⊗ₜ[L] (1 : R) :=
              (RingHom.map_det (Algebra.TensorProduct.includeLeft
                (R := L) (S := L) (A := R) (B := R)).toRingHom Φ).symm
            have hd2 : Φ₂i.det = (1 : R) ⊗ₜ[L] ΦInv.det :=
              (RingHom.map_det (Algebra.TensorProduct.includeRight
                (R := L) (A := R) (B := R)).toRingHom ΦInv).symm
            rw [hd1, hd2]
            have hdetInv : ΦInv.det = detInv := by
              have hdm : Φ.det * ΦInv.det = 1 := by rw [← Matrix.det_mul, hmul1, Matrix.det_one]
              calc ΦInv.det = (detInv * Φ.det) * ΦInv.det := by rw [mul_comm detInv, hdet, one_mul]
                _ = detInv * (Φ.det * ΦInv.det) := by ring
                _ = detInv := by rw [hdm, mul_one]
            rw [hdetInv]
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          change abstractTorsorHom D DR hDR_alg (detInv ⊗ₜ[K] MZi.det.val) = _
          rw [abstractTorsorHom_tmul, hdet_val, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_comm detInv, hdet]
      | algebraMap l =>
        refine ⟨algebraMap L R l ⊗ₜ[K] 1, ?_⟩
        change abstractTorsorHom D DR hDR_alg (algebraMap L R l ⊗ₜ[K] 1) = _
        rw [abstractTorsorHom_tmul, Subalgebra.coe_one, mul_one, ← mul_one (algebraMap L R l),
          ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      | add u v _ _ hu hv => rw [TensorProduct.tmul_add]; exact add_mem hu hv
      | mul u v _ _ hu hv =>
        have hmul : (1 : R) ⊗ₜ[L] (u * v) = ((1 : R) ⊗ₜ[L] u) * ((1 : R) ⊗ₜ[L] v) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [hmul]; exact mul_mem hu hv
    have hmul : a ⊗ₜ[L] b = (a ⊗ₜ[L] (1 : R)) * ((1 : R) ⊗ₜ[L] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hmul]; exact mul_mem ha hb
  | add x y hx hy => exact add_mem hx hy

private lemma abstract_hopf_finiteType {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [Algebra L R]
    [Algebra K R] [IsScalarTower K L R] (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (DR : Derivation K R R) (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l))
    (hsimple : IsSimpleDiffRing DR)
    (hconstR : ∀ r : R, DR r = 0 → r ∈ Set.range (algebraMap K R))
    (Φ ΦInv : Matrix (Fin n) (Fin n) R) (detInv : R)
    (hdet : Φ.det * detInv = 1) (hmul1 : Φ * ΦInv = 1)
    (hΦ : ∀ i j, DR (Φ i j) = ∑ k : Fin n, algebraMap L R (A i k) * Φ k j)
    (hΦInv : ∀ i j, DR (ΦInv i j) = -∑ k : Fin n, ΦInv i k * algebraMap L R (A k j))
    (hgen : Algebra.adjoin L (Set.range (fun p : Fin n × Fin n => Φ p.1 p.2) ∪ {detInv}) = ⊤) :
    Algebra.FiniteType K (hopfSubalg D DR hDR_alg) := by
  classical
  let H := hopfSubalg D DR hDR_alg
  let Z := hopfZ D A DR hDR_alg Φ ΦInv hΦ hΦInv
  let ZInv := hopfZInv D A DR hDR_alg Φ ΦInv hΦ hΦInv
  let H₀ : Subalgebra K H :=
    Algebra.adjoin K (Set.range (fun p : Fin n × Fin n => Z p.1 p.2) ∪
      Set.range (fun p : Fin n × Fin n => ZInv p.1 p.2))
  have hH₀_top : H₀ = ⊤ := by
    rw [eq_top_iff]
    intro h _
    obtain ⟨t, ht⟩ := abstractTorsorHom_surjective_adjoin D A DR hDR_alg Φ ΦInv detInv hdet hmul1
      hΦ hΦInv hgen h.val
    have ht' : (Algebra.TensorProduct.map (AlgHom.id K R) H₀.val) t = (1 : R) ⊗ₜ[K] h := by
      apply abstractTorsorHom_injective D DR hDR_alg hsimple hconstR
      rw [abstractTorsorHom_tmul, ← Algebra.TensorProduct.one_def, one_mul]
      exact ht
    let bR := Module.Basis.ofVectorSpace K R
    have hne : bR.repr (1 : R) ≠ 0 := fun h0 =>
      one_ne_zero (bR.repr.injective (by rwa [map_zero]))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
    let φ : R →ₗ[K] K := (bR.repr 1 i)⁻¹ • bR.coord i
    have hφ1 : φ 1 = 1 := by simp [φ, inv_mul_cancel₀ hi]
    let ev : R ⊗[K] H →ₗ[K] H := (TensorProduct.lid K H).toLinearMap.comp (LinearMap.rTensor H φ)
    have hev_mem : ∀ u : R ⊗[K] H₀,
        ev ((Algebra.TensorProduct.map (AlgHom.id K R) H₀.val) u) ∈ H₀ := fun u => by
      induction u using TensorProduct.inductionOn with
      | tmul r x =>
        simp only [ev, LinearMap.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
          id_eq, Subalgebra.coe_val, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.lid_tmul]
        exact H₀.smul_mem x.property (φ r)
      | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    have hh : ev ((1 : R) ⊗ₜ[K] h) = h := by simp [ev, hφ1]
    rw [← hh, ← ht']
    exact hev_mem t
  refine ⟨⟨(Finset.univ.image fun p : Fin n × Fin n => Z p.1 p.2) ∪
    (Finset.univ.image fun p : Fin n × Fin n => ZInv p.1 p.2), ?_⟩⟩
  simpa [H₀, Finset.coe_union, Finset.coe_image, Set.image_univ] using hH₀_top

private lemma abstract_galOfPoint {n : ℕ} {R : Type*} [CommRing R] [Algebra L R]
    [Algebra K R] [IsScalarTower K L R] (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (DR : Derivation K R R) (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l))
    (hsimple : IsSimpleDiffRing DR)
    (hconstR : ∀ r : R, DR r = 0 → r ∈ Set.range (algebraMap K R))
    (Φ ΦInv : Matrix (Fin n) (Fin n) R) (detInv : R)
    (hdet : Φ.det * detInv = 1) (hmul1 : Φ * ΦInv = 1) (hmul2 : ΦInv * Φ = 1)
    (hΦ : ∀ i j, DR (Φ i j) = ∑ k : Fin n, algebraMap L R (A i k) * Φ k j)
    (hΦInv : ∀ i j, DR (ΦInv i j) = -∑ k : Fin n, ΦInv i k * algebraMap L R (A k j))
    (hgen : Algebra.adjoin L (Set.range (fun p : Fin n × Fin n => Φ p.1 p.2) ∪ {detInv}) = ⊤)
    (χ : hopfSubalg D DR hDR_alg →ₐ[K] K) :
    let H := hopfSubalg D DR hDR_alg
    let eT : R ⊗[K] H ≃ₐ[K] R ⊗[L] R := AlgEquiv.ofBijective (abstractTorsorHom D DR hDR_alg)
      ⟨abstractTorsorHom_injective D DR hDR_alg hsimple hconstR, fun z => by
        obtain ⟨t, ht⟩ := abstractTorsorHom_surjective_adjoin D A DR hDR_alg Φ ΦInv detInv
          hdet hmul1 hΦ hΦInv hgen z
        exact ⟨_, ht⟩⟩
    ∃ σ : R ≃ₐ[L] R, (∀ r : R, DR (σ r) = σ (DR r)) ∧
      ∀ r : R, ((Algebra.TensorProduct.rid K K R).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K R) χ)) (eT.symm ((1 : R) ⊗ₜ[L] r)) = σ r := by
  intro H eT
  have heT_apply : ∀ u : R ⊗[K] H, eT u = abstractTorsorHom D DR hDR_alg u := fun _ => rfl
  let Z := hopfZ D A DR hDR_alg Φ ΦInv hΦ hΦInv
  let ZInv := hopfZInv D A DR hDR_alg Φ ΦInv hΦ hΦInv
  let mkEnd : (H →ₐ[K] K) → (R →ₐ[L] R) := fun ψ =>
    let fK : R →ₐ[K] R :=
      ((Algebra.TensorProduct.rid K K R).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K R) ψ)).comp
          (eT.symm.toAlgHom.comp
            ((Algebra.TensorProduct.includeRight (R := L) (A := R) (B := R)).restrictScalars K))
    { toRingHom := fK.toRingHom
      commutes' := fun l => by
        change fK (algebraMap L R l) = algebraMap L R l
        have h1 : (1 : R) ⊗ₜ[L] algebraMap L R l = eT (algebraMap L R l ⊗ₜ[K] 1) := by
          rw [heT_apply, abstractTorsorHom_tmul, Subalgebra.coe_one, mul_one,
            ← mul_one (algebraMap L R l), ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one]
        change ((Algebra.TensorProduct.rid K K R).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id K R) ψ))
            (eT.symm ((1 : R) ⊗ₜ[L] algebraMap L R l)) = algebraMap L R l
        rw [h1, AlgEquiv.symm_apply_apply]
        simp }
  let swapH : H →ₐ[K] H :=
    { toFun := fun h => ⟨Algebra.TensorProduct.comm L R R h.val, by
        change tensorDeriv D DR hDR_alg _ = 0
        have hcomm : ∀ z : R ⊗[L] R,
            tensorDeriv D DR hDR_alg (Algebra.TensorProduct.comm L R R z) =
              Algebra.TensorProduct.comm L R R (tensorDeriv D DR hDR_alg z) := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul a b =>
            rw [Algebra.TensorProduct.comm_tmul, tensorDeriv_tmul, tensorDeriv_tmul, map_add,
              Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, add_comm]
          | add x y hx hy => simp only [map_add, hx, hy]
        rw [hcomm, h.property, map_zero]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.val y.val)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
      commutes' := fun c => Subtype.ext (by
        change Algebra.TensorProduct.comm L R R (algebraMap K (R ⊗[L] R) c) =
          algebraMap K (R ⊗[L] R) c
        rw [IsScalarTower.algebraMap_apply K L (R ⊗[L] R), AlgEquiv.commutes]) }
  have hmk_fund : ∀ (ψ : H →ₐ[K] K) (i j : Fin n),
      mkEnd ψ (Φ i j) = ∑ k : Fin n, Φ i k * algebraMap K R (ψ (Z k j)) := fun ψ i j => by
    have h1 : (1 : R) ⊗ₜ[L] Φ i j = eT (∑ k : Fin n, Φ i k ⊗ₜ[K] Z k j) := by
      rw [map_sum]
      have hterm : ∀ k : Fin n, eT (Φ i k ⊗ₜ[K] Z k j) =
          ∑ m : Fin n, (Φ i k * ΦInv k m) ⊗ₜ[L] Φ m j := fun k => by
        rw [heT_apply, abstractTorsorHom_tmul]
        simp only [Z, hopfZ, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ m : Fin n,
          ∑ k : Fin n, (Φ i k * ΦInv k m) ⊗ₜ[L] Φ m j =
            ((1 : Matrix (Fin n) (Fin n) R) i m) ⊗ₜ[L] Φ m j := fun m => by
        rw [← TensorProduct.sum_tmul]
        congr 1
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i m) hmul1
        rw [Matrix.mul_apply] at h
        exact h
      simp_rw [hinner]
      rw [Finset.sum_eq_single i
        (fun m _ hmi => by rw [Matrix.one_apply_ne (Ne.symm hmi), TensorProduct.zero_tmul])
        (fun h => absurd (Finset.mem_univ i) h), Matrix.one_apply_eq]
    change ((Algebra.TensorProduct.rid K K R).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K R) ψ)) (eT.symm ((1 : R) ⊗ₜ[L] Φ i j)) = _
    rw [h1, AlgEquiv.symm_apply_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
  have hswapZ : ∀ i j : Fin n, swapH (Z i j) = ZInv i j := fun i j => by
    apply Subtype.ext
    change Algebra.TensorProduct.comm L R R (∑ k : Fin n, ΦInv i k ⊗ₜ[L] Φ k j) =
      ∑ k : Fin n, Φ k j ⊗ₜ[L] ΦInv i k
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => rfl
  have hZZInv : ∀ i j : Fin n,
      (∑ k : Fin n, (Z i k).val * (ZInv k j).val) = (1 : Matrix (Fin n) (Fin n) (R ⊗[L] R)) i j ∧
      (∑ k : Fin n, (ZInv i k).val * (Z k j).val) =
          (1 : Matrix (Fin n) (Fin n) (R ⊗[L] R)) i j := by
    let Φ₁ : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
      Φ.map (Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := R) (B := R)).toRingHom
    let Φ₁i : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
      ΦInv.map (Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := R) (B := R)).toRingHom
    let Φ₂ : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
      Φ.map (Algebra.TensorProduct.includeRight (R := L) (A := R) (B := R)).toRingHom
    let Φ₂i : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
      ΦInv.map (Algebra.TensorProduct.includeRight (R := L) (A := R) (B := R)).toRingHom
    have hZ : Matrix.of (fun a b => (Z a b).val) = Φ₁i * Φ₂ := by
      ext a b; simp [Z, hopfZ, Φ₁i, Φ₂, Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul]
    have hZi : Matrix.of (fun a b => (ZInv a b).val) = Φ₂i * Φ₁ := by
      ext a b; simp [ZInv, hopfZInv, Φ₂i, Φ₁, Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul]
    have h1a : Φ₁ * Φ₁i = 1 := by
      rw [← Matrix.map_mul, hmul1, Matrix.map_one _ (map_zero _) (map_one _)]
    have h1b : Φ₁i * Φ₁ = 1 := by
      rw [← Matrix.map_mul, hmul2, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2a : Φ₂ * Φ₂i = 1 := by
      rw [← Matrix.map_mul, hmul1, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2b : Φ₂i * Φ₂ = 1 := by
      rw [← Matrix.map_mul, hmul2, Matrix.map_one _ (map_zero _) (map_one _)]
    have hp1 : Matrix.of (fun a b => (Z a b).val) * Matrix.of (fun a b => (ZInv a b).val) = 1 := by
      rw [hZ, hZi, Matrix.mul_assoc, ← Matrix.mul_assoc Φ₂, h2a, Matrix.one_mul, h1b]
    have hp2 : Matrix.of (fun a b => (ZInv a b).val) * Matrix.of (fun a b => (Z a b).val) = 1 := by
      rw [hZi, hZ, Matrix.mul_assoc, ← Matrix.mul_assoc Φ₁, h1a, Matrix.one_mul, h2b]
    intro i j
    exact ⟨by simpa [Matrix.mul_apply] using congrFun (congrFun hp1 i) j,
      by simpa [Matrix.mul_apply] using congrFun (congrFun hp2 i) j⟩
  have hcomp_id : ∀ (ψ₁ ψ₂ : H →ₐ[K] K),
      (∀ i j, ∑ k : Fin n, ψ₁ (Z i k) * ψ₂ (Z k j) = (1 : Matrix (Fin n) (Fin n) K) i j) →
      (mkEnd ψ₁).comp (mkEnd ψ₂) = AlgHom.id L R := fun ψ₁ ψ₂ hinv => by
    apply eq_of_fundMat_eq Φ detInv hdet hgen
    intro i j
    simp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq, hmk_fund ψ₂, map_sum, map_mul]
    have hfix : ∀ c : K, mkEnd ψ₁ (algebraMap K R c) = algebraMap K R c := fun c => by
      rw [IsScalarTower.algebraMap_apply K L R, (mkEnd ψ₁).commutes]
    simp_rw [hfix, hmk_fund ψ₁, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hinner : ∀ m : Fin n,
        ∑ k : Fin n, Φ i m * (algebraMap K R (ψ₁ (Z m k)) * algebraMap K R (ψ₂ (Z k j))) =
          Φ i m * algebraMap K R ((1 : Matrix (Fin n) (Fin n) K) m j) := fun m => by
      rw [← Finset.mul_sum, ← hinv m j, map_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ => (map_mul _ _ _).symm
    simp_rw [hinner, Matrix.one_apply]
    rw [Finset.sum_eq_single j (fun m _ hmj => by simp [hmj])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  have hmul_Z : ∀ i j,
      ∑ k : Fin n, (χ.comp swapH) (Z i k) * χ (Z k j) = (1 : Matrix (Fin n) (Fin n) K) i j := by
    intro i j
    have hsub : ∑ k : Fin n, ZInv i k * Z k j = (1 : Matrix (Fin n) (Fin n) H) i j := by
      apply Subtype.ext
      have h2 := (hZZInv i j).2
      by_cases hij : i = j
      · subst hij; simpa using h2
      · simpa [Matrix.one_apply_ne hij] using h2
    have hij := congrArg χ hsub
    simp only [map_sum, map_mul, AlgHom.comp_apply, hswapZ] at hij ⊢
    rw [hij]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  have hmul_Z' : ∀ i j,
      ∑ k : Fin n, χ (Z i k) * (χ.comp swapH) (Z k j) = (1 : Matrix (Fin n) (Fin n) K) i j := by
    intro i j
    have hsub : ∑ k : Fin n, Z i k * ZInv k j = (1 : Matrix (Fin n) (Fin n) H) i j := by
      apply Subtype.ext
      have h1 := (hZZInv i j).1
      by_cases hij : i = j
      · subst hij; simpa using h1
      · simpa [Matrix.one_apply_ne hij] using h1
    have hij := congrArg χ hsub
    simp only [map_sum, map_mul, AlgHom.comp_apply, hswapZ] at hij ⊢
    rw [hij]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  let σ : R ≃ₐ[L] R := AlgEquiv.ofAlgHom (mkEnd χ) (mkEnd (χ.comp swapH))
    (hcomp_id χ (χ.comp swapH) hmul_Z') (hcomp_id (χ.comp swapH) χ hmul_Z)
  refine ⟨σ, fun r => ?_, fun r => rfl⟩
  let g : R ⊗[K] H →ₐ[K] R :=
    (Algebra.TensorProduct.rid K K R).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K R) χ)
  have hcomm_eT : ∀ t : R ⊗[K] H,
      DR (g t) = g (eT.symm (tensorDeriv D DR hDR_alg (eT t))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a h =>
      have hdt : tensorDeriv D DR hDR_alg (eT (a ⊗ₜ[K] h)) = eT (DR a ⊗ₜ[K] h) := by
        change tensorDeriv D DR hDR_alg (abstractTorsorHom D DR hDR_alg (a ⊗ₜ[K] h)) =
          abstractTorsorHom D DR hDR_alg (DR a ⊗ₜ[K] h)
        rw [abstractTorsorHom_tmul, abstractTorsorHom_tmul, (tensorDeriv D DR hDR_alg).leibniz,
          h.property, smul_zero, zero_add, tensorDeriv_tmul, DR.map_one_eq_zero,
              TensorProduct.tmul_zero,
          add_zero, smul_eq_mul, mul_comm]
      rw [hdt, AlgEquiv.symm_apply_apply]
      simp [g, Algebra.smul_def, DR.leibniz, DR.map_algebraMap]
    | add x y hx hy => simp only [map_add, hx, hy]
  change DR (g (eT.symm ((1 : R) ⊗ₜ[L] r))) = g (eT.symm ((1 : R) ⊗ₜ[L] DR r))
  rw [hcomm_eT, AlgEquiv.apply_symm_apply, tensorDeriv_tmul, DR.map_one_eq_zero,
    TensorProduct.zero_tmul, zero_add]

private lemma abstract_pv_fixed_rel [CharZero K] [IsAlgClosed K] {n : ℕ}
    {R : Type*} [CommRing R] [IsDomain R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    [Algebra.FiniteType L R]
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) (DR : Derivation K R R)
    (hDR_alg : ∀ l : L, DR (algebraMap L R l) = algebraMap L R (D l))
    (hsimple : IsSimpleDiffRing DR)
    (hconstR : ∀ r : R, DR r = 0 → r ∈ Set.range (algebraMap K R))
    (Φ ΦInv : Matrix (Fin n) (Fin n) R) (detInv : R)
    (hdet : Φ.det * detInv = 1) (hmul1 : Φ * ΦInv = 1) (hmul2 : ΦInv * Φ = 1)
    (hΦ : ∀ i j, DR (Φ i j) = ∑ k : Fin n, algebraMap L R (A i k) * Φ k j)
    (hΦInv : ∀ i j, DR (ΦInv i j) = -∑ k : Fin n, ΦInv i k * algebraMap L R (A k j))
    (hgen : Algebra.adjoin L (Set.range (fun p : Fin n × Fin n => Φ p.1 p.2) ∪ {detInv}) = ⊤)
    {a b : R} (hb : b ≠ 0)
    (hfix : ∀ σ : R ≃ₐ[L] R, (∀ r : R, DR (σ r) = σ (DR r)) → a * σ b = b * σ a) :
    ∃ l : L, a = algebraMap L R l * b := by
  classical
  let H := hopfSubalg D DR hDR_alg
  let eT : R ⊗[K] H ≃ₐ[K] R ⊗[L] R := AlgEquiv.ofBijective (abstractTorsorHom D DR hDR_alg)
    ⟨abstractTorsorHom_injective D DR hDR_alg hsimple hconstR, fun z => by
      obtain ⟨t, ht⟩ := abstractTorsorHom_surjective_adjoin D A DR hDR_alg Φ ΦInv detInv
        hdet hmul1 hΦ hΦInv hgen z
      exact ⟨_, ht⟩⟩
  have : Algebra.FiniteType K H :=
    abstract_hopf_finiteType D A DR hDR_alg hsimple hconstR Φ ΦInv detInv hdet hmul1 hΦ hΦInv hgen
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsReduced (R ⊗[L] R) := isReduced_tensorProduct_self_of_charZero (L := L) (R := R)
  have : IsReduced H := isReduced_of_injective H.val Subtype.val_injective
  let w : R ⊗[L] R := a ⊗ₜ[L] b - b ⊗ₜ[L] a
  have hw0 : w = 0 := by
    apply eT.symm.injective
    rw [map_zero]
    let bR := Module.Basis.ofVectorSpace K R
    let bRH : Module.Basis (Module.Basis.ofVectorSpaceIndex K R) H (H ⊗[K] R) := bR.baseChange H
    let eR : R ⊗[K] H ≃ₗ[K] (Module.Basis.ofVectorSpaceIndex K R →₀ H) :=
      (TensorProduct.comm K R H).trans (bRH.repr.restrictScalars K)
    apply eR.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    rw [zero_apply]
    by_contra hhi
    obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_isReduced (K := K) hhi
    obtain ⟨σ, hσ_comm, hσ_eq⟩ := abstract_galOfPoint D A DR hDR_alg hsimple hconstR
      Φ ΦInv detInv hdet hmul1 hmul2 hΦ hΦInv hgen χ
    have hrel : a * σ b - b * σ a = 0 := sub_eq_zero.mpr (hfix σ hσ_comm)
    let g : R ⊗[K] H →ₐ[K] R :=
      (Algebra.TensorProduct.rid K K R).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K R) χ)
    have hgw : g (eT.symm w) = 0 := by
      have htmul : ∀ r₁ r₂ : R, g (eT.symm (r₁ ⊗ₜ[L] r₂)) = r₁ * σ r₂ := fun r₁ r₂ => by
        have h1 : r₁ ⊗ₜ[L] r₂ = eT (r₁ ⊗ₜ[K] 1) * ((1 : R) ⊗ₜ[L] r₂) := by
          change r₁ ⊗ₜ[L] r₂ = abstractTorsorHom D DR hDR_alg (r₁ ⊗ₜ[K] 1) * ((1 : R) ⊗ₜ[L] r₂)
          rw [abstractTorsorHom_tmul, Subalgebra.coe_one, mul_one,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [h1, map_mul, AlgEquiv.symm_apply_apply, map_mul]
        have hg1 : g (r₁ ⊗ₜ[K] 1) = r₁ := by simp [g]
        rw [hg1, hσ_eq r₂]
      simp only [w, map_sub, htmul, hrel]
    have hcoord : bR.repr (g (eT.symm w)) i = χ (eR (eT.symm w) i) := by
      have hcomm : ∀ t : R ⊗[K] H, bR.repr (g t) i = χ (eR t i) := fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul r h =>
          have h1 : bR.repr (g (r ⊗ₜ[K] h)) i = χ h * bR.repr r i := by simp [g]
          have h2 : eR (r ⊗ₜ[K] h) i = bR.repr r i • h := by
            change bRH.repr (h ⊗ₜ[K] r) i = bR.repr r i • h
            have hr : r = ∑ j ∈ (bR.repr r).support, bR.repr r j • bR j := by
              conv_lhs => rw [← bR.linearCombination_repr r]
              rfl
            conv_lhs => rw [hr, TensorProduct.tmul_sum, map_sum]
            change (FunLike.evalAddMonoidHom _ i) (∑ j ∈ (bR.repr r).support,
              bRH.repr (h ⊗ₜ[K] (bR.repr r j • bR j))) = _
            rw [map_sum]
            change ∑ j ∈ (bR.repr r).support, bRH.repr (h ⊗ₜ[K] (bR.repr r j • bR j)) i = _
            have hterm : ∀ j, bRH.repr (h ⊗ₜ[K] (bR.repr r j • bR j)) i =
                if j = i then bR.repr r j • h else 0 := fun j => by
              have : h ⊗ₜ[K] (bR.repr r j • bR j) = (bR.repr r j • h) • bRH j := by
                rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
                  TensorProduct.smul_tmul]
              rw [this, map_smul, bRH.repr_self, smul_apply, Finsupp.single_apply,
                smul_eq_mul]
              by_cases hij : j = i
              · subst hij; simp
              · simp [hij, Ne.symm hij]
            simp_rw [hterm]
            by_cases hi' : i ∈ (bR.repr r).support
            · rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (fun h => absurd hi' h)]
              simp
            · rw [Finset.sum_eq_zero fun j hj => by simp [show j ≠ i from fun h => hi' (h ▸ hj)],
                Finsupp.notMem_support_iff.mp hi', zero_smul]
          rw [h1, h2, map_smul, smul_eq_mul, mul_comm]
        | add x y hx hy => simp only [map_add, add_apply, hx, hy]
      exact hcomm (eT.symm w)
    rw [hgw, map_zero, zero_apply] at hcoord
    exact hχ hcoord.symm
  let bL := Module.Basis.ofVectorSpace L R
  have hne : bL.repr b ≠ 0 := fun h0 => hb (bL.repr.injective (by rwa [map_zero]))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  let φ : R →ₗ[L] L := (bL.repr b i)⁻¹ • bL.coord i
  have hφb : φ b = 1 := by simp [φ, inv_mul_cancel₀ hi]
  let evR : R ⊗[L] R →ₗ[L] R := (TensorProduct.rid L R).toLinearMap.comp (LinearMap.lTensor R φ)
  have hev0 := congrArg evR hw0
  simp only [w, map_sub, map_zero, evR, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, hφb, one_smul] at hev0
  exact ⟨φ a, by rw [← Algebra.smul_def, ← sub_eq_zero]; exact hev0⟩

end AbstractHopf

/-! ### Section 3: Differential Galois Group, Hopf Algebra, and Fixed-Field Theorem on `PVRing` -/

section DifferentialGalois

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The differential Galois group of `D(Y) = A * Y`: differential `L`-algebra automorphisms of
`PVRing D A`. -/
@[ext]
structure PVGal {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) where
  /-- The underlying `L`-algebra automorphism of `PVRing D A`. -/
  toAlgEquiv : PVRing D A ≃ₐ[L] PVRing D A
  /-- Compatibility with `pvDeriv D A`. -/
  comm_deriv' : ∀ r : PVRing D A, pvDeriv D A (toAlgEquiv r) = toAlgEquiv (pvDeriv D A r)

namespace PVGal

variable {n : ℕ} {D : Derivation K L L} {A : Matrix (Fin n) (Fin n) L}

lemma comm_deriv (σ : PVGal D A) (r : PVRing D A) :
    pvDeriv D A (σ.toAlgEquiv r) = σ.toAlgEquiv (pvDeriv D A r) := σ.comm_deriv' r

noncomputable instance : Group (PVGal D A) where
  one := ⟨AlgEquiv.refl, fun _ => rfl⟩
  mul σ τ := ⟨τ.toAlgEquiv.trans σ.toAlgEquiv, fun r => by
    change pvDeriv D A (σ.toAlgEquiv (τ.toAlgEquiv r)) =
      σ.toAlgEquiv (τ.toAlgEquiv (pvDeriv D A r))
    rw [σ.comm_deriv, τ.comm_deriv]⟩
  inv σ := ⟨σ.toAlgEquiv.symm, fun r => σ.toAlgEquiv.injective (by
    rw [← σ.comm_deriv, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply])⟩
  mul_assoc _ _ _ := PVGal.ext (by ext r; rfl)
  one_mul _ := PVGal.ext (by ext r; rfl)
  mul_one _ := PVGal.ext (by ext r; rfl)
  inv_mul_cancel σ := PVGal.ext (by ext r; exact σ.toAlgEquiv.symm_apply_apply r)

@[simp] lemma one_toAlgEquiv : (1 : PVGal D A).toAlgEquiv = AlgEquiv.refl := rfl

@[simp] lemma mul_toAlgEquiv (σ τ : PVGal D A) (r : PVRing D A) :
    (σ * τ).toAlgEquiv r = σ.toAlgEquiv (τ.toAlgEquiv r) := rfl

@[simp] lemma inv_toAlgEquiv (σ : PVGal D A) :
    σ⁻¹.toAlgEquiv = σ.toAlgEquiv.symm := rfl

end PVGal

omit [Algebra K L] in
private lemma pvGal_fundMat_const_aux {n : ℕ} {R : Type*} [CommRing R] [Algebra L R] [Algebra K R]
    (A : Matrix (Fin n) (Fin n) L) (DR : Derivation K R R)
    (Φ ΦInv : Matrix (Fin n) (Fin n) R)
    (hΦ : ∀ i j, DR (Φ i j) = ∑ k : Fin n, algebraMap L R (A i k) * Φ k j)
    (hΦInv : ∀ i j, DR (ΦInv i j) = -∑ k : Fin n, ΦInv i k * algebraMap L R (A k j))
    (σ : R ≃ₐ[L] R) (hσ : ∀ r : R, DR (σ r) = σ (DR r)) (i j : Fin n) :
    DR ((ΦInv * Φ.map σ) i j) = 0 := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, DR.leibniz, smul_eq_mul, hΦInv, hσ, hΦ,
    map_mul, AlgEquiv.commutes]
  have h1 : ∑ k : Fin n, σ (Φ k j) * (-∑ r : Fin n, ΦInv i r * algebraMap L R (A r k)) =
      -∑ k : Fin n, ∑ r : Fin n, ΦInv i r * algebraMap L R (A r k) * σ (Φ k j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_neg, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have h2 : ∑ k : Fin n, ΦInv i k * ∑ r : Fin n, algebraMap L R (A k r) * σ (Φ r j) =
      ∑ k : Fin n, ∑ r : Fin n, ΦInv i r * algebraMap L R (A r k) * σ (Φ k j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).symm
  rw [Finset.sum_add_distrib, h2, h1, add_neg_cancel]

private lemma pvGal_fundMat_const [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) (i j : Fin n) :
    ((pvFundMatInv D A) * (pvFundMat D A).map σ.toAlgEquiv) i j ∈
      Set.range (algebraMap K (PVRing D A)) :=
  const_eq_K_pvRing D hconst A (pvGal_fundMat_const_aux A (pvDeriv D A) (pvFundMat D A)
    (pvFundMatInv D A) (pvFundMat_deriv D A) (pvFundMatInv_deriv D A) σ.toAlgEquiv σ.comm_deriv i j)

private noncomputable def pvGalMat [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (pvGal_fundMat_const D hconst A σ i j).choose

private lemma pvGalMat_spec [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) (i j : Fin n) :
    σ.toAlgEquiv (pvFundMat D A i j) =
      ∑ k : Fin n, pvFundMat D A i k * algebraMap K (PVRing D A) (pvGalMat D hconst A σ k j) := by
  have hC : (pvGalMat D hconst A σ).map (algebraMap K (PVRing D A)) =
      pvFundMatInv D A * (pvFundMat D A).map σ.toAlgEquiv := by
    ext r s
    exact (pvGal_fundMat_const D hconst A σ r s).choose_spec
  have hmul : (pvFundMat D A).map σ.toAlgEquiv =
      pvFundMat D A * (pvGalMat D hconst A σ).map (algebraMap K (PVRing D A)) := by
    rw [hC, ← Matrix.mul_assoc, pvFundMat_mul_inv, Matrix.one_mul]
  simpa [Matrix.mul_apply] using congrFun (congrFun hmul i) j

private lemma pvGalMat_mul [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ τ : PVGal D A) :
    pvGalMat D hconst A (σ * τ) = pvGalMat D hconst A σ * pvGalMat D hconst A τ := by
  have hinj : Function.Injective (algebraMap K (PVRing D A)) := RingHom.injective _
  ext i j
  apply hinj
  have h1 : ((pvGalMat D hconst A (σ * τ)).map (algebraMap K (PVRing D A))) i j =
      ((pvGalMat D hconst A σ * pvGalMat D hconst A τ).map (algebraMap K (PVRing D A))) i j := by
    have hmat : pvFundMat D A * (pvGalMat D hconst A (σ * τ)).map (algebraMap K (PVRing D A)) =
        pvFundMat D A * ((pvGalMat D hconst A σ * pvGalMat D hconst A τ).map
          (algebraMap K (PVRing D A))) := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      rw [← pvGalMat_spec D hconst A (σ * τ) r s, PVGal.mul_toAlgEquiv,
        pvGalMat_spec D hconst A τ r s, map_sum]
      have hfix : ∀ c : K, σ.toAlgEquiv (algebraMap K (PVRing D A) c) =
          algebraMap K (PVRing D A) c := fun c => by
        rw [IsScalarTower.algebraMap_apply K L (PVRing D A), AlgEquiv.commutes]
      simp_rw [map_mul, hfix, pvGalMat_spec D hconst A σ, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      exact Finset.sum_comm
    have hmul := congrArg (pvFundMatInv D A * ·) hmat
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pvFundMatInv_mul, Matrix.one_mul,
      Matrix.one_mul] at hmul
    exact congrFun (congrFun hmul i) j
  simpa using h1

private lemma pvGalMat_one [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    pvGalMat D hconst A 1 = 1 := by
  have hinj : Function.Injective (algebraMap K (PVRing D A)) := RingHom.injective _
  ext i j
  apply hinj
  have hC : (pvGalMat D hconst A 1).map (algebraMap K (PVRing D A)) = 1 := by
    ext r s
    rw [Matrix.map_apply]
    have hs := (pvGal_fundMat_const D hconst A 1 r s).choose_spec
    have h1 : (pvFundMat D A).map (1 : PVGal D A).toAlgEquiv = pvFundMat D A := by ext a b; rfl
    exact hs.trans (by rw [h1, pvFundMatInv_mul])
  have hij := congrFun (congrFun hC i) j
  simp only [Matrix.map_apply] at hij
  rw [hij]
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

/-- Faithful matrix representation `PVGal D A →* GL_n(K)` given by `σ(Φ) = Φ * C(σ)`. -/
noncomputable def pvGalToGL [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    PVGal D A →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun σ :=
    { val := pvGalMat D hconst A σ
      inv := pvGalMat D hconst A σ⁻¹
      val_inv := by rw [← pvGalMat_mul, mul_inv_cancel, pvGalMat_one]
      inv_val := by rw [← pvGalMat_mul, inv_mul_cancel, pvGalMat_one] }
  map_one' := Units.ext (pvGalMat_one D hconst A)
  map_mul' σ τ := Units.ext (pvGalMat_mul D hconst A σ τ)

lemma pvGalToGL_spec [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) (i j : Fin n) :
    σ.toAlgEquiv (pvFundMat D A i j) =
      ∑ k : Fin n, pvFundMat D A i k * algebraMap K (PVRing D A)
          ((pvGalToGL D hconst A σ).val k j) :=
  pvGalMat_spec D hconst A σ i j

theorem pvGalToGL_injective [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    Function.Injective (pvGalToGL D hconst A) := fun σ τ h => by
  have hmat : ∀ i j, σ.toAlgEquiv (pvFundMat D A i j) = τ.toAlgEquiv (pvFundMat D A i j) :=
    fun i j => by rw [pvGalToGL_spec D hconst A, pvGalToGL_spec D hconst A, h]
  have heq : σ.toAlgEquiv.toAlgHom = τ.toAlgEquiv.toAlgHom :=
    eq_of_fundMat_eq (pvFundMat D A) (pvDetInv D A) (pvFundMat_det_mul D A)
      (pvRing_adjoin_generators D A) _ _ hmat
  exact PVGal.ext (AlgEquiv.ext fun x => AlgHom.congr_fun heq x)

/-- Induced `L`-algebra automorphism of the Picard–Vessiot field `PVFrac D A`. -/
noncomputable def pvGalFrac [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) (σ : PVGal D A) : PVFrac D A ≃ₐ[L] PVFrac D A :=
  IsLocalization.algEquivOfAlgEquiv (M := nonZeroDivisors (PVRing D A))
    (T := nonZeroDivisors (PVRing D A)) (PVFrac D A) (PVFrac D A) σ.toAlgEquiv (by
      ext y
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact fun h => hx (σ.toAlgEquiv.injective (h.trans (map_zero _).symm))
      · intro hy
        refine ⟨σ.toAlgEquiv.symm y, fun h => hy ?_, AlgEquiv.apply_symm_apply _ _⟩
        rw [← AlgEquiv.apply_symm_apply σ.toAlgEquiv y, h, map_zero])

@[simp]
lemma pvGalFrac_algebraMap [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) (σ : PVGal D A) (r : PVRing D A) :
    pvGalFrac D A σ (algebraMap (PVRing D A) (PVFrac D A) r) =
      algebraMap (PVRing D A) (PVFrac D A) (σ.toAlgEquiv r) :=
  IsLocalization.algEquivOfAlgEquiv_eq _ r

@[simp]
lemma pvGalFrac_one [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) (x : PVFrac D A) :
    pvGalFrac D A 1 x = x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := PVRing D A) x
  rw [map_div₀, pvGalFrac_algebraMap, pvGalFrac_algebraMap]; rfl

@[simp]
lemma pvGalFrac_mul [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) (σ τ : PVGal D A) (x : PVFrac D A) :
    pvGalFrac D A (σ * τ) x = pvGalFrac D A σ (pvGalFrac D A τ x) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := PVRing D A) x
  simp only [map_div₀, pvGalFrac_algebraMap, PVGal.mul_toAlgEquiv]

lemma pvGalFrac_comm_deriv [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) (σ : PVGal D A) (x : PVFrac D A) :
    pvFracDeriv D A (pvGalFrac D A σ x) = pvGalFrac D A σ (pvFracDeriv D A x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := PVRing D A) x
  have hb0 : algebraMap (PVRing D A) (PVFrac D A) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PVRing D A) (PVFrac D A))).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hσb0 : pvGalFrac D A σ (algebraMap (PVRing D A) (PVFrac D A) b) ≠ 0 :=
    (map_ne_zero_iff _ (pvGalFrac D A σ).injective).mpr hb0
  have hdiv : ∀ (u v : PVFrac D A), v ≠ 0 →
      pvFracDeriv D A (u / v) = (pvFracDeriv D A u * v - u * pvFracDeriv D A v) / v ^ 2 :=
    fun u v hv => by
      have h1 := congrArg (pvFracDeriv D A) (div_mul_cancel₀ u hv)
      rw [(pvFracDeriv D A).leibniz, smul_eq_mul, smul_eq_mul] at h1
      field_simp at h1 ⊢
      linear_combination h1
  rw [map_div₀, hdiv _ _ hσb0, hdiv _ _ hb0, map_div₀, map_sub, map_mul, map_mul, map_pow,
    pvGalFrac_algebraMap, pvGalFrac_algebraMap, pvFracDeriv_algebraMap_ring,
    pvFracDeriv_algebraMap_ring, pvFracDeriv_algebraMap_ring, pvFracDeriv_algebraMap_ring,
    σ.comm_deriv, σ.comm_deriv, pvGalFrac_algebraMap, pvGalFrac_algebraMap]

/-- Tensor-product derivation `D ⊗ 1 + 1 ⊗ D` on `PVRing D A ⊗[L] PVRing D A`. -/
noncomputable def pvTensorDeriv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Derivation K (PVRing D A ⊗[L] PVRing D A) (PVRing D A ⊗[L] PVRing D A) :=
  tensorDeriv D (pvDeriv D A) (pvDeriv_algebraMap D A)

@[simp]
lemma pvTensorDeriv_tmul {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (a b : PVRing D A) :
    pvTensorDeriv D A (a ⊗ₜ[L] b) = pvDeriv D A a ⊗ₜ[L] b + a ⊗ₜ[L] pvDeriv D A b :=
  tensorDeriv_tmul D (pvDeriv D A) (pvDeriv_algebraMap D A) a b

/-- The Hopf algebra `H = ker(pvTensorDeriv D A)` inside `PVRing D A ⊗[L] PVRing D A`. -/
noncomputable def pvHopfAlg {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Subalgebra K (PVRing D A ⊗[L] PVRing D A) :=
  hopfSubalg D (pvDeriv D A) (pvDeriv_algebraMap D A)

@[simp]
lemma mem_pvHopfAlg {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {z : PVRing D A ⊗[L] PVRing D A} : z ∈ pvHopfAlg D A ↔ pvTensorDeriv D A z = 0 := Iff.rfl

/-- The Picard–Vessiot torsor isomorphism
`PVRing D A ⊗[K] pvHopfAlg D A ≃ₐ[K] PVRing D A ⊗[L] PVRing D A`. -/
noncomputable def pvTorsorEquiv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    PVRing D A ⊗[K] pvHopfAlg D A ≃ₐ[K] PVRing D A ⊗[L] PVRing D A :=
  AlgEquiv.ofBijective (abstractTorsorHom D (pvDeriv D A) (pvDeriv_algebraMap D A))
    ⟨abstractTorsorHom_injective D (pvDeriv D A) (pvDeriv_algebraMap D A)
        (isSimpleDiffRing_pvRing D A) (fun _ hr => const_eq_K_pvRing D hconst A hr),
      fun z => by
        obtain ⟨t, ht⟩ := abstractTorsorHom_surjective_adjoin D A (pvDeriv D A)
          (pvDeriv_algebraMap D A) (pvFundMat D A) (pvFundMatInv D A) (pvDetInv D A)
          (pvFundMat_det_mul D A) (pvFundMat_mul_inv D A) (pvFundMat_deriv D A)
          (pvFundMatInv_deriv D A) (pvRing_adjoin_generators D A) z
        exact ⟨_, ht⟩⟩

@[simp]
lemma pvTorsorEquiv_tmul [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (r : PVRing D A) (h : pvHopfAlg D A) :
    pvTorsorEquiv D hconst A (r ⊗ₜ[K] h) = (r ⊗ₜ[L] 1) * h.val :=
  abstractTorsorHom_tmul D (pvDeriv D A) (pvDeriv_algebraMap D A) r h

theorem pvHopfAlg_finiteType [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    Algebra.FiniteType K (pvHopfAlg D A) :=
  abstract_hopf_finiteType D A (pvDeriv D A) (pvDeriv_algebraMap D A)
    (isSimpleDiffRing_pvRing D A) (fun _ hr => const_eq_K_pvRing D hconst A hr)
    (pvFundMat D A) (pvFundMatInv D A) (pvDetInv D A) (pvFundMat_det_mul D A)
    (pvFundMat_mul_inv D A) (pvFundMat_deriv D A) (pvFundMatInv_deriv D A)
    (pvRing_adjoin_generators D A)

theorem pvHopfAlg_isReduced [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    IsReduced (pvHopfAlg D A) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hred : IsReduced (PVRing D A ⊗[L] PVRing D A) := isReduced_tensorProduct_self_of_charZero
  exact ⟨fun x hx => Subtype.ext (IsReduced.eq_zero x.val (by
    rcases hx with ⟨m, hm⟩
    exact ⟨m, by simpa using congrArg Subtype.val hm⟩))⟩

/-- **Picard–Vessiot Galois fixed-field theorem**: every element of `PVFrac D A` fixed by all
differential Galois automorphisms lies in the base field `L`. -/
theorem pvFrac_fixed_eq_L [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {x : PVFrac D A} (hx : ∀ σ : PVGal D A, pvGalFrac D A σ x = x) :
    x ∈ Set.range (algebraMap L (PVFrac D A)) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := PVRing D A) x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbF : algebraMap (PVRing D A) (PVFrac D A) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PVRing D A) (PVFrac D A))).mpr hb0
  have hfix : ∀ σ : PVRing D A ≃ₐ[L] PVRing D A,
      (∀ r : PVRing D A, pvDeriv D A (σ r) = σ (pvDeriv D A r)) → a * σ b = b * σ a := by
    intro σ hσ
    have hσx := hx ⟨σ, hσ⟩
    have hσb0 : algebraMap (PVRing D A) (PVFrac D A) (σ b) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (PVRing D A) (PVFrac D A))).mpr
        (fun h => hb0 (σ.injective (h.trans (map_zero _).symm)))
    rw [map_div₀, pvGalFrac_algebraMap, pvGalFrac_algebraMap, div_eq_div_iff hσb0 hbF] at hσx
    exact IsFractionRing.injective (PVRing D A) (PVFrac D A) (by
      rw [map_mul, map_mul]
      calc algebraMap (PVRing D A) (PVFrac D A) a * algebraMap (PVRing D A) (PVFrac D A) (σ b)
          = algebraMap (PVRing D A) (PVFrac D A) (σ a) * algebraMap (PVRing D A) (PVFrac D A) b :=
            hσx.symm
        _ = algebraMap (PVRing D A) (PVFrac D A) b * algebraMap (PVRing D A) (PVFrac D A) (σ a) :=
            mul_comm _ _)
  obtain ⟨l, hl⟩ := abstract_pv_fixed_rel D A (pvDeriv D A) (pvDeriv_algebraMap D A)
    (isSimpleDiffRing_pvRing D A) (fun _ hr => const_eq_K_pvRing D hconst A hr)
    (pvFundMat D A) (pvFundMatInv D A) (pvDetInv D A) (pvFundMat_det_mul D A)
    (pvFundMat_mul_inv D A) (pvFundMatInv_mul D A) (pvFundMat_deriv D A)
    (pvFundMatInv_deriv D A) (pvRing_adjoin_generators D A) hb0 hfix
  refine ⟨l, ?_⟩
  rw [eq_div_iff hbF, IsScalarTower.algebraMap_apply L (PVRing D A) (PVFrac D A), ← map_mul, ← hl]

end DifferentialGalois

end Dwork

