module

public import PaperLib.RingTheory.BigCohenMacaulay.AndreLemma
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Monic Polynomial Splitting and Integral-Closure Denominator Bounds over Perfectoid Rings

This module proves two fundamental tools for mixed-characteristic perfectoid algebra:

1. **Monic Polynomial Splitting** (`DirectSummand.exists_perfectoid_root_of_monic`):
   for every nontrivial `p`-torsion-free integral perfectoid ring `A` and every monic polynomial
   `F ∈ A[T]` of degree `d ≥ 1`, there exists a `p`-completely faithfully flat nontrivial
   `p`-torsion-free integral perfectoid `A`-algebra `A'` containing a root `α ∈ A'` of `F`.
   The construction reuses the prismatic inverse-limit ring `prismLimitSubring` on `S_T := S₀[T]`
   modulo `h := F̄ + ξ₀ X₀`, together with `exists_perfectoid_of_prismBase`.

2. **Perfectoid Integral-Closure Denominator Bound**
   (`DirectSummand.untilt_mul_mem_of_isIntegral_away_p`):
   in any nontrivial `p`-torsion-free integral perfectoid ring `B` with `ξ` generating `ker θ_B`
   and `ϖ_k := ((frobeniusEquiv (PreTilt B p) p).symm^[k] (ξ.coeff 0)).untilt` (`k ≥ 1`),
   for every `z ∈ Localization.Away (p : B)` integral over `B`, the product `ϖ_k * z` lies in the
   image of `B`.

## Main declarations

- `DirectSummand.exists_perfectoid_root_of_monic`: monic polynomial root extraction in a
  `p`-completely faithfully flat integral perfectoid extension.
- `DirectSummand.pow_p_dvd_imp_dvd_of_perfectoid`: `ϖ_k ^ (p * r) ∣ y ^ p → ϖ_k ^ r ∣ y`.
- `DirectSummand.untilt_mul_mem_of_isIntegral_away_p`: `ϖ_k * z ∈ B` for `z ∈ B[1/p]` integral
  over `B`.
-/

public section

open Ideal MvPolynomial
open scoped nonZeroDivisors DeltaRing

universe u

namespace DirectSummand

section MonicSplitting

variable {p : ℕ} [Fact p.Prime]

private lemma monic_prism_quotient_props {S₀ B_T P1 : Type u} [CommRing S₀] [CharP S₀ p]
    [CommRing B_T] [CommRing P1] {ξ₀ : S₀}
    (hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ₀}))
    (ι_0 : S₀ →+* B_T) (π1 : B_T →+* P1)
    (hsurj : Function.Surjective π1) (hker : RingHom.ker π1 = Ideal.span {ι_0 ξ₀})
    (hBT_reg : IsSMulRegular B_T (ι_0 ξ₀)) (h_BT : B_T) (c1 : P1)
    (hproj1_h : π1 h_BT = c1) (hc1_reg : IsSMulRegular P1 c1)
    [Algebra (S₀ ⧸ Ideal.span {ξ₀}) (P1 ⧸ Ideal.span {c1})]
    (hcomm : ∀ s : S₀,
      Ideal.Quotient.mk (Ideal.span {c1}) (π1 (ι_0 s)) =
        algebraMap (S₀ ⧸ Ideal.span {ξ₀}) (P1 ⧸ Ideal.span {c1})
          (Ideal.Quotient.mk (Ideal.span {ξ₀}) s))
    (hff_P1c1 : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀}) (P1 ⧸ Ideal.span {c1})) :
    let B := B_T ⧸ Ideal.span {h_BT}
    let _ : Algebra S₀ B := ((Ideal.Quotient.mk (Ideal.span {h_BT})).comp ι_0).toAlgebra
    Nontrivial B ∧ CharP B p ∧ IsSMulRegular B (algebraMap S₀ B ξ₀) ∧
      Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
        (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B)) := by
  dsimp only
  let B := B_T ⧸ Ideal.span {h_BT}
  let mkB : B_T →+* B := Ideal.Quotient.mk (Ideal.span {h_BT})
  let ι_B : S₀ →+* B := mkB.comp ι_0
  let _ : Algebra S₀ B := ι_B.toAlgebra
  have hB_reg : IsSMulRegular B (algebraMap S₀ B ξ₀) := by
    intro x₁ x₂ hx
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    have hdiff : ι_0 ξ₀ * (b₁ - b₂) ∈ Ideal.span {h_BT} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
      exact hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hdiff
    have hpc : π1 c = 0 := by
      apply hc1_reg
      change c1 * π1 c = c1 * 0
      rw [mul_zero, ← hproj1_h, ← map_mul, ← hc, map_mul]
      have h0 : π1 (ι_0 ξ₀) = 0 :=
        RingHom.mem_ker.mp (hker ▸ Ideal.subset_span rfl)
      rw [h0, zero_mul]
    have hc_mem : c ∈ Ideal.span {ι_0 ξ₀} := hker ▸ (RingHom.mem_ker.mpr hpc)
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton.mp hc_mem
    have hb_eq : b₁ - b₂ = h_BT * c' := by
      apply hBT_reg
      change ι_0 ξ₀ * (b₁ - b₂) = ι_0 ξ₀ * (h_BT * c')
      rw [hc]; ring
    apply Ideal.Quotient.eq.mpr
    rw [hb_eq]
    exact Ideal.mul_mem_right c' _ (Ideal.subset_span rfl)
  let IξB : Ideal B := (Ideal.span {ξ₀}).map (algebraMap S₀ B)
  have hIξB_eq : IξB = Ideal.span {ι_B ξ₀} := by
    change (Ideal.span {ξ₀}).map ι_B = Ideal.span {ι_B ξ₀}
    rw [Ideal.map_span, Set.image_singleton]
  let qBP : B ⧸ IξB →+* P1 ⧸ Ideal.span {c1} :=
    Ideal.Quotient.lift IξB
      (Ideal.Quotient.lift (Ideal.span {h_BT})
        ((Ideal.Quotient.mk (Ideal.span {c1})).comp π1)
        fun b hb ↦ by
          obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hb
          rw [RingHom.comp_apply, map_mul, hproj1_h, map_mul,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl : c1 ∈ Ideal.span {c1}),
            zero_mul])
      fun y hy ↦ by
        rw [hIξB_eq] at hy
        obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk (Ideal.span {c1}) (π1 (ι_0 ξ₀ * b)) = 0
        have hπ0 : π1 (ι_0 ξ₀) = 0 := RingHom.mem_ker.mp (hker.symm ▸ Ideal.subset_span rfl)
        rw [map_mul, hπ0, zero_mul, map_zero]
  let eBT1 : (B_T ⧸ Ideal.span {ι_0 ξ₀}) ≃+* P1 :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  let toBmod : B_T ⧸ Ideal.span {ι_0 ξ₀} →+* B ⧸ IξB :=
    Ideal.Quotient.lift (Ideal.span {ι_0 ξ₀}) ((Ideal.Quotient.mk IξB).comp mkB)
      fun b hb ↦ by
        obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hb
        rw [RingHom.comp_apply, map_mul, map_mul]
        change Ideal.Quotient.mk IξB (ι_B ξ₀) * _ = 0
        have hmem : ι_B ξ₀ ∈ IξB := hIξB_eq ▸ Ideal.subset_span rfl
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul]
  let qPB : P1 ⧸ Ideal.span {c1} →+* B ⧸ IξB :=
    Ideal.Quotient.lift (Ideal.span {c1}) (toBmod.comp eBT1.symm.toRingHom) fun y hy ↦ by
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
      rw [RingHom.comp_apply, map_mul, map_mul]
      have hc1_pre : eBT1.symm c1 = Ideal.Quotient.mk (Ideal.span {ι_0 ξ₀}) h_BT := by
        apply eBT1.injective
        rw [eBT1.apply_symm_apply]
        simp only [eBT1, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
          RingHom.quotientKerEquivOfSurjective_apply_mk, hproj1_h]
      change toBmod (eBT1.symm c1) * _ = 0
      rw [hc1_pre]
      change Ideal.Quotient.mk IξB (mkB h_BT) * _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
        h_BT ∈ Ideal.span {h_BT}), map_zero, zero_mul]
  let eBP : (B ⧸ IξB) ≃+* (P1 ⧸ Ideal.span {c1}) :=
    RingEquiv.ofRingHom qBP qPB
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun y ↦ by
        obtain ⟨b, rfl⟩ := hsurj y
        have hpre : eBT1.symm (π1 b) = Ideal.Quotient.mk (Ideal.span {ι_0 ξ₀}) b := by
          apply eBT1.injective
          rw [eBT1.apply_symm_apply]
          simp only [eBT1, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
            RingHom.quotientKerEquivOfSurjective_apply_mk]
        change qBP (toBmod (eBT1.symm (π1 b))) = _
        rw [hpre]; rfl))
      (Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun b ↦ by
        change toBmod (eBT1.symm (π1 b)) = _
        have hpre : eBT1.symm (π1 b) = Ideal.Quotient.mk (Ideal.span {ι_0 ξ₀}) b := by
          apply eBT1.injective
          rw [eBT1.apply_symm_apply]
          simp only [eBT1, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
            RingHom.quotientKerEquivOfSurjective_apply_mk]
        rw [hpre]; rfl)))
  have hB_ff1 : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀}) (B ⧸ IξB) := by
    refine faithfullyFlat_of_ringEquiv (RingEquiv.refl (S₀ ⧸ Ideal.span {ξ₀})) eBP.symm
      (fun r ↦ ?_) hff_P1c1
    apply eBP.injective
    rw [eBP.apply_symm_apply]
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h2 : algebraMap (S₀ ⧸ Ideal.span {ξ₀}) (B ⧸ IξB)
        (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) = Ideal.Quotient.mk IξB (ι_B s) := by
      rw [← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply S₀ (S₀ ⧸ Ideal.span {ξ₀}),
        IsScalarTower.algebraMap_apply S₀ B, Ideal.Quotient.algebraMap_eq]
      rfl
    rw [RingEquiv.refl_apply, h2]
    exact (hcomm s).symm
  have hB_nt : Nontrivial B := by
    have hq_nt : Nontrivial (B ⧸ IξB) := by
      rcases subsingleton_or_nontrivial (B ⧸ IξB) with hs | hnt
      · exfalso
        have hne := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal
          (S₀ ⧸ Ideal.span {ξ₀}) (B ⧸ IξB)).mp hB_ff1).2 ⊥ bot_ne_top
        exact hne (Subsingleton.elim _ _)
      · exact hnt
    obtain ⟨a, b, hab⟩ := exists_pair_ne (B ⧸ IξB)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨⟨x, y, fun hxy ↦ hab (by rw [hxy])⟩⟩
  have hB_charP : CharP B p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast ι_B, CharP.cast_eq_zero S₀ p, map_zero])
  exact ⟨hB_nt, hB_charP, hB_reg, hB_ff1⟩

/-- Abstract helper: if `P1` is free over `R1 ≃+* R₀[T]` on a nonempty index type `ι`, and
`f1 ∈ R1` corresponds to a monic polynomial `F₀ ∈ R₀[T]` of degree `d ≥ 1`, then
`c1 := algebraMap R1 P1 f1` is regular on `P1` and `P1 ⧸ (c1)` is faithfully flat over `R₀`. -/
private lemma faithfullyFlat_free_quot_monic {R₀ R1 P1 : Type u} {ι : Type*} [Nonempty ι]
    [CommRing R₀] [CommRing R1] [CommRing P1] [Algebra R1 P1]
    (eST1 : R1 ≃+* Polynomial R₀) (φ1 : (ι →₀ R1) ≃ₗ[R1] P1)
    {f1 : R1} {F₀ : Polynomial R₀} (heST1_f1 : eST1 f1 = F₀)
    (hF₀_monic : F₀.Monic) (hd : 1 ≤ F₀.natDegree) :
    let c1 : P1 := algebraMap R1 P1 f1
    let _ : Algebra R₀ (P1 ⧸ Ideal.span {c1}) :=
      (((Ideal.Quotient.mk (Ideal.span {c1})).comp (algebraMap R1 P1)).comp
        (eST1.symm.toRingHom.comp Polynomial.C)).toAlgebra
    IsSMulRegular P1 c1 ∧ Module.FaithfullyFlat R₀ (P1 ⧸ Ideal.span {c1}) := by
  dsimp only
  let c1 : P1 := algebraMap R1 P1 f1
  let _ : Algebra R₀ (P1 ⧸ Ideal.span {c1}) :=
    (((Ideal.Quotient.mk (Ideal.span {c1})).comp (algebraMap R1 P1)).comp
      (eST1.symm.toRingHom.comp Polynomial.C)).toAlgebra
  have hf1_reg : IsSMulRegular R1 f1 := by
    have hF₀_reg : IsSMulRegular (Polynomial R₀) F₀ := hF₀_monic.isRegular.left
    intro r₁ r₂ hr
    apply eST1.injective
    apply hF₀_reg
    have h1 := congrArg eST1 hr
    simpa only [smul_eq_mul, map_mul, heST1_f1] using h1
  have hc1_reg : IsSMulRegular P1 c1 := by
    intro y₁ y₂ hy
    have hsmul : ∀ y : P1, c1 * y = f1 • y := fun y ↦ by rw [Algebra.smul_def]
    have hy' : f1 • y₁ = f1 • y₂ := by
      simpa only [smul_eq_mul, hsmul] using hy
    apply φ1.symm.injective
    ext e
    apply hf1_reg
    have he := congrArg (fun z : ι →₀ R1 ↦ z e) (by
      rw [← map_smul φ1.symm, ← map_smul φ1.symm, hy'] :
      f1 • φ1.symm y₁ = f1 • φ1.symm y₂)
    simpa only [smul_apply] using he
  let qAd : R1 →+* AdjoinRoot F₀ := (AdjoinRoot.mk F₀).comp eST1.toRingHom
  have hqAd_f1 : qAd f1 = 0 := by
    change AdjoinRoot.mk F₀ (eST1 f1) = 0
    rw [heST1_f1, AdjoinRoot.mk_self]
  have hqAd_C : ∀ r₀ : R₀,
      qAd (eST1.symm (Polynomial.C r₀)) = algebraMap R₀ (AdjoinRoot F₀) r₀ := fun r₀ ↦ by
    change AdjoinRoot.mk F₀ (eST1 (eST1.symm (Polynomial.C r₀))) = _
    rw [eST1.apply_symm_apply]; rfl
  let toFree : (P1 ⧸ Ideal.span {c1}) →ₗ[R₀] (ι →₀ AdjoinRoot F₀) :=
    { toFun := Quotient.lift (fun y : P1 ↦ (φ1.symm y).mapRange qAd (map_zero qAd))
        fun y₁ y₂ hrel ↦ by
          have hmem : y₁ - y₂ ∈ Ideal.span {c1} :=
            (Submodule.quotientRel_def (Ideal.span {c1})).mp hrel
          obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
          have hdiff : y₁ - y₂ = f1 • z := by rw [hz, Algebra.smul_def]
          ext e
          rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← sub_eq_zero, ← map_sub,
            ← sub_apply, ← map_sub φ1.symm, hdiff, map_smul, smul_apply,
            smul_eq_mul, map_mul, hqAd_f1, zero_mul]
      map_add' := fun x₁ x₂ ↦ by
        obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
        obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
        change (φ1.symm (y₁ + y₂)).mapRange qAd (map_zero qAd) =
          (φ1.symm y₁).mapRange qAd (map_zero qAd) + (φ1.symm y₂).mapRange qAd (map_zero qAd)
        rw [map_add, Finsupp.mapRange_add (map_add qAd)]
      map_smul' := fun r₀ x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hsmul : r₀ • Ideal.Quotient.mk (Ideal.span {c1}) y =
            Ideal.Quotient.mk (Ideal.span {c1}) (eST1.symm (Polynomial.C r₀) • y) := by
          rw [Algebra.smul_def, Algebra.smul_def]
          exact (map_mul (Ideal.Quotient.mk (Ideal.span {c1})) _ _).symm
        rw [hsmul]
        change (φ1.symm (eST1.symm (Polynomial.C r₀) • y)).mapRange qAd (map_zero qAd) =
          r₀ • (φ1.symm y).mapRange qAd (map_zero qAd)
        rw [map_smul]
        ext e
        rw [Finsupp.mapRange_apply, smul_apply, smul_apply,
          Finsupp.mapRange_apply, smul_eq_mul, map_mul, hqAd_C, Algebra.smul_def] }
  let singleMap (e : ι) : AdjoinRoot F₀ →ₗ[R₀] (P1 ⧸ Ideal.span {c1}) :=
    { toFun := Quotient.lift
        (fun g : Polynomial R₀ ↦ Ideal.Quotient.mk (Ideal.span {c1})
          (φ1 (Finsupp.single e (eST1.symm g))))
        fun g₁ g₂ hrel ↦ by
          have hmem : g₁ - g₂ ∈ Ideal.span {F₀} :=
            (Submodule.quotientRel_def (Ideal.span {F₀})).mp hrel
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
          apply Ideal.Quotient.eq.mpr
          rw [← map_sub, ← Finsupp.single_sub, ← map_sub, hq, map_mul]
          have hF₀_pre : eST1.symm F₀ = f1 := by
            apply eST1.injective; rw [eST1.apply_symm_apply, heST1_f1]
          rw [hF₀_pre, show Finsupp.single e (f1 * eST1.symm q) =
            f1 • Finsupp.single e (eST1.symm q) by ext i; simp [smul_eq_mul], map_smul,
            Algebra.smul_def]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      map_add' := fun a₁ a₂ ↦ by
        obtain ⟨g₁, rfl⟩ := (show Function.Surjective (AdjoinRoot.mk F₀) from
          Ideal.Quotient.mk_surjective) a₁
        obtain ⟨g₂, rfl⟩ := (show Function.Surjective (AdjoinRoot.mk F₀) from
          Ideal.Quotient.mk_surjective) a₂
        change Ideal.Quotient.mk (Ideal.span {c1})
          (φ1 (Finsupp.single e (eST1.symm (g₁ + g₂)))) =
          Ideal.Quotient.mk (Ideal.span {c1}) (φ1 (Finsupp.single e (eST1.symm g₁))) +
            Ideal.Quotient.mk (Ideal.span {c1}) (φ1 (Finsupp.single e (eST1.symm g₂)))
        rw [map_add, Finsupp.single_add, map_add, map_add]
      map_smul' := fun r₀ a ↦ by
        obtain ⟨g, rfl⟩ := (show Function.Surjective (AdjoinRoot.mk F₀) from
          Ideal.Quotient.mk_surjective) a
        have hsmul : r₀ • AdjoinRoot.mk F₀ g = AdjoinRoot.mk F₀ (Polynomial.C r₀ * g) := by
          rw [Algebra.smul_def, map_mul]; rfl
        rw [hsmul]
        change Ideal.Quotient.mk (Ideal.span {c1})
          (φ1 (Finsupp.single e (eST1.symm (Polynomial.C r₀ * g)))) =
          r₀ • Ideal.Quotient.mk (Ideal.span {c1}) (φ1 (Finsupp.single e (eST1.symm g)))
        rw [map_mul, show Finsupp.single e (eST1.symm (Polynomial.C r₀) * eST1.symm g) =
          eST1.symm (Polynomial.C r₀) • Finsupp.single e (eST1.symm g) by
            ext i; simp [smul_eq_mul],
          map_smul, Algebra.smul_def, map_mul, Algebra.smul_def]
        rfl }
  let fromFree : (ι →₀ AdjoinRoot F₀) →ₗ[R₀] (P1 ⧸ Ideal.span {c1}) :=
    Finsupp.lsum R₀ singleMap
  let eP1Free : (P1 ⧸ Ideal.span {c1}) ≃ₗ[R₀] (ι →₀ AdjoinRoot F₀) :=
    { toFun := toFree
      invFun := fromFree
      map_add' := toFree.map_add'
      map_smul' := toFree.map_smul'
      left_inv := fun x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        set c : ι →₀ R1 := φ1.symm y
        have hy : y = φ1 c := (φ1.apply_symm_apply y).symm
        rw [hy]
        change fromFree ((φ1.symm (φ1 c)).mapRange qAd (map_zero qAd)) =
          Ideal.Quotient.mk (Ideal.span {c1}) (φ1 c)
        rw [LinearEquiv.symm_apply_apply]
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c₁ c₂ h₁ h₂ =>
          rw [Finsupp.mapRange_add (map_add qAd), map_add, map_add, map_add, h₁, h₂]
        | single e r =>
          rw [Finsupp.mapRange_single, Finsupp.lsum_single]
          change Ideal.Quotient.mk (Ideal.span {c1})
            (φ1 (Finsupp.single e (eST1.symm (eST1 r)))) = _
          rw [eST1.symm_apply_apply]
      right_inv := fun c ↦ by
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        | single e a =>
          obtain ⟨g, rfl⟩ := (show Function.Surjective (AdjoinRoot.mk F₀) from
            Ideal.Quotient.mk_surjective) a
          rw [Finsupp.lsum_single]
          change (φ1.symm (φ1 (Finsupp.single e (eST1.symm g)))).mapRange qAd (map_zero qAd) = _
          rw [LinearEquiv.symm_apply_apply, Finsupp.mapRange_single]
          congr 1
          change AdjoinRoot.mk F₀ (eST1 (eST1.symm g)) = AdjoinRoot.mk F₀ g
          rw [eST1.apply_symm_apply] }
  let pb := AdjoinRoot.powerBasis' hF₀_monic
  let eP1Total : (ι × Fin F₀.natDegree →₀ R₀) ≃ₗ[R₀] (P1 ⧸ Ideal.span {c1}) :=
    (Finsupp.curryLinearEquiv R₀).trans
      ((Finsupp.mapRange.linearEquiv pb.basis.repr.symm).trans eP1Free.symm)
  have : Nonempty (ι × Fin F₀.natDegree) :=
    ⟨⟨Classical.arbitrary ι, ⟨0, hd⟩⟩⟩
  exact ⟨hc1_reg, faithfullyFlat_of_free_nonempty eP1Total⟩

/-- Helper constructing the intermediate base ring `B := B_T ⧸ (Fbar + ξ₀ X₀)` from a monic
lifted polynomial `Ftilde ∈ W(S₀)[T]` of degree `≥ 1`, isolating the prismatic limit and
stage-1 quotient calculations behind an abstract existential type `B : Type u`. -/
private lemma monic_prism_base {S₀ : Type u} [CommRing S₀] [CharP S₀ p]
    {ξ : WittVector p S₀} (hξ_dist : ξ.IsDistinguished)
    (hξ₀_reg : IsSMulRegular S₀ (ξ.coeff 0))
    (hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ.coeff 0}))
    {Ftilde : Polynomial (WittVector p S₀)} (hFtilde_monic : Ftilde.Monic)
    (hd : 1 ≤ Ftilde.natDegree) :
    let S_T := Polynomial S₀
    let ξ_T : WittVector p S_T := WittVector.map Polynomial.C ξ
    let g_T : WittVector p S_T :=
      Polynomial.eval₂ (WittVector.map Polynomial.C)
        (WittVector.teichmuller p Polynomial.X) Ftilde
    let Fbar : S_T := Ftilde.map (WittVector.constantCoeff (p := p) (R := S₀))
    ∃ (B : Type u) (_ : CommRing B) (_ : Nontrivial B) (_ : CharP B p) (_ : Algebra S₀ B)
      (ι_ST_B : S_T →+* B) (π_B : MvPolynomial ℕ S_T →+* B),
      IsSMulRegular B (algebraMap S₀ B (ξ.coeff 0)) ∧
      Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ.coeff 0})
        (B ⧸ (Ideal.span {ξ.coeff 0}).map (algebraMap S₀ B)) ∧
      ι_ST_B.comp Polynomial.C = algebraMap S₀ B ∧
      (∀ f : S_T, π_B (MvPolynomial.C f) = ι_ST_B f) ∧
      π_B (MvPolynomial.C Fbar + MvPolynomial.C (ξ_T.coeff 0) * MvPolynomial.X 0) = 0 ∧
      (∀ k : ℕ, π_B (prismEqModP (p := p) ξ_T g_T k) = 0) := by
  intro S_T ξ_T g_T Fbar
  let ξ₀ : S₀ := ξ.coeff 0
  let R₀ := S₀ ⧸ Ideal.span {ξ₀}
  have hS₀_nt : Nontrivial S₀ := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne R₀
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨⟨x, y, fun hxy ↦ hab (by rw [hxy])⟩⟩
  let d : ℕ := Ftilde.natDegree
  have hξ_T_coeff0 : ξ_T.coeff 0 = Polynomial.C ξ₀ := WittVector.map_coeff Polynomial.C ξ 0
  have hξ_T_dist : ξ_T.IsDistinguished := by
    rw [WittVector.isDistinguished_iff, WittVector.map_coeff]
    exact (WittVector.isDistinguished_iff.mp hξ_dist).map Polynomial.C
  have hξ_T_reg : IsSMulRegular S_T (ξ_T.coeff 0) := by
    intro q₁ q₂ hq
    dsimp only at hq
    rw [smul_eq_mul, smul_eq_mul, hξ_T_coeff0] at hq
    ext i
    apply hξ₀_reg
    have hi := congrArg (fun q : Polynomial S₀ ↦ q.coeff i) hq
    change (Polynomial.C ξ₀ * q₁).coeff i = (Polynomial.C ξ₀ * q₂).coeff i at hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hi
    exact hi
  let F₀ : Polynomial R₀ := Fbar.map (Ideal.Quotient.mk (Ideal.span {ξ₀}))
  have hFbar_monic : Fbar.Monic := hFtilde_monic.map _
  have hF₀_monic : F₀.Monic := hFbar_monic.map _
  have hF₀_deg : F₀.natDegree = d := by
    rw [hFbar_monic.natDegree_map, hFtilde_monic.natDegree_map]
  let B_T := prismLimitSubring (p := p) ξ_T g_T
  let ι_BT : S_T →+* B_T := baseToPrismLimit (p := p) ξ_T g_T
  let ι_0 : S₀ →+* B_T := ι_BT.comp Polynomial.C
  have hBT_props := prismLimit_regular_and_quotient (p := p) hξ_T_dist hξ_T_reg g_T
  have hι_0_ξ₀ : ι_0 ξ₀ = ι_BT (ξ_T.coeff 0) := congrArg ι_BT hξ_T_coeff0.symm
  have hBT_reg : IsSMulRegular B_T (ι_0 ξ₀) := hι_0_ξ₀ ▸ hBT_props.1
  let h_BT : B_T :=
    mvPolyToPrismLimit (p := p) ξ_T g_T
      (MvPolynomial.C Fbar + MvPolynomial.C (ξ_T.coeff 0) * MvPolynomial.X 0)
  let R1 := S_T ⧸ Ideal.span {ξ_T.coeff 0 ^ 1}
  let mkR1 : S_T →+* R1 := Ideal.Quotient.mk (Ideal.span {ξ_T.coeff 0 ^ 1})
  let eST1_fwd : R1 →+* Polynomial R₀ :=
    Ideal.Quotient.lift (Ideal.span {ξ_T.coeff 0 ^ 1})
      (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {ξ₀})))
      fun q hq ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hq
        rw [pow_one, hξ_T_coeff0, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl : ξ₀ ∈ Ideal.span {ξ₀}),
          map_zero, zero_mul]
  let eST1_bwd_C : R₀ →+* R1 :=
    Ideal.Quotient.lift (Ideal.span {ξ₀}) (mkR1.comp Polynomial.C) fun s hs ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
      rw [RingHom.comp_apply, map_mul, map_mul]
      have h0 : mkR1 (Polynomial.C ξ₀) = 0 := by
        rw [← hξ_T_coeff0]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
      rw [h0, zero_mul]
  let eST1_bwd : Polynomial R₀ →+* R1 :=
    Polynomial.eval₂RingHom eST1_bwd_C (mkR1 Polynomial.X)
  let eST1 : R1 ≃+* Polynomial R₀ :=
    RingEquiv.ofRingHom eST1_fwd eST1_bwd
      (Polynomial.ringHom_ext (fun r₀ ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r₀
        change eST1_fwd (eST1_bwd (Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s))) =
          Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)
        rw [show eST1_bwd (Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)) =
          eST1_bwd_C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) from Polynomial.eval₂_C _ _]
        change Polynomial.map (Ideal.Quotient.mk (Ideal.span {ξ₀})) (Polynomial.C s) = _
        exact Polynomial.map_C _)
        (by
          change eST1_fwd (eST1_bwd Polynomial.X) = Polynomial.X
          rw [show eST1_bwd Polynomial.X = mkR1 Polynomial.X from Polynomial.eval₂_X _ _]
          change Polynomial.map (Ideal.Quotient.mk (Ideal.span {ξ₀})) Polynomial.X = Polynomial.X
          exact Polynomial.map_X _))
      (Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext (fun s ↦ by
        change eST1_bwd (Polynomial.map (Ideal.Quotient.mk (Ideal.span {ξ₀})) (Polynomial.C s)) =
          mkR1 (Polynomial.C s)
        rw [Polynomial.map_C]
        exact Polynomial.eval₂_C _ _)
        (by
          change eST1_bwd (Polynomial.map (Ideal.Quotient.mk (Ideal.span {ξ₀})) Polynomial.X) =
            mkR1 Polynomial.X
          rw [Polynomial.map_X]
          exact Polynomial.eval₂_X _ _)))
  let P1 := PrismStage (p := p) ξ_T g_T 1
  let f1 : R1 := mkR1 Fbar
  have heST1_f1 : eST1 f1 = F₀ := rfl
  let c1 : P1 := algebraMap R1 P1 f1
  have hproj1_h : prismLimitProj (p := p) ξ_T g_T 1 h_BT = c1 := by
    change Ideal.Quotient.mk _ (MvPolynomial.map mkR1
      (MvPolynomial.C Fbar + MvPolynomial.C (ξ_T.coeff 0) * MvPolynomial.X 0)) = c1
    have hξ0 : mkR1 (ξ_T.coeff 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
    rw [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, hξ0, map_zero, zero_mul,
      add_zero]
    rfl
  let φ1 := LinearEquiv.ofBijective (prismStageBasisMap (p := p) ξ_T g_T 1)
    (prismStageBasisMap_bijective (p := p) hξ_T_dist hξ_T_reg g_T 1)
  have : Nonempty (InfExp p) := ⟨⟨0, fun _ ↦ (Fact.out : p.Prime).pos⟩⟩
  let _ : Algebra R₀ (P1 ⧸ Ideal.span {c1}) :=
    (((Ideal.Quotient.mk (Ideal.span {c1})).comp (algebraMap R1 P1)).comp
      (eST1.symm.toRingHom.comp Polynomial.C)).toAlgebra
  obtain ⟨hc1_reg, hff_P1c1⟩ :=
    faithfullyFlat_free_quot_monic eST1 φ1 heST1_f1 hF₀_monic (hF₀_deg ▸ hd)
  let B := B_T ⧸ Ideal.span {h_BT}
  let mkB : B_T →+* B := Ideal.Quotient.mk (Ideal.span {h_BT})
  let ι_B : S₀ →+* B := mkB.comp ι_0
  let _ : Algebra S₀ B := ι_B.toAlgebra
  have hker1 : RingHom.ker (prismLimitProj (p := p) ξ_T g_T 1) = Ideal.span {ι_0 ξ₀} := by
    rw [(hBT_props.2 1).2, pow_one, hι_0_ξ₀]
  have hcomm1 : ∀ s : S₀,
      Ideal.Quotient.mk (Ideal.span {c1}) (prismLimitProj (p := p) ξ_T g_T 1 (ι_0 s)) =
        algebraMap R₀ (P1 ⧸ Ideal.span {c1})
          (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) := fun s ↦ by
    have heST1_s : eST1.symm (Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)) =
        mkR1 (Polynomial.C s) := by
      apply eST1.injective
      rw [eST1.apply_symm_apply]
      exact (Polynomial.map_C _).symm
    change Ideal.Quotient.mk (Ideal.span {c1})
      (Ideal.Quotient.mk _ (MvPolynomial.map mkR1 (MvPolynomial.C (Polynomial.C s)))) =
      Ideal.Quotient.mk (Ideal.span {c1})
        (Ideal.Quotient.mk _ (MvPolynomial.C (eST1.symm (Polynomial.C
          (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)))))
    rw [heST1_s, MvPolynomial.map_C]
  obtain ⟨hB_nt, hB_charP, hB_reg, hB_ff1⟩ :=
    monic_prism_quotient_props hR₀_nt ι_0 (prismLimitProj (p := p) ξ_T g_T 1)
      (hBT_props.2 1).1 hker1 hBT_reg h_BT c1 hproj1_h hc1_reg hcomm1 hff_P1c1
  refine ⟨B, inferInstance, hB_nt, hB_charP, inferInstance, mkB.comp ι_BT,
    mkB.comp (mvPolyToPrismLimit (p := p) ξ_T g_T), hB_reg, hB_ff1, rfl, ?_, ?_, ?_⟩
  · intro f
    rfl
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  · intro k
    rw [RingHom.comp_apply, mvPolyToPrismLimit_prismEqModP, map_zero]

/-- **Monic Polynomial Splitting in a `p`-Completely Faithfully Flat Perfectoid Extension**:
for every nontrivial `p`-torsion-free integral perfectoid ring `A` and every monic polynomial
`F : Polynomial A` of degree `≥ 1`, there exists a nontrivial `p`-torsion-free integral
perfectoid `A`-algebra `A'` that is `p`-completely faithfully flat over `A`, has a tilt
homomorphism `PreTilt A p →+* PreTilt A' p`, and contains a root `α : A'` of `F`. -/
theorem exists_perfectoid_root_of_monic {A : Type u} [CommRing A] [Nontrivial A]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hAp : IsSMulRegular A (p : A)) {F : Polynomial A} (hF : F.Monic) (hd : 1 ≤ F.natDegree) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Nontrivial A') (_ : Algebra A A')
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A') (_ : Fact ¬IsUnit (p : A')),
      IsSMulRegular A' (p : A') ∧
      (∃ f_tilt : PreTilt A p →+* PreTilt A' p,
        ∀ x : PreTilt A p, (f_tilt x).untilt = algebraMap A A' x.untilt) ∧
      (∃ α : A', Polynomial.aeval α F = 0) ∧
      (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
        (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A'))) := by
  let S₀ := PreTilt A p
  obtain ⟨ξ, hξ⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := A)
  obtain ⟨_, hξ_dist, eA, _⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  have hξ₀_reg : IsSMulRegular S₀ (ξ.coeff 0) :=
    isSMulRegular_coeff_zero_of_ker_fontaineTheta hAp hξ
  let ξ₀ : S₀ := ξ.coeff 0
  let R₀ := S₀ ⧸ Ideal.span {ξ₀}
  have hR₀_nt : Nontrivial R₀ := by
    have : Nontrivial (ModP A p) := inferInstance
    have hmap : (Ideal.span {ξ}).map (WittVector.constantCoeff : WittVector p S₀ →+* S₀) =
        Ideal.span {ξ₀} := by
      rw [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply]
    let eMod : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* R₀ :=
      (Ideal.span {ξ}).wittVectorQuotientPEquiv.trans (Ideal.quotEquivOfEq hmap)
    let hModA : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* ModP A p :=
      Ideal.quotientEquiv _ _ eA (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    exact (hModA.symm.trans eMod).symm.toEquiv.nontrivial
  have hW_nt : Nontrivial (WittVector p S₀) := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    obtain ⟨x, rfl⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := A) a
    obtain ⟨y, rfl⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := A) b
    exact ⟨⟨x, y, fun hxy ↦ hab (by rw [hxy])⟩⟩
  -- Step 1: Lift `F` to a monic polynomial `Ftilde ∈ W(S₀)[T]` of the exact same degree `d`.
  let d : ℕ := F.natDegree
  have hliftCoeff : ∀ i : ℕ, ∃ w : WittVector p S₀,
      WittVector.fontaineTheta A p w = F.coeff i :=
    fun i ↦ TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (A := A) _
  choose cW hcW using hliftCoeff
  let Ftilde : Polynomial (WittVector p S₀) :=
    (∑ i ∈ Finset.range d, Polynomial.monomial i (cW i)) + Polynomial.monomial d 1
  have hFtilde_coeff_lt : ∀ i < d, Ftilde.coeff i = cW i := fun i hi ↦ by
    have hsum : (∑ j ∈ Finset.range d, Polynomial.monomial j (cW j)).coeff i =
        ∑ j ∈ Finset.range d, (Polynomial.monomial j (cW j)).coeff i :=
      map_sum (Polynomial.lcoeff _ i) _ _
    rw [Polynomial.coeff_add, hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ne_of_lt hi, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
    · intro j _ hji
      simp only [hji.symm, ↓reduceIte]
    · intro hi'; exact (hi' (Finset.mem_range.mpr hi)).elim
  have hFtilde_coeff_eq : Ftilde.coeff d = 1 := by
    have hsum : (∑ j ∈ Finset.range d, Polynomial.monomial j (cW j)).coeff d =
        ∑ j ∈ Finset.range d, (Polynomial.monomial j (cW j)).coeff d :=
      map_sum (Polynomial.lcoeff _ d) _ _
    rw [Polynomial.coeff_add, hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ↓reduceIte]
    rw [Finset.sum_eq_zero, zero_add]
    intro j hj
    have hne : d ≠ j := ne_of_gt (Finset.mem_range.mp hj)
    simp only [hne, ↓reduceIte]
  have hFtilde_coeff_gt : ∀ i, d < i → Ftilde.coeff i = 0 := fun i hi ↦ by
    have hsum : (∑ j ∈ Finset.range d, Polynomial.monomial j (cW j)).coeff i =
        ∑ j ∈ Finset.range d, (Polynomial.monomial j (cW j)).coeff i :=
      map_sum (Polynomial.lcoeff _ i) _ _
    rw [Polynomial.coeff_add, hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ne_of_gt hi, ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : i ≠ j := ne_of_gt ((Finset.mem_range.mp hj).trans hi)
    simp only [hne, ↓reduceIte]
  have hFtilde_deg : Ftilde.natDegree = d := by
    refine le_antisymm ?_ ?_
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ hFtilde_coeff_gt i hi
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hFtilde_coeff_eq]; exact one_ne_zero)
  have hFtilde_monic : Ftilde.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hFtilde_deg, hFtilde_coeff_eq]
  have hFtilde_map : Ftilde.map (WittVector.fontaineTheta A p) = F := by
    ext i
    rw [Polynomial.coeff_map]
    rcases lt_trichotomy i d with hi | rfl | hi
    · rw [hFtilde_coeff_lt i hi, hcW i]
    · rw [hFtilde_coeff_eq, map_one]
      exact hF.leadingCoeff.symm
    · rw [hFtilde_coeff_gt i hi, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hi]
  -- Step 2: Obtain the abstract prismatic base `B` from `monic_prism_base`.
  let S_T := Polynomial S₀
  let ξ_T : WittVector p S_T := WittVector.map Polynomial.C ξ
  let g_T : WittVector p S_T :=
    Polynomial.eval₂ (WittVector.map Polynomial.C) (WittVector.teichmuller p Polynomial.X) Ftilde
  let Fbar : S_T := Ftilde.map (WittVector.constantCoeff (p := p) (R := S₀))
  have hg_T_coeff0 : g_T.coeff 0 = Fbar := by
    change WittVector.constantCoeff (p := p) (R := S_T) g_T = Fbar
    dsimp only [g_T]
    rw [Polynomial.hom_eval₂]
    have h1 : (WittVector.constantCoeff (p := p) (R := S_T)).comp (WittVector.map Polynomial.C) =
        Polynomial.C.comp (WittVector.constantCoeff (p := p) (R := S₀)) :=
      RingHom.ext fun w ↦ WittVector.map_coeff Polynomial.C w 0
    have h2 : WittVector.constantCoeff (p := p) (R := S_T)
        (WittVector.teichmuller p Polynomial.X) = Polynomial.X :=
      WittVector.teichmuller_coeff_zero p Polynomial.X
    rw [h1, h2]
    rfl
  obtain ⟨B, _, hB_nt, hB_charP, _, ι_ST_B, π_B, hB_reg, hB_ff1, hι_ST_C_B, hπ_C, hπ_h,
    hπ_prismEq⟩ :=
    monic_prism_base hξ_dist hξ₀_reg hR₀_nt hFtilde_monic (hFtilde_deg ▸ hd)
  -- Step 3: Upgrade `B` to completed perfection `S` and untilt `A'` via
  -- `exists_perfectoid_of_prismBase`.
  obtain ⟨S, _, hS_nt, hS_charP, hS_perf, toS, A', _, hA'_nt, _, hA'_perf, hA'_notUnit, mkS, τ,
    hA'_reg, hmkS_ξ', hmkS_theta, hτ_untilt, hff_all⟩ :=
    exists_perfectoid_of_prismBase hAp hξ hB_reg hB_ff1
  let ι_S : S₀ →+* S := toS.comp (algebraMap S₀ B)
  let f_tilt : PreTilt A p →+* PreTilt A' p := τ.toRingHom.comp ι_S
  have hf_tilt : ∀ x : PreTilt A p, (f_tilt x).untilt = algebraMap A A' x.untilt := by
    intro x
    change (τ (ι_S x)).untilt = algebraMap A A' x.untilt
    rw [hτ_untilt (ι_S x), ← WittVector.map_teichmuller,
      hmkS_theta (WittVector.teichmuller p x), WittVector.fontaineTheta_teichmuller]
  -- Step 4: Lift the prismatic relation via `deltaLift` to find a root `α ∈ A'` of `F`!
  let _ : DeltaRing p (MvPolynomial ℕ (WittVector p S_T)) := mvPolyDeltaRing (p := p)
  let ι_ST : S_T →+* S := toS.comp ι_ST_B
  have hι_ST_C : ι_ST.comp Polynomial.C = ι_S := by
    rw [RingHom.comp_assoc, hι_ST_C_B]
  have hmap_comp : ∀ w : WittVector p S₀,
      WittVector.map ι_ST (WittVector.map Polynomial.C w) = WittVector.map ι_S w := fun w ↦ by
    ext n
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact DFunLike.congr_fun hι_ST_C (w.coeff n)
  let π_T : MvPolynomial ℕ (WittVector p S_T) →+* S :=
    (toS.comp π_B).comp (MvPolynomial.map (WittVector.constantCoeff (p := p) (R := S_T)))
  let ψ_T : MvPolynomial ℕ (WittVector p S_T) →δ[p] WittVector p S :=
    WittVector.deltaLift p π_T
  let C_delta : WittVector p S_T →δ[p] MvPolynomial ℕ (WittVector p S_T) :=
    ⟨MvPolynomial.C, fun w ↦ (mvPolyDelta_C (p := p) w).symm⟩
  have hψ_C : ψ_T.comp C_delta = WittVector.mapDeltaRingHom p ι_ST := by
    refine (WittVector.eq_deltaLift (p := p) (g := ψ_T.comp C_delta)
        (f := ι_ST.comp (WittVector.constantCoeff (p := p) (R := S_T))) fun w ↦ ?_).trans
      (WittVector.eq_deltaLift (p := p) (g := WittVector.mapDeltaRingHom p ι_ST)
        (f := ι_ST.comp (WittVector.constantCoeff (p := p) (R := S_T))) fun w ↦ ?_).symm
    · change (ψ_T (MvPolynomial.C w)).coeff 0 = ι_ST (w.coeff 0)
      rw [WittVector.coeff_zero_deltaLift]
      simp only [π_T, RingHom.comp_apply, MvPolynomial.map_C,
        WittVector.constantCoeff_apply, hπ_C]
      rfl
    · exact WittVector.map_coeff ι_ST w 0
  let zW : WittVector p S := ψ_T (MvPolynomial.C g_T + MvPolynomial.C ξ_T * MvPolynomial.X 0)
  have hzW_zero : zW = 0 := by
    refine wittVector_eq_zero_of_iterate_delta_coeff_zero (p := p) fun k ↦ ?_
    cases k with
    | zero =>
      rw [Function.iterate_zero_apply, WittVector.coeff_zero_deltaLift]
      simp only [π_T, RingHom.comp_apply, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
        WittVector.constantCoeff_apply, hg_T_coeff0]
      rw [← map_mul toS, ← map_add toS, ← map_mul π_B, ← map_add π_B, hπ_h, map_zero]
    | succ k =>
      have hcomm : (DeltaRing.delta p)^[k + 1] zW =
          ψ_T ((DeltaRing.delta p)^[k] (prismEq (p := p) ξ_T g_T 0)) := by
        rw [Function.iterate_succ_apply, ← ψ_T.map_delta]
        have hstep : ∀ n : ℕ, (DeltaRing.delta p)^[n] (ψ_T (prismEq (p := p) ξ_T g_T 0)) =
            ψ_T ((DeltaRing.delta p)^[n] (prismEq (p := p) ξ_T g_T 0)) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ψ_T.map_delta]
        exact hstep k
      rw [hcomm, ← prismEq_eq_iterate_delta (p := p) ξ_T g_T k, WittVector.coeff_zero_deltaLift]
      change toS (π_B (prismEqModP (p := p) ξ_T g_T k)) = 0
      rw [hπ_prismEq k, map_zero]
  have hzW_expand :
      zW = WittVector.map ι_ST g_T + WittVector.map ι_S ξ * ψ_T (MvPolynomial.X 0) := by
    change ψ_T (C_delta g_T + C_delta ξ_T * MvPolynomial.X 0) = _
    rw [map_add, map_mul]
    have hg_eq : ψ_T (C_delta g_T) = WittVector.map ι_ST g_T := DFunLike.congr_fun hψ_C g_T
    have hξ_eq : ψ_T (C_delta ξ_T) = WittVector.map ι_S ξ := by
      change (ψ_T.comp C_delta) ξ_T = WittVector.map ι_S ξ
      rw [hψ_C]
      exact hmap_comp ξ
    rw [hg_eq, hξ_eq]
  let α : A' := mkS (WittVector.teichmuller p (ι_ST Polynomial.X))
  have hα_root : Polynomial.aeval α F = 0 := by
    have h0 : mkS (WittVector.map ι_ST g_T) = 0 := by
      have hz := congrArg mkS hzW_zero
      rw [hzW_expand, map_add, map_mul, hmkS_ξ', zero_mul, add_zero, map_zero] at hz
      exact hz
    have heval : mkS (WittVector.map ι_ST g_T) = Polynomial.aeval α F := by
      change (mkS.comp (WittVector.map ι_ST))
        (Polynomial.eval₂ (WittVector.map Polynomial.C)
          (WittVector.teichmuller p Polynomial.X) Ftilde) = _
      rw [Polynomial.hom_eval₂]
      have hC : (mkS.comp (WittVector.map ι_ST)).comp (WittVector.map Polynomial.C) =
          (algebraMap A A').comp (WittVector.fontaineTheta A p) := RingHom.ext fun w ↦ by
        simp only [RingHom.comp_apply]
        rw [hmap_comp w, hmkS_theta w]
      have hX : (mkS.comp (WittVector.map ι_ST)) (WittVector.teichmuller p Polynomial.X) = α := by
        simp only [RingHom.comp_apply, WittVector.map_teichmuller]
        rfl
      rw [hC, hX, ← Polynomial.eval₂_map, hFtilde_map]
      rfl
    rw [← heval, h0]
  exact ⟨A', inferInstance, hA'_nt, inferInstance, hA'_perf, hA'_notUnit, hA'_reg,
    ⟨f_tilt, hf_tilt⟩, ⟨α, hα_root⟩, hff_all⟩

end MonicSplitting

/-! ### Perfectoid `p`-th Root Divisibility and Integral-Closure Denominator Bounds -/

section PerfectoidIntegralClosure

variable {p : ℕ} [Fact p.Prime]

/-- In a nontrivial `p`-torsion-free integral perfectoid ring `B` with `ξ` generating `ker θ_B`
and `ϖ_k := ((frobeniusEquiv (PreTilt B p) p).symm^[k] (ξ.coeff 0)).untilt` (`k ≥ 1`),
`ϖ_k ^ (p * r) ∣ y ^ p` implies `ϖ_k ^ r ∣ y`. -/
lemma pow_p_dvd_imp_dvd_of_perfectoid {B : Type u} [CommRing B]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B] [Fact ¬IsUnit (p : B)]
    (hBp : IsSMulRegular B (p : B)) {ξ : WittVector p (PreTilt B p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B p) = Ideal.span {ξ})
    {k : ℕ} (hk : 1 ≤ k) {y : B} {r : ℕ} :
    let ϖ : B := ((_root_.frobeniusEquiv (PreTilt B p) p).symm^[k] (ξ.coeff 0)).untilt
    ϖ ^ (p * r) ∣ y ^ p → ϖ ^ r ∣ y := by
  intro ϖ
  let S := PreTilt B p
  let t : S := (_root_.frobeniusEquiv S p).symm^[k] (ξ.coeff 0)
  have ht_pow : t ^ (p ^ k) = ξ.coeff 0 := by
    have hgen : ∀ (n : ℕ) (s : S), ((_root_.frobeniusEquiv S p).symm^[n] s) ^ (p ^ n) = s := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
    exact hgen k (ξ.coeff 0)
  obtain ⟨_, hξ_dist, eB, heB_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta B p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hϖ_pow : ϖ ^ (p ^ k) = -(WittVector.fontaineTheta B p (u : WittVector p S)) * (p : B) := by
    have h1 : ϖ ^ (p ^ k) = (ξ.coeff 0).untilt := by
      rw [← map_pow, ht_pow]
    have h2 := congrArg (WittVector.fontaineTheta B p) hu
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
    rw [h1]
    linear_combination -h2
  have huB : IsUnit (-(WittVector.fontaineTheta B p (u : WittVector p S))) :=
    (u.isUnit.map (WittVector.fontaineTheta B p)).neg
  obtain ⟨uB, huB_eq⟩ := huB
  have hp_eq : (p : B) = (uB⁻¹ : Bˣ) * ϖ ^ (p ^ k) := by
    rw [hϖ_pow, ← huB_eq, ← mul_assoc, Units.inv_mul, one_mul]
  have hϖ_dvd_p : ϖ ∣ (p : B) := by
    rw [hp_eq]
    have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
    exact dvd_mul_of_dvd_right (dvd_pow_self ϖ (Nat.ne_of_gt hpos)) _
  have hϖ_reg : IsSMulRegular B ϖ := by
    intro a b hab
    have hpow : ϖ ^ (p ^ k) * (a - b) = 0 := by
      have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
      rw [show ϖ ^ (p ^ k) = ϖ ^ (p ^ k - 1) * ϖ by rw [← pow_succ, Nat.sub_add_cancel hpos],
        mul_assoc, mul_sub]
      have h0 : ϖ * a - ϖ * b = 0 := sub_eq_zero.mpr (by simpa only [smul_eq_mul] using hab)
      rw [h0, mul_zero]
    rw [hϖ_pow, ← huB_eq, mul_assoc] at hpow
    have hp0 : (p : B) * (a - b) = 0 := uB.isUnit.mul_right_eq_zero.mp hpow
    exact sub_eq_zero.mp (hBp (by simpa only [smul_eq_mul, mul_zero] using hp0))
  -- Base step `r = 1`: `ϖ ^ p ∣ y ^ p → ϖ ∣ y`.
  have hstep1 : ∀ z : B, ϖ ^ p ∣ z ^ p → ϖ ∣ z := by
    intro z hz
    obtain ⟨w, hw⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := B) z
    let s : S := w.coeff 0
    -- Map `z` into `B ⧸ (p) ≃+* S ⧸ (ξ.coeff 0)`
    have hmap_ξ : (Ideal.span {ξ}).map (WittVector.constantCoeff : WittVector p S →+* S) =
        Ideal.span {ξ.coeff 0} := by
      rw [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply]
    let eMod : (B ⧸ Ideal.span {(p : B)}) ≃+* (S ⧸ Ideal.span {ξ.coeff 0}) :=
      (Ideal.quotientEquiv _ _ eB.symm (by
        rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans
        ((Ideal.span {ξ}).wittVectorQuotientPEquiv.trans (Ideal.quotEquivOfEq hmap_ξ))
    have heMod_theta : ∀ v : WittVector p S,
        eMod (Ideal.Quotient.mk (Ideal.span {(p : B)}) (WittVector.fontaineTheta B p v)) =
          Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) (v.coeff 0) := fun v ↦ by
      have hv : eB.symm (WittVector.fontaineTheta B p v) =
          Ideal.Quotient.mk (Ideal.span {ξ}) v := by
        rw [← heB_mk v, RingEquiv.symm_apply_apply]
      change Ideal.quotEquivOfEq hmap_ξ ((Ideal.span {ξ}).wittVectorQuotientPEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p S ⧸ Ideal.span {ξ})})
          (eB.symm (WittVector.fontaineTheta B p v)))) = _
      rw [hv, (Ideal.span {ξ}).wittVectorQuotientPEquiv_mk_mk]
      rfl
    have heMod_untilt : ∀ a : S,
        eMod (Ideal.Quotient.mk (Ideal.span {(p : B)}) a.untilt) =
          Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) a := fun a ↦ by
      rw [← WittVector.fontaineTheta_teichmuller, heMod_theta, WittVector.teichmuller_coeff_zero]
    obtain ⟨q, hq⟩ := hz
    obtain ⟨wq, hwq⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := B) q
    have hmod_eq : Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) (s ^ p) =
        Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) (t ^ p * wq.coeff 0) := by
      have h1 := congrArg (fun b : B ↦ eMod (Ideal.Quotient.mk (Ideal.span {(p : B)}) b)) hq
      rw [map_pow, map_mul, map_pow, map_pow, map_mul, map_pow, ← hw, ← hwq, heMod_theta w,
        heMod_untilt t, heMod_theta wq] at h1
      simpa only [map_pow, map_mul] using h1
    have hsub_mem : s ^ p - t ^ p * wq.coeff 0 ∈ Ideal.span {ξ.coeff 0} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hmod_eq, sub_self])
    obtain ⟨d, hd_eq⟩ := Ideal.mem_span_singleton.mp hsub_mem
    have hpk_ge : p ≤ p ^ k := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk
    have hsp : s ^ p = t ^ p * (wq.coeff 0 + t ^ (p ^ k - p) * d) := by
      have htpk : ξ.coeff 0 = t ^ p * t ^ (p ^ k - p) := by
        rw [← ht_pow, ← pow_add, Nat.add_sub_cancel' hpk_ge]
      rw [htpk] at hd_eq
      linear_combination hd_eq
    obtain ⟨e, he⟩ := surjective_frobenius S p (wq.coeff 0 + t ^ (p ^ k - p) * d)
    have hse : s = t * e := by
      apply injective_frobenius S p
      rw [frobenius_def, frobenius_def, mul_pow, hsp]
      change t ^ p * (wq.coeff 0 + t ^ (p ^ k - p) * d) = t ^ p * (frobenius S p e)
      rw [he]
    have hmod_z : Ideal.Quotient.mk (Ideal.span {(p : B)}) z =
        Ideal.Quotient.mk (Ideal.span {(p : B)}) (ϖ * e.untilt) := by
      apply eMod.injective
      rw [← hw, heMod_theta w, map_mul, map_mul, heMod_untilt t, heMod_untilt e,
        ← map_mul, ← hse]
    have hz_sub : z - ϖ * e.untilt ∈ Ideal.span {(p : B)} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hmod_z, sub_self])
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hz_sub
    have hz_eq : z = ϖ * e.untilt + (p : B) * c := by linear_combination hc
    rw [hz_eq]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hϖ_dvd_p _)
  -- Induct on `r`.
  induction r generalizing y with
  | zero =>
    intro _
    rw [pow_zero]
    exact one_dvd y
  | succ r ih =>
    intro hdiv
    have hdiv1 : ϖ ^ p ∣ y ^ p :=
      dvd_trans (pow_dvd_pow ϖ (Nat.le_mul_of_pos_right p (Nat.succ_pos r))) hdiv
    obtain ⟨y', rfl⟩ := hstep1 y hdiv1
    have hdiv' : ϖ ^ (p * r) ∣ y' ^ p := by
      obtain ⟨c, hc⟩ := hdiv
      refine ⟨c, ?_⟩
      apply hϖ_reg.pow p
      change ϖ ^ p * y' ^ p = ϖ ^ p * (ϖ ^ (p * r) * c)
      rw [← mul_pow, hc, ← mul_assoc, ← pow_add, show p + p * r = p * (r + 1) by ring]
    obtain ⟨y'', hy''⟩ := ih hdiv'
    exact ⟨y'', by rw [hy'', pow_succ', mul_assoc]⟩

/-- Iterated `p`-th root divisibility: `ϖ_k ^ (p ^ n * r) ∣ y ^ (p ^ n) → ϖ_k ^ r ∣ y`. -/
lemma pow_p_pow_dvd_imp_dvd_of_perfectoid {B : Type u} [CommRing B]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B] [Fact ¬IsUnit (p : B)]
    (hBp : IsSMulRegular B (p : B)) {ξ : WittVector p (PreTilt B p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B p) = Ideal.span {ξ})
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {y : B} {r : ℕ} :
    let ϖ : B := ((_root_.frobeniusEquiv (PreTilt B p) p).symm^[k] (ξ.coeff 0)).untilt
    ϖ ^ (p ^ n * r) ∣ y ^ (p ^ n) → ϖ ^ r ∣ y := by
  intro ϖ
  induction n generalizing r y with
  | zero =>
    intro h
    simpa only [pow_zero, one_mul, pow_one] using h
  | succ n ih =>
    intro h
    have h1 : ϖ ^ (p ^ n * (p * r)) ∣ (y ^ p) ^ (p ^ n) := by
      rw [← pow_mul, mul_comm p (p ^ n), ← pow_succ, ← mul_assoc, ← pow_succ]
      exact h
    exact pow_p_dvd_imp_dvd_of_perfectoid hBp hξ hk (ih h1)

/-- **Perfectoid Integral-Closure Denominator Bound**: in a nontrivial `p`-torsion-free integral
perfectoid ring `B` with `ξ` generating `ker θ_B` and `ϖ_k := (frob^{-k}(ξ₀)).untilt`
(`k ≥ 1`), every `z ∈ Localization.Away (p : B)` integral over `B` satisfies
`ϖ_k * z ∈ range (algebraMap B _)`. -/
theorem untilt_mul_mem_of_isIntegral_away_p {B : Type u} [CommRing B] [Nontrivial B]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B] [Fact ¬IsUnit (p : B)]
    (hBp : IsSMulRegular B (p : B)) {ξ : WittVector p (PreTilt B p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B p) = Ideal.span {ξ})
    {k : ℕ} (hk : 1 ≤ k) {z : Localization.Away (p : B)} (hz : IsIntegral B z) :
    let ϖ : B := ((_root_.frobeniusEquiv (PreTilt B p) p).symm^[k] (ξ.coeff 0)).untilt
    ∃ b : B, algebraMap B (Localization.Away (p : B)) b =
      algebraMap B (Localization.Away (p : B)) ϖ * z := by
  intro ϖ
  let L := Localization.Away (p : B)
  let S := PreTilt B p
  let t : S := (_root_.frobeniusEquiv S p).symm^[k] (ξ.coeff 0)
  have ht_pow : t ^ (p ^ k) = ξ.coeff 0 := by
    have hgen : ∀ (n : ℕ) (s : S), ((_root_.frobeniusEquiv S p).symm^[n] s) ^ (p ^ n) = s := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
    exact hgen k (ξ.coeff 0)
  have hξ_dist : ξ.IsDistinguished :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta B p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hϖ_pow : ϖ ^ (p ^ k) = -(WittVector.fontaineTheta B p (u : WittVector p S)) * (p : B) := by
    have h1 : ϖ ^ (p ^ k) = (ξ.coeff 0).untilt := by rw [← map_pow, ht_pow]
    have h2 := congrArg (WittVector.fontaineTheta B p) hu
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
    rw [h1]; linear_combination -h2
  have huB : IsUnit (-(WittVector.fontaineTheta B p (u : WittVector p S))) :=
    (u.isUnit.map (WittVector.fontaineTheta B p)).neg
  obtain ⟨uB, huB_eq⟩ := huB
  have hsub_nzd : Submonoid.powers (p : B) ≤ B⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_left.mpr fun a ha ↦
      hBp.pow n (by simpa only [smul_eq_mul, mul_zero] using ha)
  have hinj : Function.Injective (algebraMap B L) :=
    IsLocalization.injective L hsub_nzd
  have hϖ_unit_L : IsUnit (algebraMap B L ϖ) := by
    have hp_unit : IsUnit (algebraMap B L (p : B)) :=
      IsLocalization.Away.algebraMap_isUnit (p : B)
    have hpow_unit : IsUnit (algebraMap B L ϖ ^ (p ^ k)) := by
      rw [← map_pow, hϖ_pow, ← huB_eq, map_mul]
      exact (uB.isUnit.map (algebraMap B L)).mul hp_unit
    exact isUnit_of_dvd_unit
      (dvd_pow_self _ (Nat.ne_of_gt (Nat.one_le_pow k p (Fact.out : p.Prime).pos)))
      hpow_unit
  -- Step 1: Clear denominators for `z`: `ϖ ^ m * z ∈ range (algebraMap B L)`.
  obtain ⟨⟨c₀, ⟨_, N, rfl⟩⟩, hsurj⟩ :=
    IsLocalization.surj (Submonoid.powers (p : B)) z
  have hz_denom : ∃ c : B, algebraMap B L c = algebraMap B L (ϖ ^ (N * p ^ k)) * z := by
    refine ⟨(uB : B) ^ N * c₀, ?_⟩
    rw [mul_comm N (p ^ k), pow_mul, hϖ_pow, ← huB_eq, mul_pow, map_mul, map_mul, map_pow,
      mul_assoc, mul_comm _ z, hsurj]
  obtain ⟨c₁, hc₁⟩ := hz_denom
  let m : ℕ := N * p ^ k
  -- Step 2: Using integrality of `z`, find a uniform exponent `s ≥ 1` clearing all `z ^ j`.
  obtain ⟨P, hP_monic, hP_eval⟩ := hz
  let d : ℕ := P.natDegree
  have hspan : ∀ j : ℕ, ∃ r : Fin d → B,
      z ^ j = ∑ i : Fin d, algebraMap B L (r i) * z ^ (i : ℕ) := by
    cases hd_eq : d with
    | zero =>
      exfalso
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hd_eq
      rw [hP1, Polynomial.eval₂_one] at hP_eval
      exact one_ne_zero (hinj (by rw [map_one, map_zero, hP_eval]))
    | succ d' =>
      have hzd : z ^ (d' + 1) =
          ∑ i : Fin (d' + 1), algebraMap B L (-P.coeff i) * z ^ (i : ℕ) := by
        have hdeg : P.natDegree = d' + 1 := hd_eq
        have heval : Polynomial.eval₂ (algebraMap B L) z P =
            (∑ i : Fin (d' + 1), algebraMap B L (P.coeff i) * z ^ (i : ℕ)) + z ^ (d' + 1) := by
          rw [Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg,
            hP_monic.coeff_natDegree, map_one, one_mul, hdeg, ← Fin.sum_univ_eq_sum_range]
        rw [hP_eval] at heval
        have : z ^ (d' + 1) =
            -(∑ i : Fin (d' + 1), algebraMap B L (P.coeff i) * z ^ (i : ℕ)) :=
          eq_neg_of_add_eq_zero_right heval.symm
        rw [this, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_neg, neg_mul]
      intro j
      induction j with
      | zero =>
        refine ⟨fun i ↦ if i.val = 0 then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single (0 : Fin (d' + 1))]
        · simp
        · intro i _ hi
          have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [hi0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ j ih =>
        obtain ⟨r, hr⟩ := ih
        let r' : Fin (d' + 1) → B := fun i ↦
          (if h : 0 < i.val then r ⟨i.val - 1, by omega⟩ else 0) +
            r (Fin.last d') * (-P.coeff i.val)
        refine ⟨r', ?_⟩
        rw [pow_succ, hr, Finset.sum_mul]
        have hsplit : (∑ i : Fin (d' + 1), algebraMap B L (r i) * z ^ (i : ℕ) * z) =
            (∑ i : Fin (d' + 1), if h : 0 < i.val then
              algebraMap B L (r ⟨i.val - 1, by omega⟩) * z ^ (i : ℕ) else 0) +
            algebraMap B L (r (Fin.last d')) * z ^ (d' + 1) := by
          have hrew : ∀ i : Fin (d' + 1), algebraMap B L (r i) * z ^ (i : ℕ) * z =
              algebraMap B L (r i) * z ^ (i.val + 1) := fun i ↦ by rw [mul_assoc, ← pow_succ]
          simp_rw [hrew]
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
            Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.val_last, Fin.val_castSucc]
          exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ rfl)
        rw [hsplit, hzd, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [r', map_add, map_mul, add_mul, mul_assoc]
        split_ifs <;> simp
  let s : ℕ := max 1 (d * m)
  have hs_pos : 1 ≤ s := le_max_left 1 (d * m)
  have hpow_clear : ∀ j : ℕ, ∃ c : B, algebraMap B L c = algebraMap B L (ϖ ^ s) * z ^ j := by
    intro j
    obtain ⟨r, hr⟩ := hspan j
    have hi_clear : ∀ i : Fin d, ∃ ci : B,
        algebraMap B L ci = algebraMap B L (ϖ ^ s) * z ^ (i : ℕ) := by
      intro i
      have hle : i.val * m ≤ s :=
        le_trans (Nat.mul_le_mul_right m (le_of_lt i.isLt)) (le_max_right _ _)
      refine ⟨ϖ ^ (s - i.val * m) * c₁ ^ i.val, ?_⟩
      rw [map_mul, map_pow, map_pow, hc₁, mul_pow, map_pow, ← pow_mul, ← mul_assoc,
        ← pow_add, mul_comm m i.val, Nat.sub_add_cancel hle, ← map_pow]
    choose ci hci using hi_clear
    refine ⟨∑ i : Fin d, r i * ci i, ?_⟩
    rw [hr, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hci i]
    ring
  -- Step 3: One-shot `p ^ s`-th power + iterated `p`-th root divisibility!
  obtain ⟨b, hb⟩ := hpow_clear 1
  rw [pow_one] at hb
  obtain ⟨c, hc⟩ := hpow_clear (p ^ s)
  have hps_ge : s ≤ p ^ s := by
    calc s ≤ 2 ^ s := le_of_lt Nat.lt_two_pow_self
      _ ≤ p ^ s := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le s
  have hmul_eq : b ^ (p ^ s) = ϖ ^ (s * p ^ s - s) * c := by
    apply hinj
    rw [map_pow, hb, mul_pow, map_mul, hc, ← map_pow, ← pow_mul, ← mul_assoc,
      ← map_mul, ← pow_add]
    congr 2
    have hs1 : s ≤ s * p ^ s := Nat.le_mul_of_pos_right s (Nat.pow_pos (Fact.out : p.Prime).pos)
    rw [Nat.sub_add_cancel hs1]
  have hdiv_pow : ϖ ^ (p ^ s * (s - 1)) ∣ b ^ (p ^ s) := by
    rw [hmul_eq]
    refine dvd_mul_of_dvd_left (pow_dvd_pow ϖ ?_) c
    have : p ^ s * (s - 1) = s * p ^ s - p ^ s := by
      rw [mul_comm, Nat.mul_sub_right_distrib, one_mul]
    omega
  obtain ⟨b', hb'⟩ := pow_p_pow_dvd_imp_dvd_of_perfectoid hBp hξ hk s hdiv_pow
  refine ⟨b', ?_⟩
  have hunit_pow : IsUnit (algebraMap B L (ϖ ^ (s - 1))) := by
    rw [map_pow]; exact hϖ_unit_L.pow (s - 1)
  apply hunit_pow.mul_left_cancel
  rw [← map_mul, ← hb', hb, ← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hs_pos]

end PerfectoidIntegralClosure

end DirectSummand
