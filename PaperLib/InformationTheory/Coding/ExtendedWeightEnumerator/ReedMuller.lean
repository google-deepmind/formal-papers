module

public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.Basic
public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.ReedMullerParam

import Mathlib.Algebra.Polynomial.Roots

/-!
# First-Order Reed--Muller Extension Weights and Jurrius's Extended Weight Enumerator

This module combines the extended weight enumerator machinery of
`PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.Basic` with the affine-linear
parameterization and rank-enumeration results of
`PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.ReedMullerParam` to establish closed
formulas for all extension weight distributions and the full three-variable extended weight
enumerator of the first-order generalized $q$-ary Reed--Muller code $\mathcal{R}_q(1, m)$
(`TauCeti.reedMullerCode F 1 m`):

1. **Extension weight distribution and extension-code weight enumerator**:
   - `InformationTheory.ReedMuller.extensionWeightDistribution_reedMullerCode_one_sub`,
     `InformationTheory.ReedMuller.extensionWeightDistribution_reedMullerCode_one_full`,
     `InformationTheory.ReedMuller.extensionWeightDistribution_reedMullerCode_one_eq_zero`, and
     `InformationTheory.ReedMuller.weightEnumerator_extensionCode_reedMullerCode_one`: closed
     formulas in Gaussian $q$-binomial coefficients (`qBinom`) for all extension-code weight
     distributions $A_w^{(r)}(\mathcal{R}_q(1, m))$ ($r \in \mathbb{N}$) and homogeneous weight
     enumerators $W_{\mathcal{R}_q(1, m) \otimes_F E}(X, Y)$.
2. **Jurrius's extended weight enumerator**:
   - `InformationTheory.ReedMuller.extendedWeightEnumerator_reedMullerCode_one`: Jurrius's closed
     formula for $W_{\mathcal{R}_q(1, m)}(X, Y, U) \in \mathbb{Z}[X, Y, U]$.
3. **Concrete witnesses on $\mathcal{R}_2(1, 2)$**:
   - Explicit minimum distance, Ravagnani support-duality witness, quadratic extension weight
     distribution over $\mathbb{F}_4$, and expanded polynomial form of
     $W_{\mathcal{R}_2(1, 2)}(X, Y, U)$.

## Main declarations

* `InformationTheory.ReedMuller.extensionWeightDistribution_reedMullerCode_one_sub`,
  `InformationTheory.ReedMuller.extensionWeightDistribution_reedMullerCode_one_full`,
  `InformationTheory.ReedMuller.extensionWeightDistribution_reedMullerCode_one_eq_zero`,
  `InformationTheory.ReedMuller.weightEnumerator_extensionCode_reedMullerCode_one`,
  `InformationTheory.ReedMuller.extendedWeightEnumerator_reedMullerCode_one`.
* `InformationTheory.ReedMuller.hammingMinDist_reedMullerCode_zmod_two_one_two`,
  `InformationTheory.ReedMuller.support_duality_witness_reedMullerCode_zmod_two_one_two`,
  `InformationTheory.ReedMuller.extensionWeightDistribution_reedMullerCode_zmod_two_one_two_quad`,
  `InformationTheory.ReedMuller.extendedWeightEnumerator_reedMullerCode_zmod_two_one_two`.

## Verification status

All declarations in this module are proved without `sorry` under standard Lean axioms.

## References

* Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi, *The DNA Coverage Depth Problem: Duality,
  Weight Distributions, and Applications*, arXiv:2603.06489 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace InformationTheory.ReedMuller

open Finset MvPolynomial Submodule TauCeti TauCeti.LinearCode InformationTheory
open scoped BigOperators

/-! ### 1. Extension weight distribution and Jurrius's extended weight enumerator -/

section JurriusExtendedWeightEnumerator

private lemma rmWeight_strictMono {q m : ℕ} (hq : 2 ≤ q) :
    StrictMonoOn (fun t : ℕ ↦ q ^ m - q ^ (m - t)) (Set.Iic m) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [Set.mem_Iic] at ht₁ ht₂
  have hpow_lt : q ^ (m - t₂) < q ^ (m - t₁) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow_le : q ^ (m - t₁) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m t₁)
  dsimp only
  omega

private lemma rmWeight_lt_pow {q m t : ℕ} (hq : 1 ≤ q) :
    q ^ m - q ^ (m - t) < q ^ m := by
  have hpos : 0 < q ^ (m - t) := Nat.pow_pos hq
  have hpow : 0 < q ^ m := Nat.pow_pos hq
  omega

/-- Closed formula for the sub-maximal extension weights $w = q^m - q^{m - t}$ ($0 \le t \le m$)
of `reedMullerCode F 1 m` across all extension degrees `r : ℕ`. -/
theorem extensionWeightDistribution_reedMullerCode_one_sub {F : Type*} [Field F] [Fintype F]
    {m t : ℕ} (ht : t ≤ m) (r : ℕ) :
    ((reedMullerCode F 1 m).extensionWeightDistribution r
        (Fintype.card F ^ m - Fintype.card F ^ (m - t)) : ℤ) =
      (∏ j ∈ Finset.range t, ((Fintype.card F : ℤ) ^ r - (Fintype.card F : ℤ) ^ j)) *
        (Fintype.card F : ℤ) ^ t * qBinom (Fintype.card F : ℤ) m t := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rcases eq_or_ne r 0 with rfl | hr
  · rw [extensionWeightDistribution_zero]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have hw_ne : q ^ m - q ^ (m - t) ≠ 0 := by
        have hlt : q ^ (m - t) < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_ne, Nat.cast_zero]
      symm
      have hprod0 : (∏ j ∈ Finset.range t, ((q : ℤ) ^ 0 - (q : ℤ) ^ j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero ht0)) (by simp)
      rw [hprod0, zero_mul, zero_mul]
  · classical
    let _ : NeZero r := ⟨hr⟩
    let E := FiniteField.Extension F (ringChar F) r
    let _ : Fintype E := Fintype.ofFinite E
    have hdimE : Module.finrank F E = r := FiniteField.finrank_extension F (ringChar F) r
    rw [extensionWeightDistribution_of_ne_zero _ r _, Set.weightDistribution_def]
    simp_rw [fieldExtensionCode_def, SetLike.mem_coe]
    let θ := reedMullerCodeOneExtensionEquiv (F := F) E m
    let w_t := q ^ m - q ^ (m - t)
    have hiff : ∀ p : E × ((Fin m → F) →ₗ[F] E),
        hammingNorm (θ p).val = w_t ↔
          Module.finrank F (LinearMap.range p.2) = t ∧ p.1 ∈ LinearMap.range p.2 := by
      rintro ⟨b₀, L⟩
      have hθ : (θ (b₀, L)).val = fun v ↦ b₀ + L v :=
        funext (coe_reedMullerCodeOneExtensionEquiv_apply E m (b₀, L))
      rw [hθ, hammingNorm_affineLinear (F := F) (E := E)]
      have hs_le : Module.finrank F (LinearMap.range L) ≤ m := by
        have hrn := L.finrank_range_add_finrank_ker; rw [Module.finrank_fin_fun] at hrn; omega
      split_ifs with hb₀
      · refine ⟨fun heq ↦ ⟨?_, hb₀⟩, fun ⟨hs, _⟩ ↦ by rw [hs]⟩
        exact (rmWeight_strictMono hq).injOn hs_le ht heq
      · exact ⟨fun heq ↦ absurd heq (ne_of_gt (rmWeight_lt_pow Fintype.card_pos)),
          fun ⟨_, hb₀'⟩ ↦ absurd hb₀' hb₀⟩
    have _ : Finite ((Fin m → F) →ₗ[F] E) := Finite.of_injective _ DFunLike.coe_injective
    let _ : Fintype ((Fin m → F) →ₗ[F] E) := Fintype.ofFinite _
    let LSet := {L : (Fin m → F) →ₗ[F] E // Module.finrank F (LinearMap.range L) = t}
    let eCount : (Σ L : LSet, LinearMap.range L.val) ≃
        {x : (Fin m → F) → E // x ∈ (reedMullerCode F 1 m).extensionCode E ∧
          hammingNorm x = w_t} :=
      { toFun := fun ⟨L, b₀⟩ ↦ ⟨(θ (b₀.val, L.val)).val, (θ (b₀.val, L.val)).property,
          (hiff (b₀.val, L.val)).mpr ⟨L.property, b₀.property⟩⟩
        invFun := fun x ↦
          let p := θ.symm ⟨x.val, x.property.1⟩
          have hp := (hiff p).mp (by rw [θ.apply_symm_apply]; exact x.property.2)
          ⟨⟨p.2, hp.1⟩, ⟨p.1, hp.2⟩⟩
        left_inv := fun ⟨L, b₀⟩ ↦ by
          dsimp only
          have hp : θ.symm ⟨(θ (b₀.val, L.val)).val, (θ (b₀.val, L.val)).property⟩ =
              (b₀.val, L.val) :=
            θ.symm_apply_apply (b₀.val, L.val)
          refine Sigma.ext (Subtype.ext (congrArg Prod.snd hp)) ?_
          rw [Subtype.heq_iff_coe_eq (fun x ↦ by dsimp only; rw [congrArg Prod.snd hp])]
          dsimp only
          exact congrArg Prod.fst hp
        right_inv := fun x ↦ by
          ext v
          exact congrFun (congrArg Subtype.val (θ.apply_symm_apply ⟨x.val, x.property.1⟩)) v }
    have hcard_eq :
        Nat.card {x : (Fin m → F) → E // x ∈ (reedMullerCode F 1 m).extensionCode E ∧
          hammingNorm x = w_t} = Fintype.card (Σ L : LSet, LinearMap.range L.val) := by
      rw [← Nat.card_congr eCount, Nat.card_eq_fintype_card]
    rw [show Nat.card {x : (Fin m → F) → E // x ∈ (reedMullerCode F 1 m).extensionCode E ∧
        hammingNorm x = Fintype.card F ^ m - Fintype.card F ^ (m - t)} =
      Fintype.card (Σ L : LSet, LinearMap.range L.val) from hcard_eq, Fintype.card_sigma]
    have hrange_card : ∀ L : LSet, Fintype.card (LinearMap.range L.val) = q ^ t := fun L ↦ by
      rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.range L.val), L.property]
    simp_rw [hrange_card, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_eq_nat_card (α := LSet)]
    rw [Nat.cast_mul, Nat.cast_pow, int_natCard_linearMap_finrank_range_eq ht, hdimE]
    ring

/-- Closed formula for the maximal extension weight $w = q^m$ of `reedMullerCode F 1 m` across all
extension degrees `r : ℕ`. -/
theorem extensionWeightDistribution_reedMullerCode_one_full {F : Type*} [Field F] [Fintype F]
    (m r : ℕ) :
    ((reedMullerCode F 1 m).extensionWeightDistribution r (Fintype.card F ^ m) : ℤ) =
      ∑ t ∈ Finset.Icc 1 (m + 1),
        (∏ j ∈ Finset.range t, ((Fintype.card F : ℤ) ^ r - (Fintype.card F : ℤ) ^ j)) *
          qBinom (Fintype.card F : ℤ) m (t - 1) := by
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  rcases eq_or_ne r 0 with rfl | hr
  · rw [extensionWeightDistribution_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.pow_pos hq_pos).ne', Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hprod0 : (∏ j ∈ Finset.range t, ((q : ℤ) ^ 0 - (q : ℤ) ^ j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Finset.mem_Icc.mp ht).1) (by simp)
    rw [hprod0, zero_mul]
  · classical
    let _ : NeZero r := ⟨hr⟩
    let E := FiniteField.Extension F (ringChar F) r
    let _ : Fintype E := Fintype.ofFinite E
    have hdimE : Module.finrank F E = r := FiniteField.finrank_extension F (ringChar F) r
    have hcardE : Fintype.card E = q ^ r := by
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
    rw [extensionWeightDistribution_of_ne_zero _ r _, Set.weightDistribution_def]
    simp_rw [fieldExtensionCode_def, SetLike.mem_coe]
    let θ := reedMullerCodeOneExtensionEquiv (F := F) E m
    have hiff : ∀ p : E × ((Fin m → F) →ₗ[F] E),
        hammingNorm (θ p).val = q ^ m ↔ p.1 ∉ LinearMap.range p.2 := by
      rintro ⟨b₀, L⟩
      have hθ : (θ (b₀, L)).val = fun v ↦ b₀ + L v :=
        funext (coe_reedMullerCodeOneExtensionEquiv_apply E m (b₀, L))
      rw [hθ, hammingNorm_affineLinear (F := F) (E := E)]
      split_ifs with hb₀
      · exact ⟨fun h ↦ absurd h (ne_of_lt (rmWeight_lt_pow hq_pos)), fun h ↦ absurd hb₀ h⟩
      · exact ⟨fun _ ↦ hb₀, fun _ ↦ rfl⟩
    have _ : Finite ((Fin m → F) →ₗ[F] E) := Finite.of_injective _ DFunLike.coe_injective
    let _ : Fintype ((Fin m → F) →ₗ[F] E) := Fintype.ofFinite _
    let eAll : (Σ L : (Fin m → F) →ₗ[F] E, {b₀ : E // b₀ ∉ LinearMap.range L}) ≃
        {x : (Fin m → F) → E // x ∈ (reedMullerCode F 1 m).extensionCode E ∧
          hammingNorm x = q ^ m} :=
      { toFun := fun ⟨L, b₀⟩ ↦ ⟨(θ (b₀.val, L)).val, (θ (b₀.val, L)).property,
          (hiff (b₀.val, L)).mpr b₀.property⟩
        invFun := fun x ↦
          let p := θ.symm ⟨x.val, x.property.1⟩
          ⟨p.2, ⟨p.1, (hiff p).mp (by rw [θ.apply_symm_apply]; exact x.property.2)⟩⟩
        left_inv := fun ⟨L, b₀⟩ ↦ by
          dsimp only
          have hp : θ.symm ⟨(θ (b₀.val, L)).val, (θ (b₀.val, L)).property⟩ = (b₀.val, L) :=
            θ.symm_apply_apply (b₀.val, L)
          refine Sigma.ext (congrArg Prod.snd hp) ?_
          rw [Subtype.heq_iff_coe_eq (fun x ↦ by dsimp only; rw [congrArg Prod.snd hp])]
          dsimp only
          exact congrArg Prod.fst hp
        right_inv := fun x ↦ by
          ext v
          exact congrFun (congrArg Subtype.val (θ.apply_symm_apply ⟨x.val, x.property.1⟩)) v }
    have hcard_eq :
        Nat.card {x : (Fin m → F) → E // x ∈ (reedMullerCode F 1 m).extensionCode E ∧
          hammingNorm x = q ^ m} =
        Fintype.card (Σ L : (Fin m → F) →ₗ[F] E, {b₀ : E // b₀ ∉ LinearMap.range L}) := by
      rw [← Nat.card_congr eAll, Nat.card_eq_fintype_card]
    rw [show Nat.card {x : (Fin m → F) → E // x ∈ (reedMullerCode F 1 m).extensionCode E ∧
        hammingNorm x = Fintype.card F ^ m} =
      Fintype.card (Σ L : (Fin m → F) →ₗ[F] E, {b₀ : E // b₀ ∉ LinearMap.range L})
      from hcard_eq, Fintype.card_sigma, Nat.cast_sum]
    have hfib : ∀ L : (Fin m → F) →ₗ[F] E,
        (Fintype.card {b₀ : E // b₀ ∉ LinearMap.range L} : ℤ) =
          (q : ℤ) ^ r - (q : ℤ) ^ Module.finrank F (LinearMap.range L) := by
      intro L
      have hle : Module.finrank F (LinearMap.range L) ≤ r :=
        (Submodule.finrank_le (LinearMap.range L)).trans_eq hdimE
      have hpow_le : q ^ Module.finrank F (LinearMap.range L) ≤ q ^ r :=
        Nat.pow_le_pow_right hq_pos hle
      have hcardR : Fintype.card (LinearMap.range L) =
          q ^ Module.finrank F (LinearMap.range L) :=
        Module.card_eq_pow_finrank (K := F) (V := LinearMap.range L)
      rw [Fintype.card_subtype_compl, hcardE, hcardR, Nat.cast_sub hpow_le, Nat.cast_pow,
        Nat.cast_pow]
    simp_rw [hfib]
    have hpart :
        ∑ L : (Fin m → F) →ₗ[F] E,
            ((q : ℤ) ^ r - (q : ℤ) ^ Module.finrank F (LinearMap.range L)) =
          ∑ s ∈ Finset.range (m + 1),
            (#({L : (Fin m → F) →ₗ[F] E | Module.finrank F (LinearMap.range L) = s}) : ℤ) *
              ((q : ℤ) ^ r - (q : ℤ) ^ s) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun L ↦ Module.finrank F (LinearMap.range L))
        (t := Finset.range (m + 1))]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hcongr :
            ∑ L ∈ {L : (Fin m → F) →ₗ[F] E | Module.finrank F (LinearMap.range L) = s},
                ((q : ℤ) ^ r - (q : ℤ) ^ Module.finrank F (LinearMap.range L)) =
              ∑ _ ∈ {L : (Fin m → F) →ₗ[F] E | Module.finrank F (LinearMap.range L) = s},
                ((q : ℤ) ^ r - (q : ℤ) ^ s) :=
          Finset.sum_congr rfl fun L hL ↦ by rw [(Finset.mem_filter.mp hL).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      · intro L _
        have hrn := L.finrank_range_add_finrank_ker; rw [Module.finrank_fin_fun] at hrn
        exact Finset.mem_range.mpr (by omega)
    rw [hpart]
    have hshift :
        ∑ t ∈ Finset.Icc 1 (m + 1),
            (∏ j ∈ Finset.range t, ((q : ℤ) ^ r - (q : ℤ) ^ j)) *
              qBinom (q : ℤ) m (t - 1) =
          ∑ s ∈ Finset.range (m + 1),
            (∏ j ∈ Finset.range (s + 1), ((q : ℤ) ^ r - (q : ℤ) ^ j)) *
              qBinom (q : ℤ) m s := by
      refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
      · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨ht1, htm⟩
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (Finset.mem_Icc.mp ht₁).1; have h2 := (Finset.mem_Icc.mp ht₂).1; omega
      · intro s hs; have hsm := Finset.mem_range.mp hs
        exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1]
    rw [hshift]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hcard_eq :
        (#({L : (Fin m → F) →ₗ[F] E | Module.finrank F (LinearMap.range L) = s}) : ℤ) =
          (Nat.card {L : (Fin m → F) →ₗ[F] E //
            Module.finrank F (LinearMap.range L) = s} : ℤ) := by
      congr 1
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    rw [hcard_eq, int_natCard_linearMap_finrank_range_eq hsm, hdimE, Finset.prod_range_succ]
    ring

/-- Every weight `w` outside `{q^m} ∪ {q^m - q^(m - t) | t ≤ m}` has vanishing extension weight
distribution `extensionWeightDistribution r w = 0` for `reedMullerCode F 1 m`. -/
theorem extensionWeightDistribution_reedMullerCode_one_eq_zero {F : Type*} [Field F] [Fintype F]
    {m r w : ℕ} (hw_full : w ≠ Fintype.card F ^ m)
    (hw_sub : ∀ t ≤ m, w ≠ Fintype.card F ^ m - Fintype.card F ^ (m - t)) :
    (reedMullerCode F 1 m).extensionWeightDistribution r w = 0 := by
  let q := Fintype.card F
  rcases eq_or_ne r 0 with rfl | hr
  · rw [extensionWeightDistribution_zero, ite_eq_right_iff.mpr]
    intro hw
    exact absurd hw (by simpa [q] using hw_sub 0 (Nat.zero_le m))
  · classical
    let _ : NeZero r := ⟨hr⟩
    let E := FiniteField.Extension F (ringChar F) r
    let _ : Fintype E := Fintype.ofFinite E
    rw [extensionWeightDistribution_of_ne_zero _ r _, Set.weightDistribution_def,
      Nat.card_eq_zero]
    refine .inl ⟨fun ⟨x, hxC, hxwt⟩ ↦ ?_⟩
    rw [fieldExtensionCode_def] at hxC
    obtain ⟨⟨b₀, L⟩, hp⟩ := (reedMullerCodeOneExtensionEquiv E m).surjective ⟨x, hxC⟩
    have hx_eq : x = fun v ↦ b₀ + L v :=
      funext fun v ↦ (congrFun (congrArg Subtype.val hp.symm) v).trans
        (coe_reedMullerCodeOneExtensionEquiv_apply E m (b₀, L) v)
    rw [hx_eq, hammingNorm_affineLinear (F := F) (E := E)] at hxwt
    split_ifs at hxwt with hb₀
    · have hs_le : Module.finrank F (LinearMap.range L) ≤ m := by
        have hrn := L.finrank_range_add_finrank_ker; rw [Module.finrank_fin_fun] at hrn; omega
      exact hw_sub _ hs_le hxwt.symm
    · exact hw_full hxwt.symm

private lemma sum_extensionWeightDistribution_reedMullerCode_one {F : Type*} [Field F] [Fintype F]
    (m r : ℕ) :
    ∑ w ∈ Finset.range (Fintype.card F ^ m + 1),
        MvPolynomial.C ((reedMullerCode F 1 m).extensionWeightDistribution r w : ℤ) *
          MvPolynomial.X (0 : Fin 2) ^ (Fintype.card F ^ m - w) * MvPolynomial.X 1 ^ w =
      ∑ t ∈ Finset.Icc 1 (m + 1),
          MvPolynomial.C
            ((∏ j ∈ Finset.range t, ((Fintype.card F : ℤ) ^ r - (Fintype.card F : ℤ) ^ j)) *
              qBinom (Fintype.card F : ℤ) m (t - 1)) *
            MvPolynomial.X 1 ^ (Fintype.card F ^ m) +
        ∑ t ∈ Finset.range (m + 1),
          MvPolynomial.C
            ((∏ j ∈ Finset.range t, ((Fintype.card F : ℤ) ^ r - (Fintype.card F : ℤ) ^ j)) *
              (Fintype.card F : ℤ) ^ t * qBinom (Fintype.card F : ℤ) m t) *
            MvPolynomial.X 0 ^ (Fintype.card F ^ (m - t)) *
            MvPolynomial.X 1 ^ (Fintype.card F ^ m - Fintype.card F ^ (m - t)) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rw [Finset.sum_range_succ, add_comm]
  congr 1
  · rw [extensionWeightDistribution_reedMullerCode_one_full m r, Nat.sub_self, pow_zero, mul_one,
      map_sum, Finset.sum_mul]
  · let f : ℕ → ℕ := fun t ↦ q ^ m - q ^ (m - t)
    have hf_inj : Set.InjOn f (Finset.range (m + 1)) := fun t₁ ht₁ t₂ ht₂ heq ↦
      (rmWeight_strictMono hq).injOn
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₂)) heq
    have hf_sub : (Finset.range (m + 1)).image f ⊆ Finset.range (q ^ m) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
      exact Finset.mem_range.mpr (rmWeight_lt_pow Fintype.card_pos)
    rw [← Finset.sum_subset hf_sub]
    · rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hpow_le : q ^ (m - t) ≤ q ^ m := Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le m t)
      have hsub_sub : q ^ m - f t = q ^ (m - t) := by dsimp only [f]; omega
      rw [extensionWeightDistribution_reedMullerCode_one_sub htm r, hsub_sub]
    · intro w hw hnot_img
      have hw_lt : w < q ^ m := Finset.mem_range.mp hw
      have hw_sub : ∀ t ≤ m, w ≠ q ^ m - q ^ (m - t) := fun t htm heq ↦
        hnot_img (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), heq.symm⟩)
      rw [extensionWeightDistribution_reedMullerCode_one_eq_zero hw_lt.ne hw_sub, Nat.cast_zero,
        map_zero, zero_mul, zero_mul]

/-- Closed-form homogeneous weight enumerator of the extension code
`(reedMullerCode F 1 m).extensionCode E` over any finite extension $E / F$. -/
theorem weightEnumerator_extensionCode_reedMullerCode_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (m : ℕ) :
    (((reedMullerCode F 1 m).extensionCode E : Set ((Fin m → F) → E)).weightEnumerator) =
      ∑ t ∈ Finset.Icc 1 (m + 1),
          MvPolynomial.C
            ((∏ j ∈ Finset.range t,
                ((Fintype.card F : ℤ) ^ Module.finrank F E - (Fintype.card F : ℤ) ^ j)) *
              qBinom (Fintype.card F : ℤ) m (t - 1)) *
            MvPolynomial.X 1 ^ (Fintype.card F ^ m) +
        ∑ t ∈ Finset.range (m + 1),
          MvPolynomial.C
            ((∏ j ∈ Finset.range t,
                ((Fintype.card F : ℤ) ^ Module.finrank F E - (Fintype.card F : ℤ) ^ j)) *
              (Fintype.card F : ℤ) ^ t * qBinom (Fintype.card F : ℤ) m t) *
            MvPolynomial.X 0 ^ (Fintype.card F ^ (m - t)) *
            MvPolynomial.X 1 ^ (Fintype.card F ^ m - Fintype.card F ^ (m - t)) := by
  rw [Set.weightEnumerator_def, Fintype.card_pi_const]
  have hcongr :
      ∑ w ∈ Finset.range (Fintype.card F ^ m + 1),
          MvPolynomial.C
            (((reedMullerCode F 1 m).extensionCode E :
              Set ((Fin m → F) → E)).weightDistribution w : ℤ) *
            MvPolynomial.X (0 : Fin 2) ^ (Fintype.card F ^ m - w) * MvPolynomial.X 1 ^ w =
        ∑ w ∈ Finset.range (Fintype.card F ^ m + 1),
          MvPolynomial.C
            ((reedMullerCode F 1 m).extensionWeightDistribution (Module.finrank F E) w : ℤ) *
            MvPolynomial.X 0 ^ (Fintype.card F ^ m - w) * MvPolynomial.X 1 ^ w :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [weightDistribution_extensionCode_eq _ rfl w]
  rw [hcongr, sum_extensionWeightDistribution_reedMullerCode_one m (Module.finrank F E)]

/-- **Jurrius's Extended Weight Enumerator Formula**: for any finite field `F`
(`q = Fintype.card F`) and any `m : ℕ`, the extended weight enumerator of `reedMullerCode F 1 m`
in `MvPolynomial (Fin 3) ℤ` (`X 0` $= X$, `X 1` $= Y$, `X 2` $= U$) is
$$\sum_{t=1}^{m+1} \Bigl(\prod_{j=0}^{t-1} (U - q^j)\Bigr) \binom{m}{t-1}_q Y^{q^m}
  + \sum_{t=0}^m \Bigl(\prod_{j=0}^{t-1} (U - q^j)\Bigr)
      q^t \binom{m}{t}_q X^{q^{m-t}} Y^{q^m - q^{m-t}}.$$ -/
theorem extendedWeightEnumerator_reedMullerCode_one {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    (reedMullerCode F 1 m).extendedWeightEnumerator =
      ∑ t ∈ Finset.Icc 1 (m + 1),
          (∏ j ∈ Finset.range t,
              (MvPolynomial.X 2 - MvPolynomial.C ((Fintype.card F : ℤ) ^ j))) *
            MvPolynomial.C (qBinom (Fintype.card F : ℤ) m (t - 1)) *
            MvPolynomial.X 1 ^ (Fintype.card F ^ m) +
        ∑ t ∈ Finset.range (m + 1),
          (∏ j ∈ Finset.range t,
              (MvPolynomial.X 2 - MvPolynomial.C ((Fintype.card F : ℤ) ^ j))) *
            MvPolynomial.C ((Fintype.card F : ℤ) ^ t * qBinom (Fintype.card F : ℤ) m t) *
            MvPolynomial.X 0 ^ (Fintype.card F ^ (m - t)) *
            MvPolynomial.X 1 ^ (Fintype.card F ^ m - Fintype.card F ^ (m - t)) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let R₂ := MvPolynomial (Fin 2) ℤ
  let toPoly : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] Polynomial R₂ :=
    MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.X]
  let emb : R₂ →ₐ[ℤ] MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
  let fromPoly : Polynomial R₂ →+* MvPolynomial (Fin 3) ℤ :=
    Polynomial.eval₂RingHom emb.toRingHom (MvPolynomial.X 2)
  have hleft_inv : fromPoly.comp toPoly.toRingHom = RingHom.id (MvPolynomial (Fin 3) ℤ) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [fromPoly, toPoly]
    · intro i
      fin_cases i <;> simp [fromPoly, toPoly, emb, R₂]
  have htoPoly_inj : Function.Injective toPoly := fun p₁ p₂ h ↦ by
    have h' := congrArg fromPoly h
    simpa using (RingHom.congr_fun hleft_inv p₁).symm.trans
      (h'.trans (RingHom.congr_fun hleft_inv p₂))
  have heval_toPoly : ∀ (u : R₂) (P : MvPolynomial (Fin 3) ℤ),
      Polynomial.eval u (toPoly P) =
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, u] P := by
    intro u P
    let h₁ : MvPolynomial (Fin 3) ℤ →+* R₂ := (Polynomial.evalRingHom u).comp toPoly.toRingHom
    let h₂ : MvPolynomial (Fin 3) ℤ →+* R₂ :=
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, u]).toRingHom
    have heq : h₁ = h₂ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [h₁, h₂, toPoly]
      · intro i; fin_cases i <;> simp [h₁, h₂, toPoly]
    exact RingHom.congr_fun heq P
  apply htoPoly_inj
  set P := toPoly (reedMullerCode F 1 m).extendedWeightEnumerator
  set Q := toPoly
    (∑ t ∈ Finset.Icc 1 (m + 1),
        (∏ j ∈ Finset.range t, (MvPolynomial.X 2 - MvPolynomial.C ((q : ℤ) ^ j))) *
          MvPolynomial.C (qBinom (q : ℤ) m (t - 1)) * MvPolynomial.X 1 ^ (q ^ m) +
      ∑ t ∈ Finset.range (m + 1),
        (∏ j ∈ Finset.range t, (MvPolynomial.X 2 - MvPolynomial.C ((q : ℤ) ^ j))) *
          MvPolynomial.C ((q : ℤ) ^ t * qBinom (q : ℤ) m t) *
          MvPolynomial.X 0 ^ (q ^ (m - t)) * MvPolynomial.X 1 ^ (q ^ m - q ^ (m - t)))
  let pts : Fin (max P.natDegree Q.natDegree + 1) → R₂ :=
    fun r ↦ MvPolynomial.C ((q : ℤ) ^ (r : ℕ))
  have hpts_inj : Function.Injective pts := by
    intro r₁ r₂ h
    have hpow : (q : ℤ) ^ (r₁ : ℕ) = (q : ℤ) ^ (r₂ : ℕ) :=
      MvPolynomial.C_injective (Fin 2) ℤ h
    have hnat : q ^ (r₁ : ℕ) = q ^ (r₂ : ℕ) := by exact_mod_cast hpow
    exact Fin.ext (Nat.pow_right_injective hq hnat)
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q hpts_inj (fun r ↦ ?_) ?_
  · rw [heval_toPoly, heval_toPoly]
    have hLHS := aeval_pow_card_extendedWeightEnumerator (reedMullerCode F 1 m) (r : ℕ)
    rw [Fintype.card_pi_const] at hLHS
    rw [hLHS, sum_extensionWeightDistribution_reedMullerCode_one m (r : ℕ)]
    simp only [pts, map_add, map_sum, map_mul, map_prod, map_sub, map_pow, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by simp [q]; ring
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_self _

end JurriusExtendedWeightEnumerator

/-! ### 2. Concrete witnesses on the binary `[4, 3, 2]_2` Reed--Muller code $\mathcal{R}_2(1, 2)$ -/

section ConcreteWitnesses

/-- The binary first-order Reed--Muller code `reedMullerCode (ZMod 2) 1 2` of length $4$ and
dimension $3$ has minimum Hamming distance $2$. -/
theorem hammingMinDist_reedMullerCode_zmod_two_one_two :
    (reedMullerCode (ZMod 2) 1 2 : Set ((Fin 2 → ZMod 2) → ZMod 2)).hammingMinDist = 2 := by
  rw [hammingMinDist_reedMullerCode_one (by omega), ZMod.card]
  norm_num

/-- Non-vacuous support-duality witness on `reedMullerCode (ZMod 2) 1 2`: on the coordinate
hyperplane `S = {v : Fin 2 → ZMod 2 | v 0 = 0}` of cardinality $2$, Ravagnani's cardinality
duality formula holds with nontrivial ambient supported subcode. -/
theorem support_duality_witness_reedMullerCode_zmod_two_one_two :
    let C := reedMullerCode (ZMod 2) 1 2
    let S : Finset (Fin 2 → ZMod 2) := Finset.univ.filter fun v ↦ v 0 = 0
    1 ≤ Module.finrank (ZMod 2) (C.supportedSubcode (S : Set (Fin 2 → ZMod 2))) ∧
      Nat.card (C.supportedSubcode (S : Set (Fin 2 → ZMod 2))) * 2 ^ 2 =
        8 * Nat.card (LinearCode.supportedSubcode C.euclideanDual (S : Set (Fin 2 → ZMod 2))ᶜ) := by
  intro C S
  have hS_card : S.card = 2 := by decide
  have hC_card : Nat.card C = 8 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C),
      finrank_reedMullerCode_one 2, Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  refine ⟨?_, ?_⟩
  · let wSub : C := reedMullerCodeOneEquiv (ZMod 2) 2 (1, LinearMap.proj 0)
    have hw_apply : ∀ v : Fin 2 → ZMod 2, wSub.val v = 1 + v 0 := fun v ↦
      coe_reedMullerCodeOneEquiv_apply (ZMod 2) 2 (1, LinearMap.proj 0) v
    have hw_mem : wSub.val ∈ C.supportedSubcode (S : Set (Fin 2 → ZMod 2)) := by
      refine mem_supportedSubcode.mpr ⟨wSub.property, ?_⟩
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hv
      have hv1 : v 0 = 1 := by
        have hlt : (v 0).val < 2 := ZMod.val_lt (v 0)
        rw [← ZMod.natCast_zmod_val (v 0)]
        interval_cases hv0 : (v 0).val
        · exact absurd (by rw [← ZMod.natCast_zmod_val (v 0), hv0]; rfl) hv
        · rfl
      rw [hw_apply, hv1]
      decide
    have hw_ne : (⟨wSub.val, hw_mem⟩ : C.supportedSubcode (S : Set (Fin 2 → ZMod 2))) ≠ 0 :=
      fun h0 ↦ by
        have hval := congrFun (congrArg Subtype.val h0) 0
        rw [hw_apply] at hval
        revert hval; decide
    have : Nontrivial (C.supportedSubcode (S : Set (Fin 2 → ZMod 2))) := ⟨⟨_, 0, hw_ne⟩⟩
    exact Nat.succ_le_of_lt Module.finrank_pos
  · have hrav := natCard_supportedSubcode_finset_mul_pow_sub C S
    rw [ZMod.card, Fintype.card_pi_const, ZMod.card, hS_card, hC_card] at hrav
    simpa using hrav

/-- Exact quadratic-extension weight distribution ($r = 2$, over $\mathbb{F}_4$) of the binary
`[4, 3, 2]_2` Reed--Muller code `reedMullerCode (ZMod 2) 1 2`:
$(A_0^{(2)}, A_1^{(2)}, A_2^{(2)}, A_3^{(2)}, A_4^{(2)}) = (1, 0, 18, 24, 21)$ (summing to
$64 = 4^3$). -/
theorem extensionWeightDistribution_reedMullerCode_zmod_two_one_two_quad :
    let C := reedMullerCode (ZMod 2) 1 2
    C.extensionWeightDistribution 2 0 = 1 ∧
      C.extensionWeightDistribution 2 1 = 0 ∧
      C.extensionWeightDistribution 2 2 = 18 ∧
      C.extensionWeightDistribution 2 3 = 24 ∧
      C.extensionWeightDistribution 2 4 = 21 := by
  intro C
  have hq0 : qBinom (2 : ℤ) 2 0 = 1 := by decide
  have hq1 : qBinom (2 : ℤ) 2 1 = 3 := by decide
  have hq2 : qBinom (2 : ℤ) 2 2 = 1 := by decide
  have h0 := extensionWeightDistribution_reedMullerCode_one_sub
    (F := ZMod 2) (m := 2) (t := 0) (by omega) 2
  have h2 := extensionWeightDistribution_reedMullerCode_one_sub
    (F := ZMod 2) (m := 2) (t := 1) (by omega) 2
  have h3 := extensionWeightDistribution_reedMullerCode_one_sub
    (F := ZMod 2) (m := 2) (t := 2) (by omega) 2
  have h4 := extensionWeightDistribution_reedMullerCode_one_full (F := ZMod 2) 2 2
  rw [ZMod.card] at h0 h2 h3 h4
  norm_num [Finset.prod_range_succ, Finset.sum_Icc_succ_top, hq0, hq1, hq2] at h0 h2 h3 h4
  have h1 : C.extensionWeightDistribution 2 1 = 0 :=
    extensionWeightDistribution_reedMullerCode_one_eq_zero
      (by rw [ZMod.card]; norm_num)
      (fun t ht ↦ by rw [ZMod.card]; interval_cases t <;> norm_num)
  exact ⟨by exact_mod_cast h0, h1, by exact_mod_cast h2, by exact_mod_cast h3,
    by exact_mod_cast h4⟩

/-- Explicit expanded polynomial formula for the extended weight enumerator of the binary
`[4, 3, 2]_2` Reed--Muller code `reedMullerCode (ZMod 2) 1 2` in `MvPolynomial (Fin 3) ℤ`:
$$W_{\mathcal{R}_2(1, 2)}(X, Y, U) = X^4 + 6(U - 1) X^2 Y^2 + 4(U - 1)(U - 2) X Y^3
  + (U - 1)(U^2 - 3U + 3) Y^4.$$ -/
theorem extendedWeightEnumerator_reedMullerCode_zmod_two_one_two :
    (reedMullerCode (ZMod 2) 1 2).extendedWeightEnumerator =
      MvPolynomial.X 0 ^ 4 +
        6 * (MvPolynomial.X 2 - 1) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        4 * (MvPolynomial.X 2 - 1) * (MvPolynomial.X 2 - 2) *
          MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
        (MvPolynomial.X 2 - 1) * (MvPolynomial.X 2 ^ 2 - 3 * MvPolynomial.X 2 + 3) *
          MvPolynomial.X 1 ^ 4 := by
  have hq0 : qBinom (2 : ℤ) 2 0 = 1 := by decide
  have hq1 : qBinom (2 : ℤ) 2 1 = 3 := by decide
  have hq2 : qBinom (2 : ℤ) 2 2 = 1 := by decide
  rw [extendedWeightEnumerator_reedMullerCode_one 2, ZMod.card]
  have hIcc : Finset.Icc 1 (2 + 1) = ({1, 2, 3} : Finset ℕ) := by decide
  have hrange : Finset.range (2 + 1) = ({0, 1, 2} : Finset ℕ) := by decide
  rw [hIcc, hrange]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, Finset.prod_range_zero, Finset.prod_range_succ]
  norm_num [hq0, hq1, hq2]
  ring

end ConcreteWitnesses

end InformationTheory.ReedMuller
