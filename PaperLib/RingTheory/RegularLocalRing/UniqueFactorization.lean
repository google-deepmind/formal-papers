module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Module.StableEquivalent
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

import Mathlib.RingTheory.DualNumber
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Auslander–Buchsbaum Unique Factorization for Regular Local Rings

This module develops auxiliary results around the Auslander–Buchsbaum theorem that every regular
local ring of arbitrary Krull dimension is a unique factorization domain
(`UniqueFactorizationMonoid`), bridging to `TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid`:

1. **Invertibility of locally principal ideals**: surjectivity of the evaluation pairing
   `contractLeft A Q` implies `Module.Invertible A Q`, and over a Noetherian integral domain any
   nonzero ideal that is locally principal at every maximal ideal is an invertible module.
2. **Kaplansky's stably free base-change lemma and flat ideal extension**: over a Noetherian local
   ring `R` and flat commutative `R`-algebra `A`, if a finitely generated `R`-module `M` has finite
   projective dimension and `A ⊗[R] M` is projective over `A`, then `A ⊗[R] M` is stably free over
   `A` and stably equivalent (`TauCeti.StableEquivalent`) to `Fin r → A` for some `r : ℕ`; moreover,
   for any ideal `I` of `R`, `A ⊗[R] I` is `A`-linearly equivalent to `I.map (algebraMap R A)`.
3. **Auslander–Buchsbaum factoriality**: regular parameters in `𝔪 \ 𝔪²` are prime elements, every
   regular local ring is a `UniqueFactorizationMonoid`, every height-one prime ideal in a regular
   local ring is principal, and localizations of regular rings at prime ideals are factorial.

## Main declarations

- `Ideal.invertible_of_surjective_contractLeft`,
  `Ideal.invertible_of_isPrincipal_localization_maximal`
- `Module.isStablyFree_tensorProduct_of_hasProjectiveDimensionLE`,
  `Module.exists_stableEquivalent_fin_fun_tensorProduct_of_hasProjectiveDimensionLE`
- `Ideal.range_rid_comp_baseChange_subtype`,
  `Module.Flat.injective_rid_comp_baseChange_subtype`,
  `Module.Flat.tensorProductIdealLinearEquivMap`
- `IsRegularLocalRing.prime_of_mem_maximalIdeal_notMem_sq`,
  `IsRegularLocalRing.uniqueFactorizationMonoid`,
  `IsRegularLocalRing.isPrincipal_of_height_eq_one`
- `IsRegularRing.uniqueFactorizationMonoid_localization_atPrime`,
  `IsRegularRing.uniqueFactorizationMonoid_of_isLocalization_atPrime`
- `PowerSeries.uniqueFactorizationMonoid_rat`,
  `TrivSqZeroExt.not_isRegularLocalRing_rat`
-/

public section

open CategoryTheory IsLocalRing TensorProduct
open scoped PowerSeries

universe u w

/-! ### 1. Invertibility of locally principal ideals -/

section InvertibleIdeal

/-- For any commutative ring $A$ and ideal $Q \trianglelefteq A$, if the evaluation pairing
`contractLeft A Q` $: Q^\vee \otimes_A Q \to A$ is surjective, then $Q$ is an invertible
$A$-module (`Module.Invertible A Q`). -/
theorem Ideal.invertible_of_surjective_contractLeft {A : Type*} [CommRing A] (Q : Ideal A)
    (hsurj : Function.Surjective (contractLeft A Q)) : Module.Invertible A Q where
  bijective := by
    refine ⟨fun z₁ z₂ hz_eq ↦ sub_eq_zero.mp ?_, hsurj⟩
    set z := z₁ - z₂
    have hz : contractLeft A Q z = 0 := by rw [map_sub, hz_eq, sub_self]
    have hsymm : ∀ (f : Module.Dual A Q) (x y : Q), f x • y = f y • x := fun f x y ↦ by
      have hcommQ : (x : A) • y = (y : A) • x := Subtype.ext (mul_comm x.val y.val)
      have hfx : (y : A) * f x = (x : A) * f y := by
        calc (y : A) * f x = f ((y : A) • x) := (f.map_smul (y : A) x).symm
          _ = f ((x : A) • y) := by rw [hcommQ]
          _ = (x : A) * f y := f.map_smul (x : A) y
      exact Subtype.ext (by
        simp only [SetLike.val_smul, smul_eq_mul]
        rw [mul_comm (f x), hfx, mul_comm])
    obtain ⟨w, hw⟩ := hsurj 1
    obtain ⟨S, hSw⟩ := w.exists_finset
    obtain ⟨T, hTz⟩ := z.exists_finset
    have hw1 : ∑ i ∈ S, i.1 i.2 = (1 : A) := by
      simpa [map_sum] using (congrArg (contractLeft A Q) hSw).symm.trans hw
    have hz0 : ∑ j ∈ T, j.1 j.2 = (0 : A) := by
      simpa [map_sum] using (congrArg (contractLeft A Q) hTz).symm.trans hz
    calc z = (1 : A) • z := (one_smul A z).symm
      _ = (∑ i ∈ S, i.1 i.2) • ∑ j ∈ T, j.1 ⊗ₜ[A] j.2 := by rw [← hw1, ← hTz]
      _ = ∑ i ∈ S, ∑ j ∈ T, j.1 ⊗ₜ[A] (i.1 i.2 • j.2) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.tmul_smul _ _ _).symm
      _ = ∑ i ∈ S, (∑ j ∈ T, i.1 j.2 • j.1) ⊗ₜ[A] i.2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsymm i.1 i.2 j.2, ← TensorProduct.smul_tmul]
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            suffices ∑ j ∈ T, i.1 j.2 • j.1 = 0 by rw [this, zero_tmul]
            ext t
            rw [LinearMap.sum_apply, LinearMap.zero_apply]
            calc ∑ j ∈ T, (i.1 j.2 • j.1) t
              _ = ∑ j ∈ T, i.1 (j.1 t • j.2) := Finset.sum_congr rfl fun j _ ↦ by
                    rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul,
                      ← i.1.map_smul]
              _ = i.1 (∑ j ∈ T, j.1 j.2 • t) := by
                    rw [← map_sum]
                    congr 1
                    exact Finset.sum_congr rfl fun j _ ↦ hsymm j.1 t j.2
              _ = i.1 ((∑ j ∈ T, j.1 j.2) • t) := by rw [Finset.sum_smul]
              _ = 0 := by rw [hz0, zero_smul, map_zero]

/-- Over a Noetherian integral domain $A$, any nonzero ideal $Q \trianglelefteq A$ whose extension
to $A_M$ is principal for every maximal ideal $M$ of $A$ is an invertible $A$-module. -/
theorem Ideal.invertible_of_isPrincipal_localization_maximal {A : Type*} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] {Q : Ideal A} (hQ_ne : Q ≠ ⊥)
    (hloc : ∀ (M : Ideal A) [M.IsMaximal],
      (Q.map (algebraMap A (Localization.AtPrime M))).IsPrincipal) : Module.Invertible A Q := by
  apply Ideal.invertible_of_surjective_contractLeft Q
  rw [← LinearMap.range_eq_top]
  by_contra hne_top
  obtain ⟨M, hM, hleM⟩ := Ideal.exists_le_maximal (LinearMap.range (contractLeft A Q)) hne_top
  let AM := Localization.AtPrime M
  let j := algebraMap A AM
  have hj_inj : Function.Injective j := IsLocalization.injective AM M.primeCompl_le_nonZeroDivisors
  obtain ⟨g, hg⟩ := (hloc M).principal
  obtain ⟨a0, s0, rfl⟩ := IsLocalization.exists_mk'_eq M.primeCompl g
  have hmem_g : IsLocalization.mk' AM a0 s0 ∈ Q.map j := by
    rw [hg]
    exact Ideal.mem_span_singleton_self _
  have hmem_a0 : j a0 ∈ Q.map j := by
    have hmul := (Q.map j).mul_mem_left (j s0) hmem_g
    rwa [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left] at hmul
  obtain ⟨⟨⟨q1, hq1⟩, t0⟩, ht0⟩ :=
    (IsLocalization.mem_map_algebraMap_iff M.primeCompl AM).mp hmem_a0
  dsimp at ht0
  let a : A := (t0 : A) * a0
  have ha_mem : a ∈ Q := by
    have haq : a = q1 := hj_inj (by simpa [a, j, map_mul, mul_comm] using ht0)
    exact haq ▸ hq1
  have hspan_ja : Q.map j = Ideal.span {j a} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem j ha_mem))
    rw [hg, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    have hu_t0 : IsUnit (j t0) := IsLocalization.map_units AM t0
    have hu_s0 : IsUnit (j s0) := IsLocalization.map_units AM s0
    refine ⟨(hu_t0.unit⁻¹ : AMˣ).val * (hu_s0.unit⁻¹ : AMˣ).val, ?_⟩
    simp only [a, map_mul]
    have ht1 : j t0 * (hu_t0.unit⁻¹ : AMˣ).val = 1 := IsUnit.mul_val_inv hu_t0
    have hs1 : j a0 * (hu_s0.unit⁻¹ : AMˣ).val = IsLocalization.mk' AM a0 s0 := by
      apply hu_s0.mul_left_cancel
      rw [← mul_assoc, mul_comm (j s0) (j a0), mul_assoc, IsUnit.mul_val_inv hu_s0, mul_one,
        IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
    calc IsLocalization.mk' AM a0 s0
      _ = 1 * (j a0 * (hu_s0.unit⁻¹ : AMˣ).val) := by rw [one_mul, hs1]
      _ = (j t0 * (hu_t0.unit⁻¹ : AMˣ).val) * (j a0 * (hu_s0.unit⁻¹ : AMˣ).val) := by rw [ht1]
      _ = j t0 * j a0 * ((hu_t0.unit⁻¹ : AMˣ).val * (hu_s0.unit⁻¹ : AMˣ).val) := by ring
  obtain ⟨q0, hq0_mem, hq0_ne⟩ := (Submodule.ne_bot_iff Q).mp hQ_ne
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    have hjq0 : j q0 ∈ Ideal.span {j a} := hspan_ja ▸ Ideal.mem_map_of_mem j hq0_mem
    simp only [ha0, map_zero, Ideal.mem_span_singleton, zero_dvd_iff] at hjq0
    exact hq0_ne (hj_inj (hjq0.trans (map_zero j).symm))
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian Q : Q.FG)
  have hF_div : ∀ b : F, ∃ (s : M.primeCompl) (r : A), (s : A) * b.val = r * a := fun b ↦ by
    have hbQ : b.val ∈ Q := hF ▸ Submodule.subset_span b.property
    have hjb : j b.val ∈ Ideal.span {j a} := hspan_ja ▸ Ideal.mem_map_of_mem j hbQ
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hjb
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq M.primeCompl u
    refine ⟨s, r, hj_inj ?_⟩
    rw [map_mul, map_mul, hu]
    calc j s * (j a * IsLocalization.mk' AM r s)
      _ = j a * (j s * IsLocalization.mk' AM r s) := by ring
      _ = j a * j r := by
            rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
      _ = j r * j a := mul_comm _ _
  choose sF rF hsrF using hF_div
  classical
  let Sprod : M.primeCompl := ∏ b : F, sF b
  have hS_div : ∀ q : Q, ∃ c : A, (Sprod : A) * q.val = c * a := by
    let J : Ideal A :=
      { carrier := {x : A | ∃ c : A, (Sprod : A) * x = c * a}
        add_mem' := fun ⟨cx, hcx⟩ ⟨cy, hcy⟩ ↦
          ⟨cx + cy, by rw [mul_add, hcx, hcy, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun d _ ⟨cx, hcx⟩ ↦
          ⟨d * cx, by dsimp; rw [← mul_assoc, mul_comm (Sprod : A) d, mul_assoc, hcx, mul_assoc]⟩ }
    have hQJ : Q ≤ J := by
      rw [← hF, Ideal.span_le]
      intro x hx
      let b : F := ⟨x, hx⟩
      obtain ⟨k, hk⟩ : (sF b : A) ∣ (Sprod : A) := by
        dsimp [Sprod]
        rw [Submonoid.coe_finsetProd]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
      exact ⟨k * rF b, by
        dsimp [b]
        rw [hk, mul_comm (sF b : A) k, mul_assoc, hsrF b, ← mul_assoc]⟩
    exact fun q ↦ hQJ q.property
  choose cFun hcFun using hS_div
  let fDual : Module.Dual A Q :=
    { toFun := cFun
      map_add' := fun q₁ q₂ ↦ mul_right_cancel₀ ha_ne <| by
        rw [← hcFun (q₁ + q₂), Submodule.coe_add, mul_add, hcFun q₁, hcFun q₂, add_mul]
      map_smul' := fun d q ↦ mul_right_cancel₀ ha_ne <| by
        rw [RingHom.id_apply, smul_eq_mul, mul_assoc, ← hcFun, Submodule.coe_smul_of_tower,
          smul_eq_mul, ← mul_assoc, mul_comm (Sprod : A) d, mul_assoc, hcFun] }
  have hf_a : fDual ⟨a, ha_mem⟩ = (Sprod : A) :=
    mul_right_cancel₀ ha_ne (hcFun ⟨a, ha_mem⟩).symm
  have hS_in_M : (Sprod : A) ∈ M := hleM ⟨fDual ⊗ₜ[A] ⟨a, ha_mem⟩, by simp [hf_a]⟩
  exact Sprod.property hS_in_M

end InvertibleIdeal

/-! ### 2. Kaplansky's stably free base-change lemma and flat ideal extension -/

section KaplanskyStablyFree

/-- **Kaplansky's Stably Free Base-Change Lemma**: over a Noetherian local ring $R$ and flat
commutative $R$-algebra $A$, if a finitely generated $R$-module $M$ has projective dimension at
most $n$ and $A \otimes_R M$ is projective over $A$, then $A \otimes_R M$ is stably free over
$A$. -/
theorem Module.isStablyFree_tensorProduct_of_hasProjectiveDimensionLE
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (A : Type w) [CommRing A] [Algebra R A] [Module.Flat R A]
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ)
    [hpd : HasProjectiveDimensionLE (ModuleCat.of R M) n]
    [hproj : Module.Projective A (A ⊗[R] M)] : Module.IsStablyFree A (A ⊗[R] M) := by
  induction n generalizing M with
  | zero =>
    have hlt : HasProjectiveDimensionLT (ModuleCat.of R M) 1 := hpd
    have : Module.Projective R M :=
      (IsProjective.iff_projective M).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr hlt)
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    infer_instance
  | succ n ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let K := LinearMap.ker f
    have hSf := LinearMap.shortExact_shortComplexKer hf
    have hprojF : CategoryTheory.Projective f.shortComplexKer.X₂ :=
      (IsProjective.iff_projective (Fin k → R)).mp
        (Module.Projective.of_basis (Pi.basisFun R (Fin k)))
    have hK_pd : HasProjectiveDimensionLE (ModuleCat.of R K) n :=
      (hSf.hasProjectiveDimensionLT_X₃_iff n hprojF).mp hpd
    let iA : A ⊗[R] K →ₗ[A] A ⊗[R] (Fin k → R) := LinearMap.baseChange A K.subtype
    let fA : A ⊗[R] (Fin k → R) →ₗ[A] A ⊗[R] M := LinearMap.baseChange A f
    have hiA : Function.Injective iA :=
      Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
    have hfA : Function.Surjective fA := LinearMap.lTensor_surjective A hf
    have hexKP : Function.Exact K.subtype f := fun u ↦ by simp [K]
    have hexA : Function.Exact iA fA := lTensor_exact A hexKP hf
    obtain ⟨sA, hsA⟩ := Module.projective_lifting_property fA LinearMap.id hfA
    have hker_mem : ∀ w : A ⊗[R] (Fin k → R), w - sA (fA w) ∈ LinearMap.range iA := fun w ↦ by
      rw [← hexA.linearMap_ker_eq, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hsA,
        LinearMap.id_apply, sub_self]
    let eRange : A ⊗[R] K ≃ₗ[A] LinearMap.range iA := LinearEquiv.ofInjective iA hiA
    let projRange : A ⊗[R] (Fin k → R) →ₗ[A] LinearMap.range iA :=
      (LinearMap.id - sA.comp fA).codRestrict (LinearMap.range iA) hker_mem
    let pA : A ⊗[R] (Fin k → R) →ₗ[A] A ⊗[R] K := eRange.symm.toLinearMap.comp projRange
    have hiA_pA : ∀ w, iA (pA w) = w - sA (fA w) := fun w ↦
      congrArg Subtype.val (eRange.apply_symm_apply (projRange w))
    have hpA_iA : pA.comp iA = LinearMap.id := LinearMap.ext fun z ↦ hiA <| by
      rw [LinearMap.comp_apply, LinearMap.id_apply, hiA_pA, (hexA (iA z)).mpr ⟨z, rfl⟩, map_zero,
        sub_zero]
    have : Module.Free R (Fin k → R) := Module.Free.of_basis (Pi.basisFun R (Fin k))
    have : Module.Projective A (A ⊗[R] K) := Module.Projective.of_split iA pA hpA_iA
    have : Module.IsStablyFree A (A ⊗[R] K) := ih (M := K)
    obtain ⟨G, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod A (A ⊗[R] K)
    let splitEquiv : ((A ⊗[R] M) × (A ⊗[R] K)) ≃ₗ[A] (A ⊗[R] (Fin k → R)) :=
      { toLinearMap := sA.coprod iA
        invFun := fA.prod pA
        left_inv := fun ⟨u, v⟩ ↦ Prod.ext (by
            simp only [LinearMap.toFun_eq_coe, LinearMap.coprod_apply, LinearMap.prod_apply,
              Function.prod_apply, map_add, Prod.fst_add]
            rw [← LinearMap.comp_apply, hsA, LinearMap.id_apply,
              (hexA (iA v)).mpr ⟨v, rfl⟩, add_zero]) (by
            have hps : pA (sA u) = 0 := hiA <| by
              rw [map_zero, hiA_pA, ← LinearMap.comp_apply fA sA, hsA, LinearMap.id_apply,
                sub_self]
            simp only [LinearMap.toFun_eq_coe, LinearMap.coprod_apply, LinearMap.prod_apply,
              Function.prod_apply, map_add, Prod.snd_add]
            rw [hps, zero_add, ← LinearMap.comp_apply, hpA_iA, LinearMap.id_apply])
        right_inv := fun w ↦ by
          simp only [LinearMap.toFun_eq_coe, LinearMap.prod_apply, Function.prod_apply,
            LinearMap.coprod_apply]
          rw [hiA_pA, add_sub_cancel] }
    have : Module.Free A ((A ⊗[R] M) × (A ⊗[R] K)) := Module.Free.of_equiv splitEquiv.symm
    have : Module.Free A ((A ⊗[R] M) × ((A ⊗[R] K) × G)) :=
      Module.Free.of_equiv (LinearEquiv.prodAssoc A (A ⊗[R] M) (A ⊗[R] K) G)
    exact Module.IsStablyFree.of_free_prod A (A ⊗[R] M) ((A ⊗[R] K) × G)

/-- Over a Noetherian local ring $R$ and flat commutative $R$-algebra $A$, if $M$ is a finitely
generated $R$-module of projective dimension at most $n$ and $A \otimes_R M$ is projective over $A$,
then $A \otimes_R M$ is stably equivalent (`TauCeti.StableEquivalent`) to $A^r$ for some
$r \in \mathbb{N}$. -/
theorem Module.exists_stableEquivalent_fin_fun_tensorProduct_of_hasProjectiveDimensionLE
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (A : Type w) [CommRing A] [Algebra R A] [Module.Flat R A]
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of R M) n]
    [Module.Projective A (A ⊗[R] M)] :
    ∃ r : ℕ, TauCeti.StableEquivalent A (A ⊗[R] M) (Fin r → A) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton (A ⊗[R] M) := Module.subsingleton A _
    exact ⟨0, TauCeti.StableEquivalent.of_equiv
      { toFun := 0
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_smul' := fun _ _ ↦ Subsingleton.elim _ _
        invFun := 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _ }⟩
  have : Module.IsStablyFree A (A ⊗[R] M) :=
    Module.isStablyFree_tensorProduct_of_hasProjectiveDimensionLE A n
  obtain ⟨G, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod A (A ⊗[R] M)
  let eG : G ≃ₗ[A] (Fin (Fintype.card (Module.Free.ChooseBasisIndex A G)) → A) :=
    (Module.Free.chooseBasis A G).equivFun.trans
      (LinearEquiv.funCongrLeft A A (Fintype.equivFin _).symm)
  let eMG : ((A ⊗[R] M) × G) ≃ₗ[A]
      (Fin (Fintype.card (Module.Free.ChooseBasisIndex A ((A ⊗[R] M) × G))) → A) :=
    (Module.Free.chooseBasis A ((A ⊗[R] M) × G)).equivFun.trans
      (LinearEquiv.funCongrLeft A A (Fintype.equivFin _).symm)
  set k := Fintype.card (Module.Free.ChooseBasisIndex A G)
  set m := Fintype.card (Module.Free.ChooseBasisIndex A ((A ⊗[R] M) × G))
  let eProd : ((A ⊗[R] M) × (Fin k → A)) ≃ₗ[A] (Fin m → A) :=
    ((LinearEquiv.refl A (A ⊗[R] M)).prodCongr eG.symm).trans eMG
  have hinj :
      Function.Injective (eProd.toLinearMap.comp (LinearMap.inr A (A ⊗[R] M) (Fin k → A))) :=
    eProd.injective.comp LinearMap.inr_injective
  have hkm : k ≤ m := StrongRankCondition.le_of_fin_injective _ hinj
  refine ⟨m - k, TauCeti.stableEquivalent_fin_fun_iff.mpr ⟨k, ⟨?_⟩⟩⟩
  exact eProd.trans (LinearEquiv.funCongrLeft A A (finCongr (Nat.sub_add_cancel hkm)))

/-- For any commutative $R$-algebra $A$ and ideal $I \trianglelefteq R$, the range of the scalar
multiplication map $A \otimes_R I \to A$ equals the extended ideal $I \cdot A$. -/
theorem Ideal.range_rid_comp_baseChange_subtype {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (I : Ideal R) :
    LinearMap.range
      ((Algebra.TensorProduct.rid R A A).toLinearMap.comp (LinearMap.baseChange A I.subtype)) =
        I.map (algebraMap R A) := by
  let μ := (Algebra.TensorProduct.rid R A A).toLinearMap.comp (LinearMap.baseChange A I.subtype)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    refine TensorProduct.inductionOn z (fun a y ↦ ?_)
      (fun x y hx hy ↦ by rw [map_add]; exact (I.map (algebraMap R A)).add_mem hx hy)
    have hμ_tmul : μ (a ⊗ₜ[R] y) = algebraMap R A y.val * a := by simp [μ, Algebra.smul_def]
    rw [hμ_tmul, mul_comm]
    exact (I.map (algebraMap R A)).mul_mem_left a (Ideal.mem_map_of_mem _ y.property)
  · rw [Ideal.map, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨1 ⊗ₜ[R] ⟨r, hr⟩, by simp [Algebra.smul_def]⟩

/-- Over a flat commutative $R$-algebra $A$, scalar multiplication $A \otimes_R I \to A$ along an
ideal $I \trianglelefteq R$ is injective. -/
theorem Module.Flat.injective_rid_comp_baseChange_subtype {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] (I : Ideal R) :
    Function.Injective
      ((Algebra.TensorProduct.rid R A A).toLinearMap.comp (LinearMap.baseChange A I.subtype)) :=
  (Algebra.TensorProduct.rid R A A).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype)

/-- Over a flat commutative $R$-algebra $A$, tensoring an ideal $I \trianglelefteq R$ with $A$ is
$A$-linearly isomorphic to the extended ideal $I \cdot A$. -/
@[expose]
noncomputable def Module.Flat.tensorProductIdealLinearEquivMap {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] (I : Ideal R) :
    A ⊗[R] I ≃ₗ[A] I.map (algebraMap R A) :=
  (LinearEquiv.ofInjective _ (Module.Flat.injective_rid_comp_baseChange_subtype I)).trans
    (LinearEquiv.ofEq _ _ (Ideal.range_rid_comp_baseChange_subtype I))

/-- Explicit definition of `Module.Flat.tensorProductIdealLinearEquivMap` via
`LinearEquiv.ofInjective` and `Ideal.range_rid_comp_baseChange_subtype`. -/
theorem Module.Flat.tensorProductIdealLinearEquivMap_def {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] (I : Ideal R) :
    Module.Flat.tensorProductIdealLinearEquivMap (A := A) I =
      (LinearEquiv.ofInjective _ (Module.Flat.injective_rid_comp_baseChange_subtype I)).trans
        (LinearEquiv.ofEq _ _ (Ideal.range_rid_comp_baseChange_subtype I)) :=
  rfl

/-- Over a flat commutative $R$-algebra $A$, the underlying element in $A$ of
`Module.Flat.tensorProductIdealLinearEquivMap` on a pure tensor $a \otimes x$ equals $a \cdot x$. -/
theorem Module.Flat.coe_tensorProductIdealLinearEquivMap_tmul {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] (I : Ideal R) (a : A) (x : I) :
    ((Module.Flat.tensorProductIdealLinearEquivMap (A := A) I (a ⊗ₜ[R] x) :
      I.map (algebraMap R A)) : A) = a * algebraMap R A x.val := by
  simp [Module.Flat.tensorProductIdealLinearEquivMap, Algebra.smul_def, mul_comm]

/-- Over a flat commutative $R$-algebra $A$, `Module.Flat.tensorProductIdealLinearEquivMap` sends a
pure tensor $a \otimes x$ to $a \cdot x$ inside the extended ideal $I \cdot A$. -/
@[simp, grind =]
theorem Module.Flat.tensorProductIdealLinearEquivMap_tmul {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] (I : Ideal R) (a : A) (x : I) :
    Module.Flat.tensorProductIdealLinearEquivMap (A := A) I (a ⊗ₜ[R] x) =
      ⟨a * algebraMap R A x.val,
        (I.map (algebraMap R A)).mul_mem_left a (Ideal.mem_map_of_mem _ x.property)⟩ :=
  Subtype.ext (Module.Flat.coe_tensorProductIdealLinearEquivMap_tmul I a x)

/-- Over a flat commutative $R$-algebra $A$, the inverse of
`Module.Flat.tensorProductIdealLinearEquivMap` sends the image of $x \in I$ in $I \cdot A$ to
$1 \otimes x$. -/
@[simp, grind =]
theorem Module.Flat.tensorProductIdealLinearEquivMap_symm_algebraMap {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] (I : Ideal R) (x : I) :
    (Module.Flat.tensorProductIdealLinearEquivMap (A := A) I).symm
      ⟨algebraMap R A x.val, Ideal.mem_map_of_mem _ x.property⟩ = (1 : A) ⊗ₜ[R] x := by
  apply (Module.Flat.tensorProductIdealLinearEquivMap (A := A) I).injective
  simp

end KaplanskyStablyFree

/-! ### 3. Auslander–Buchsbaum unique factorization theorem -/

section AuslanderBuchsbaum

/-- Every regular parameter $x \in \mathfrak{m}_R \setminus \mathfrak{m}_R^2$ of a regular local
ring $R$ is a prime element (`Prime x`). -/
theorem IsRegularLocalRing.prime_of_mem_maximalIdeal_notMem_sq {R : Type*} [CommRing R]
    [IsRegularLocalRing R] {x : R} (hx_mem : x ∈ maximalIdeal R) (hx_sq : x ∉ maximalIdeal R ^ 2) :
    Prime x := by
  have hx_ne : x ≠ 0 := fun h0 ↦ hx_sq (h0 ▸ zero_mem _)
  have : (Ideal.span {x}).IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hx_mem hx_sq
  exact (Ideal.span_singleton_prime hx_ne).mp this

/-- **Auslander–Buchsbaum Theorem**: every regular local ring of arbitrary Krull dimension is a
unique factorization domain (`UniqueFactorizationMonoid`). -/
theorem IsRegularLocalRing.uniqueFactorizationMonoid (R : Type u) [CommRing R]
    [IsRegularLocalRing R] : UniqueFactorizationMonoid R :=
  TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid

/-- In any regular local ring $R$, every height-$1$ prime ideal is principal. -/
theorem IsRegularLocalRing.isPrincipal_of_height_eq_one {R : Type*} [CommRing R]
    [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime] (hp : p.height = 1) : p.IsPrincipal := by
  have : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
  exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp

/-- Every regular ring (`IsRegularRing`) is locally factorial: its localization
`Localization.AtPrime p` at every prime ideal $p$ is a `UniqueFactorizationMonoid`. -/
theorem IsRegularRing.uniqueFactorizationMonoid_localization_atPrime {R : Type*} [CommRing R]
    [IsRegularRing R] (p : Ideal R) [p.IsPrime] :
    UniqueFactorizationMonoid (Localization.AtPrime p) :=
  IsRegularLocalRing.uniqueFactorizationMonoid (Localization.AtPrime p)

/-- Every localization `S` of a regular ring `R` at a prime ideal `p` (`IsLocalization.AtPrime S p`)
is a `UniqueFactorizationMonoid`. -/
theorem IsRegularRing.uniqueFactorizationMonoid_of_isLocalization_atPrime {R : Type*} [CommRing R]
    [IsRegularRing R] (p : Ideal R) [p.IsPrime] (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S p] : UniqueFactorizationMonoid S :=
  let e := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) S
  e.toMulEquiv.uniqueFactorizationMonoid
    (IsRegularRing.uniqueFactorizationMonoid_localization_atPrime p)

/-! ### 4. Non-vacuity witnesses -/

/-- Concrete positive witness: the formal power series ring $\mathbb{Q}\llbracket X \rrbracket$ is
a nontrivial regular local ring and hence a unique factorization domain via
`IsRegularLocalRing.uniqueFactorizationMonoid`. -/
theorem PowerSeries.uniqueFactorizationMonoid_rat :
    Nontrivial ℚ⟦X⟧ ∧ IsRegularLocalRing ℚ⟦X⟧ ∧ UniqueFactorizationMonoid ℚ⟦X⟧ :=
  ⟨inferInstance, inferInstance, IsRegularLocalRing.uniqueFactorizationMonoid ℚ⟦X⟧⟩

/-- Concrete negative witness: the rational dual-number ring `TrivSqZeroExt ℚ ℚ` is a nontrivial
Noetherian local ring that is not a regular local ring. -/
theorem TrivSqZeroExt.not_isRegularLocalRing_rat :
    Nontrivial (TrivSqZeroExt ℚ ℚ) ∧ IsLocalRing (TrivSqZeroExt ℚ ℚ) ∧
      IsNoetherianRing (TrivSqZeroExt ℚ ℚ) ∧ ¬ IsRegularLocalRing (TrivSqZeroExt ℚ ℚ) := by
  refine ⟨inferInstance, inferInstanceAs (IsLocalRing (DualNumber ℚ)),
    inferInstanceAs (IsNoetherianRing (DualNumber ℚ)), fun hreg ↦ ?_⟩
  have : IsDomain (TrivSqZeroExt ℚ ℚ) := @TauCeti.IsRegularLocalRing.isDomain _ _ hreg
  have hsq : (TrivSqZeroExt.inr (1 : ℚ) : TrivSqZeroExt ℚ ℚ) * TrivSqZeroExt.inr 1 = 0 :=
    TrivSqZeroExt.inr_mul_inr ℚ 1 1
  have hne : (TrivSqZeroExt.inr (1 : ℚ) : TrivSqZeroExt ℚ ℚ) ≠ 0 := fun h ↦
    one_ne_zero (α := ℚ) (by simpa using congrArg TrivSqZeroExt.snd h)
  exact hne (mul_self_eq_zero.mp hsq)

end AuslanderBuchsbaum
