module

public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Tuples
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Combinatorics.SetFamily.SkewBollobas.GenericProjection
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Skew Bollobás Tuple Bounds: Multinomial and Exponential Bounds

This module proves the uniform multinomial bound and the general exponential bound for ordered skew
Bollobás systems of `d`-tuples of subspaces `Submodule.IsSkewBollobasTuple` inside a
finite-dimensional vector space `V` over an arbitrary field `F`, together with `[Nontrivial]`
sharpness witnesses over arbitrary fields under standard Lean axioms:

1. **Multinomial bound (uniform tuple dimensions)**: for any finite linearly ordered index type `ι`
   and skew Bollobás `d`-tuple system `(A i ℓ)_{i ∈ ι, ℓ : Fin d}` with constant component
   dimensions `Module.finrank F (A i ℓ) = a ℓ`,
   `Fintype.card ι ≤ Nat.multinomial Finset.univ a`
   (`Submodule.IsSkewBollobasTuple.card_le_multinomial`), proved over infinite fields via tail-sum
   generic linear projections onto `Fin (∑ r ≥ ℓ, a r) → F`, complementary-degree
   `exteriorPower.wedgePairing`, `LinearIndependent.of_lowerTriangular_pairing`, and
   `Nat.prod_choose_tail_eq_multinomial`, and extended to arbitrary fields via `AlgebraicClosure F`.
2. **Exponential bound (`d ^ dim V`) and automatic finiteness**: whenever `0 < d`, any `ι`-indexed
   skew Bollobás `d`-tuple system in a finite-dimensional `F`-space `V` has finite index type
   (`Submodule.IsSkewBollobasTuple.finite_of_finiteDimensional`) and satisfies
   `Fintype.card ι ≤ d ^ Module.finrank F V` (`Submodule.IsSkewBollobasTuple.card_le_pow_finrank`)
   as well as the corresponding `Nat.card` bounds
   (`Submodule.IsSkewBollobasTuple.natCard_le_multinomial`,
   `Submodule.IsSkewBollobasTuple.natCard_le_pow_finrank`).
3. **Sharpness witnesses**: over any field `F`, `6` coordinate-permutation `3`-tuples in
   `Fin 3 → F` attain `Nat.multinomial Finset.univ ![1, 1, 1] = 6`
   (`Submodule.exists_isSkewBollobasTuple_sharp_multinomial`), and `4` strictly skew coordinate
   `2`-tuples in `Fin 2 → F` attain `2 ^ 2 = 4`
   (`Submodule.exists_isSkewBollobasTuple_sharp_pow_finrank`).

## Main declarations

- `Submodule.IsSkewBollobasTuple.finite_of_finiteDimensional`
- `Submodule.IsSkewBollobasTuple.card_le_multinomial`
- `Submodule.IsSkewBollobasTuple.natCard_le_multinomial`
- `Submodule.IsSkewBollobasTuple.card_le_pow_finrank`
- `Submodule.IsSkewBollobasTuple.natCard_le_pow_finrank`
- `Submodule.exists_isSkewBollobasTuple_sharp_multinomial`
- `Submodule.exists_isSkewBollobasTuple_sharp_pow_finrank`

## References

* Zhiyi Liu, Lihua Feng, Tingzeng Wu, *Bollobás-type inequalities for subspaces via weight
  invariance*, arXiv:2603.25007 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Submodule

section MultinomialInfiniteField

open scoped TensorProduct

private theorem finrank_iSup_subtype_eq_sum {F V κ : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype κ]
    {B : κ → Submodule F V} (hB : iSupIndep B) {P : κ → Prop} [DecidablePred P]
    {a : κ → ℕ} (ha : ∀ k, Module.finrank F (B k) = a k) :
    Module.finrank F ↥(⨆ r : { r : κ // P r }, B r.val) =
      ∑ r ∈ Finset.univ.filter P, a r := by
  classical
  have hB_sub : iSupIndep (fun r : { r : κ // P r } ↦ B r.val) := hB.comp Subtype.val_injective
  rw [(iSupIndep_iff_finrank_iSup_eq_sum _).mp hB_sub]
  calc ∑ r : { r : κ // P r }, Module.finrank F (B r.val)
    _ = ∑ r : { r : κ // P r }, a r.val := Finset.sum_congr rfl fun r _ ↦ ha r.val
    _ = ∑ r ∈ Finset.univ.filter P, a r := by
        simpa using (Finset.sum_subtype (Finset.univ.filter P) (fun r ↦ by simp) a).symm

private theorem card_le_multinomial_of_infinite_succ
    {F V ι : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [LinearOrder ι] [Fintype ι] {d' : ℕ}
    {A : ι → Fin (d' + 1) → Submodule F V} (hA : IsSkewBollobasTuple A)
    {a : Fin (d' + 1) → ℕ} (ha : ∀ i ℓ, Module.finrank F (A i ℓ) = a ℓ) :
    Fintype.card ι ≤ Nat.multinomial Finset.univ a := by
  classical
  let tailSum (k : Fin d') : ℕ :=
    ∑ r ∈ Finset.univ.filter (fun r : Fin (d' + 1) ↦ k.castSucc ≤ r), a r
  let strictTailSum (k : Fin d') : ℕ :=
    ∑ r ∈ Finset.univ.filter (fun r : Fin (d' + 1) ↦ k.castSucc < r), a r
  have hsum_split : ∀ k : Fin d', tailSum k = a k.castSucc + strictTailSum k := by
    intro k
    have hfil :
        Finset.univ.filter (fun r : Fin (d' + 1) ↦ k.castSucc ≤ r) =
          insert k.castSucc (Finset.univ.filter (fun r : Fin (d' + 1) ↦ k.castSucc < r)) := by
      ext r
      simp [le_iff_eq_or_lt, eq_comm]
    have hnot : k.castSucc ∉ Finset.univ.filter (fun r : Fin (d' + 1) ↦ k.castSucc < r) := by
      simp
    simp only [tailSum, strictTailSum, hfil, Finset.sum_insert hnot]
  let S (i : ι) (k : Fin d') : Submodule F V :=
    ⨆ r : { r : Fin (d' + 1) // k.castSucc ≤ r }, A i r.val
  let T (i : ι) (k : Fin d') : Submodule F V :=
    ⨆ r : { r : Fin (d' + 1) // k.castSucc < r }, A i r.val
  have hS_fin : ∀ i k, Module.finrank F ↥(S i k) = tailSum k :=
    fun i k ↦ finrank_iSup_subtype_eq_sum (hA.iSupIndep i) (ha i)
  have hT_fin : ∀ i k, Module.finrank F ↥(T i k) = strictTailSum k :=
    fun i k ↦ finrank_iSup_subtype_eq_sum (hA.iSupIndep i) (ha i)
  have hA_le_S : ∀ i k, A i k.castSucc ≤ S i k := fun i k ↦
    le_iSup (fun r : { r : Fin (d' + 1) // k.castSucc ≤ r } ↦ A i r.val) ⟨k.castSucc, le_rfl⟩
  have hT_le_S : ∀ i k, T i k ≤ S i k := fun i k ↦
    iSup_le fun r ↦ le_iSup (fun s : { s : Fin (d' + 1) // k.castSucc ≤ s } ↦ A i s.val)
      ⟨r.val, r.property.le⟩
  have hsup_eq_S : ∀ i k, A i k.castSucc ⊔ T i k = S i k := by
    intro i k
    refine le_antisymm (sup_le (hA_le_S i k) (hT_le_S i k)) (iSup_le fun r ↦ ?_)
    rcases eq_or_lt_of_le r.property with hEq | hlt
    · rw [← hEq]
      exact le_sup_left
    · exact le_trans (le_iSup (fun s : { s : Fin (d' + 1) // k.castSucc < s } ↦ A i s.val)
        ⟨r.val, hlt⟩) le_sup_right
  have hdisj_AT : ∀ i k, Disjoint (A i k.castSucc) (T i k) := by
    intro i k
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (A i k.castSucc) (T i k)
    rw [hsup_eq_S i k, hS_fin i k, ha i k.castSucc, hT_fin i k, hsum_split k] at hgrass
    have hinf0 : Module.finrank F ↥(A i k.castSucc ⊓ T i k) = 0 := by omega
    exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf0)
  have hex_proj : ∀ k : Fin d', ∃ π : V →ₗ[F] (Fin (tailSum k) → F),
      ∀ i : ι, Set.InjOn π ((S i k : Submodule F V) : Set V) := by
    intro k
    obtain ⟨π, hπ⟩ := LinearMap.exists_injOn_subspaces_of_finrank_eq (s := tailSum k)
      (Finset.univ : Finset ι) (fun i ↦ S i k) (fun i _ ↦ hS_fin i k)
    exact ⟨π, fun i ↦ hπ i (Finset.mem_univ i)⟩
  choose π hπ using hex_proj
  let U : Fin d' → Type _ := fun k ↦ Fin (tailSum k) → F
  let A_slot (i : ι) (k : Fin d') : Submodule F (U k) := (A i k.castSucc).map (π k)
  let T_slot (i : ι) (k : Fin d') : Submodule F (U k) := (T i k).map (π k)
  have hinj_sup : ∀ i k, Set.InjOn (π k)
      (((A i k.castSucc ⊔ T i k : Submodule F V) : Set V)) := by
    intro i k
    rw [hsup_eq_S i k]
    exact hπ k i
  have hdisj' : ∀ i k, Disjoint (A_slot i k) (T_slot i k) := by
    intro i k
    rw [disjoint_iff, eq_bot_iff]
    rintro w ⟨⟨x, hxA, hxw⟩, ⟨y, hyT, hyw⟩⟩
    have hxy : x = y :=
      hinj_sup i k (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hyT) (hxw.trans hyw.symm)
    have hbot : x ∈ A i k.castSucc ⊓ T i k := ⟨hxA, hxy ▸ hyT⟩
    rw [disjoint_iff.mp (hdisj_AT i k), Submodule.mem_bot] at hbot
    rw [← hxw, hbot, map_zero, Submodule.mem_bot]
  have hfin_A' : ∀ i k, Module.finrank F ↥(A_slot i k) = a k.castSucc := by
    intro i k
    have hinj : Function.Injective ((π k).domRestrict (A i k.castSucc)) := by
      intro x y hxy
      exact Subtype.ext (hπ k i (hA_le_S i k x.property) (hA_le_S i k y.property) hxy)
    calc Module.finrank F ↥(A_slot i k)
      _ = Module.finrank F ↥(LinearMap.range ((π k).domRestrict (A i k.castSucc))) :=
          (LinearEquiv.ofEq _ _
            (LinearMap.range_domRestrict (A i k.castSucc) (π k)).symm).finrank_eq
      _ = Module.finrank F ↥(A i k.castSucc) := LinearMap.finrank_range_of_inj hinj
      _ = a k.castSucc := ha i k.castSucc
  have hfin_T' : ∀ i k, Module.finrank F ↥(T_slot i k) = strictTailSum k := by
    intro i k
    have hinj : Function.Injective ((π k).domRestrict (T i k)) := by
      intro x y hxy
      exact Subtype.ext (hπ k i (hT_le_S i k x.property) (hT_le_S i k y.property) hxy)
    calc Module.finrank F ↥(T_slot i k)
      _ = Module.finrank F ↥(LinearMap.range ((π k).domRestrict (T i k))) :=
          (LinearEquiv.ofEq _ _
            (LinearMap.range_domRestrict (T i k) (π k)).symm).finrank_eq
      _ = Module.finrank F ↥(T i k) := LinearMap.finrank_range_of_inj hinj
      _ = strictTailSum k := hT_fin i k
  have hnot_disj' : ∀ ⦃i j : ι⦄, i < j → ∃ k : Fin d', ¬ Disjoint (A_slot i k) (T_slot j k) := by
    intro i j hij
    obtain ⟨p, q, hpq, hnd⟩ := hA.exists_lt_not_disjoint hij
    have hp_lt : p.val < d' := by
      have hq_le : q.val ≤ d' := Nat.lt_succ_iff.mp q.isLt
      exact Nat.lt_of_lt_of_le hpq hq_le
    let k : Fin d' := ⟨p.val, hp_lt⟩
    have hkp : k.castSucc = p := Fin.ext rfl
    have hkq : k.castSucc < q := hkp ▸ hpq
    have hne : A i p ⊓ A j q ≠ ⊥ := disjoint_iff.not.mp hnd
    obtain ⟨v, ⟨hvA, hvB⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvS : v ∈ S i k := hA_le_S i k (hkp ▸ hvA)
    have hvT : v ∈ T j k :=
      le_iSup (fun s : { s : Fin (d' + 1) // k.castSucc < s } ↦ A j s.val) ⟨q, hkq⟩ hvB
    have hπv0 : π k v ≠ 0 := fun h0 ↦
      hv0 (hπ k i hvS (S i k).zero_mem (h0.trans (map_zero (π k)).symm))
    refine ⟨k, fun hdisj ↦ hπv0 ?_⟩
    have hmem : π k v ∈ A_slot i k ⊓ T_slot j k :=
      ⟨Submodule.mem_map_of_mem (hkp ▸ hvA), Submodule.mem_map_of_mem hvT⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    exact hmem
  have hU_fin : ∀ k : Fin d', Module.finrank F (U k) = a k.castSucc + strictTailSum k := by
    intro k
    rw [Module.finrank_fin_fun, hsum_split k]
  have hvol_dim : ∀ k : Fin d',
      Module.finrank F (⋀[F]^(Module.finrank F (U k)) (U k)) = Module.finrank F F := by
    intro k
    rw [exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self]
  let vol : ∀ k : Fin d', ⋀[F]^(Module.finrank F (U k)) (U k) ≃ₗ[F] F :=
    fun k ↦ LinearEquiv.ofFinrankEq _ _ (hvol_dim k)
  let bA : ∀ (i : ι) (k : Fin d'), Module.Basis (Fin (a k.castSucc)) F ↥(A_slot i k) :=
    fun i k ↦ Module.finBasisOfFinrankEq F ↥(A_slot i k) (hfin_A' i k)
  let bT : ∀ (j : ι) (k : Fin d'), Module.Basis (Fin (strictTailSum k)) F ↥(T_slot j k) :=
    fun j k ↦ Module.finBasisOfFinrankEq F ↥(T_slot j k) (hfin_T' j k)
  let ωA : ∀ (i : ι) (k : Fin d'), ⋀[F]^(a k.castSucc) (U k) :=
    fun i k ↦ exteriorPower.ιMulti F (a k.castSucc) fun r ↦ (bA i k r : U k)
  let ωT : ∀ (j : ι) (k : Fin d'), ⋀[F]^(strictTailSum k) (U k) :=
    fun j k ↦ exteriorPower.ιMulti F (strictTailSum k) fun r ↦ (bT j k r : U k)
  let x : ι → ⨂[F] k : Fin d', ⋀[F]^(a k.castSucc) (U k) :=
    fun i ↦ PiTensorProduct.tprod F (ωA i)
  let y : ι → ⨂[F] k : Fin d', ⋀[F]^(strictTailSum k) (U k) :=
    fun j ↦ PiTensorProduct.tprod F (ωT j)
  let Φ : (⨂[F] k : Fin d', ⋀[F]^(a k.castSucc) (U k)) →ₗ[F]
      (⨂[F] k : Fin d', ⋀[F]^(strictTailSum k) (U k)) →ₗ[F] F :=
    PiTensorProduct.dualDistrib ∘ₗ
      PiTensorProduct.map fun k ↦ exteriorPower.wedgePairing (vol k) (hU_fin k).symm
  have hpair : ∀ i j : ι, Φ (x i) (y j) =
      ∏ k : Fin d', exteriorPower.wedgePairing (vol k) (hU_fin k).symm (ωA i k) (ωT j k) := by
    intro i j
    simp only [Φ, x, y, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.dualDistrib_apply]
  have hli : LinearIndependent F x := by
    refine LinearIndependent.of_lowerTriangular_pairing Φ (x := x) (y := y)
      (fun i ↦ ?_) fun i j hij ↦ ?_
    · rw [hpair i i, Finset.prod_ne_zero_iff]
      intro k _
      exact (exteriorPower.wedgePairing_ιMulti_ne_zero_iff (vol k) (hU_fin k).symm
        (bA i k) (bT i k)).mpr (hdisj' i k)
    · obtain ⟨k, hk⟩ := hnot_disj' hij
      have hk0 : exteriorPower.wedgePairing (vol k) (hU_fin k).symm (ωA i k) (ωT j k) = 0 :=
        not_ne_iff.mp ((exteriorPower.wedgePairing_ιMulti_ne_zero_iff (vol k) (hU_fin k).symm
          (bA i k) (bT j k)).not.mpr hk)
      rw [hpair i j]
      exact Finset.prod_eq_zero (Finset.mem_univ k) hk0
  have : Module.Finite F (⨂[F] k : Fin d', ⋀[F]^(a k.castSucc) (U k)) :=
    Module.Finite.of_basis
      (Basis.piTensorProduct fun k ↦ Module.finBasis F (⋀[F]^(a k.castSucc) (U k)))
  calc Fintype.card ι
    _ ≤ Module.finrank F (⨂[F] k : Fin d', ⋀[F]^(a k.castSucc) (U k)) :=
        hli.fintype_card_le_finrank
    _ = ∏ k : Fin d', (Module.finrank F (U k)).choose (a k.castSucc) :=
        PiTensorProduct.finrank_exteriorPower
    _ = ∏ k : Fin d', (tailSum k).choose (a k.castSucc) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [Module.finrank_fin_fun]
    _ = Nat.multinomial Finset.univ a := Nat.prod_choose_tail_eq_multinomial a

end MultinomialInfiniteField

section ScalarExtension

private theorem linearIndependent_map_ringHom
    {F K : Type*} [Field F] [Field K] (σ : F →+* K) {m N : ℕ}
    {v : Fin m → Fin N → F} (hv : LinearIndependent F v) :
    LinearIndependent K (fun j k ↦ σ (v j k)) := by
  have hneF : exteriorPower.ιMulti F m v ≠ 0 := (exteriorPower.ιMulti_ne_zero_iff v).2 hv
  let bF := (Pi.basisFun F (Fin N)).exteriorPower m
  let bK := (Pi.basisFun K (Fin N)).exteriorPower m
  have hreprF : bF.repr (exteriorPower.ιMulti F m v) ≠ 0 :=
    fun h0 ↦ hneF (bF.repr.injective (by simpa using h0))
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hreprF
  rw [zero_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti] at hs
  simp only [Module.Basis.coord_apply, Pi.basisFun_repr] at hs
  have hsK : bK.repr (exteriorPower.ιMulti K m (fun j k ↦ σ (v j k))) s ≠ 0 := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    simp only [Module.Basis.coord_apply, Pi.basisFun_repr]
    have hmat :
        (Matrix.of fun i j : Fin m ↦ σ (v i (Set.powersetCard.ofFinEmbEquiv.symm s j))) =
          σ.mapMatrix (Matrix.of fun i j : Fin m ↦
            v i (Set.powersetCard.ofFinEmbEquiv.symm s j)) := by
      ext i j
      simp
    rw [hmat, ← σ.map_det]
    exact (map_ne_zero σ).2 hs
  have hneK : exteriorPower.ιMulti K m (fun j k ↦ σ (v j k)) ≠ 0 :=
    fun h0 ↦ hsK (by simp [h0])
  exact (exteriorPower.ιMulti_ne_zero_iff _).1 hneK

private theorem exists_skewBollobasTuple_map_ringHom
    {F K : Type*} [Field F] [Field K] (σ : F →+* K) {m d N : ℕ}
    {A : Fin m → Fin d → Submodule F (Fin N → F)} (hA : IsSkewBollobasTuple A)
    {a : Fin d → ℕ} (ha : ∀ i ℓ, Module.finrank F (A i ℓ) = a ℓ) :
    ∃ AK : Fin m → Fin d → Submodule K (Fin N → K),
      IsSkewBollobasTuple AK ∧ ∀ i ℓ, Module.finrank K (AK i ℓ) = a ℓ := by
  let bA : ∀ (i : Fin m) (ℓ : Fin d), Module.Basis (Fin (a ℓ)) F ↥(A i ℓ) :=
    fun i ℓ ↦ (Module.finBasis F ↥(A i ℓ)).reindex (finCongr (ha i ℓ))
  let uF : Fin m → ∀ ℓ : Fin d, Fin (a ℓ) → Fin N → F := fun i ℓ r ↦ (bA i ℓ r : Fin N → F)
  let uK : Fin m → ∀ ℓ : Fin d, Fin (a ℓ) → Fin N → K := fun i ℓ r k ↦ σ (uF i ℓ r k)
  let AK : Fin m → Fin d → Submodule K (Fin N → K) :=
    fun i ℓ ↦ Submodule.span K (Set.range (uK i ℓ))
  have hli_totK : ∀ i : Fin m,
      LinearIndependent K (fun p : (Σ ℓ : Fin d, Fin (a ℓ)) ↦ uK i p.1 p.2) := by
    intro i
    have hli_totF :
        LinearIndependent F (fun p : (Σ ℓ : Fin d, Fin (a ℓ)) ↦ uF i p.1 p.2) := by
      let w : ∀ ℓ : Fin d, Fin (a ℓ) → A i ℓ := fun ℓ r ↦ bA i ℓ r
      have hcoe : (fun p : (Σ ℓ : Fin d, Fin (a ℓ)) ↦ uF i p.1 p.2) =
          DirectSum.coeLinearMap (A i) ∘
            fun p : (Σ ℓ : Fin d, Fin (a ℓ)) ↦
              DirectSum.lof F (Fin d) (fun ℓ ↦ A i ℓ) p.1 (w p.1 p.2) :=
        funext fun p ↦ (DirectSum.coeLinearMap_lof (A i) p.1 (w p.1 p.2)).symm
      rw [hcoe, (DirectSum.coeLinearMap (A i)).linearIndependent_iff_of_injOn
        (hA.iSupIndep i).dfinsupp_lsum_injective.injOn]
      exact (DFinsupp.linearIndependent_single_iff w).2 fun ℓ ↦ (bA i ℓ).linearIndependent
    let M : ℕ := Fintype.card (Σ ℓ : Fin d, Fin (a ℓ))
    let e : Fin M ≃ (Σ ℓ : Fin d, Fin (a ℓ)) := (Fintype.equivFin _).symm
    have hli_finF : LinearIndependent F (fun t : Fin M ↦ uF i (e t).1 (e t).2) :=
      hli_totF.comp e e.injective
    have hli_finK : LinearIndependent K (fun t : Fin M ↦ uK i (e t).1 (e t).2) :=
      linearIndependent_map_ringHom σ hli_finF
    have hcomp_eq :
        (fun p : (Σ ℓ : Fin d, Fin (a ℓ)) ↦ uK i p.1 p.2) =
          (fun t : Fin M ↦ uK i (e t).1 (e t).2) ∘ e.symm :=
      funext fun p ↦ by
        simp only [Function.comp_apply]
        rw [Equiv.apply_symm_apply]
    rw [hcomp_eq]
    exact hli_finK.comp e.symm e.symm.injective
  have hli_slot : ∀ i ℓ, LinearIndependent K (uK i ℓ) := fun i ℓ ↦
    (hli_totK i).comp (fun r : Fin (a ℓ) ↦ ⟨ℓ, r⟩) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have hfin_AK : ∀ i ℓ, Module.finrank K (AK i ℓ) = a ℓ := fun i ℓ ↦ by
    rw [finrank_span_eq_card (hli_slot i ℓ), Fintype.card_fin]
  have hiSup_span : ∀ i : Fin m,
      (⨆ ℓ : Fin d, AK i ℓ) =
        Submodule.span K (Set.range fun p : (Σ ℓ : Fin d, Fin (a ℓ)) ↦ uK i p.1 p.2) := by
    intro i
    refine le_antisymm (iSup_le fun ℓ ↦ Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨r, rfl⟩
      exact ⟨⟨ℓ, r⟩, rfl⟩
    · rintro _ ⟨⟨ℓ, r⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem ℓ (Submodule.subset_span ⟨r, rfl⟩)
  have hindep_AK : ∀ i : Fin m, iSupIndep (AK i) := by
    intro i
    rw [iSupIndep_iff_finrank_iSup_eq_sum, hiSup_span i, finrank_span_eq_card (hli_totK i),
      Fintype.card_sigma]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Fintype.card_fin, hfin_AK i ℓ]
  have hlt_AK : ∀ ⦃i j : Fin m⦄, i < j → ∃ p q, p < q ∧ ¬ Disjoint (AK i p) (AK j q) := by
    intro i j hij
    obtain ⟨p, q, hpq, hnd⟩ := hA.exists_lt_not_disjoint hij
    rw [disjoint_iff] at hnd
    obtain ⟨x, ⟨hxA, hxB⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnd
    let xK : Fin N → K := fun k ↦ σ (x k)
    have hxK_ne : xK ≠ 0 := fun h0 ↦ hx0 <| by
      ext k
      exact σ.injective (by simpa [xK] using congr_fun h0 k)
    have hxK_A : xK ∈ AK i p := by
      let xA : ↥(A i p) := ⟨x, hxA⟩
      have hsum : x = ∑ r : Fin (a p), (bA i p).repr xA r • uF i p r := by
        have hrepr := congrArg (A i p).subtype ((bA i p).sum_repr xA).symm
        rw [map_sum] at hrepr
        exact hrepr
      have hxK_eq : xK = ∑ r : Fin (a p), σ ((bA i p).repr xA r) • uK i p r := by
        ext k
        have hk := congr_fun hsum k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        simpa [xK, uK, map_sum, map_mul] using congrArg σ hk
      rw [hxK_eq]
      exact (AK i p).sum_mem fun r _ ↦ (AK i p).smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    have hxK_B : xK ∈ AK j q := by
      let xB : ↥(A j q) := ⟨x, hxB⟩
      have hsum : x = ∑ r : Fin (a q), (bA j q).repr xB r • uF j q r := by
        have hrepr := congrArg (A j q).subtype ((bA j q).sum_repr xB).symm
        rw [map_sum] at hrepr
        exact hrepr
      have hxK_eq : xK = ∑ r : Fin (a q), σ ((bA j q).repr xB r) • uK j q r := by
        ext k
        have hk := congr_fun hsum k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        simpa [xK, uK, map_sum, map_mul] using congrArg σ hk
      rw [hxK_eq]
      exact (AK j q).sum_mem fun r _ ↦ (AK j q).smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    exact ⟨p, q, hpq, fun hdisj ↦ hxK_ne (Submodule.disjoint_def.1 hdisj xK hxK_A hxK_B)⟩
  exact ⟨AK, isSkewBollobasTuple_iff.2 ⟨hindep_AK, hlt_AK⟩, hfin_AK⟩

end ScalarExtension

section Bounds

private theorem card_le_multinomial_fin
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {m d : ℕ} {A : Fin m → Fin d → Submodule F V} (hA : IsSkewBollobasTuple A)
    {a : Fin d → ℕ} (ha : ∀ i ℓ, Module.finrank F (A i ℓ) = a ℓ) :
    m ≤ Nat.multinomial Finset.univ a := by
  cases d with
  | zero =>
    have hsub : Subsingleton (Fin m) := ⟨fun i j ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · obtain ⟨p, _, _, _⟩ := hA.exists_lt_not_disjoint hlt
        exact Fin.elim0 p
      · rfl
      · obtain ⟨p, _, _, _⟩ := hA.exists_lt_not_disjoint hgt
        exact Fin.elim0 p⟩
    have hm1 : m ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
    simpa [Nat.multinomial, Nat.div_self (Nat.factorial_pos _)] using hm1
  | succ d' =>
    let N := Module.finrank F V
    let eV : V ≃ₗ[F] (Fin N → F) := (Module.finBasis F V).equivFun
    let A₁ : Fin m → Fin (d' + 1) → Submodule F (Fin N → F) :=
      fun i ℓ ↦ (A i ℓ).map eV.toLinearMap
    have hA₁ : IsSkewBollobasTuple A₁ := hA.map_of_injOn eV.toLinearMap fun _ ↦ eV.injective.injOn
    have ha₁ : ∀ i ℓ, Module.finrank F (A₁ i ℓ) = a ℓ := fun i ℓ ↦ by
      rw [LinearEquiv.finrank_map_eq, ha i ℓ]
    obtain ⟨AK, hAK, haK⟩ :=
      exists_skewBollobasTuple_map_ringHom (algebraMap F (AlgebraicClosure F)) hA₁ ha₁
    simpa using card_le_multinomial_of_infinite_succ hAK haK

/-- **Multinomial Bound for Skew Bollobás Subspace Tuples**: over any field `F` inside a
finite-dimensional vector space `V`, any finite linearly ordered skew Bollobás `d`-tuple system
`(A i ℓ)` with uniform component dimensions `Module.finrank F (A i ℓ) = a ℓ` satisfies
`Fintype.card ι ≤ Nat.multinomial Finset.univ a`. -/
theorem IsSkewBollobasTuple.card_le_multinomial
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LinearOrder ι] [Fintype ι] {d : ℕ} {A : ι → Fin d → Submodule F V}
    (hA : IsSkewBollobasTuple A) {a : Fin d → ℕ}
    (ha : ∀ i ℓ, Module.finrank F (A i ℓ) = a ℓ) :
    Fintype.card ι ≤ Nat.multinomial Finset.univ a := by
  let e : Fin (Fintype.card ι) ≃o ↥(Finset.univ : Finset ι) :=
    (Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ
  let g : Fin (Fintype.card ι) → ι := fun k ↦ (e k).val
  have hg : StrictMono g := fun _ _ hlt ↦ Subtype.mk_lt_mk.1 (e.strictMono hlt)
  exact card_le_multinomial_fin (hA.comp_strictMono hg) fun k ℓ ↦ ha (g k) ℓ

private theorem card_le_pow_finrank_fin
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {m d : ℕ} (hd : 0 < d) {A : Fin m → Fin d → Submodule F V}
    (hA : IsSkewBollobasTuple A) :
    m ≤ d ^ Module.finrank F V := by
  classical
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl 0 hd)
  | succ d' =>
    let last : Fin (d' + 1) := Fin.last d'
    choose C hC using fun i : Fin m ↦ Submodule.exists_isCompl (⨆ ℓ : Fin (d' + 1), A i ℓ)
    let A' (i : Fin m) (ℓ : Fin (d' + 1)) : Submodule F V :=
      if ℓ = last then A i ℓ ⊔ C i else A i ℓ
    have hA_le : ∀ i ℓ, A i ℓ ≤ A' i ℓ := fun i ℓ ↦ by
      dsimp only [A']
      split_ifs
      · exact le_sup_left
      · exact le_rfl
    have hindep' : ∀ i : Fin m, iSupIndep (A' i) := by
      intro i
      rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s v hv hsum ℓ₀ hℓ₀
      let vLast : V := if hlast : last ∈ s then v last else 0
      have hvLast_mem : vLast ∈ A i last ⊔ C i := by
        by_cases hlast : last ∈ s
        · simpa [vLast, hlast, A'] using hv last hlast
        · simp [vLast, hlast]
      obtain ⟨u, huA, c, hcC, huc⟩ := Submodule.mem_sup.mp hvLast_mem
      let w : Fin (d' + 1) → V := fun ℓ ↦ if ℓ = last then u else v ℓ
      have hw_mem : ∀ ℓ ∈ s, w ℓ ∈ A i ℓ := by
        intro ℓ hℓ
        dsimp only [w]
        split_ifs with hEq
        · exact hEq ▸ huA
        · simpa [A', hEq] using hv ℓ hℓ
      let c' : V := if last ∈ s then c else 0
      have hc'C : c' ∈ C i := by
        dsimp only [c']
        split_ifs
        · exact hcC
        · exact (C i).zero_mem
      have hsum_eq : (∑ ℓ ∈ s, w ℓ) + c' = 0 := by
        by_cases hlast : last ∈ s
        · have hw_last : w last = u := by simp [w]
          have hsum_erase : ∑ ℓ ∈ s.erase last, w ℓ = ∑ ℓ ∈ s.erase last, v ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [w, (Finset.mem_erase.mp hℓ).1]
          have hc'_eq : c' = c := by simp [c', hlast]
          have hvLast_eq : vLast = v last := by simp [vLast, hlast]
          rw [hc'_eq, ← Finset.add_sum_erase s w hlast, hw_last, hsum_erase, add_right_comm, huc,
            hvLast_eq, Finset.add_sum_erase s v hlast, hsum]
        · have hc'_eq : c' = 0 := by simp [c', hlast]
          have hsum_w : ∑ ℓ ∈ s, w ℓ = ∑ ℓ ∈ s, v ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [w, show ℓ ≠ last from fun h ↦ hlast (h ▸ hℓ)]
          rw [hc'_eq, add_zero, hsum_w, hsum]
      have hsum_mem : (∑ ℓ ∈ s, w ℓ) ∈ ⨆ ℓ, A i ℓ :=
        Submodule.sum_mem _ fun ℓ hℓ ↦ Submodule.mem_iSup_of_mem ℓ (hw_mem ℓ hℓ)
      have hsum_neg : (∑ ℓ ∈ s, w ℓ) = -c' := eq_neg_of_add_eq_zero_left hsum_eq
      have hc'_bot : -c' ∈ (⨆ ℓ, A i ℓ) ⊓ C i := ⟨hsum_neg ▸ hsum_mem, (C i).neg_mem hc'C⟩
      rw [disjoint_iff.mp (hC i).disjoint, Submodule.mem_bot] at hc'_bot
      have hw_sum0 : ∑ ℓ ∈ s, w ℓ = 0 := hsum_neg.trans hc'_bot
      have hw0 : w ℓ₀ = 0 :=
        (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (hA.iSupIndep i) s w hw_mem hw_sum0
          ℓ₀ hℓ₀
      by_cases hℓ_last : ℓ₀ = last
      · subst hℓ_last
        have hif : last ∈ s := hℓ₀
        have hc0 : c = 0 := by
          have : -c = 0 := by simpa [c', hif] using hc'_bot
          exact neg_eq_zero.mp this
        have hu0 : u = 0 := by simpa [w] using hw0
        have hvLast_eq : vLast = v last := by simp [vLast, hif]
        rw [← hvLast_eq, ← huc, hu0, hc0, add_zero]
      · simpa [w, hℓ_last] using hw0
    have hA' : IsSkewBollobasTuple A' := by
      refine isSkewBollobasTuple_iff.2 ⟨hindep', fun i j hij ↦ ?_⟩
      obtain ⟨p, q, hpq, hnd⟩ := hA.exists_lt_not_disjoint hij
      exact ⟨p, q, hpq, fun hdisj ↦ hnd (hdisj.mono (hA_le i p) (hA_le j q))⟩
    have hiSup_top : ∀ i : Fin m, (⨆ ℓ : Fin (d' + 1), A' i ℓ) = ⊤ := by
      intro i
      refine eq_top_iff.mpr ?_
      rw [← (hC i).sup_eq_top]
      have hCA : C i ≤ A' i last := by
        have hEq : A' i last = A i last ⊔ C i := by simp [A']
        rw [hEq]
        exact le_sup_right
      exact sup_le (iSup_le fun ℓ ↦ le_trans (hA_le i ℓ) (le_iSup (A' i) ℓ))
        (le_trans hCA (le_iSup (A' i) last))
    have hsum_dim : ∀ i : Fin m,
        ∑ ℓ : Fin (d' + 1), Module.finrank F (A' i ℓ) = Module.finrank F V := by
      intro i
      rw [← (iSupIndep_iff_finrank_iSup_eq_sum (A' i)).mp (hindep' i), hiSup_top i, finrank_top]
    let anti : Finset (Fin (d' + 1) → ℕ) := Finset.piAntidiag Finset.univ (Module.finrank F V)
    let fiber (a : Fin (d' + 1) → ℕ) : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ (fun ℓ ↦ Module.finrank F (A' i ℓ)) = a
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (fun ℓ ↦ Module.finrank F (A' i ℓ)) ∈ anti := fun i _ ↦
      Finset.mem_piAntidiag.mpr ⟨hsum_dim i, fun _ _ ↦ Finset.mem_univ _⟩
    have hfiber_le : ∀ a ∈ anti, (fiber a).card ≤ Nat.multinomial Finset.univ a := by
      intro a _
      let e := (fiber a).orderIsoOfFin rfl
      let g : Fin (fiber a).card → Fin m := fun k ↦ (e k).val
      have hg : StrictMono g := fun _ _ hlt ↦ Subtype.mk_lt_mk.1 (e.strictMono hlt)
      refine card_le_multinomial_fin (hA'.comp_strictMono hg) fun k ℓ ↦ ?_
      have hk_mem : g k ∈ fiber a := (e k).property
      exact congrFun (Finset.mem_filter.mp hk_mem).2 ℓ
    calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ = ∑ a ∈ anti, (fiber a).card := by
          simpa [fiber] using Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ a ∈ anti, Nat.multinomial Finset.univ a :=
          Finset.sum_le_sum fun a ha ↦ hfiber_le a ha
      _ = ∑ a ∈ anti, Nat.multinomial Finset.univ a * ∏ _ℓ : Fin (d' + 1), (1 : ℕ) ^ a _ℓ := by
          simp
      _ = (∑ _ℓ : Fin (d' + 1), (1 : ℕ)) ^ Module.finrank F V :=
          (Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun _ ↦ 1) (Module.finrank F V)).symm
      _ = (d' + 1) ^ Module.finrank F V := by simp

/-- Any linearly ordered index type `ι` carrying a skew Bollobás `d`-tuple system of subspaces in
a finite-dimensional `F`-vector space `V` is automatically `Finite`. -/
theorem IsSkewBollobasTuple.finite_of_finiteDimensional
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LinearOrder ι] {d : ℕ} {A : ι → Fin d → Submodule F V}
    (hA : IsSkewBollobasTuple A) : Finite ι := by
  cases d with
  | zero =>
    have hsub : Subsingleton ι := ⟨fun i j ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · obtain ⟨p, _, _, _⟩ := hA.exists_lt_not_disjoint hlt
        exact Fin.elim0 p
      · rfl
      · obtain ⟨p, _, _, _⟩ := hA.exists_lt_not_disjoint hgt
        exact Fin.elim0 p⟩
    exact inferInstance
  | succ d' =>
    by_contra hinf
    have : Infinite ι := not_finite_iff_infinite.mp hinf
    let M : ℕ := (d' + 1) ^ Module.finrank F V + 1
    obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq ι M
    let e := S.orderIsoOfFin hS
    let g : Fin M → ι := fun k ↦ (e k).val
    have hg : StrictMono g := fun _ _ hlt ↦ Subtype.mk_lt_mk.1 (e.strictMono hlt)
    have hle := card_le_pow_finrank_fin (Nat.succ_pos d') (hA.comp_strictMono hg)
    rw [Nat.succ_eq_add_one] at hle
    omega

/-- **Exponential Bound for Skew Bollobás Subspace Tuples**: for `0 < d`, any finite linearly
ordered skew Bollobás `d`-tuple system `(A i ℓ)` in a finite-dimensional `F`-vector space `V`
satisfies `Fintype.card ι ≤ d ^ Module.finrank F V`. -/
theorem IsSkewBollobasTuple.card_le_pow_finrank
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LinearOrder ι] [Fintype ι] {d : ℕ} (hd : 0 < d) {A : ι → Fin d → Submodule F V}
    (hA : IsSkewBollobasTuple A) :
    Fintype.card ι ≤ d ^ Module.finrank F V := by
  let e := (Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ
  let g : Fin (Fintype.card ι) → ι := fun k ↦ (e k).val
  have hg : StrictMono g := fun _ _ hlt ↦ Subtype.mk_lt_mk.1 (e.strictMono hlt)
  exact card_le_pow_finrank_fin hd (hA.comp_strictMono hg)

/-- `Nat.card` form of `Submodule.IsSkewBollobasTuple.card_le_multinomial` without requiring a
prior `[Fintype ι]` instance. -/
theorem IsSkewBollobasTuple.natCard_le_multinomial
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LinearOrder ι] {d : ℕ} {A : ι → Fin d → Submodule F V}
    (hA : IsSkewBollobasTuple A) {a : Fin d → ℕ}
    (ha : ∀ i ℓ, Module.finrank F (A i ℓ) = a ℓ) :
    Nat.card ι ≤ Nat.multinomial Finset.univ a := by
  have : Finite ι := hA.finite_of_finiteDimensional
  let : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact hA.card_le_multinomial ha

/-- `Nat.card` form of `Submodule.IsSkewBollobasTuple.card_le_pow_finrank` without requiring a
prior `[Fintype ι]` instance. -/
theorem IsSkewBollobasTuple.natCard_le_pow_finrank
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LinearOrder ι] {d : ℕ} (hd : 0 < d) {A : ι → Fin d → Submodule F V}
    (hA : IsSkewBollobasTuple A) :
    Nat.card ι ≤ d ^ Module.finrank F V := by
  have : Finite ι := hA.finite_of_finiteDimensional
  let : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact hA.card_le_pow_finrank hd

end Bounds

section SharpnessWitnesses

private def permThreeList : Fin 6 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2]
  | 1 => ![0, 2, 1]
  | 2 => ![1, 0, 2]
  | 3 => ![1, 2, 0]
  | 4 => ![2, 0, 1]
  | 5 => ![2, 1, 0]

private theorem permThreeList_inj (i : Fin 6) : Function.Injective (permThreeList i) := by
  fin_cases i <;> decide

private theorem permThreeList_lt (i j : Fin 6) (hij : i < j) :
    ∃ p q : Fin 3, p < q ∧ permThreeList i p = permThreeList j q := by
  revert i j hij
  decide

/-- Sharpness witness for `Submodule.IsSkewBollobasTuple.card_le_multinomial` over any field `F`:
in `Fin 3 → F` with `a = ![1, 1, 1]`, six ordered triples of coordinate lines form a skew Bollobás
tuple system attaining `Nat.multinomial Finset.univ ![1, 1, 1] = 6`. -/
theorem exists_isSkewBollobasTuple_sharp_multinomial (F : Type*) [Field F] :
    ∃ (A : Fin 6 → Fin 3 → Submodule F (Fin 3 → F)) (a : Fin 3 → ℕ),
      a = ![1, 1, 1] ∧
        IsSkewBollobasTuple A ∧
        (∀ i ℓ, Module.finrank F (A i ℓ) = a ℓ) ∧
        Fintype.card (Fin 6) = Nat.multinomial Finset.univ a := by
  let b := Pi.basisFun F (Fin 3)
  let A : Fin 6 → Fin 3 → Submodule F (Fin 3 → F) :=
    fun i ℓ ↦ Submodule.span F {b (permThreeList i ℓ)}
  have hsingle_ne : ∀ r : Fin 3, (b r : Fin 3 → F) ≠ 0 := fun r ↦ b.ne_zero r
  have hindep : ∀ i : Fin 6, iSupIndep (A i) := by
    intro i
    let v : Fin 3 → (Fin 3 → F) := fun ℓ ↦ b (permThreeList i ℓ)
    have hv_li : LinearIndependent F v :=
      b.linearIndependent.comp (permThreeList i) (permThreeList_inj i)
    have hsp : iSupIndep (fun ℓ ↦ Submodule.span F {v ℓ}) := hv_li.iSupIndep_span_singleton
    exact hsp
  have hlt : ∀ ⦃i j : Fin 6⦄, i < j → ∃ p q, p < q ∧ ¬ Disjoint (A i p) (A j q) := by
    intro i j hij
    obtain ⟨p, q, hpq, heq⟩ := permThreeList_lt i j hij
    refine ⟨p, q, hpq, fun hdisj ↦ hsingle_ne (permThreeList i p) ?_⟩
    have hmem : b (permThreeList i p) ∈ A i p ⊓ A j q :=
      ⟨Submodule.subset_span rfl, heq ▸ Submodule.subset_span rfl⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    exact hmem
  refine ⟨A, ![1, 1, 1], rfl, isSkewBollobasTuple_iff.2 ⟨hindep, hlt⟩, fun i ℓ ↦ ?_, by decide⟩
  rw [finrank_span_singleton (hsingle_ne _)]
  fin_cases ℓ <;> rfl

private def binPart : Fin 4 → Fin 2 → Finset (Fin 2)
  | 0 => ![{0, 1}, ∅]
  | 1 => ![{0}, {1}]
  | 2 => ![{1}, {0}]
  | 3 => ![∅, {0, 1}]

private theorem binPart_pairwise (i : Fin 4) :
    Pairwise fun p q : Fin 2 ↦ Disjoint (binPart i p) (binPart i q) := by
  fin_cases i <;> intro p q hpq <;> revert p q hpq <;> decide

private theorem binPart_skew (i j : Fin 4) (hij : i < j) :
    ¬ Disjoint (binPart i 0) (binPart j 1) := by
  revert i j hij
  decide

private theorem binPart_non_symm : Disjoint (binPart 2 0) (binPart 0 1) := by
  decide

/-- Sharpness witness for `Submodule.IsSkewBollobasTuple.card_le_pow_finrank` over any field `F`:
in `Fin 2 → F` (`d = 2, n = 2`), four strictly skew coordinate `2`-tuples form a skew Bollobás
tuple system attaining `2 ^ 2 = 4`. -/
theorem exists_isSkewBollobasTuple_sharp_pow_finrank (F : Type*) [Field F] :
    ∃ A : Fin 4 → Fin 2 → Submodule F (Fin 2 → F),
      IsSkewBollobasTuple A ∧
        (∃ i j : Fin 4, i < j ∧ Disjoint (A j 0) (A i 1)) ∧
        Fintype.card (Fin 4) = 2 ^ Module.finrank F (Fin 2 → F) := by
  let b := Pi.basisFun F (Fin 2)
  let A : Fin 4 → Fin 2 → Submodule F (Fin 2 → F) :=
    fun i ℓ ↦ Submodule.span F (b '' (binPart i ℓ : Set (Fin 2)))
  have hweak : Finset.IsWeakBollobasTuple binPart := by
    refine Finset.isWeakBollobasTuple_iff.2 ⟨binPart_pairwise, fun i j hij ↦ ?_⟩
    exact ⟨0, 1, by decide, binPart_skew i j hij⟩
  have hsub_weak := hweak.submodule_span b
  have hlt : ∀ ⦃i j : Fin 4⦄, i < j → ∃ p q, p < q ∧ ¬ Disjoint (A i p) (A j q) := by
    intro i j hij
    obtain ⟨x, hx0, hx1⟩ := Finset.not_disjoint_iff.mp (binPart_skew i j hij)
    refine ⟨0, 1, by decide, fun hdisj ↦ b.ne_zero x ?_⟩
    have hmem : b x ∈ A i 0 ⊓ A j 1 :=
      ⟨Submodule.subset_span (Set.mem_image_of_mem b hx0),
        Submodule.subset_span (Set.mem_image_of_mem b hx1)⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    exact hmem
  have hns : Disjoint (A 2 0) (A 0 1) :=
    b.linearIndependent.disjoint_span_image (Finset.disjoint_coe.mpr binPart_non_symm)
  refine ⟨A, isSkewBollobasTuple_iff.2 ⟨hsub_weak.iSupIndep, hlt⟩, ⟨0, 2, by decide, hns⟩, ?_⟩
  rw [Module.finrank_fin_fun]
  decide

end SharpnessWitnesses

end Submodule
