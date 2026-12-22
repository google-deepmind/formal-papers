/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronMacLane
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPBasis

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronKunz
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPowerSeries
import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.LocalRing.CoefficientField

/-!
# Cotangent Independence, `p`-Basis Decomposition, and Characteristic `p` Case I

This module establishes the `p`-basis power series decomposition for complete regular local
`k`-algebras in characteristic `p` and proves Case I (`r < d + 1`) of the characteristic-`p`
inductive step for Néron–Popescu general desingularization:
1. `exists_purelyInseparable_pRoots`: iterated `AdjoinRoot (X ^ p - C u)` for a `p`-independent
   list, with universal property for arbitrary commutative `F`-algebras.
2. `cotangent_linearIndep_of_pIndep`: cotangent-space linear independence via `TrivSqZeroExt`.
3. `exists_pBasis_mvPowerSeries_decomp`: Cohen power-series decomposition adapted to a `p`-basis.
4. `hasSmoothFactorization_charP_caseI`: Case I (`r < d + 1`) of the characteristic-`p` step.
-/

public section

universe u

open scoped TensorProduct Polynomial
open IsLocalRing

namespace Algebra

/-! ### Section 3: Cotangent Linear Independence and `p`-Basis Power Series Decomposition -/

section CotangentIndependence

/-- Iterated `AdjoinRoot (X ^ p - C u)` for a `p`-independent `Nodup` list `l : List F`.
Produces a finite purely inseparable field extension `L / F` generated as a ring over `F` by
`p`-th roots `ρ x` (`x ∈ l`), satisfying the universal property for ANY `F`-algebra `E`. -/
theorem exists_purelyInseparable_pRoots {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (l : List F) (hl_nd : l.Nodup) (hl_pi : PIndep p F {x | x ∈ l}) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L),
      Module.Finite F L ∧ IsPurelyInseparable F L ∧
      ∃ ρ : F → L,
        (∀ x ∈ l, (ρ x) ^ p = algebraMap F L x) ∧
        (∀ z : L, ∃ c ∈ adjoinPow p F {x | x ∈ l}, z ^ p = algebraMap F L c) ∧
        (∀ S : Subring L, (∀ c : F, algebraMap F L c ∈ S) → (∀ x ∈ l, ρ x ∈ S) → S = ⊤) ∧
        (∀ (E : Type u) [CommRing E] [Algebra F E] (r : F → E),
          (∀ x ∈ l, (r x) ^ p = algebraMap F E x) →
          ∃ ψ : L →ₐ[F] E, ∀ x ∈ l, ψ (ρ x) = r x) := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar F p := .prime hp
  induction l with
  | nil =>
    refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ 0,
      fun _ h ↦ absurd h List.not_mem_nil,
      fun z ↦ ⟨z ^ p, pow_mem_adjoinPow _ z, rfl⟩,
      fun S hS _ ↦ le_antisymm le_top fun z _ ↦ hS z,
      fun E _ _ _ _ ↦ ⟨Algebra.ofId F E, fun _ h ↦ absurd h List.not_mem_nil⟩⟩
  | cons a l' ih =>
    have ha_not : a ∉ l' := (List.nodup_cons.mp hl_nd).1
    have hl'_nd : l'.Nodup := (List.nodup_cons.mp hl_nd).2
    have hl'_pi : PIndep p F {x | x ∈ l'} :=
      hl_pi.mono fun x hx ↦ List.mem_cons_of_mem a hx
    obtain ⟨L₁, _, _, hFin₁, hPI₁, ρ₁, hρ₁, hpow₁, hgen₁, huniv₁⟩ := ih hl'_nd hl'_pi
    have hCharL₁ : CharP L₁ p := charP_of_injective_algebraMap (algebraMap F L₁).injective p
    have : ExpChar L₁ p := .prime hp
    have ha_not_pow : ∀ c : L₁, c ^ p ≠ algebraMap F L₁ a := by
      intro c hc
      obtain ⟨d, hd, hcd⟩ := hpow₁ c
      have had : a = d := (algebraMap F L₁).injective (hc.symm.trans hcd)
      have hdiff : {x | x ∈ a :: l'} \ {a} = {x | x ∈ l'} := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_cons, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hx, hne⟩
          · exact absurd rfl hne
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, fun h ↦ ha_not (h ▸ hx)⟩
      exact (pIndep_iff.mp hl_pi) a List.mem_cons_self (hdiff ▸ had ▸ hd)
    let g : L₁[X] := Polynomial.X ^ p - Polynomial.C (algebraMap F L₁ a)
    have hirr : Irreducible g := _root_.irreducible_X_pow_sub_C_of_prime hp ha_not_pow
    let : Fact (Irreducible g) := ⟨hirr⟩
    let L₂ := AdjoinRoot g
    let : Field L₂ := inferInstance
    have hCharL₂ : CharP L₂ p := charP_of_injective_algebraMap (algebraMap F L₂).injective p
    have : ExpChar L₂ p := .prime hp
    have hFin_12 : Module.Finite L₁ L₂ := (AdjoinRoot.powerBasis hirr.ne_zero).finite
    have hFin₂ : Module.Finite F L₂ := Module.Finite.trans L₁ L₂
    have hroot_pow : (AdjoinRoot.root g) ^ p = algebraMap F L₂ a := by
      have h0 : Polynomial.aeval (AdjoinRoot.root g) g = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simp only [g, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      exact sub_eq_zero.mp h0
    have hpow₂ : ∀ z : L₂, ∃ c ∈ adjoinPow p F {x | x ∈ a :: l'}, z ^ p = algebraMap F L₂ c := by
      let S_pow : Subring L₂ :=
        { carrier := {z | ∃ c ∈ adjoinPow p F {x | x ∈ a :: l'}, z ^ p = algebraMap F L₂ c}
          zero_mem' := ⟨0, zero_mem _, by rw [zero_pow hp.ne_zero, map_zero]⟩
          one_mem' := ⟨1, one_mem _, by rw [one_pow, map_one]⟩
          add_mem' := by
            rintro z₁ z₂ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
            exact ⟨c₁ + c₂, add_mem hc₁ hc₂, by rw [add_pow_char, h₁, h₂, map_add]⟩
          neg_mem' := by
            rintro z ⟨c, hc, hz⟩
            refine ⟨-c, neg_mem hc, ?_⟩
            rw [← frobenius_def p, map_neg, frobenius_def, hz, map_neg]
          mul_mem' := by
            rintro z₁ z₂ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
            exact ⟨c₁ * c₂, mul_mem hc₁ hc₂, by rw [mul_pow, h₁, h₂, map_mul]⟩ }
      intro z
      induction z using AdjoinRoot.induction_on with
      | ih q =>
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ =>
          rw [map_add]
          exact S_pow.add_mem h₁ h₂
        | monomial n t =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
            AdjoinRoot.mk_X]
          have ht : AdjoinRoot.of g t ∈ S_pow := by
            obtain ⟨c, hc, htc⟩ := hpow₁ t
            refine ⟨c, adjoinPow_mono (fun x hx ↦ List.mem_cons_of_mem a hx) hc, ?_⟩
            rw [← map_pow, htc]
            rfl
          have hrt : AdjoinRoot.root g ∈ S_pow :=
            ⟨a, subset_adjoinPow _ List.mem_cons_self, hroot_pow⟩
          exact S_pow.mul_mem ht (S_pow.pow_mem hrt n)
    have hPI₂ : IsPurelyInseparable F L₂ := by
      rw [isPurelyInseparable_iff_pow_mem F p]
      intro z
      obtain ⟨c, _, hc⟩ := hpow₂ z
      exact ⟨1, c, by simpa using hc.symm⟩
    let ρ₂ : F → L₂ := fun x ↦ if x = a then AdjoinRoot.root g else AdjoinRoot.of g (ρ₁ x)
    refine ⟨L₂, inferInstance, inferInstance, hFin₂, hPI₂, ρ₂, ?_, hpow₂, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [ρ₂, hroot_pow]
      · have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx')
        simp only [ρ₂, hxa, ↓reduceIte]
        rw [← map_pow, hρ₁ x hx']
        rfl
    · intro S hSF hSρ
      have hS₁ : S.comap (AdjoinRoot.of g) = ⊤ :=
        hgen₁ (S.comap (AdjoinRoot.of g)) (fun c ↦ hSF c) fun x hx' ↦ by
          have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx')
          have h1 := hSρ x (List.mem_cons_of_mem a hx')
          change (AdjoinRoot.of g) (ρ₁ x) ∈ S
          simpa only [ρ₂, hxa, ↓reduceIte] using h1
      have hroot_mem : AdjoinRoot.root g ∈ S := by
        have h1 := hSρ a List.mem_cons_self
        simpa only [ρ₂, ↓reduceIte] using h1
      refine le_antisymm le_top fun z hz ↦ ?_
      clear hz
      induction z using AdjoinRoot.induction_on with
      | ih q =>
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
        | monomial n t =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
            AdjoinRoot.mk_X]
          have ht : AdjoinRoot.of g t ∈ S := by
            have : t ∈ S.comap (AdjoinRoot.of g) := hS₁.symm ▸ trivial
            exact this
          exact S.mul_mem ht (S.pow_mem hroot_mem n)
    · intro E _ _ r hr
      obtain ⟨ψ₁, hψ₁⟩ := huniv₁ E r (fun x hx ↦ hr x (List.mem_cons_of_mem a hx))
      have hroot_r : Polynomial.eval₂ ψ₁.toRingHom (r a) g = 0 := by
        simp only [g, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        change (r a) ^ p - ψ₁ (algebraMap F L₁ a) = 0
        rw [ψ₁.commutes, hr a List.mem_cons_self, sub_self]
      let ψ₂_ring : L₂ →+* E := AdjoinRoot.lift ψ₁.toRingHom (r a) hroot_r
      let ψ₂ : L₂ →ₐ[F] E :=
        { toRingHom := ψ₂_ring
          commutes' := fun c ↦ by
            change AdjoinRoot.lift ψ₁.toRingHom (r a) hroot_r
              (AdjoinRoot.of g (algebraMap F L₁ c)) = algebraMap F E c
            rw [AdjoinRoot.lift_of]
            exact ψ₁.commutes c }
      refine ⟨ψ₂, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp only [ρ₂, ↓reduceIte]
        exact AdjoinRoot.lift_root hroot_r
      · have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx')
        simp only [ρ₂, hxa, ↓reduceIte]
        change AdjoinRoot.lift ψ₁.toRingHom (r a) hroot_r (AdjoinRoot.of g (ρ₁ x)) = r x
        rw [AdjoinRoot.lift_of]
        exact hψ₁ x hx'

/-- **Cotangent linear independence via `TrivSqZeroExt`**: Let `(R, 𝔪)` be a regular local
`k`-algebra of dimension `D`, geometrically regular over `k`, with residue field `κ`.
Let `Λ₀ ⊆ k` map to a `p`-independent subset of `κ`, `F₀ = Subfield.closure Λ₀`, `s : κ →ₐ[F₀] R`
a coefficient field, and `t : Fin r → k` injective with `Disjoint Λ₀ (range t)`,
`PIndep p k (Λ₀ ∪ range t)`, and `algebraMap k κ (t j) ∈ adjoinPow p κ (algebraMap k κ '' Λ₀)`.
Then `y j := algebraMap k R (t j) - s (algebraMap k κ (t j)) ∈ 𝔪` have `κ`-linearly independent
images in `CotangentSpace R`. -/
theorem cotangent_linearIndep_of_pIndep {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsRegularLocalRing R] [TauCeti.Excellence.GeometricallyRegular k R]
    (p : ℕ) [Fact p.Prime] [CharP k p] {D : ℕ} (hdim : ringKrullDim R = (D : WithBot ℕ∞))
    {Λ₀ : Set k}
    (hCharκ : CharP (ResidueField R) p)
    (hΛ₀ : PIndep p (ResidueField R) (algebraMap k (ResidueField R) '' Λ₀))
    (s : ResidueField R →+* R) (hs : ∀ a : ResidueField R, residue R (s a) = a)
    (hs_Λ₀ : ∀ a ∈ Λ₀, s (algebraMap k (ResidueField R) a) = algebraMap k R a)
    {r : ℕ} (t : Fin r → k) (ht_inj : Function.Injective t)
    (hdisj : Disjoint Λ₀ (Set.range t)) (hpi : PIndep p k (Λ₀ ∪ Set.range t))
    (ht_mem : ∀ j : Fin r,
      algebraMap k (ResidueField R) (t j) ∈
        adjoinPow p (ResidueField R) (algebraMap k (ResidueField R) '' Λ₀)) :
    let hy : ∀ j : Fin r,
        algebraMap k R (t j) - s (algebraMap k (ResidueField R) (t j)) ∈ maximalIdeal R :=
      fun j ↦ (residue_eq_zero_iff _).mp (by
        rw [map_sub, hs]
        change algebraMap k (ResidueField R) (t j) - algebraMap k (ResidueField R) (t j) = 0
        exact sub_self _)
    LinearIndependent (ResidueField R)
      (fun j : Fin r ↦ (maximalIdeal R).toCotangent ⟨_, hy j⟩) := by
  classical
  intro hy
  set κ := ResidueField R
  have hp : p.Prime := Fact.out
  have : ExpChar k p := .prime hp
  have : ExpChar κ p := .prime hp
  have hCharR : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  -- Step 1: Collect a single finite `S₀ ⊆ Λ₀` covering all `algebraMap k κ (t j)`.
  have hfin_j : ∀ j : Fin r, ∃ S_j : Finset k, (S_j : Set k) ⊆ Λ₀ ∧
      algebraMap k κ (t j) ∈ adjoinPow p κ (algebraMap k κ '' (S_j : Set k)) := fun j ↦ by
    obtain ⟨U, hUsub, hUmem⟩ := mem_adjoinPow_iff_exists_finset.mp (ht_mem j)
    choose pre hpre_mem hpre_eq using fun u : U ↦ hUsub u.property
    let S_j : Finset k := Finset.univ.image pre
    refine ⟨S_j, ?_, adjoinPow_mono ?_ hUmem⟩
    · rintro x hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hpre_mem u
    · intro y hyU
      exact ⟨pre ⟨y, hyU⟩,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩), hpre_eq ⟨y, hyU⟩⟩
  choose S_of hS_of_sub hS_of_mem using hfin_j
  let S₀ : Finset k := Finset.univ.biUnion S_of
  have hS₀_sub : (S₀ : Set k) ⊆ Λ₀ := by
    intro x hx
    obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    exact hS_of_sub j hxj
  have hS₀_mem : ∀ j : Fin r,
      algebraMap k κ (t j) ∈ adjoinPow p κ (algebraMap k κ '' (S₀ : Set k)) := fun j ↦
    adjoinPow_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem S_of
      (Finset.mem_univ j)))) (hS_of_mem j)
  -- Step 2: Build `κ' / κ` adjoining `p`-th roots of `algebraMap k κ '' S₀`.
  let l₀ : List κ := S₀.toList.map (algebraMap k κ)
  have hl₀_nd : l₀.Nodup := S₀.nodup_toList.map (algebraMap k κ).injective
  have hl₀_set : {x : κ | x ∈ l₀} = algebraMap k κ '' (S₀ : Set k) := by
    ext x
    simp only [Set.mem_ofPred_eq, l₀, List.mem_map, Finset.mem_toList, Set.mem_image,
      Finset.mem_coe]
  have hl₀_pi : PIndep p κ {x : κ | x ∈ l₀} := by
    rw [hl₀_set]
    exact hΛ₀.mono (Set.image_mono hS₀_sub)
  obtain ⟨κ', _, _, _, _, ρ_κ, hρ_κ, _, hgen_κ, _⟩ :=
    exists_purelyInseparable_pRoots p l₀ hl₀_nd hl₀_pi
  have hCharκ' : CharP κ' p := charP_of_injective_algebraMap (algebraMap κ κ').injective p
  have : ExpChar κ' p := .prime hp
  -- Every element of `adjoinPow p κ (algebraMap k κ '' S₀)` has a `p`-th root in `κ'`.
  have hroot_in_κ' : ∀ y ∈ adjoinPow p κ (algebraMap k κ '' (S₀ : Set k)),
      ∃ b : κ', b ^ p = algebraMap κ κ' y := by
    let P_sub : Subfield κ :=
      { carrier := {y | ∃ b : κ', b ^ p = algebraMap κ κ' y}
        one_mem' := ⟨1, by rw [one_pow, map_one]⟩
        zero_mem' := ⟨0, by rw [zero_pow hp.ne_zero, map_zero]⟩
        add_mem' := by
          rintro y₁ y₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
          exact ⟨b₁ + b₂, by rw [add_pow_char, h₁, h₂, map_add]⟩
        neg_mem' := by
          rintro y ⟨b, hb⟩
          refine ⟨-b, ?_⟩
          rw [← frobenius_def p, map_neg, frobenius_def, hb, map_neg]
        mul_mem' := by
          rintro y₁ y₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
          exact ⟨b₁ * b₂, by rw [mul_pow, h₁, h₂, map_mul]⟩
        inv_mem' := by
          rintro y ⟨b, hb⟩
          exact ⟨b⁻¹, by rw [inv_pow, hb, map_inv₀]⟩ }
    have hle : adjoinPow p κ (algebraMap k κ '' (S₀ : Set k)) ≤ P_sub := by
      rw [adjoinPow_le_iff]
      refine ⟨fun c ↦ ⟨algebraMap κ κ' c, by rw [← map_pow]⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hu_mem : algebraMap k κ u ∈ l₀ := by
        change algebraMap k κ u ∈ {y : κ | y ∈ l₀}
        rw [hl₀_set]
        exact ⟨u, hu, rfl⟩
      exact ⟨ρ_κ (algebraMap k κ u), hρ_κ _ hu_mem⟩
    intro y hy
    exact hle hy
  choose b_t hb_t using fun j : Fin r ↦ hroot_in_κ' _ (hS₀_mem j)
  -- Step 3: Build `L / k` adjoining `p`-th roots of `S₀` and `t`.
  let lL : List k := S₀.toList ++ (List.finRange r).map t
  have hlL_nd : lL.Nodup := by
    rw [List.nodup_append]
    refine ⟨S₀.nodup_toList, (List.nodup_finRange r).map ht_inj, fun a ha b hb hab ↦ ?_⟩
    subst hab
    rw [Finset.mem_toList] at ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    exact Set.disjoint_left.mp hdisj (hS₀_sub ha) ⟨j, rfl⟩
  have hlL_set : {x : k | x ∈ lL} ⊆ Λ₀ ∪ Set.range t := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact Or.inl (hS₀_sub (Finset.mem_toList.mp h1))
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h2
      exact Or.inr ⟨j, rfl⟩
  obtain ⟨L, _, _, hFinL, hPIL, ρ_L, hρ_L, _, _, hunivL⟩ :=
    exists_purelyInseparable_pRoots p lL hlL_nd (hpi.mono hlL_set)
  -- Step 4: Construct `N_R = CotangentSpace R ⧸ W` and `M₀ = (κ' ⊗[κ] N_R) × (Fin r → κ')`.
  let v : Fin r → CotangentSpace R := fun j ↦ (maximalIdeal R).toCotangent ⟨_, hy j⟩
  let W : Submodule κ (CotangentSpace R) := Submodule.span κ (Set.range v)
  let N_R := CotangentSpace R ⧸ W
  have hfin_cot : Module.finrank κ (CotangentSpace R) = D := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [hdim] at h1
    exact_mod_cast h1
  have hfin_add : Module.finrank κ N_R + Module.finrank κ W = D :=
    W.finrank_quotient_add_finrank.trans hfin_cot
  let M₀ := (κ' ⊗[κ] N_R) × (Fin r → κ')
  have hfin_tensor : Module.finrank κ' (κ' ⊗[κ] N_R) = Module.finrank κ N_R := by
    let bN := Module.finBasis κ N_R
    have h1 := Module.finrank_eq_card_basis (bN.baseChange κ')
    simpa only [Fintype.card_fin] using h1
  have hfin_M₀ : Module.finrank κ' M₀ = Module.finrank κ N_R + r := by
    rw [Module.finrank_prod, hfin_tensor, Module.finrank_pi, Fintype.card_fin]
  -- Step 5: Define the derivation `δ : R → N_R` and ring map `π_R : R →+* TrivSqZeroExt κ' M₀`.
  have hsub_mem (x : R) : x - s (residue R x) ∈ maximalIdeal R :=
    (residue_eq_zero_iff _).mp (by rw [map_sub, hs, sub_self])
  let δ : R → N_R := fun x ↦ W.mkQ ((maximalIdeal R).toCotangent ⟨x - s (residue R x), hsub_mem x⟩)
  have hδ_zero : δ 0 = 0 := by
    simp only [δ, map_zero, sub_zero]
    exact map_zero _
  have hδ_one : δ 1 = 0 := by
    simp only [δ, map_one, sub_self]
    exact map_zero _
  have hδ_add (x₁ x₂ : R) : δ (x₁ + x₂) = δ x₁ + δ x₂ := by
    simp only [δ, ← map_add]
    congr 2
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add]
    ring
  have hδ_mul (x₁ x₂ : R) : δ (x₁ * x₂) = residue R x₁ • δ x₂ + residue R x₂ • δ x₁ := by
    let c₁ := s (residue R x₁)
    let c₂ := s (residue R x₂)
    let m₁ : maximalIdeal R := ⟨x₁ - c₁, hsub_mem x₁⟩
    let m₂ : maximalIdeal R := ⟨x₂ - c₂, hsub_mem x₂⟩
    have hsplit : (⟨x₁ * x₂ - s (residue R (x₁ * x₂)), hsub_mem (x₁ * x₂)⟩ : maximalIdeal R) =
        c₁ • m₂ + c₂ • m₁ + m₁ * m₂ := by
      apply Subtype.ext
      change x₁ * x₂ - s (residue R (x₁ * x₂)) =
        c₁ * (x₂ - c₂) + c₂ * (x₁ - c₁) + (x₁ - c₁) * (x₂ - c₂)
      rw [map_mul, map_mul]
      ring
    have hm12 : (maximalIdeal R).toCotangent (m₁ * m₂) = 0 :=
      ((maximalIdeal R).toCotangent_eq_zero (m₁ * m₂)).mpr
        (by rw [pow_two]; exact Ideal.mul_mem_mul m₁.property m₂.property)
    have htc1 : (maximalIdeal R).toCotangent (c₁ • m₂) =
        residue R x₁ • (maximalIdeal R).toCotangent m₂ := by
      rw [← IsLocalRing.toCotangentSpace_apply, ← IsLocalRing.toCotangentSpace_apply,
        map_smulₛₗ, hs]
    have htc2 : (maximalIdeal R).toCotangent (c₂ • m₁) =
        residue R x₂ • (maximalIdeal R).toCotangent m₁ := by
      rw [← IsLocalRing.toCotangentSpace_apply, ← IsLocalRing.toCotangentSpace_apply,
        map_smulₛₗ, hs]
    dsimp only [δ]
    rw [hsplit]
    simp only [map_add, hm12, add_zero, htc1, htc2, map_smul]
    rfl
  have hδ_s (a : κ) : δ (s a) = 0 := by
    simp only [δ, hs, sub_self]
    exact map_zero _
  have hδ_S₀ (u : k) (hu : u ∈ S₀) : δ (algebraMap k R u) = 0 := by
    have h1 : algebraMap k R u = s (algebraMap k κ u) := (hs_Λ₀ u (hS₀_sub hu)).symm
    rw [h1]
    exact hδ_s _
  have hδ_t (j : Fin r) : δ (algebraMap k R (t j)) = 0 := by
    dsimp only [δ]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨j, rfl⟩)
  let π_R : R →+* TrivSqZeroExt κ' M₀ :=
    { toFun := fun x ↦
        TrivSqZeroExt.inl (algebraMap κ κ' (residue R x)) +
          TrivSqZeroExt.inr ((1 : κ') ⊗ₜ[κ] δ x, 0)
      map_zero' := by
        apply TrivSqZeroExt.ext
        · simp
        · apply Prod.ext <;> simp [hδ_zero]
      map_one' := by
        apply TrivSqZeroExt.ext
        · simp
        · apply Prod.ext <;> simp [hδ_one]
      map_add' := fun x₁ x₂ ↦ by
        apply TrivSqZeroExt.ext
        · simp [map_add]
        · dsimp only [M₀]
          apply Prod.ext <;> simp [hδ_add, TensorProduct.tmul_add]
      map_mul' := fun x₁ x₂ ↦ by
        apply TrivSqZeroExt.ext
        · simp [map_mul]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add, hδ_mul, TensorProduct.tmul_add]
          dsimp only [M₀]
          apply Prod.ext
          · have hsmul (a : κ) (w : N_R) :
                algebraMap κ κ' a • ((1 : κ') ⊗ₜ[κ] w) = (1 : κ') ⊗ₜ[κ] (a • w) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def,
                TensorProduct.smul_tmul]
            simp only [op_smul_eq_smul]
            change (1 : κ') ⊗ₜ[κ] (residue R x₁ • δ x₂) + (1 : κ') ⊗ₜ[κ] (residue R x₂ • δ x₁) =
              algebraMap κ κ' (residue R x₁) • ((1 : κ') ⊗ₜ[κ] δ x₂) +
                algebraMap κ κ' (residue R x₂) • ((1 : κ') ⊗ₜ[κ] δ x₁)
            rw [hsmul, hsmul]
          · change (0 : Fin r → κ') =
              algebraMap κ κ' (residue R x₁) • (0 : Fin r → κ') +
                MulOpposite.op (algebraMap κ κ' (residue R x₂)) • (0 : Fin r → κ')
            simp }
  -- Step 6: Lift `π_R` to `π_L : L →ₐ[k] TrivSqZeroExt κ' M₀`, hence `π_B : L ⊗[k] R →+* ...`.
  let : Algebra k (TrivSqZeroExt κ' M₀) := (π_R.comp (algebraMap k R)).toAlgebra
  have hCharT : CharP (TrivSqZeroExt κ' M₀) p := by
    have hinj : Function.Injective (TrivSqZeroExt.inlHom κ' M₀) := TrivSqZeroExt.inl_injective
    exact charP_of_injective_ringHom hinj p
  have : ExpChar (TrivSqZeroExt κ' M₀) p := .prime hp
  have hinr_pow (m : M₀) : (TrivSqZeroExt.inr (R := κ') m) ^ p = 0 := by
    have hp2 : p = 2 + (p - 2) := (Nat.add_sub_of_le hp.two_le).symm
    rw [hp2, pow_add, pow_two, TrivSqZeroExt.inr_mul_inr, zero_mul]
  let r_map : k → TrivSqZeroExt κ' M₀ := fun x ↦
    if h : ∃ j : Fin r, t j = x then
      TrivSqZeroExt.inl (b_t h.choose) + TrivSqZeroExt.inr (0, Pi.single h.choose 1)
    else if x ∈ S₀ then
      TrivSqZeroExt.inl (ρ_κ (algebraMap k κ x))
    else 0
  have hr_pow : ∀ x ∈ lL, (r_map x) ^ p = algebraMap k (TrivSqZeroExt κ' M₀) x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · have hxS : x ∈ S₀ := Finset.mem_toList.mp h1
      have hnot_t : ¬ ∃ j : Fin r, t j = x := by
        rintro ⟨j, rfl⟩
        exact Set.disjoint_left.mp hdisj (hS₀_sub hxS) ⟨j, rfl⟩
      simp only [r_map, hnot_t, ↓reduceDIte, hxS, ↓reduceIte]
      have hx_mem : algebraMap k κ x ∈ l₀ := by
        change algebraMap k κ x ∈ {y : κ | y ∈ l₀}
        rw [hl₀_set]
        exact ⟨x, hxS, rfl⟩
      change (TrivSqZeroExt.inlHom κ' M₀ (ρ_κ (algebraMap k κ x))) ^ p = _
      rw [← map_pow, hρ_κ _ hx_mem, TrivSqZeroExt.inlHom_apply]
      change TrivSqZeroExt.inl (algebraMap κ κ' (algebraMap k κ x)) =
        TrivSqZeroExt.inl (algebraMap κ κ' (residue R (algebraMap k R x))) +
          TrivSqZeroExt.inr (((1 : κ') ⊗ₜ[κ] δ (algebraMap k R x), (0 : Fin r → κ')) : M₀)
      rw [hδ_S₀ x hxS, TensorProduct.tmul_zero,
        show ((0 : κ' ⊗[κ] N_R), (0 : Fin r → κ')) = 0 from rfl,
        TrivSqZeroExt.inr_zero, add_zero]
      rfl
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h2
      have hex : ∃ j' : Fin r, t j' = t j := ⟨j, rfl⟩
      simp only [r_map, hex, ↓reduceDIte]
      have hch : hex.choose = j := ht_inj hex.choose_spec
      rw [hch, add_pow_char, hinr_pow, add_zero]
      change (TrivSqZeroExt.inlHom κ' M₀ (b_t j)) ^ p = _
      rw [← map_pow, hb_t j, TrivSqZeroExt.inlHom_apply]
      change TrivSqZeroExt.inl (algebraMap κ κ' (algebraMap k κ (t j))) =
        TrivSqZeroExt.inl (algebraMap κ κ' (residue R (algebraMap k R (t j)))) +
          TrivSqZeroExt.inr (((1 : κ') ⊗ₜ[κ] δ (algebraMap k R (t j)), (0 : Fin r → κ')) : M₀)
      rw [hδ_t j, TensorProduct.tmul_zero,
        show ((0 : κ' ⊗[κ] N_R), (0 : Fin r → κ')) = 0 from rfl,
        TrivSqZeroExt.inr_zero, add_zero]
      rfl
  obtain ⟨π_L, hπ_L⟩ := hunivL (TrivSqZeroExt κ' M₀) r_map hr_pow
  let π_RAlg : R →ₐ[k] TrivSqZeroExt κ' M₀ := { toRingHom := π_R, commutes' := fun _ ↦ rfl }
  let B := L ⊗[k] R
  let π_B : B →ₐ[k] TrivSqZeroExt κ' M₀ :=
    Algebra.TensorProduct.lift π_L π_RAlg (fun _ _ ↦ Commute.all _ _)
  -- Step 7: `B = L ⊗[k] R` is regular local of dimension `≤ D`, so `𝔪_B` has `≤ D` generators.
  have hRegB : IsRegularRing B :=
    TauCeti.Excellence.GeometricallyRegular.isRegularRing_tensorProduct L
  have hLocB : IsLocalRing B := by
    have hRL := (isLocalRing_tensorProduct_of_isPurelyInseparable (k := k) (L := L) (S := R)).1
    exact (Algebra.TensorProduct.comm k R L).toRingEquiv.isLocalRing
  have hRegLocB : IsRegularLocalRing B := IsRegularLocalRing.of_isRegularRing_of_isLocalRing B
  have hdimB : ringKrullDim B ≤ (D : WithBot ℕ∞) := by
    let : Algebra R B := Algebra.TensorProduct.rightAlgebra
    have : Module.Finite R B := by
      let eComm : R ⊗[k] L ≃ₗ[R] B :=
        { toLinearMap :=
            { toFun := (TensorProduct.comm k R L).toLinearMap
              map_add' := map_add _
              map_smul' := fun r' z ↦ by
                induction z using TensorProduct.inductionOn with
                | tmul r'' x =>
                  change x ⊗ₜ[k] (r' * r'') = (1 ⊗ₜ[k] r') * (x ⊗ₜ[k] r'')
                  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
                | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂] }
          invFun := (TensorProduct.comm k R L).symm
          left_inv := (TensorProduct.comm k R L).left_inv
          right_inv := (TensorProduct.comm k R L).right_inv }
      exact Module.Finite.equiv eComm
    have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
    exact (TauCeti.ringKrullDim_le_of_isIntegral (R := R) (S := B)).trans_eq hdim
  have hspan_le : (maximalIdeal B).spanFinrank ≤ D := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)
    rw [← h1] at hdimB
    exact_mod_cast hdimB
  obtain ⟨gB, hgB⟩ :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
      (IsNoetherian.noetherian (maximalIdeal B)) D).mp hspan_le
  -- Step 8: Show `snd ∘ π_B` maps `𝔪_B` onto `M₀` and is spanned by `{snd (π_B (gB i))}`.
  have hsurj_inl : ∀ c : κ', ∃ b : B, π_B b = TrivSqZeroExt.inl c := by
    let S_inl : Subring κ' :=
      { carrier := {c | ∃ b : B, π_B b = TrivSqZeroExt.inl c}
        zero_mem' := ⟨0, by rw [map_zero, TrivSqZeroExt.inl_zero]⟩
        one_mem' := ⟨1, by rw [map_one, TrivSqZeroExt.inl_one]⟩
        add_mem' := by
          rintro c₁ c₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
          exact ⟨b₁ + b₂, by rw [map_add, h₁, h₂, TrivSqZeroExt.inl_add]⟩
        neg_mem' := by
          rintro c ⟨b, hb⟩
          exact ⟨-b, by rw [map_neg, hb, TrivSqZeroExt.inl_neg]⟩
        mul_mem' := by
          rintro c₁ c₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
          exact ⟨b₁ * b₂, by rw [map_mul, h₁, h₂, TrivSqZeroExt.inl_mul]⟩ }
    have htop_inl : S_inl = ⊤ := by
      refine hgen_κ S_inl (fun a ↦ ?_) (fun y hy ↦ ?_)
      · refine ⟨(1 : L) ⊗ₜ[k] (s a), ?_⟩
        change π_L 1 * π_RAlg (s a) = TrivSqZeroExt.inl (algebraMap κ κ' a)
        rw [map_one, one_mul]
        change TrivSqZeroExt.inl (algebraMap κ κ' (residue R (s a))) +
          TrivSqZeroExt.inr (((1 : κ') ⊗ₜ[κ] δ (s a), (0 : Fin r → κ')) : M₀) = _
        rw [hs, hδ_s, TensorProduct.tmul_zero,
          show ((0 : κ' ⊗[κ] N_R), (0 : Fin r → κ')) = 0 from rfl,
          TrivSqZeroExt.inr_zero, add_zero]
      · have hy' : y ∈ algebraMap k κ '' (S₀ : Set k) := by
          rw [← hl₀_set]
          exact hy
        obtain ⟨u, hu, rfl⟩ := hy'
        have huS : u ∈ S₀ := hu
        refine ⟨(ρ_L u) ⊗ₜ[k] (1 : R), ?_⟩
        change π_L (ρ_L u) * π_RAlg 1 = TrivSqZeroExt.inl (ρ_κ (algebraMap k κ u))
        rw [map_one, mul_one, hπ_L u (List.mem_append_left _ (Finset.mem_toList.mpr huS))]
        have hnot_t : ¬ ∃ j : Fin r, t j = u := by
          rintro ⟨j, rfl⟩
          exact Set.disjoint_left.mp hdisj (hS₀_sub huS) ⟨j, rfl⟩
        simp only [r_map, hnot_t, ↓reduceDIte, huS, ↓reduceIte]
    intro c
    have : c ∈ S_inl := htop_inl.symm ▸ trivial
    exact this
  let fstComp : B →+* κ' := (TrivSqZeroExt.fstHom κ' κ' M₀).toRingHom.comp π_B.toRingHom
  have hfst_surj : Function.Surjective fstComp := fun c ↦ by
    obtain ⟨b, hb⟩ := hsurj_inl c
    exact ⟨b, by change (π_B b).fst = c; rw [hb, TrivSqZeroExt.fst_inl]⟩
  have hker_fst : RingHom.ker fstComp = maximalIdeal B := by
    have hmax : (RingHom.ker fstComp).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective fstComp hfst_surj
    exact IsLocalRing.eq_maximalIdeal hmax
  -- Every `m : M₀` is `(π_B b).snd` for some `b ∈ maximalIdeal B`.
  have hsurj_snd : ∀ m : M₀, ∃ b ∈ maximalIdeal B, (π_B b).snd = m := by
    let Im : Submodule κ' M₀ :=
      { carrier := {m | ∃ b ∈ maximalIdeal B, (π_B b).snd = m}
        zero_mem' := ⟨0, zero_mem _, by rw [map_zero, TrivSqZeroExt.snd_zero]⟩
        add_mem' := by
          rintro m₁ m₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
          exact ⟨b₁ + b₂, add_mem hb₁ hb₂, by rw [map_add, TrivSqZeroExt.snd_add, h₁, h₂]⟩
        smul_mem' := by
          rintro c m ⟨b, hb, hbm⟩
          obtain ⟨bc, hbc⟩ := hsurj_inl c
          have hbf : (π_B b).fst = 0 := by
            have : b ∈ RingHom.ker fstComp := hker_fst.symm ▸ hb
            exact this
          refine ⟨bc * b, Ideal.mul_mem_left _ bc hb, ?_⟩
          rw [map_mul, hbc, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.snd_inl, hbf, hbm, smul_zero, add_zero] }
    have htop_Im : Im = ⊤ := by
      refine le_antisymm le_top ?_
      rintro ⟨m₁, m₂⟩ hmem
      clear hmem
      have h1 : (m₁, (0 : Fin r → κ')) ∈ Im := by
        induction m₁ using TensorProduct.inductionOn with
        | tmul c w =>
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective W w
          obtain ⟨⟨x, hx⟩, rfl⟩ := (maximalIdeal R).toCotangent_surjective z
          have hx_res : residue R x = 0 := (residue_eq_zero_iff x).mpr hx
          have hδx : δ x = W.mkQ ((maximalIdeal R).toCotangent ⟨x, hx⟩) := by
            dsimp only [δ]
            congr 2
            apply Subtype.ext
            simp [hx_res]
          have hbx_mem : (1 : L) ⊗ₜ[k] x ∈ maximalIdeal B := by
            rw [← hker_fst, RingHom.mem_ker]
            change (π_L 1 * π_RAlg x).fst = 0
            rw [map_one, one_mul]
            change algebraMap κ κ' (residue R x) + 0 = 0
            rw [hx_res, map_zero, add_zero]
          have hbase_mem : ((1 : κ') ⊗ₜ[κ] (W.mkQ ((maximalIdeal R).toCotangent ⟨x, hx⟩)),
              (0 : Fin r → κ')) ∈ Im := by
            refine ⟨(1 : L) ⊗ₜ[k] x, hbx_mem, ?_⟩
            change (π_L 1 * π_RAlg x).snd = _
            rw [map_one, one_mul]
            change (0 : M₀) + ((1 : κ') ⊗ₜ[κ] δ x, 0) = _
            rw [zero_add, hδx]
          have hsmul := Im.smul_mem c hbase_mem
          have hsmul_eq : c • (((1 : κ') ⊗ₜ[κ] (W.mkQ ((maximalIdeal R).toCotangent ⟨x, hx⟩)),
              (0 : Fin r → κ')) : M₀) =
              (c ⊗ₜ[κ] (W.mkQ ((maximalIdeal R).toCotangent ⟨x, hx⟩)), (0 : Fin r → κ')) :=
            Prod.ext (by
              change c • ((1 : κ') ⊗ₜ[κ] _) = _
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]) (smul_zero c)
          rwa [hsmul_eq] at hsmul
        | add a₁ a₂ ha₁ ha₂ =>
          have h12 := Im.add_mem ha₁ ha₂
          have hadd_eq : ((a₁, (0 : Fin r → κ')) : M₀) + (a₂, 0) = (a₁ + a₂, 0) :=
            Prod.ext rfl (add_zero _)
          rwa [hadd_eq] at h12
      have h2 : ((0 : κ' ⊗[κ] N_R), m₂) ∈ Im := by
        have hdecomp : (((0 : κ' ⊗[κ] N_R), m₂) : M₀) =
            ∑ j : Fin r, m₂ j • (((0 : κ' ⊗[κ] N_R), Pi.single j (1 : κ')) : M₀) := by
          apply Prod.ext
          · simp [Prod.fst_sum]
          · ext j
            simp [Prod.snd_sum, Pi.single_apply]
        rw [hdecomp]
        refine Im.sum_mem fun j _ ↦ Im.smul_mem (m₂ j) ?_
        obtain ⟨b', hb'⟩ := hsurj_inl (b_t j)
        let b : B := (ρ_L (t j)) ⊗ₜ[k] (1 : R) - b'
        have hπb : π_B b = TrivSqZeroExt.inr (0, Pi.single j 1) := by
          rw [map_sub, hb']
          have hterm : π_B ((ρ_L (t j)) ⊗ₜ[k] (1 : R)) =
              TrivSqZeroExt.inl (b_t j) + TrivSqZeroExt.inr (0, Pi.single j 1) := by
            change π_L (ρ_L (t j)) * π_RAlg 1 = _
            rw [map_one, mul_one,
              hπ_L (t j) (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))]
            have hex : ∃ j' : Fin r, t j' = t j := ⟨j, rfl⟩
            simp only [r_map, hex, ↓reduceDIte]
            rw [ht_inj hex.choose_spec]
          rw [hterm, add_sub_cancel_left]
        refine ⟨b, ?_, by rw [hπb, TrivSqZeroExt.snd_inr]⟩
        rw [← hker_fst, RingHom.mem_ker]
        change (π_B b).fst = 0
        rw [hπb, TrivSqZeroExt.fst_inr]
      have h12 := Im.add_mem h1 h2
      have hadd_eq : ((m₁, (0 : Fin r → κ')) : M₀) + ((0 : κ' ⊗[κ] N_R), m₂) = (m₁, m₂) :=
        Prod.ext (add_zero m₁) (zero_add m₂)
      rwa [hadd_eq] at h12
    intro m
    have : m ∈ Im := htop_Im.symm ▸ trivial
    exact this
  -- Show `{snd (π_B (gB i)) | i : Fin D}` spans `M₀` over `κ'`.
  let G : Submodule κ' M₀ := Submodule.span κ' (Set.range fun i : Fin D ↦ (π_B (gB i)).snd)
  have hG_top : G = ⊤ := by
    refine le_antisymm le_top fun m _ ↦ ?_
    obtain ⟨b, hb, rfl⟩ := hsurj_snd m
    rw [← hgB] at hb
    refine Submodule.span_induction
      (p := fun x hx ↦ x ∈ maximalIdeal B → (π_B x).snd ∈ G) ?_ ?_ ?_ ?_ hb (hgB ▸ hb)
    · rintro _ ⟨i, rfl⟩ _
      exact Submodule.subset_span ⟨i, rfl⟩
    · intro _; rw [map_zero, TrivSqZeroExt.snd_zero]; exact zero_mem G
    · intro x y hx hy ihx ihy _
      rw [map_add, TrivSqZeroExt.snd_add]
      exact add_mem (ihx (hgB ▸ hx)) (ihy (hgB ▸ hy))
    · intro c x hx ihx _
      have hxm : x ∈ maximalIdeal B := hgB ▸ hx
      have hxf : (π_B x).fst = 0 := by
        have : x ∈ RingHom.ker fstComp := hker_fst.symm ▸ hxm
        exact this
      rw [smul_eq_mul, map_mul, TrivSqZeroExt.snd_mul, hxf, op_smul_eq_smul, zero_smul, add_zero]
      exact G.smul_mem (π_B c).fst (ihx hxm)
  -- Step 9: Dimension count gives `finrank κ W = r`, hence `LinearIndependent κ v`.
  have hM₀_le : Module.finrank κ' M₀ ≤ D := by
    rw [← finrank_top κ' M₀, ← hG_top]
    refine (finrank_span_le_card (Set.range fun i : Fin D ↦ (π_B (gB i)).snd)).trans ?_
    simpa only [Set.toFinset_card, Fintype.card_fin] using
      Fintype.card_range_le (fun i : Fin D ↦ (π_B (gB i)).snd)
  have hr_le_W : r ≤ Module.finrank κ W := by omega
  have hW_le_r : Module.finrank κ W ≤ r := by
    refine (finrank_span_le_card (Set.range v)).trans ?_
    simpa only [Set.toFinset_card, Fintype.card_fin] using Fintype.card_range_le v
  have hcard_eq : Fintype.card (Fin r) = Module.finrank κ W := by
    rw [Fintype.card_fin]
    exact le_antisymm hr_le_W hW_le_r
  exact linearIndependent_iff_card_eq_finrank_span.mpr hcard_eq

/-- **Complete Regular Local `p`-Basis Power Series Decomposition**: For a complete regular local
`k`-algebra `(R, 𝔪)` of dimension `D`, geometrically regular over a field `k` of prime
characteristic `p`, with residue field `κ := ResidueField R`:
there exist a subset `Λ₀ ⊆ k`, a number `r ≤ D`, an injective `t : Fin r → k`, a coefficient field
`s : κ →+* R`, regular parameters `u : Fin D → R`, and an isomorphism
`e : MvPowerSeries (Fin D) κ ≃+* R` such that:
1. `algebraMap k κ '' Λ₀` is `p`-independent in `κ` and `∀ c : k, algebraMap k κ c ∈ κ^p(Λ₀)`;
2. `Λ₀` and `range t` are disjoint, `Λ₀ ∪ range t` is a `p`-basis of `k`;
3. `s` is a section of `residue R` fixing `Λ₀` (i.e. `s (algebraMap k κ a) = algebraMap k R a`);
4. `e (C a) = s a`, `e (X i) = u i`, and for every `j : Fin r`,
   `algebraMap k R (t j) = s (algebraMap k κ (t j)) + u ⟨j.1, lt_of_lt_of_le j.2 hr⟩`. -/
theorem exists_pBasis_mvPowerSeries_decomp {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [TauCeti.Excellence.GeometricallyRegular k R]
    (p : ℕ) [Fact p.Prime] [CharP k p] {D : ℕ} (hdim : ringKrullDim R = (D : WithBot ℕ∞)) :
    ∃ (_ : CharP (ResidueField R) p) (Λ₀ : Set k) (r : ℕ) (hr : r ≤ D) (t : Fin r → k)
      (s : ResidueField R →+* R) (u : Fin D → R) (e : MvPowerSeries (Fin D) (ResidueField R) ≃+* R),
      PIndep p (ResidueField R) (algebraMap k (ResidueField R) '' Λ₀) ∧
      (∀ c : k, algebraMap k (ResidueField R) c ∈
        adjoinPow p (ResidueField R) (algebraMap k (ResidueField R) '' Λ₀)) ∧
      Function.Injective t ∧
      Disjoint Λ₀ (Set.range t) ∧
      PIndep p k (Λ₀ ∪ Set.range t) ∧
      adjoinPow p k (Λ₀ ∪ Set.range t) = ⊤ ∧
      (∀ a : ResidueField R, residue R (s a) = a) ∧
      (∀ a ∈ Λ₀, s (algebraMap k (ResidueField R) a) = algebraMap k R a) ∧
      Ideal.span (Set.range u) = maximalIdeal R ∧
      e.toRingHom.comp MvPowerSeries.C = s ∧
      (∀ i : Fin D, e (MvPowerSeries.X i) = u i) ∧
      (∀ j : Fin r, algebraMap k R (t j) =
        s (algebraMap k (ResidueField R) (t j)) + u ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) := by
  classical
  set κ := ResidueField R
  have hp : p.Prime := Fact.out
  have hCharR : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have hCharκ : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  -- Step 1: Pick maximal `Λ₀ ⊆ k` whose image in `κ` is `p`-independent.
  obtain ⟨U₀, -, hU₀_sub, hU₀_pi, hU₀_eq⟩ := exists_maximal_pIndep (p := p) (K := κ)
    (S₀ := ∅) (T := Set.range (algebraMap k κ)) (Set.empty_subset _) pIndep_empty
  let Λ₀ : Set k := algebraMap k κ ⁻¹' U₀
  have hΛ₀_img : algebraMap k κ '' Λ₀ = U₀ := Set.image_preimage_eq_iff.mpr hU₀_sub
  have hΛ₀_pi_κ : PIndep p κ (algebraMap k κ '' Λ₀) := hΛ₀_img ▸ hU₀_pi
  have hΛ₀_cover : ∀ c : k, algebraMap k κ c ∈ adjoinPow p κ (algebraMap k κ '' Λ₀) := fun c ↦ by
    rw [hΛ₀_img, hU₀_eq]
    exact subset_adjoinPow _ ⟨c, rfl⟩
  -- `Λ₀` is `p`-independent in `k`.
  have hΛ₀_pi_k : PIndep p k Λ₀ := by
    rw [pIndep_iff]
    intro a ha ha_mem
    have hmap : ∀ x ∈ adjoinPow p k (Λ₀ \ {a}),
        algebraMap k κ x ∈ adjoinPow p κ ((algebraMap k κ '' Λ₀) \ {algebraMap k κ a}) := by
      let E : Subfield k :=
        (adjoinPow p κ ((algebraMap k κ '' Λ₀) \ {algebraMap k κ a})).comap (algebraMap k κ)
      have hle : adjoinPow p k (Λ₀ \ {a}) ≤ E := by
        rw [adjoinPow_le_iff]
        refine ⟨fun c ↦ ?_, ?_⟩
        · change algebraMap k κ (c ^ p) ∈
              adjoinPow p κ ((algebraMap k κ '' Λ₀) \ {algebraMap k κ a})
          rw [map_pow]
          exact pow_mem_adjoinPow _ _
        · rintro x ⟨hxΛ, hxa⟩
          exact subset_adjoinPow _ ⟨⟨x, hxΛ, rfl⟩,
            fun h ↦ hxa ((algebraMap k κ).injective h)⟩
      exact fun x hx ↦ hle hx
    exact (pIndep_iff.mp hΛ₀_pi_κ) (algebraMap k κ a) ⟨a, ha, rfl⟩ (hmap a ha_mem)
  -- Step 2: Extend `Λ₀` to a `p`-basis `Λ` of `k`.
  obtain ⟨Λ, hΛ₀Λ, -, hΛ_pi, hΛ_eq⟩ := exists_maximal_pIndep (p := p) (K := k)
    (S₀ := Λ₀) (T := Set.univ) (Set.subset_univ _) hΛ₀_pi_k
  have hΛ_top : adjoinPow p k Λ = ⊤ := by
    rw [hΛ_eq]
    exact le_antisymm le_top fun x _ ↦ subset_adjoinPow Set.univ trivial
  -- Step 3: Obtain coefficient field `s : κ →ₐ[F₀] R` via `formallySmooth_of_pIndep`.
  let F₀ : Subfield k := Subfield.closure Λ₀
  let : Algebra F₀ R := ((algebraMap k R).comp F₀.subtype).toAlgebra
  have hFS_F₀ : Algebra.FormallySmooth F₀ κ := by
    convert formallySmooth_of_pIndep p hΛ₀_pi_κ
    exact Algebra.algebra_ext _ _ fun _ ↦ rfl
  let sAlg : κ →ₐ[F₀] R := TauCeti.residueFieldSection F₀ R
  let s : κ →+* R := sAlg.toRingHom
  have hs : ∀ a : κ, residue R (s a) = a := TauCeti.residue_residueFieldSection F₀ R
  have hs_Λ₀ : ∀ a ∈ Λ₀, s (algebraMap k κ a) = algebraMap k R a := fun a ha ↦
    sAlg.commutes ⟨a, Subfield.subset_closure ha⟩
  -- Step 4: Show `T_set := Λ \ Λ₀` is finite of cardinality `r ≤ D`.
  let T_set : Set k := Λ \ Λ₀
  have hT_fin : T_set.Finite := by
    by_contra hinf
    obtain ⟨T_f, hT_f_sub, hT_f_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (D + 1)
    let eT : Fin (D + 1) ≃ T_f := (Fintype.equivFinOfCardEq (by simpa using hT_f_card)).symm
    let t' : Fin (D + 1) → k := fun j ↦ (eT j).val
    have ht'_inj : Function.Injective t' := Subtype.val_injective.comp eT.injective
    have hdisj' : Disjoint Λ₀ (Set.range t') := by
      rw [Set.disjoint_left]
      rintro x hx ⟨j, rfl⟩
      exact (hT_f_sub (eT j).property).2 hx
    have hsub' : Λ₀ ∪ Set.range t' ⊆ Λ := Set.union_subset hΛ₀Λ (by
      rintro _ ⟨j, rfl⟩; exact (hT_f_sub (eT j).property).1)
    have hli := cotangent_linearIndep_of_pIndep p hdim hCharκ hΛ₀_pi_κ s hs hs_Λ₀
      t' ht'_inj hdisj' (hΛ_pi.mono hsub') (fun j ↦ hΛ₀_cover (t' j))
    have hfin_cot : Module.finrank κ (CotangentSpace R) = D := by
      have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
      rw [hdim] at h1
      exact_mod_cast h1
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hfin_cot] at hle
    omega
  let T_fin : Finset k := hT_fin.toFinset
  let r : ℕ := T_fin.card
  let eT : Fin r ≃ T_fin := (Fintype.equivFinOfCardEq (Fintype.card_coe T_fin)).symm
  let t : Fin r → k := fun j ↦ (eT j).val
  have ht_inj : Function.Injective t := Subtype.val_injective.comp eT.injective
  have ht_range : Set.range t = T_set := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact hT_fin.mem_toFinset.mp (eT j).property
    · intro hx
      exact ⟨eT.symm ⟨x, hT_fin.mem_toFinset.mpr hx⟩, by simp [t]⟩
  have hdisj : Disjoint Λ₀ (Set.range t) := by
    rw [ht_range]
    exact disjoint_sdiff_self_right
  have hunion : Λ₀ ∪ Set.range t = Λ := by
    rw [ht_range]
    exact Set.union_sdiff_cancel hΛ₀Λ
  have hli := cotangent_linearIndep_of_pIndep p hdim hCharκ hΛ₀_pi_κ s hs hs_Λ₀
    t ht_inj hdisj (hunion.symm ▸ hΛ_pi) (fun j ↦ hΛ₀_cover (t j))
  have hfin_cot : Module.finrank κ (CotangentSpace R) = D := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [hdim] at h1
    exact_mod_cast h1
  have hr : r ≤ D := by
    have hle := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, hfin_cot] at hle
  -- Step 5: Extend `{toCotangent (y j)}` to a generating family `u : Fin D → R` of `𝔪_R`.
  have hy : ∀ j : Fin r, algebraMap k R (t j) - s (algebraMap k κ (t j)) ∈ maximalIdeal R :=
    fun j ↦ (residue_eq_zero_iff _).mp (by
      rw [map_sub, hs]
      change algebraMap k κ (t j) - algebraMap k κ (t j) = 0
      exact sub_self _)
  let v : Fin r → CotangentSpace R := fun j ↦ (maximalIdeal R).toCotangent ⟨_, hy j⟩
  let W : Submodule κ (CotangentSpace R) := Submodule.span κ (Set.range v)
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  have hfinW : Module.finrank κ W = r := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfinW' : Module.finrank κ W' = D - r := by
    have hadd : Module.finrank κ W + Module.finrank κ W' = D := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hW'
      rwa [hfin_cot] at h1
    omega
  let bW' := Module.finBasisOfFinrankEq κ W' hfinW'
  choose z_lift hz_lift using fun i : Fin (D - r) ↦
    (maximalIdeal R).toCotangent_surjective (bW' i : CotangentSpace R)
  let u : Fin D → R := fun i ↦
    if h : i.val < r then algebraMap k R (t ⟨i.val, h⟩) - s (algebraMap k κ (t ⟨i.val, h⟩))
    else (z_lift ⟨i.val - r, by omega⟩).val
  have hu_mem : ∀ i : Fin D, u i ∈ maximalIdeal R := fun i ↦ by
    dsimp only [u]
    split_ifs with h
    · exact hy ⟨i.val, h⟩
    · exact (z_lift ⟨i.val - r, by omega⟩).property
  have hu_span : Ideal.span (Set.range u) = maximalIdeal R := by
    let uSub : Fin D → maximalIdeal R := fun i ↦ ⟨u i, hu_mem i⟩
    have hspan_cot : Submodule.span κ ((maximalIdeal R).toCotangent '' Set.range uSub) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hW'.sup_eq_top, sup_le_iff]
      constructor
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine Submodule.subset_span ⟨uSub ⟨j.val, lt_of_lt_of_le j.isLt hr⟩, ⟨_, rfl⟩, ?_⟩
        dsimp only [v, uSub, u]
        simp [j.isLt]
      · intro w hw
        have hw_rep := bW'.sum_repr ⟨w, hw⟩
        have hw_val : w = ∑ i : Fin (D - r), (bW'.repr ⟨w, hw⟩ i) • (bW' i : CotangentSpace R) := by
          have h1 : w = (∑ i : Fin (D - r), (bW'.repr ⟨w, hw⟩ i) • bW' i : W').val :=
            congrArg Subtype.val hw_rep.symm
          simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
        rw [hw_val]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        have hlt : ¬ (r + i.val) < r := by omega
        have hltD : r + i.val < D := by omega
        refine Submodule.subset_span ⟨uSub ⟨r + i.val, hltD⟩, ⟨_, rfl⟩, ?_⟩
        dsimp only [uSub, u]
        simp only [hlt, ↓reduceDIte]
        have hsub : r + i.val - r = i.val := by omega
        have hfin : (⟨r + i.val - r, by omega⟩ : Fin (D - r)) = i := Fin.ext hsub
        exact (congrArg (maximalIdeal R).toCotangent
          (Subtype.ext (congrArg (fun j ↦ (z_lift j).val) hfin))).trans (hz_lift i)
    have hspan_m : Submodule.span R (Set.range uSub) = ⊤ :=
      IsLocalRing.CotangentSpace.span_image_eq_top_iff.mp hspan_cot
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hu_mem i
    · intro x hx
      have hxm : (⟨x, hx⟩ : maximalIdeal R) ∈ Submodule.span R (Set.range uSub) :=
        hspan_m.symm ▸ trivial
      have hmap := Submodule.mem_map_of_mem (f := (maximalIdeal R).subtype) hxm
      rw [Submodule.map_span, ← Set.range_comp] at hmap
      exact hmap
  -- Step 6: Build the Cohen power series isomorphism `e : MvPowerSeries (Fin D) κ ≃+* R`.
  have hs_surj : Function.Surjective ((residue R).comp s) := fun a ↦ ⟨a, hs a⟩
  obtain ⟨e, heC, heX⟩ := mvPowerSeries_equiv_of_isRegularLocalRing hdim s hs_surj u hu_span
  refine ⟨hCharκ, Λ₀, r, hr, t, s, u, e, hΛ₀_pi_κ, hΛ₀_cover, ht_inj, hdisj,
    hunion.symm ▸ hΛ_pi, hunion.symm ▸ hΛ_top, hs, hs_Λ₀, hu_span, heC, heX, fun j ↦ ?_⟩
  dsimp only [u]
  simp only [j.isLt, ↓reduceDIte]
  ring

end CotangentIndependence

/-! ### Section 4: Characteristic `p` Case I (`r < d + 1`) -/

section CharPCaseI

/-- In `MvPowerSeries (Fin D) κ`, no variable `X i` lies in `(maximalIdeal)^2`. -/
private theorem mvPowerSeries_X_notMem_maximalIdeal_sq {κ : Type u} [Field κ] (D : ℕ) (i : Fin D) :
    (MvPowerSeries.X i : MvPowerSeries (Fin D) κ) ∉
      (maximalIdeal (MvPowerSeries (Fin D) κ)) ^ 2 := by
  intro hmem
  have hcoeff0 : ∀ f ∈ (maximalIdeal (MvPowerSeries (Fin D) κ)) ^ 2,
      MvPowerSeries.coeff (Finsupp.single i 1) f = 0 := by
    intro f hf
    rw [pow_two] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ by
      rw [map_add, hx, hy, add_zero])
    have ha0 : MvPowerSeries.coeff 0 a = 0 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
      by_contra hne
      exact (mem_maximalIdeal a).mp ha
        ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hne))
    have hb0 : MvPowerSeries.coeff 0 b = 0 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
      by_contra hne
      exact (mem_maximalIdeal b).mp hb
        ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hne))
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    have hsum_i : pq.1 i + pq.2 i = 1 := by
      have := congrArg (fun f : Fin D →₀ ℕ ↦ f i) hpq
      simpa [add_apply] using this
    have hother : ∀ j ≠ i, pq.1 j = 0 ∧ pq.2 j = 0 := fun j hj ↦ by
      have := congrArg (fun f : Fin D →₀ ℕ ↦ f j) hpq
      simp only [add_apply, Finsupp.single_eq_of_ne hj] at this
      exact ⟨by omega, by omega⟩
    rcases (show pq.1 i = 0 ∨ pq.2 i = 0 by omega) with h1 | h2
    · have hp1 : pq.1 = 0 := Finsupp.ext fun j ↦ if hj : j = i then hj ▸ h1 else (hother j hj).1
      rw [hp1, ha0, zero_mul]
    · have hp2 : pq.2 = 0 := Finsupp.ext fun j ↦ if hj : j = i then hj ▸ h2 else (hother j hj).2
      rw [hp2, hb0, mul_zero]
  have h1 := hcoeff0 _ hmem
  simp [MvPowerSeries.coeff_X] at h1

/-- **Characteristic `p` Case I (`r < d + 1`)**: If a complete regular local `k`-algebra `R`
of dimension `d + 1` (geometrically regular over `k`) has `r < d + 1` in its `p`-basis power
series decomposition, then `k → R` factors through the smooth algebra `k[X]` with regular
`k[X] → R` of fiber dimension `≤ d`, and hence admits smooth factorization by induction. -/
theorem hasSmoothFactorization_charP_caseI (d : ℕ)
    (hIH : ∀ (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
      [IsNoetherianRing A] [IsNoetherianRing R] [TauCeti.Excellence.RegularAlgebraMap A R],
      FiberDimLE A R (some d) → HasSmoothFactorization A R)
    {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsRegularLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (hdim : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hCharκ : CharP (ResidueField R) p)
    {Λ₀ : Set k} {r : ℕ} (hr_lt : r < d + 1) (t : Fin r → k)
    (s : ResidueField R →+* R) (u : Fin (d + 1) → R)
    (e : MvPowerSeries (Fin (d + 1)) (ResidueField R) ≃+* R)
    (hΛ₀_pi : PIndep p (ResidueField R) (algebraMap k (ResidueField R) '' Λ₀))
    (hΛ₀_cover : ∀ c : k, algebraMap k (ResidueField R) c ∈
      adjoinPow p (ResidueField R) (algebraMap k (ResidueField R) '' Λ₀))
    (ht_inj : Function.Injective t)
    (hdisj : Disjoint Λ₀ (Set.range t))
    (hΛ_top : adjoinPow p k (Λ₀ ∪ Set.range t) = ⊤)
    (hs_Λ₀ : ∀ a ∈ Λ₀, s (algebraMap k (ResidueField R) a) = algebraMap k R a)
    (hu_span : Ideal.span (Set.range u) = maximalIdeal R)
    (heC : e.toRingHom.comp MvPowerSeries.C = s)
    (heX : ∀ i : Fin (d + 1), e (MvPowerSeries.X i) = u i)
    (ht_eq : ∀ j : Fin r, algebraMap k R (t j) =
      s (algebraMap k (ResidueField R) (t j)) + u ⟨j.val, lt_trans j.isLt hr_lt⟩) :
    HasSmoothFactorization k R := by
  classical
  set κ := ResidueField R
  have hp : p.Prime := Fact.out
  have : ExpChar k p := .prime hp
  have : ExpChar κ p := .prime hp
  have hCharR : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : ExpChar R p := .prime hp
  have hCharKX : CharP k[X] p := charP_of_injective_algebraMap Polynomial.C_injective p
  have : ExpChar k[X] p := .prime hp
  have : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  let i_d : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let x : R := u i_d
  have hxm : x ∈ maximalIdeal R := hu_span ▸ Ideal.subset_span ⟨i_d, rfl⟩
  have hx2 : x ∉ maximalIdeal R ^ 2 := by
    intro hmem
    have hmap : (maximalIdeal R ^ 2).map e.symm.toRingHom =
        maximalIdeal (MvPowerSeries (Fin (d + 1)) κ) ^ 2 := by
      rw [Ideal.map_pow]
      congr 1
      exact IsLocalRing.map_ringEquiv_maximalIdeal e.symm
    have hX : MvPowerSeries.X i_d ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) κ) ^ 2 := by
      have hXe : MvPowerSeries.X i_d = e.symm x := (e.symm_apply_eq.mpr (heX i_d).symm).symm
      rw [← hmap, hXe]
      exact Ideal.mem_map_of_mem _ hmem
    exact mvPowerSeries_X_notMem_maximalIdeal_sq (d + 1) i_d hX
  have hx0 : x ≠ 0 := fun h0 ↦ hx2 (h0 ▸ zero_mem _)
  let : Algebra k[X] R := (Polynomial.aeval x : k[X] →ₐ[k] R).toRingHom.toAlgebra
  have : IsScalarTower k k[X] R := .of_algebraMap_eq fun c ↦ by
    change algebraMap k R c = Polynomial.aeval x (Polynomial.C c)
    simp
  have hflat : Module.Flat k[X] R := flat_polynomial_of_mem_maximalIdeal hxm hx0
  have hfib := fiber_regular_and_dim_polynomial (k := k) hdim hxm hx2
  have hdim_poly : FiberDimLE k[X] R (some d) := fun q _ ↦ (hfib q).2
  -- Show `(relativeFrobenius k[X] R p).Flat` via `flat_of_injective_range_eq_mvPowerSeriesSubring`.
  let Φ : FrobBase k[X] p ⊗[k[X]] R →+* MvPowerSeries (Fin (d + 1)) κ :=
    e.symm.toRingHom.comp (relativeFrobenius k[X] R p)
  let K' : Subfield κ := adjoinPow p κ (algebraMap k κ '' Λ₀)
  let S_idx : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ i.val < r ∨ i.val = d
  have hΦ_tmul (f : k[X]) (g : R) :
      Φ (⟨f⟩ ⊗ₜ[k[X]] g) = e.symm (Polynomial.aeval x f) * (e.symm g) ^ p := by
    change e.symm (relativeFrobenius k[X] R p (⟨f⟩ ⊗ₜ[k[X]] g)) = _
    rw [relativeFrobenius_tmul, map_mul, map_pow]
    rfl
  have he_C (a : κ) : e.symm (s a) = MvPowerSeries.C a := by
    rw [e.symm_apply_eq]
    exact (RingHom.congr_fun heC a).symm
  have he_X (i : Fin (d + 1)) : e.symm (u i) = MvPowerSeries.X i :=
    e.symm_apply_eq.mpr (heX i).symm
  have he_Λ₀ (a : k) (ha : a ∈ Λ₀) :
      e.symm (algebraMap k R a) = MvPowerSeries.C (algebraMap k κ a) := by
    rw [← hs_Λ₀ a ha, he_C]
  have he_t (j : Fin r) :
      e.symm (algebraMap k R (t j)) =
        MvPowerSeries.C (algebraMap k κ (t j)) +
            MvPowerSeries.X ⟨j.val, lt_trans j.isLt hr_lt⟩ := by
    rw [ht_eq j, map_add, he_C, he_X]
  -- Range of `Φ`.
  have hΦ_range : Set.range Φ =
      (Subring.closure (MvPowerSeries.C '' (K' : Set κ) ∪
        Set.range (fun g : MvPowerSeries (Fin (d + 1)) κ ↦ g ^ p) ∪
        MvPowerSeries.X '' (S_idx : Set (Fin (d + 1)))) :
          Set (MvPowerSeries (Fin (d + 1)) κ)) := by
    let Tsub := Subring.closure (MvPowerSeries.C '' (K' : Set κ) ∪
      Set.range (fun g : MvPowerSeries (Fin (d + 1)) κ ↦ g ^ p) ∪
      MvPowerSeries.X '' (S_idx : Set (Fin (d + 1))))
    suffices hsr : Φ.range = Tsub by exact congrArg SetLike.coe hsr
    refine le_antisymm ?_ ?_
    · -- `Φ.range ≤ Tsub`: first show `e.symm (algebraMap k R c) ∈ Tsub` for all `c : k`.
      have hk_in : ∀ c : k, e.symm (algebraMap k R c) ∈ Tsub := by
        let E : Subfield k :=
          { carrier := {c | e.symm (algebraMap k R c) ∈ Tsub}
            one_mem' := by
              change e.symm (algebraMap k R 1) ∈ Tsub
              rw [map_one, map_one]
              exact one_mem Tsub
            zero_mem' := by
              change e.symm (algebraMap k R 0) ∈ Tsub
              rw [map_zero, map_zero]
              exact zero_mem Tsub
            add_mem' := fun ha hb ↦ by
              change e.symm (algebraMap k R _) ∈ Tsub
              rw [map_add, map_add]
              exact add_mem ha hb
            neg_mem' := fun ha ↦ by
              change e.symm (algebraMap k R _) ∈ Tsub
              rw [map_neg, map_neg]
              exact neg_mem ha
            mul_mem' := fun ha hb ↦ by
              change e.symm (algebraMap k R _) ∈ Tsub
              rw [map_mul, map_mul]
              exact mul_mem ha hb
            inv_mem' := fun {a} ha ↦ by
              change e.symm (algebraMap k R a⁻¹) ∈ Tsub
              by_cases ha0 : a = 0
              · rw [ha0, inv_zero, map_zero, map_zero]; exact zero_mem Tsub
              · have heq : a⁻¹ = a ^ (p - 1) * (a⁻¹) ^ p := by
                  rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero p ha0),
                    show a⁻¹ * a ^ p = a⁻¹ * (a * a ^ (p - 1)) by
                      rw [← pow_succ', Nat.sub_add_cancel hp.one_le],
                    ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
                rw [heq, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
                exact mul_mem (pow_mem ha (p - 1))
                  (Subring.subset_closure (Or.inl (Or.inr ⟨_, rfl⟩))) }
        have hle : adjoinPow p k (Λ₀ ∪ Set.range t) ≤ E := by
          rw [adjoinPow_le_iff]
          refine ⟨fun b ↦ ?_, ?_⟩
          · change e.symm (algebraMap k R (b ^ p)) ∈ Tsub
            rw [map_pow, map_pow]
            exact Subring.subset_closure (Or.inl (Or.inr ⟨_, rfl⟩))
          · rintro c (hc | ⟨j, rfl⟩)
            · change e.symm (algebraMap k R c) ∈ Tsub
              rw [he_Λ₀ c hc]
              exact Subring.subset_closure
                (Or.inl (Or.inl ⟨_, subset_adjoinPow _ ⟨c, hc, rfl⟩, rfl⟩))
            · change e.symm (algebraMap k R (t j)) ∈ Tsub
              rw [he_t j]
              refine add_mem
                (Subring.subset_closure (Or.inl (Or.inl ⟨_, hΛ₀_cover (t j), rfl⟩)))
                (Subring.subset_closure (Or.inr ⟨⟨j.val, lt_trans j.isLt hr_lt⟩, ?_, rfl⟩))
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl j.isLt⟩)
        intro c
        exact hle (hΛ_top.symm ▸ trivial)
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul fa g =>
        rcases fa with ⟨f⟩
        rw [hΦ_tmul]
        refine mul_mem ?_ (Subring.subset_closure (Or.inl (Or.inr ⟨e.symm g, rfl⟩)))
        induction f using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow]
          refine mul_mem (hk_in c) (pow_mem ?_ n)
          rw [he_X i_d]
          exact Subring.subset_closure (Or.inr ⟨i_d,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩), rfl⟩)
      | add z₁ z₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    · -- `Tsub ≤ Φ.range`.
      have hK'_in : ∀ a ∈ K', MvPowerSeries.C a ∈ Φ.range := by
        intro a ha
        rw [← SetLike.mem_coe, adjoinPow_eq_subring_closure, SetLike.mem_coe] at ha
        refine Subring.closure_induction (p := fun y _ ↦ MvPowerSeries.C y ∈ Φ.range)
          ?_ ?_ ?_ ?_ ?_ ?_ ha
        · rintro y (⟨b, rfl⟩ | ⟨c, hc, rfl⟩)
          · refine ⟨(1 : FrobBase k[X] p) ⊗ₜ[k[X]] e (MvPowerSeries.C b), ?_⟩
            rw [show (1 : FrobBase k[X] p) = ⟨1⟩ from rfl, hΦ_tmul, map_one, map_one, one_mul,
              RingEquiv.symm_apply_apply, ← map_pow]
            rfl
          · refine ⟨⟨Polynomial.C c⟩ ⊗ₜ[k[X]] (1 : R), ?_⟩
            rw [hΦ_tmul, map_one, one_pow, mul_one, Polynomial.aeval_C, he_Λ₀ c hc]
        · rw [map_zero]; exact zero_mem _
        · rw [map_one]; exact one_mem _
        · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
        · intro y _ hy; rw [map_neg]; exact neg_mem hy
        · intro y₁ y₂ _ _ h₁ h₂; rw [map_mul]; exact mul_mem h₁ h₂
      rw [Subring.closure_le]
      rintro y ((⟨a, ha, rfl⟩ | ⟨g, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact hK'_in a ha
      · refine ⟨(1 : FrobBase k[X] p) ⊗ₜ[k[X]] e g, ?_⟩
        rw [show (1 : FrobBase k[X] p) = ⟨1⟩ from rfl, hΦ_tmul, map_one, map_one, one_mul,
          RingEquiv.symm_apply_apply]
      · rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2 with hir | hid
        · let j : Fin r := ⟨i.val, hir⟩
          have hi_eq : (⟨j.val, lt_trans j.isLt hr_lt⟩ : Fin (d + 1)) = i := Fin.ext rfl
          have hX_eq : MvPowerSeries.X i =
              e.symm (algebraMap k R (t j)) - MvPowerSeries.C (algebraMap k κ (t j)) := by
            rw [he_t j, hi_eq, add_sub_cancel_left]
          rw [hX_eq]
          refine sub_mem ?_ (hK'_in _ (hΛ₀_cover (t j)))
          refine ⟨⟨Polynomial.C (t j)⟩ ⊗ₜ[k[X]] (1 : R), ?_⟩
          rw [hΦ_tmul, map_one, one_pow, mul_one, Polynomial.aeval_C]
        · have hi_eq : i = i_d := Fin.ext hid
          rw [hi_eq, ← he_X i_d]
          refine ⟨⟨Polynomial.X⟩ ⊗ₜ[k[X]] (1 : R), ?_⟩
          rw [hΦ_tmul, map_one, one_pow, mul_one, Polynomial.aeval_X]
  -- Injectivity of `Φ`.
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    -- Every `z : FrobBase k[X] p ⊗[k[X]] R` can be represented over some finite `U₀ ⊆ Λ₀`.
    have hsmul_frob (f q : k[X]) (g : R) :
        (⟨f * q ^ p⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] g =
          (⟨f⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] (Polynomial.aeval x q * g) := by
      have h1 : (⟨f * q ^ p⟩ : FrobBase k[X] p) = q • (⟨f⟩ : FrobBase k[X] p) := by
        change (⟨f * q ^ p⟩ : FrobBase k[X] p) = ⟨q ^ p * f⟩
        rw [mul_comm]
      rw [h1, TensorProduct.smul_tmul]
      rfl
    have hrep_z : ∃ U₀ : Finset k, (U₀ : Set k) ⊆ Λ₀ ∧
        ∃ g : (U₀ → Fin p) → (S_idx → Fin p) → R,
          z = ∑ α : U₀ → Fin p, ∑ β : S_idx → Fin p,
            (⟨Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
              ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
                else Polynomial.X) ^ (β i).val⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] (g α β) := by
      -- First reduce any single tensor `⟨C c * X ^ n⟩ ⊗ₜ g₀` to a representation over some `U₀`.
      have hrep_mono (c : k) (n : ℕ) (g₀ : R) :
          ∃ U₀ : Finset k, (U₀ : Set k) ⊆ Λ₀ ∧
            ∃ g : (U₀ → Fin p) → (S_idx → Fin p) → R,
              (⟨Polynomial.C c * Polynomial.X ^ n⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] g₀ =
                ∑ α : U₀ → Fin p, ∑ β : S_idx → Fin p,
                  (⟨Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
                    ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
                      else Polynomial.X) ^ (β i).val⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] (g α β) := by
        have hc_mem : c ∈ adjoinPow p k (Λ₀ ∪ Set.range t) := hΛ_top.symm ▸ trivial
        obtain ⟨W_f, hW_sub, hcW⟩ := mem_adjoinPow_iff_exists_finset.mp hc_mem
        let U₀ : Finset k := W_f.filter fun a ↦ a ∈ Λ₀
        have hU₀_sub : (U₀ : Set k) ⊆ Λ₀ := fun a ha ↦ (Finset.mem_filter.mp ha).2
        let T_f : Finset k := Finset.univ.image t
        have htT (j : Fin r) : t j ∈ T_f := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have hW_in : (W_f : Set k) ⊆ (↑(U₀ ∪ T_f) : Set k) := fun a ha ↦ by
          rcases hW_sub ha with hΛ | ⟨j, rfl⟩
          · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hΛ⟩))
          · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (htT j))
        obtain ⟨c_coef, hc_eq⟩ := exists_pMonomial_repr_of_mem_adjoinPow (U₀ ∪ T_f)
          (adjoinPow_mono hW_in hcW)
        have hdisj_UT : Disjoint U₀ T_f := Finset.disjoint_left.mpr fun a haU haT ↦ by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp haT
          exact Set.disjoint_left.mp hdisj (hU₀_sub haU) ⟨j, rfl⟩
        let eUT : ↥(U₀ ∪ T_f) ≃ ↥U₀ ⊕ Fin r :=
          { toFun := fun w ↦ if hw : w.val ∈ U₀ then Sum.inl ⟨w.val, hw⟩
              else Sum.inr (Finset.mem_image.mp
                  ((Finset.mem_union.mp w.property).resolve_left hw)).choose
            invFun := fun s ↦ match s with
              | Sum.inl u => ⟨u.val, Finset.mem_union_left _ u.property⟩
              | Sum.inr j => ⟨t j, Finset.mem_union_right _ (htT j)⟩
            left_inv := fun w ↦ by
              by_cases hw : w.val ∈ U₀
              · simp only [hw, ↓reduceDIte]
              · simp only [hw, ↓reduceDIte]
                exact Subtype.ext (Finset.mem_image.mp
                  ((Finset.mem_union.mp w.property).resolve_left hw)).choose_spec.2
            right_inv := fun s ↦ by
              cases s with
              | inl u => simp [u.property]
              | inr j =>
                have hnot : t j ∉ U₀ := fun h ↦ Finset.disjoint_left.mp hdisj_UT h (htT j)
                simp only [hnot, ↓reduceDIte]
                exact congrArg Sum.inr (ht_inj (Finset.mem_image.mp ((Finset.mem_union.mp
                  (Finset.mem_union_right U₀ (htT j))).resolve_left hnot)).choose_spec.2) }
        -- Split `S_idx` into `i.1 < r` (corresponding to `Fin r`) and `i = i_d`.
        let eS : ↥S_idx ≃ Option (Fin r) :=
          { toFun := fun i ↦ if hi : i.val.val < r then some ⟨i.val.val, hi⟩ else none
            invFun := fun o ↦ match o with
              | some j => ⟨⟨j.val, lt_trans j.isLt hr_lt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl j.isLt⟩⟩
              | none => ⟨i_d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
            left_inv := fun i ↦ by
              by_cases hi : i.val.val < r
              · simp only [hi, ↓reduceDIte]
              · simp only [hi, ↓reduceDIte]
                have hid : i.val.val = d := (Finset.mem_filter.mp i.property).2.resolve_left hi
                exact Subtype.ext (Fin.ext hid.symm)
            right_inv := fun o ↦ by
              cases o with
              | some j => simp [j.isLt]
              | none =>
                have hnot : ¬ d < r := by omega
                simp [i_d, hnot] }
        let qn := n / p
        let rn : Fin p := ⟨n % p, Nat.mod_lt n hp.pos⟩
        let βOf (γ : Fin r → Fin p) : S_idx → Fin p := fun i ↦
          match eS i with
          | some j => γ j
          | none => rn
        have hβOf_inj : Function.Injective βOf := fun γ₁ γ₂ h ↦ funext fun j ↦ by
          have := congrFun h (eS.symm (some j))
          simpa only [βOf, Equiv.apply_symm_apply] using this
        refine ⟨U₀, hU₀_sub, fun α β ↦
          if hβ : ∃ γ : Fin r → Fin p, βOf γ = β then
            algebraMap k R (c_coef (fun w ↦ match eUT w with
              | Sum.inl u => α u
              | Sum.inr j => hβ.choose j)) * (x ^ qn * g₀)
          else 0, ?_⟩
        -- Rewrite LHS using `n = p * qn + rn` and `hc_eq`.
        have hX_split : Polynomial.C c * Polynomial.X ^ n =
            (Polynomial.C c * Polynomial.X ^ rn.val) * (Polynomial.X ^ qn) ^ p := by
          rw [← pow_mul, mul_comm qn p, mul_assoc, ← pow_add, add_comm rn.val, Nat.div_add_mod]
        rw [hX_split, hsmul_frob, Polynomial.aeval_X_pow, hc_eq, map_sum, Finset.sum_mul]
        have hsum_tmul : ∀ (f : (↥(U₀ ∪ T_f) → Fin p) → k[X]) (y : R),
            (⟨∑ i, f i⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] y =
              ∑ i, (⟨f i⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] y := by
          intro f y
          have hfe : (⟨∑ i, f i⟩ : FrobBase k[X] p) = ∑ i, (⟨f i⟩ : FrobBase k[X] p) :=
            (frobBaseEquiv k[X] p).injective (by rw [map_sum]; rfl)
          rw [hfe, TensorProduct.sum_tmul]
        rw [hsum_tmul]
        let ePair : (↥(U₀ ∪ T_f) → Fin p) ≃ (↥U₀ → Fin p) × (Fin r → Fin p) :=
          (Equiv.arrowCongr eUT (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
        rw [← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        -- Collapse the RHS sum over `β` to those of the form `βOf γ`.
        have hrhs : ∑ β : S_idx → Fin p,
            (⟨Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
              ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
                else Polynomial.X) ^ (β i).val⟩ : FrobBase k[X] p) ⊗ₜ[k[X]]
            (if hβ : ∃ γ : Fin r → Fin p, βOf γ = β then
              algebraMap k R (c_coef (fun w ↦ match eUT w with
                | Sum.inl u => α u
                | Sum.inr j => hβ.choose j)) * (x ^ qn * g₀)
            else 0) =
          ∑ γ : Fin r → Fin p,
            (⟨Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
              ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
                else Polynomial.X) ^ (βOf γ i).val⟩ : FrobBase k[X] p) ⊗ₜ[k[X]]
            (algebraMap k R (c_coef (ePair.symm (α, γ))) * (x ^ qn * g₀)) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image βOf))]
          · rw [Finset.sum_image (fun _ _ _ _ h ↦ hβOf_inj h)]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            have hex : ∃ γ' : Fin r → Fin p, βOf γ' = βOf γ := ⟨γ, rfl⟩
            simp only [hex, ↓reduceDIte]
            rw [hβOf_inj hex.choose_spec]
            congr 4
            funext w
            cases hw : eUT w <;> simp [ePair, hw]
          · intro β _ hβnot
            have hnot : ¬ ∃ γ : Fin r → Fin p, βOf γ = β := by
              rintro ⟨γ, rfl⟩
              exact hβnot (Finset.mem_image.mpr ⟨γ, Finset.mem_univ _, rfl⟩)
            simp [hnot]
        rw [hrhs]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        have hprod_UT : ∏ w : ↥(U₀ ∪ T_f), (w : k) ^ (ePair.symm (α, γ) w).val =
            (∏ u : U₀, (u : k) ^ (α u).val) * (∏ j : Fin r, (t j) ^ (γ j).val) := by
          rw [← Equiv.prod_comp eUT.symm, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun u _ ↦ ?_
            have h1 : ePair.symm (α, γ) (eUT.symm (Sum.inl u)) = α u := by simp [ePair]
            rw [h1]
            rfl
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            have h1 : ePair.symm (α, γ) (eUT.symm (Sum.inr j)) = γ j := by simp [ePair]
            rw [h1]
            rfl
        have hprod_S : ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
              else Polynomial.X) ^ (βOf γ i).val =
            Polynomial.C (∏ j : Fin r, (t j) ^ (γ j).val) * Polynomial.X ^ rn.val := by
          rw [← Equiv.prod_comp eS.symm, Fintype.prod_option, mul_comm]
          congr 1
          · rw [map_prod]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            simp [eS, βOf, j.isLt]
          · have hnot : ¬ d < r := by omega
            simp [eS, βOf, i_d, hnot]
        rw [hprod_UT, hprod_S, map_mul, map_mul, map_pow]
        have hrearr : (Polynomial.C (c_coef (ePair.symm (α, γ))) ^ p *
            (Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
              Polynomial.C (∏ j : Fin r, (t j) ^ (γ j).val))) * Polynomial.X ^ rn.val =
          (Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
            (Polynomial.C (∏ j : Fin r, (t j) ^ (γ j).val) * Polynomial.X ^ rn.val)) *
            (Polynomial.C (c_coef (ePair.symm (α, γ)))) ^ p := by ring
        rw [hrearr, hsmul_frob, Polynomial.aeval_C]
      -- Combine representations when enlarging `U₀ ⊆ U₁`.
      have hweaken : ∀ {U₀ U₁ : Finset k} (hsub : U₀ ⊆ U₁)
          (g : (U₀ → Fin p) → (S_idx → Fin p) → R),
          ∃ g' : (U₁ → Fin p) → (S_idx → Fin p) → R,
            ∑ α : U₀ → Fin p, ∑ β : S_idx → Fin p,
              (⟨Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
                ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
                  else Polynomial.X) ^ (β i).val⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] (g α β) =
            ∑ α : U₁ → Fin p, ∑ β : S_idx → Fin p,
              (⟨Polynomial.C (∏ u : U₁, (u : k) ^ (α u).val) *
                ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
                  else Polynomial.X) ^ (β i).val⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] (g' α β) := by
        intro U₀ U₁ hsub g
        let extα (α : U₀ → Fin p) : U₁ → Fin p := fun u ↦
          if hu : u.val ∈ U₀ then α ⟨u.val, hu⟩ else ⟨0, hp.pos⟩
        have hextα_inj : Function.Injective extα := fun α₁ α₂ h ↦ funext fun u ↦ by
          have := congrFun h ⟨u.val, hsub u.property⟩
          simpa only [extα, u.property, ↓reduceDIte] using this
        refine ⟨fun α β ↦ if hα : ∃ α₀, extα α₀ = α then g hα.choose β else 0, ?_⟩
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image extα))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ hextα_inj h)]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have hex : ∃ α₀, extα α₀ = extα α := ⟨α, rfl⟩
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [hex, ↓reduceDIte, hextα_inj hex.choose_spec]
          congr 2
          -- `∏ u : U₁, u ^ (extα α u) = ∏ u : U₀, u ^ (α u)`.
          have hprod_eq : ∏ u : U₁, (u : k) ^ (extα α u).val = ∏ u : U₀, (u : k) ^ (α u).val := by
            rw [← Finset.prod_subset (Finset.subset_univ
              (Finset.univ.image (fun u : U₀ ↦ (⟨u.val, hsub u.property⟩ : U₁))))]
            · rw [Finset.prod_image (f := fun u : U₁ ↦ (u : k) ^ (extα α u).val)
                (g := fun u : U₀ ↦ (⟨u.val, hsub u.property⟩ : U₁))
                (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U₁ → k) h))]
              refine Finset.prod_congr rfl fun u _ ↦ by simp [extα, u.property]
            · intro u _ hu_not
              have hnot : u.val ∉ U₀ := fun h ↦ hu_not
                (Finset.mem_image.mpr ⟨⟨u.val, h⟩, Finset.mem_univ _, rfl⟩)
              simp [extα, hnot]
          rw [hprod_eq]
        · intro α _ hα_not
          have hnot : ¬ ∃ α₀, extα α₀ = α := by
            rintro ⟨α₀, rfl⟩
            exact hα_not (Finset.mem_image.mpr ⟨α₀, Finset.mem_univ _, rfl⟩)
          refine Finset.sum_eq_zero fun β _ ↦ by simp [hnot]
      -- Closure of representable elements under addition.
      have hrep_add : ∀ {z₁ z₂ : FrobBase k[X] p ⊗[k[X]] R},
          (∃ U₀ : Finset k, (U₀ : Set k) ⊆ Λ₀ ∧ ∃ g : (U₀ → Fin p) → (S_idx → Fin p) → R,
            z₁ = ∑ α : U₀ → Fin p, ∑ β : S_idx → Fin p,
              (⟨Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
                ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
                  else Polynomial.X) ^ (β i).val⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] (g α β)) →
          (∃ U₀ : Finset k, (U₀ : Set k) ⊆ Λ₀ ∧ ∃ g : (U₀ → Fin p) → (S_idx → Fin p) → R,
            z₂ = ∑ α : U₀ → Fin p, ∑ β : S_idx → Fin p,
              (⟨Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
                ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
                  else Polynomial.X) ^ (β i).val⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] (g α β)) →
          ∃ U₀ : Finset k, (U₀ : Set k) ⊆ Λ₀ ∧ ∃ g : (U₀ → Fin p) → (S_idx → Fin p) → R,
            z₁ + z₂ = ∑ α : U₀ → Fin p, ∑ β : S_idx → Fin p,
              (⟨Polynomial.C (∏ u : U₀, (u : k) ^ (α u).val) *
                ∏ i : S_idx, (if hi : i.val < r then Polynomial.C (t ⟨i.val, hi⟩)
                  else Polynomial.X) ^ (β i).val⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] (g α β) := by
        rintro z₁ z₂ ⟨U₁, hU₁, g₁, rfl⟩ ⟨U₂, hU₂, g₂, rfl⟩
        obtain ⟨g₁', hg₁'⟩ := hweaken (Finset.subset_union_left (s₂ := U₂)) g₁
        obtain ⟨g₂', hg₂'⟩ := hweaken (Finset.subset_union_right (s₁ := U₁)) g₂
        refine ⟨U₁ ∪ U₂, by simpa using Set.union_subset hU₁ hU₂,
          fun α β ↦ g₁' α β + g₂' α β, ?_⟩
        rw [hg₁', hg₂', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ ↦ (TensorProduct.tmul_add _ _ _).symm
      clear hz
      induction z using TensorProduct.inductionOn with
      | tmul fa g₀ =>
        rcases fa with ⟨f⟩
        induction f using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ =>
          have hadd : (⟨p₁ + p₂⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] g₀ =
              (⟨p₁⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] g₀ + (⟨p₂⟩ : FrobBase k[X] p) ⊗ₜ[k[X]] g₀ :=
            TensorProduct.add_tmul _ _ _
          rw [hadd]
          exact hrep_add h₁ h₂
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          exact hrep_mono c n g₀
      | add z₁ z₂ h₁ h₂ => exact hrep_add h₁ h₂
    obtain ⟨U₀, hU₀_sub, g, hz_eq⟩ := hrep_z
    rw [hz_eq] at hz ⊢
    -- Apply `mvPowerSeries_pMonomial_eq_zero_of_sum_eq_zero` to `U := U₀.image (algebraMap k κ)`.
    let U : Finset κ := U₀.image (algebraMap k κ)
    have hU_pi : PIndep p κ (U : Set κ) := by
      have hU_sub : (U : Set κ) ⊆ algebraMap k κ '' Λ₀ := by
        rw [Finset.coe_image]
        exact Set.image_mono hU₀_sub
      exact hΛ₀_pi.mono hU_sub
    let eU : ↥U₀ ≃ ↥U :=
      { toFun := fun u ↦ ⟨algebraMap k κ u.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
        invFun := fun y ↦ ⟨(Finset.mem_image.mp y.property).choose,
          (Finset.mem_image.mp y.property).choose_spec.1⟩
        left_inv := fun u ↦ Subtype.ext ((algebraMap k κ).injective
          (Finset.mem_image.mp (Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩)).choose_spec.2)
        right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.property).choose_spec.2 }
    let aS : S_idx → κ :=
        fun i ↦ if hi : i.val.val < r then algebraMap k κ (t ⟨i.val.val, hi⟩) else 0
    let hS : (U → Fin p) → (S_idx → Fin p) → MvPowerSeries (Fin (d + 1)) κ :=
      fun α β ↦ e.symm (g (fun u ↦ α (eU u)) β)
    have hsum_zero : ∑ α : U → Fin p, ∑ β : S_idx → Fin p,
        (MvPowerSeries.C (∏ u : U, (u : κ) ^ (α u).val)) *
        (∏ i : S_idx, (MvPowerSeries.C (aS i) + MvPowerSeries.X i.val) ^ (β i).val) *
        (hS α β) ^ p = 0 := by
      rw [← hz, map_sum]
      let eα : (U₀ → Fin p) ≃ (U → Fin p) := Equiv.arrowCongr eU (Equiv.refl _)
      rw [← Equiv.sum_comp eα]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hΦ_tmul, map_mul, map_mul, Polynomial.aeval_C]
      have hU_prod : MvPowerSeries.C (∏ u : U, (u : κ) ^ (eα α u).val) =
          ∏ u : U₀, e.symm (algebraMap k R u.val) ^ (α u).val := by
        rw [map_prod, ← Equiv.prod_comp eU]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [he_Λ₀ u.val (hU₀_sub u.property), map_pow]
        simp only [eα, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
          Equiv.symm_apply_apply]
        rfl
      have hS_prod : ∏ i : S_idx, (MvPowerSeries.C (aS i) + MvPowerSeries.X i.val) ^ (β i).val =
          ∏ i : S_idx, (e.symm (Polynomial.aeval x (if hi : i.val.val < r then
            Polynomial.C (t ⟨i.val.val, hi⟩) else Polynomial.X))) ^ (β i).val := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i.val.val < r
        · simp only [aS, hi, ↓reduceDIte, Polynomial.aeval_C]
          rw [he_t ⟨i.val.val, hi⟩]
        · have hid : i.val = i_d := Fin.ext ((Finset.mem_filter.mp i.property).2.resolve_left hi)
          simp only [aS, hi, ↓reduceDIte, map_zero, zero_add, Polynomial.aeval_X]
          rw [hid, he_X i_d]
      have hh_eq : hS (eα α) β = e.symm (g α β) := by
        dsimp only [hS, eα]
        congr 2
        funext u
        simp [Equiv.arrowCongr_apply]
      rw [hU_prod, hS_prod, hh_eq]
      simp only [map_prod, map_pow]
    have hall0 := mvPowerSeries_pMonomial_eq_zero_of_sum_eq_zero p (d + 1) hU_pi aS hS hsum_zero
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    have hg0 : g α β = 0 := e.symm.injective (by
      have h1 := hall0 (fun y ↦ α (eU.symm y)) β
      simpa [hS] using h1)
    rw [hg0, TensorProduct.tmul_zero]
  have hΦ_flat : Φ.Flat :=
    flat_of_injective_range_eq_mvPowerSeriesSubring p (d + 1) K'
      (frobenius_range_le_adjoinPow _) S_idx Φ hΦ_inj hΦ_range
  have hRelFrob_flat : (relativeFrobenius k[X] R p).Flat := by
    have heq : relativeFrobenius k[X] R p = e.toRingHom.comp Φ := by
      apply RingHom.ext; intro z
      change relativeFrobenius k[X] R p z = e (e.symm (relativeFrobenius k[X] R p z))
      rw [RingEquiv.apply_symm_apply]
    rw [heq]
    exact hΦ_flat.comp (RingHom.Flat.of_bijective e.bijective)
  have : TauCeti.Excellence.RegularAlgebraMap k[X] R :=
    regularAlgebraMap_of_flat_relativeFrobenius p hRelFrob_flat
  have : Algebra.Smooth k k[X] :=
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv.{_, 0} k PUnit)
  exact HasSmoothFactorization.trans HasSmoothFactorization.of_smooth (hIH k[X] R hdim_poly)

end CharPCaseI

end Algebra
