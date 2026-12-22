module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerHomomorphism
public import PaperLib.RepresentationTheory.BrauerBlock.DefectGroup
public import PaperLib.RepresentationTheory.BrauerBlock.PrincipalBlockNilpotent

import TauCeti.GroupTheory.PGroup.FixedPointSum

/-!
# Brauer's Third Main Theorem and Principal Block Defect Groups

This module proves Brauer's Third Main Theorem over any field `F` of prime characteristic `p`
(`[Fact p.Prime]`, `[CharP F p]`): for any finite group `G` and any `p`-subgroup `Q ≤ G`, the
Brauer homomorphism `MonoidAlgebra.brauerRestrict F Q : F[G] → F[C_G(Q)]` sends
`MonoidAlgebra.principalBlockIdempotent F G` to
`MonoidAlgebra.principalBlockIdempotent F (Subgroup.centralizer (Q : Set G))`. It also deduces
nonvanishing of this image, characterizes the defect groups of the principal block as the Sylow
`p`-subgroups of `G`, and records a `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` at `p = 3`.

## Main declarations

- `MonoidAlgebra.brauerRestrict_principalBlockIdempotent`: Brauer's Third Main Theorem for
  arbitrary prime `p`.
- `MonoidAlgebra.brauerRestrict_principalBlockIdempotent_ne_zero`: nonvanishing of the Brauer
  restriction of `principalBlockIdempotent F G` at any `p`-subgroup `Q ≤ G`.
- `MonoidAlgebra.isDefectGroup_principalBlockIdempotent_sylow`,
  `MonoidAlgebra.isDefectGroup_principalBlockIdempotent_iff`: every Sylow `p`-subgroup is a defect
  group of the principal block, and `IsDefectGroup (principalBlockIdempotent F G) D` holds iff
  `IsPGroup p D ∧ ¬ p ∣ D.index`.
- `MonoidAlgebra.brauerRestrict_principalBlockIdempotent_perm_fin_three_witness`: `[Nontrivial]`
  witness on `Equiv.Perm (Fin 3)` over `ZMod 3` at `Q = alternatingGroup (Fin 3)`.

## References

* Radha Kessar, Markus Linckelmann, *A block theoretic proof of Thompson's $A\times B$-Lemma*,
  arXiv:2105.07954 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped MonoidAlgebra Pointwise

namespace MonoidAlgebra

section BrauerThirdMainHelpers

/-- Sylow conjugacy fusion lemma: if `Q` is a Sylow `p`-subgroup of `C_G(x)` (with `x ∈ C_G(Q)`),
then `x^G ∩ C_G(Q) = x^{N_G(Q)}`. -/
private lemma conj_in_centralizer_eq_normalizer_conj {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] {Q : Subgroup G} {x : G} (hxC : x ∈ Subgroup.centralizer (Q : Set G))
    (hQ_syl : ∀ S : Subgroup G, IsPGroup p S → Q ≤ S → S ≤ Subgroup.centralizer ({x} : Set G) →
      S = Q)
    (hQ_p : IsPGroup p Q) {g : G} (hgx : g * x * g⁻¹ ∈ Subgroup.centralizer (Q : Set G)) :
    ∃ n ∈ Subgroup.normalizer (Q : Set G), n * x * n⁻¹ = g * x * g⁻¹ := by
  let Cx := Subgroup.centralizer ({x} : Set G)
  have hQ_le_Cx : Q ≤ Cx := fun q hq ↦ by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact (hxC q hq).symm
  have hgQ_le_Cx : Q.map (MulAut.conj g⁻¹).toMonoidHom ≤ Cx := by
    rintro _ ⟨q, hq, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    have h1 := hgx q hq
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    calc x * (g⁻¹ * q * g) = g⁻¹ * ((g * x * g⁻¹) * q) * g := by group
      _ = g⁻¹ * (q * (g * x * g⁻¹)) * g := by rw [h1]
      _ = (g⁻¹ * q * g) * x := by group
  have hQ_max : ∀ T : Subgroup Cx, IsPGroup p T → Q.subgroupOf Cx ≤ T → T ≤ Q.subgroupOf Cx := by
    intro T hT hQT
    have hT_eq : T.map Cx.subtype = Q :=
      hQ_syl (T.map Cx.subtype) (hT.map Cx.subtype)
        (fun q hq ↦ ⟨⟨q, hQ_le_Cx hq⟩, hQT hq, rfl⟩)
        (by rintro _ ⟨⟨y, hy⟩, -, rfl⟩; exact hy)
    intro ⟨y, hy⟩ hyT
    exact hT_eq ▸ ⟨⟨y, hy⟩, hyT, rfl⟩
  let S₁ : Sylow p Cx :=
    { toSubgroup := Q.subgroupOf Cx
      maximal_isPGroup := ⟨fun ⟨⟨q, _⟩, hq⟩ ↦ by
        obtain ⟨k, hk⟩ := hQ_p ⟨q, hq⟩
        have hval : q ^ p ^ k = 1 := by
          simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk
        refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
        simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using hval, hQ_max⟩ }
  let Q₂ : Subgroup Cx := (Q.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf Cx
  have hQ₂_p : IsPGroup p Q₂ := fun ⟨⟨y, _⟩, ⟨q, hq, hqy⟩⟩ ↦ by
    obtain ⟨k, hk⟩ := hQ_p ⟨q, hq⟩
    have hq1 : q ^ p ^ k = 1 := by
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk
    have hy_eq : g⁻¹ * q * g = y := by
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        Subgroup.coe_subtype] using hqy
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    change y ^ p ^ k = 1
    rw [← hy_eq, show g⁻¹ * q * g = (MulAut.conj g⁻¹) q by simp,
      ← map_pow, hq1, map_one]
  obtain ⟨S₂, hQ₂_le_S₂⟩ := hQ₂_p.exists_le_sylow
  obtain ⟨⟨c, hcCx⟩, hc_eq⟩ := MulAction.exists_smul_eq Cx S₁ S₂
  have hQ₂_card : Nat.card Q₂ = Nat.card Q := by
    have e1 : Q₂ ≃ Q.map (MulAut.conj g⁻¹).toMonoidHom :=
      { toFun := fun ⟨⟨y, _⟩, hy⟩ ↦ ⟨y, hy⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, hgQ_le_Cx hy⟩, hy⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e1]
    exact Nat.card_congr
      (Subgroup.equivMapOfInjective Q _ (MulAut.conj g⁻¹).injective).symm.toEquiv
  have hS₁_card : Nat.card (S₁ : Subgroup Cx) = Nat.card Q := by
    have e1 : (S₁ : Subgroup Cx) ≃ Q :=
      { toFun := fun ⟨⟨y, _⟩, hy⟩ ↦ ⟨y, hy⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, hQ_le_Cx hy⟩, hy⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr e1
  have hS₂_card : Nat.card (S₂ : Subgroup Cx) = Nat.card Q := by
    rw [← hc_eq, ← hS₁_card]
    set c' : Cx := ⟨c, hcCx⟩
    have hbij : ((c' • S₁ : Sylow p Cx) : Subgroup Cx) ≃ (S₁ : Subgroup Cx) :=
      { toFun := fun w ↦ ⟨c'⁻¹ * w.val * c', by
          obtain ⟨y, hy, hyw⟩ := w.property
          have : c'⁻¹ * w.val * c' = y := by
            rw [← hyw]; change c'⁻¹ * (c' * y * c'⁻¹) * c' = y; group
          rwa [this]⟩
        invFun := fun y ↦ ⟨c' * y.val * c'⁻¹, ⟨y.val, y.property, rfl⟩⟩
        left_inv := fun _ ↦ Subtype.ext (by group)
        right_inv := fun _ ↦ Subtype.ext (by group) }
    exact Nat.card_congr hbij
  have hQ₂_eq_S₂ : Q₂ = (S₂ : Subgroup Cx) :=
    Subgroup.eq_of_le_of_card_ge hQ₂_le_S₂ (by rw [hQ₂_card, hS₂_card])
  refine ⟨g * c, ?_, ?_⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro q
    constructor
    · intro hq
      have hqS₁ : (⟨q, hQ_le_Cx hq⟩ : Cx) ∈ (S₁ : Subgroup Cx) := hq
      have hcq :
          (⟨c * q * c⁻¹, Cx.mul_mem (Cx.mul_mem hcCx (hQ_le_Cx hq)) (Cx.inv_mem hcCx)⟩ : Cx) ∈
            (S₂ : Subgroup Cx) := by
        rw [← hc_eq]
        exact ⟨⟨q, hQ_le_Cx hq⟩, hqS₁, rfl⟩
      rw [← hQ₂_eq_S₂] at hcq
      rcases hcq with ⟨q', hq', hqq'⟩
      have hval : g⁻¹ * q' * g = c * q * c⁻¹ := by
        simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
          Subgroup.coe_subtype] using hqq'
      have heq : (g * c) * q * (g * c)⁻¹ = q' := by
        calc (g * c) * q * (g * c)⁻¹ = g * (c * q * c⁻¹) * g⁻¹ := by group
          _ = g * (g⁻¹ * q' * g) * g⁻¹ := by rw [← hval]
          _ = q' := by group
      rwa [heq]
    · intro hgcq
      set q' := (g * c) * q * (g * c)⁻¹
      have hq'Q : q' ∈ Q := hgcq
      have hq'_mem : g⁻¹ * q' * g ∈ Q.map (MulAut.conj g⁻¹).toMonoidHom :=
        ⟨q', hq'Q, by simp⟩
      have hcq : (⟨g⁻¹ * q' * g, hgQ_le_Cx hq'_mem⟩ : Cx) ∈ Q₂ := hq'_mem
      rw [hQ₂_eq_S₂, ← hc_eq] at hcq
      rcases hcq with ⟨⟨y, _⟩, hyQ, hy_eq⟩
      have hval : c * y * c⁻¹ = g⁻¹ * q' * g := congrArg Subtype.val hy_eq
      have hqy : q = y := by
        have h1 : c * y * c⁻¹ = c * q * c⁻¹ := by rw [hval]; simp only [q']; group
        have h2 := congrArg (fun w ↦ c⁻¹ * w * c) h1
        exact (by simpa [mul_assoc] using h2 : y = q).symm
      rwa [hqy]
  · have hcx : x * c = c * x := hcCx x rfl
    calc (g * c) * x * (g * c)⁻¹ = g * (c * x) * c⁻¹ * g⁻¹ := by group
      _ = g * (x * c) * c⁻¹ * g⁻¹ := by rw [← hcx]
      _ = g * x * g⁻¹ := by group

/-- Given `z : F[C_G(Q)]` whose coefficients are constant on `G`-conjugates inside `C_G(Q)`,
build a central element `a ∈ Z(F[G])` supported on `C_G(Q)^G` with `brauerRestrict F Q a = z`. -/
private lemma exists_central_lift_of_conj_inv {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) (z : F[Subgroup.centralizer (Q : Set G)])
    (hconj : ∀ (c : Subgroup.centralizer (Q : Set G)) (y : G)
      (hy : y * c.val * y⁻¹ ∈ Subgroup.centralizer (Q : Set G)),
      z.coeff ⟨y * c.val * y⁻¹, hy⟩ = z.coeff c) :
    ∃ a : Subalgebra.center F F[G], brauerRestrict F Q a.val = z ∧
      ∀ g : G, a.val.coeff g ≠ 0 →
        ∃ (y : G) (hy : y * g * y⁻¹ ∈ Subgroup.centralizer (Q : Set G)),
          z.coeff ⟨y * g * y⁻¹, hy⟩ ≠ 0 := by
  classical
  let aFun : G → F := fun g ↦
    if h : ∃ y : G, y * g * y⁻¹ ∈ Subgroup.centralizer (Q : Set G) then
      z.coeff ⟨_, h.choose_spec⟩
    else 0
  have ha_eq_C : ∀ c : Subgroup.centralizer (Q : Set G), aFun c.val = z.coeff c := fun c ↦ by
    have hex : ∃ y : G, y * c.val * y⁻¹ ∈ Subgroup.centralizer (Q : Set G) :=
        ⟨1, by simp [c.property]⟩
    simp only [aFun, hex, ↓reduceDIte]
    exact hconj c hex.choose hex.choose_spec
  have ha_conj : ∀ (g x : G), aFun (g * x * g⁻¹) = aFun x := fun g x ↦ by
    by_cases hx : ∃ y : G, y * x * y⁻¹ ∈ Subgroup.centralizer (Q : Set G)
    · have ⟨y, hy⟩ := hx
      have hgx : ∃ y' : G, y' * (g * x * g⁻¹) * y'⁻¹ ∈ Subgroup.centralizer (Q : Set G) :=
        ⟨y * g⁻¹, by simpa [mul_assoc] using hy⟩
      simp only [aFun, hx, hgx, ↓reduceDIte]
      let c₁ : Subgroup.centralizer (Q : Set G) := ⟨hx.choose * x * hx.choose⁻¹, hx.choose_spec⟩
      have hrel : (hgx.choose * g * hx.choose⁻¹) * c₁.val * (hgx.choose * g * hx.choose⁻¹)⁻¹ =
          hgx.choose * (g * x * g⁻¹) * hgx.choose⁻¹ := by simp only [c₁]; group
      have hc_eq : (⟨hgx.choose * (g * x * g⁻¹) * hgx.choose⁻¹, hgx.choose_spec⟩ :
            Subgroup.centralizer (Q : Set G)) =
          ⟨(hgx.choose * g * hx.choose⁻¹) * c₁.val * (hgx.choose * g * hx.choose⁻¹)⁻¹,
            hrel.symm ▸ hgx.choose_spec⟩ := Subtype.ext hrel.symm
      rw [hc_eq]
      exact hconj c₁ (hgx.choose * g * hx.choose⁻¹) (hrel.symm ▸ hgx.choose_spec)
    · have hgx : ¬ ∃ y' : G, y' * (g * x * g⁻¹) * y'⁻¹ ∈ Subgroup.centralizer (Q : Set G) := by
        rintro ⟨y', hy'⟩
        exact hx ⟨y' * g, by simpa [mul_assoc] using hy'⟩
      simp only [aFun, hx, hgx, ↓reduceDIte]
  refine ⟨centralElemOfConjInv aFun ha_conj, ?_, ?_⟩
  · ext c; rw [brauerRestrict_coeff, centralElemOfConjInv_coeff, ha_eq_C]
  · intro g hg
    rw [centralElemOfConjInv_coeff] at hg
    by_cases hx : ∃ y : G, y * g * y⁻¹ ∈ Subgroup.centralizer (Q : Set G)
    · simp only [aFun, hx, ↓reduceDIte] at hg
      exact ⟨hx.choose, hx.choose_spec, hg⟩
    · simp only [aFun, hx, ↓reduceDIte] at hg
      exact absurd rfl hg

private lemma card_lt_card_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card H < Nat.card K := by
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective
    (fun x : H ↦ (⟨x.val, h.le x.property⟩ : K))
    (fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)) ?_
  intro hsurj
  apply h.ne
  exact le_antisymm h.le fun k hk ↦ by
    obtain ⟨⟨x, hx⟩, hxk⟩ := hsurj ⟨k, hk⟩
    have : x = k := congrArg Subtype.val hxk
    exact this ▸ hx

private lemma brauerRestrict_principalBlockIdempotent_of_sylow {p : ℕ} [Fact p.Prime] {F G : Type*}
    [Field F] [CharP F p] [Group G] [Finite G] (Q : Subgroup G) (hQ : IsPGroup p Q)
    (hQ_syl : ∀ S : Subgroup G, IsPGroup p S → Q ≤ S → S = Q) :
    brauerRestrict F Q (principalBlockIdempotent F G) =
      principalBlockIdempotent F (Subgroup.centralizer (Q : Set G)) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set C := Subgroup.centralizer (Q : Set G)
  have : Fintype C := Fintype.ofFinite C
  set b₀G := principalBlockIdempotent F G
  have hb₀G : Ring.IsBlockIdempotent b₀G := isBlockIdempotent_principalBlockIdempotent F G
  set e₀ : F[C] := brauerRestrict F Q b₀G
  have he₀_cent : e₀ ∈ TauCeti.centralIdempotents F[C] :=
    brauerRestrict_mem_centralIdempotents hQ hb₀G.mem_centralIdempotents
  have he₀_aug : MonoidAlgebra.augmentation F C e₀ = 1 := by
    rw [augmentation_brauerRestrict hQ hb₀G.mem_center_subalgebra,
      augmentation_principalBlockIdempotent]
  set b₀C := principalBlockIdempotent F C
  have hb₀C : Ring.IsBlockIdempotent b₀C := isBlockIdempotent_principalBlockIdempotent F C
  have heq_of_mul : e₀ * b₀C = e₀ → e₀ = b₀C := fun hmul ↦ by
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at he₀_aug; exact zero_ne_one he₀_aug
    rcases hb₀C.mul_eq_zero_or_eq he₀_cent with h0 | h1
    · exact absurd (hmul.symm.trans h0) he₀_ne
    · exact hmul.symm.trans h1
  let P : Sylow p G :=
    { toSubgroup := Q
      maximal_isPGroup := ⟨hQ, fun S hS hQS ↦ (hQ_syl S hS hQS).le⟩ }
  have hC_nil : Group.IsPNilpotent p C := Sylow.isPNilpotent_centralizer P
  have hb₀C_norm : b₀C = normCentralIdempotent (F := F) (Subgroup.piCore ({p}ᶜ : Set ℕ) C) :=
    principalBlockIdempotent_eq_normCentralIdempotent_of_isPNilpotent hC_nil
  have hb₀C_domCongr : ∀ n : Subgroup.normalizer (Q : Set G),
      MonoidAlgebra.domCongr F F (Subgroup.normalizerConjAut Q n) b₀C = b₀C := fun n ↦ by
    have : Fintype (Subgroup.piCore ({p}ᶜ : Set ℕ) C) := Fintype.ofFinite _
    rw [hb₀C_norm, normCentralIdempotent_def, map_smul, map_sum]
    congr 1
    set K := Subgroup.piCore ({p}ᶜ : Set ℕ) C
    have hK_map : K.map (Subgroup.normalizerConjAut Q n).toMonoidHom = K :=
      MulEquiv.map_piCore (Subgroup.normalizerConjAut Q n) ({p}ᶜ : Set ℕ)
    have hmem_iff : ∀ c : C, Subgroup.normalizerConjAut Q n c ∈ K ↔ c ∈ K := fun c ↦ by
      constructor
      · intro h
        have h1 : (Subgroup.normalizerConjAut Q n).symm (Subgroup.normalizerConjAut Q n c) ∈
            K.map (Subgroup.normalizerConjAut Q n).symm.toMonoidHom := ⟨_, h, rfl⟩
        rw [MulEquiv.map_piCore (Subgroup.normalizerConjAut Q n).symm ({p}ᶜ : Set ℕ),
          MulEquiv.symm_apply_apply] at h1
        exact h1
      · intro h; rw [← hK_map]; exact ⟨c, h, rfl⟩
    refine Finset.sum_equiv
      { toFun := fun m ↦ ⟨Subgroup.normalizerConjAut Q n m.val, (hmem_iff m.val).mpr m.property⟩
        invFun := fun m ↦ ⟨(Subgroup.normalizerConjAut Q n).symm m.val, by
          have h := (hmem_iff ((Subgroup.normalizerConjAut Q n).symm m.val)).mp
          rw [MulEquiv.apply_symm_apply] at h
          exact h m.property⟩
        left_inv := fun m ↦ Subtype.ext (MulEquiv.symm_apply_apply _ _)
        right_inv := fun m ↦ Subtype.ext (MulEquiv.apply_symm_apply _ _) }
      (fun _ ↦ by simp) fun m _ ↦ by simp [MonoidAlgebra.domCongr_single]
  have hb₀C_inv : ∀ (n : Subgroup.normalizer (Q : Set G)) (c : C),
      b₀C.coeff (Subgroup.normalizerConjAut Q n c) = b₀C.coeff c := fun n c ↦ by
    have h := congrArg (fun z : F[C] ↦ z.coeff (Subgroup.normalizerConjAut Q n c)) (hb₀C_domCongr n)
    simpa only [MonoidAlgebra.coeff_domCongr, MulEquiv.symm_apply_apply] using h.symm
  have ha_conj_C : ∀ (c : C) (y : G) (hy : y * c.val * y⁻¹ ∈ C),
      b₀C.coeff ⟨y * c.val * y⁻¹, hy⟩ = b₀C.coeff c := fun c y hy ↦ by
    obtain ⟨n, hn, hny⟩ := conj_in_centralizer_eq_normalizer_conj c.property
      (fun S hS hQS _ ↦ hQ_syl S hS hQS) hQ hy
    have hsub : (⟨y * c.val * y⁻¹, hy⟩ : C) = Subgroup.normalizerConjAut Q ⟨n, hn⟩ c :=
      Subtype.ext hny.symm
    rw [hsub]
    exact hb₀C_inv ⟨n, hn⟩ c
  obtain ⟨a, hBr_a, _⟩ := exists_central_lift_of_conj_inv Q b₀C ha_conj_C
  let u : hb₀G.isIdempotentElem_centerElem.Corner :=
    ⟨hb₀G.centerElem * a,
      (Subsemigroup.mem_corner_iff hb₀G.isIdempotentElem_centerElem).mpr
        ⟨by rw [← mul_assoc, hb₀G.isIdempotentElem_centerElem.eq],
         by rw [mul_comm hb₀G.centerElem, mul_assoc, hb₀G.isIdempotentElem_centerElem.eq,
           mul_comm a]⟩⟩
  by_cases hu : IsUnit u
  · obtain ⟨v, hv⟩ := hu
    have h1_corner : u * (v⁻¹ : Units _).val = 1 := by
      rw [← hv]; exact Units.mul_inv v
    have h1 : (u * (v⁻¹ : Units _).val).val.val = b₀G :=
      congrArg (fun x : hb₀G.isIdempotentElem_centerElem.Corner ↦ x.val.val) h1_corner
    have hBr1 := congrArg (brauerRestrict F Q) h1
    have huv : (u * (v⁻¹ : Units _).val).val.val = b₀G * a.val * (v⁻¹ : Units _).val.val.val := rfl
    rw [huv, brauerRestrict_mul hQ (Subalgebra.mul_mem _ hb₀G.mem_center_subalgebra a.property)
      (v⁻¹ : Units _).val.val.property,
      brauerRestrict_mul hQ hb₀G.mem_center_subalgebra a.property, hBr_a] at hBr1
    set w := brauerRestrict F Q (v⁻¹ : Units _).val.val.val
    have hmul_eq : e₀ * b₀C = e₀ := by
      calc e₀ * b₀C = (e₀ * b₀C * w) * b₀C := by rw [hBr1]
        _ = e₀ * (b₀C * b₀C) * w := by
            have hcomm := Subalgebra.mem_center_iff.mp hb₀C.mem_center_subalgebra w
            calc e₀ * b₀C * w * b₀C = e₀ * b₀C * (w * b₀C) := by rw [mul_assoc]
              _ = e₀ * b₀C * (b₀C * w) := by rw [← hcomm]
              _ = e₀ * (b₀C * b₀C) * w := by simp only [mul_assoc]
        _ = e₀ * b₀C * w := by rw [hb₀C.isIdempotentElem.eq]
        _ = e₀ := hBr1
    exact heq_of_mul hmul_eq
  · exfalso
    have hb₀G_prim : TauCeti.IsPrimitiveIdempotent hb₀G.centerElem :=
      { isIdempotentElem := hb₀G.isIdempotentElem_centerElem
        ne_zero := fun h0 ↦ hb₀G.ne_zero (congrArg Subtype.val h0)
        eq_zero_or_eq_zero_of_add := fun {e₁ e₂} he₁ he₂ hmul _ hadd ↦ by
          have hmem : ∀ e : Subalgebra.center F F[G], IsIdempotentElem e →
              e.val ∈ TauCeti.centralIdempotents F[G] := fun e he ↦
            TauCeti.mem_centralIdempotents.mpr
              ⟨congrArg Subtype.val he, Subring.mem_center_iff.mpr
                (Subalgebra.mem_center_iff.mp e.property)⟩
          rcases hb₀G.2.2 e₁.val e₂.val (hmem e₁ he₁) (hmem e₂ he₂)
              (congrArg Subtype.val hmul) (congrArg Subtype.val hadd) with h1 | h2
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext h2) }
    have : IsArtinianRing (Subalgebra.center F F[G]) := TauCeti.isArtinianRing_center_monoidAlgebra
    obtain ⟨n, hun0⟩ := hb₀G_prim.isNilpotent_corner_of_not_isUnit hu
    have hpow_val : ∀ k : ℕ, 1 ≤ k → (u ^ k).val.val = (b₀G * a.val) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ihm =>
        by_cases hm : m = 0
        · subst hm; rw [pow_one, pow_one]; rfl
        · rw [pow_succ, pow_succ, ← ihm (by omega)]; rfl
    have hba0 : (b₀G * a.val) ^ (n + 1) = 0 := by
      rw [← hpow_val (n + 1) (Nat.succ_pos n), pow_succ, hun0, zero_mul]; rfl
    have heb0 : (e₀ * b₀C) ^ (n + 1) = 0 := by
      rw [← hBr_a, ← brauerRestrict_mul hQ hb₀G.mem_center_subalgebra a.property,
        ← brauerRestrict_pow hQ (Subalgebra.mul_mem _ hb₀G.mem_center_subalgebra a.property)
            (n + 1),
        hba0, brauerRestrict_zero]
    have haug0 := congrArg (MonoidAlgebra.augmentation F C) heb0
    rw [map_pow, map_mul, he₀_aug, augmentation_principalBlockIdempotent,
      mul_one, one_pow, map_zero] at haug0
    exact one_ne_zero haug0

private noncomputable def normalizerAlgAct (F : Type*) {G : Type*} [CommRing F] [Group G]
    (Q : Subgroup G) (n : Subgroup.normalizer (Q : Set G)) :
    F[Subgroup.centralizer (Q : Set G)] ≃ₐ[F] F[Subgroup.centralizer (Q : Set G)] :=
  MonoidAlgebra.domCongr F F (Subgroup.normalizerConjAut Q n)

private lemma normalizerAlgAct_coeff {F G : Type*} [CommRing F] [Group G] (Q : Subgroup G)
    (n : Subgroup.normalizer (Q : Set G)) (z : F[Subgroup.centralizer (Q : Set G)])
    (c : Subgroup.centralizer (Q : Set G)) :
    (normalizerAlgAct F Q n z).coeff c = z.coeff ((Subgroup.normalizerConjAut Q n).symm c) :=
  MonoidAlgebra.coeff_domCongr (Subgroup.normalizerConjAut Q n) z c

private lemma normalizerAlgAct_mul {F G : Type*} [CommRing F] [Group G] (Q : Subgroup G)
    (n₁ n₂ : Subgroup.normalizer (Q : Set G)) (z : F[Subgroup.centralizer (Q : Set G)]) :
    normalizerAlgAct F Q (n₁ * n₂) z = normalizerAlgAct F Q n₁ (normalizerAlgAct F Q n₂ z) := by
  ext c
  rw [normalizerAlgAct_coeff, normalizerAlgAct_coeff, normalizerAlgAct_coeff]
  congr 1
  apply Subtype.ext
  simp only [Subgroup.coe_normalizerConjAut_symm_apply, Subgroup.coe_mul]
  group

private lemma normalizerAlgAct_one {F G : Type*} [CommRing F] [Group G] (Q : Subgroup G)
    (z : F[Subgroup.centralizer (Q : Set G)]) :
    normalizerAlgAct F Q 1 z = z := by
  ext c
  rw [normalizerAlgAct_coeff]
  congr 1
  apply Subtype.ext
  simp only [Subgroup.coe_normalizerConjAut_symm_apply, OneMemClass.coe_one, inv_one,
    one_mul, mul_one]

private noncomputable def blockStabSubgroup {F G : Type*} [CommRing F] [Group G] (Q : Subgroup G)
    (b : F[Subgroup.centralizer (Q : Set G)]) : Subgroup (Subgroup.normalizer (Q : Set G)) where
  carrier := {n | normalizerAlgAct F Q n b = b}
  mul_mem' {n₁ n₂} h₁ h₂ := by
    change normalizerAlgAct F Q (n₁ * n₂) b = b
    rw [normalizerAlgAct_mul, h₂, h₁]
  one_mem' := normalizerAlgAct_one Q b
  inv_mem' {n} hn := by
    change normalizerAlgAct F Q n⁻¹ b = b
    calc normalizerAlgAct F Q n⁻¹ b
        = normalizerAlgAct F Q n⁻¹ (normalizerAlgAct F Q n b) := by rw [hn]
      _ = normalizerAlgAct F Q (n⁻¹ * n) b := (normalizerAlgAct_mul Q n⁻¹ n b).symm
      _ = b := by rw [inv_mul_cancel, normalizerAlgAct_one]

private noncomputable def blockOrbitElem {F G : Type*} [CommRing F] [Group G] (Q : Subgroup G)
    (b : F[Subgroup.centralizer (Q : Set G)])
    (q : Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b) :
    F[Subgroup.centralizer (Q : Set G)] :=
  normalizerAlgAct F Q (Quotient.out q) b

private lemma blockOrbitElem_mk {F G : Type*} [CommRing F] [Group G] (Q : Subgroup G)
    (b : F[Subgroup.centralizer (Q : Set G)]) (n : Subgroup.normalizer (Q : Set G)) :
    blockOrbitElem Q b (QuotientGroup.mk n) = normalizerAlgAct F Q n b := by
  have hrel : (Quotient.out (QuotientGroup.mk n :
      Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b))⁻¹ * n ∈ blockStabSubgroup Q b :=
    QuotientGroup.eq.mp (Quotient.out_eq _)
  have h1 : normalizerAlgAct F Q
      ((Quotient.out (QuotientGroup.mk n :
        Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b))⁻¹ * n) b = b := hrel
  calc blockOrbitElem Q b (QuotientGroup.mk n)
      = normalizerAlgAct F Q (Quotient.out (QuotientGroup.mk n :
          Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b)) b := rfl
    _ = normalizerAlgAct F Q (Quotient.out (QuotientGroup.mk n :
          Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b))
          (normalizerAlgAct F Q ((Quotient.out (QuotientGroup.mk n :
            Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b))⁻¹ * n) b) := by rw [h1]
    _ = normalizerAlgAct F Q n b := by rw [← normalizerAlgAct_mul, mul_inv_cancel_left]

private lemma blockOrbitElem_inj {F G : Type*} [CommRing F] [Group G] (Q : Subgroup G)
    (b : F[Subgroup.centralizer (Q : Set G)]) :
    Function.Injective (blockOrbitElem Q b) := fun q₁ q₂ hq ↦ by
  obtain ⟨n₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨n₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  rw [blockOrbitElem_mk, blockOrbitElem_mk] at hq
  rw [QuotientGroup.eq]
  change normalizerAlgAct F Q (n₁⁻¹ * n₂) b = b
  rw [normalizerAlgAct_mul, ← hq, ← normalizerAlgAct_mul, inv_mul_cancel, normalizerAlgAct_one]

private lemma blockOrbitElem_isBlockIdempotent {F G : Type*} [CommRing F] [Group G]
    (Q : Subgroup G) {b : F[Subgroup.centralizer (Q : Set G)]} (hb : Ring.IsBlockIdempotent b)
    (q : Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b) :
    Ring.IsBlockIdempotent (blockOrbitElem Q b q) := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
  rw [blockOrbitElem_mk]
  let φ := normalizerAlgAct F Q n
  have hcent : φ b ∈ TauCeti.centralIdempotents F[Subgroup.centralizer (Q : Set G)] := by
    rcases TauCeti.mem_centralIdempotents.mp hb.mem_centralIdempotents with ⟨heid, hc⟩
    refine TauCeti.mem_centralIdempotents.mpr ⟨heid.map φ, Subring.mem_center_iff.mpr fun y ↦ ?_⟩
    have h := Subring.mem_center_iff.mp hc (φ.symm y)
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using congrArg φ h
  refine ⟨hcent, fun h0 ↦ hb.ne_zero (φ.injective (h0.trans (map_zero _).symm)),
    fun c₁ c₂ hc₁ hc₂ hmul hsum ↦ ?_⟩
  have hsymm_ci : ∀ w ∈ TauCeti.centralIdempotents F[Subgroup.centralizer (Q : Set G)],
      φ.symm w ∈ TauCeti.centralIdempotents F[Subgroup.centralizer (Q : Set G)] := fun w hw ↦ by
    rcases TauCeti.mem_centralIdempotents.mp hw with ⟨heid, hc⟩
    refine TauCeti.mem_centralIdempotents.mpr
      ⟨heid.map φ.symm, Subring.mem_center_iff.mpr fun y ↦ ?_⟩
    have h := Subring.mem_center_iff.mp hc (φ y)
    simpa only [map_mul, AlgEquiv.symm_apply_apply] using congrArg φ.symm h
  have hmul' : φ.symm c₁ * φ.symm c₂ = 0 := by rw [← map_mul, hmul, map_zero]
  have hsum' : φ.symm c₁ + φ.symm c₂ = b := by rw [← map_add, hsum, AlgEquiv.symm_apply_apply]
  rcases hb.2.2 _ _ (hsymm_ci c₁ hc₁) (hsymm_ci c₂ hc₂) hmul' hsum' with h1 | h2
  · exact Or.inl (φ.symm.injective (h1.trans (map_zero _).symm))
  · exact Or.inr (φ.symm.injective (h2.trans (map_zero _).symm))

private lemma blockOrbitElem_mul_eq_zero {F G : Type*} [CommRing F] [Group G] (Q : Subgroup G)
    {b : F[Subgroup.centralizer (Q : Set G)]} (hb : Ring.IsBlockIdempotent b)
    {q₁ q₂ : Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b} (hne : q₁ ≠ q₂) :
    blockOrbitElem Q b q₁ * blockOrbitElem Q b q₂ = 0 := by
  have hb₁ := blockOrbitElem_isBlockIdempotent Q hb q₁
  have hb₂ := blockOrbitElem_isBlockIdempotent Q hb q₂
  rcases hb₂.mul_eq_zero_or_eq hb₁.mem_centralIdempotents with h0 | h1
  · exact h0
  · rcases hb₁.mul_eq_zero_or_eq hb₂.mem_centralIdempotents with h0' | h2
    · rw [TauCeti.mul_comm_of_mem_centralIdempotents hb₁.mem_centralIdempotents]; exact h0'
    · exfalso
      have heq : blockOrbitElem Q b q₁ = blockOrbitElem Q b q₂ := by
        rw [← h2, TauCeti.mul_comm_of_mem_centralIdempotents hb₂.mem_centralIdempotents, h1]
      exact hne (blockOrbitElem_inj Q b heq)

private noncomputable def blockOrbitSum {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) (b : F[Subgroup.centralizer (Q : Set G)]) :
    F[Subgroup.centralizer (Q : Set G)] :=
  have : Fintype (Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b) := Fintype.ofFinite _
  ∑ q, blockOrbitElem Q b q

private lemma blockOrbitSum_def {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) (b : F[Subgroup.centralizer (Q : Set G)])
    [Fintype (Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b)] :
    blockOrbitSum Q b = ∑ q, blockOrbitElem Q b q := by
  rw [blockOrbitSum]; congr!

private lemma blockOrbitSum_mul_self {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) {b : F[Subgroup.centralizer (Q : Set G)]} (hb : Ring.IsBlockIdempotent b) :
    blockOrbitSum Q b * blockOrbitSum Q b = blockOrbitSum Q b := by
  have : Fintype (Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b) := Fintype.ofFinite _
  rw [blockOrbitSum_def]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_eq_single q₁]
  · exact (blockOrbitElem_isBlockIdempotent Q hb q₁).isIdempotentElem.eq
  · intro q₂ _ hne; exact blockOrbitElem_mul_eq_zero Q hb hne
  · intro h; exact absurd (Finset.mem_univ q₁) h

private lemma blockOrbitSum_ne_zero {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) {b : F[Subgroup.centralizer (Q : Set G)]} (hb : Ring.IsBlockIdempotent b) :
    blockOrbitSum Q b ≠ 0 := by
  have : Fintype (Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b) := Fintype.ofFinite _
  intro h0
  have hmul := congrArg (· * b) h0
  rw [zero_mul] at hmul
  have hcalc : blockOrbitSum Q b * b = b := by
    rw [blockOrbitSum_def, Finset.sum_mul]
    rw [Finset.sum_eq_single (QuotientGroup.mk 1)]
    · rw [blockOrbitElem_mk, normalizerAlgAct_one, hb.isIdempotentElem.eq]
    · intro q _ hne
      calc blockOrbitElem Q b q * b
          = blockOrbitElem Q b q * blockOrbitElem Q b (QuotientGroup.mk 1) := by
            rw [blockOrbitElem_mk, normalizerAlgAct_one]
        _ = 0 := blockOrbitElem_mul_eq_zero Q hb hne
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hb.ne_zero (hcalc.symm.trans hmul)

private lemma blockOrbitSum_inv {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) (b : F[Subgroup.centralizer (Q : Set G)])
    (n : Subgroup.normalizer (Q : Set G)) :
    normalizerAlgAct F Q n (blockOrbitSum Q b) = blockOrbitSum Q b := by
  have : Fintype (Subgroup.normalizer (Q : Set G) ⧸ blockStabSubgroup Q b) := Fintype.ofFinite _
  rw [blockOrbitSum_def, map_sum]
  refine Finset.sum_equiv
    { toFun := fun q ↦ n • q
      invFun := fun q ↦ n⁻¹ • q
      left_inv := fun q ↦ inv_smul_smul n q
      right_inv := fun q ↦ smul_inv_smul n q }
    (fun _ ↦ by simp) fun q _ ↦ ?_
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
  change normalizerAlgAct F Q n (blockOrbitElem Q b (QuotientGroup.mk m)) =
    blockOrbitElem Q b (QuotientGroup.mk (n * m))
  rw [blockOrbitElem_mk, blockOrbitElem_mk, normalizerAlgAct_mul]

private lemma coeff_finset_sum {F G ι : Type*} [CommRing F] {s : Finset ι}
    (f : ι → F[G]) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma blockOrbitSum_coeff_eq_zero_of_pGroup_gt {p : ℕ} [Fact p.Prime] {F G : Type*}
    [Field F] [CharP F p] [Group G] [Finite G] (Q : Subgroup G)
    (b : F[Subgroup.centralizer (Q : Set G)])
    (hnone : ∀ (R : Subgroup G), IsPGroup p R → Q < R →
      R ≤ (blockStabSubgroup Q b).map (Subgroup.normalizer (Q : Set G)).subtype →
      ∀ c : Subgroup.centralizer (Q : Set G), (∀ r ∈ R, r * c.val * r⁻¹ = c.val) → b.coeff c = 0)
    {R : Subgroup G} (hRp : IsPGroup p R) (hQR : Q < R)
    (hRN : R ≤ Subgroup.normalizer (Q : Set G)) (c : Subgroup.centralizer (Q : Set G))
    (hcR : ∀ r ∈ R, r * c.val * r⁻¹ = c.val) :
    (blockOrbitSum Q b).coeff c = 0 := by
  classical
  let NQ := Subgroup.normalizer (Q : Set G)
  let T := blockStabSubgroup Q b
  have : Fintype (NQ ⧸ T) := Fintype.ofFinite _
  let : MulAction R (NQ ⧸ T) :=
    { smul := fun r q ↦ (⟨r.val, hRN r.property⟩ : NQ) • q
      one_smul := fun q ↦ one_smul NQ q
      mul_smul := fun r₁ r₂ q ↦
        mul_smul (⟨r₁.val, hRN r₁.property⟩ : NQ) (⟨r₂.val, hRN r₂.property⟩ : NQ) q }
  have hf_inv : ∀ (r : R) (q : NQ ⧸ T),
      (blockOrbitElem Q b (r • q)).coeff c = (blockOrbitElem Q b q).coeff c := fun r q ↦ by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
    change (blockOrbitElem Q b (QuotientGroup.mk (⟨r.val, hRN r.property⟩ * m))).coeff c =
      (blockOrbitElem Q b (QuotientGroup.mk m)).coeff c
    rw [blockOrbitElem_mk, blockOrbitElem_mk, normalizerAlgAct_mul, normalizerAlgAct_coeff]
    congr 1
    apply Subtype.ext
    change r.val⁻¹ * c.val * r.val = c.val
    have := hcR r.val r.property
    calc r.val⁻¹ * c.val * r.val = r.val⁻¹ * (r.val * c.val * r.val⁻¹) * r.val := by rw [this]
      _ = c.val := by group
  rw [blockOrbitSum_def, coeff_finset_sum, hRp.sum_eq_sum_fixedPoints _ hf_inv]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hfix : ∀ r : R, r • q = q := MulAction.mem_fixedPoints.mp (Finset.mem_filter.mp hq).2
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
  rw [blockOrbitElem_mk, normalizerAlgAct_coeff]
  let R' : Subgroup G := R.map (MulAut.conj m.val⁻¹).toMonoidHom
  have hR'p : IsPGroup p R' := hRp.map (MulAut.conj m.val⁻¹).toMonoidHom
  have hQR' : Q < R' := by
    have hQ_le : Q ≤ R' := fun x hx ↦ by
      have hmx : m.val * x * m.val⁻¹ ∈ Q := (Subgroup.mem_normalizer_iff.mp m.property x).mp hx
      refine ⟨m.val * x * m.val⁻¹, hQR.le hmx, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      group
    refine lt_of_le_of_ne hQ_le fun hEq ↦ hQR.ne ?_
    ext x
    constructor
    · exact fun hx ↦ hQR.le hx
    · intro hxR
      have hmxR' : m.val⁻¹ * x * m.val ∈ R' := by
        refine ⟨x, hxR, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      have hmx : m.val⁻¹ * x * m.val ∈ Q := (SetLike.ext_iff.mp hEq _).mpr hmxR'
      have hconj := (Subgroup.mem_normalizer_iff.mp m.property (m.val⁻¹ * x * m.val)).mp hmx
      have heqx : m.val * (m.val⁻¹ * x * m.val) * m.val⁻¹ = x := by group
      rwa [heqx] at hconj
  have hR'T : R' ≤ T.map NQ.subtype := by
    rintro _ ⟨r, hr, rfl⟩
    have hrm : (QuotientGroup.mk ((⟨r, hRN hr⟩ : NQ) * m) : NQ ⧸ T) =
        QuotientGroup.mk m := hfix ⟨r, hr⟩
    have hmemT_inv : ((⟨r, hRN hr⟩ : NQ) * m)⁻¹ * m ∈ T := QuotientGroup.eq.mp hrm
    have hmemT : m⁻¹ * (⟨r, hRN hr⟩ : NQ) * m ∈ T := by
      have hinv := T.inv_mem hmemT_inv
      have heq : (((⟨r, hRN hr⟩ : NQ) * m)⁻¹ * m)⁻¹ = m⁻¹ * (⟨r, hRN hr⟩ : NQ) * m := by group
      rwa [heq] at hinv
    refine ⟨m⁻¹ * (⟨r, hRN hr⟩ : NQ) * m, hmemT, ?_⟩
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  let c' : Subgroup.centralizer (Q : Set G) := (Subgroup.normalizerConjAut Q m).symm c
  have hc'R' : ∀ r' ∈ R', r' * c'.val * r'⁻¹ = c'.val := by
    rintro _ ⟨r, hr, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    change (m.val⁻¹ * r * m.val) * (m.val⁻¹ * c.val * m.val) * (m.val⁻¹ * r * m.val)⁻¹ =
      m.val⁻¹ * c.val * m.val
    calc (m.val⁻¹ * r * m.val) * (m.val⁻¹ * c.val * m.val) * (m.val⁻¹ * r * m.val)⁻¹
        = m.val⁻¹ * (r * c.val * r⁻¹) * m.val := by group
      _ = m.val⁻¹ * c.val * m.val := by rw [hcR r hr]
  exact hnone R' hR'p hQR' hR'T c' hc'R'

private lemma exists_pGroup_gt_stabilizing_block {p : ℕ} [Fact p.Prime] {F G : Type*}
    [Field F] [CharP F p] [Group G] [Finite G] (Q : Subgroup G) (hQ : IsPGroup p Q)
    (hQ_syl : ¬ ∀ S : Subgroup G, IsPGroup p S → Q ≤ S → S = Q)
    (b : F[Subgroup.centralizer (Q : Set G)]) (hb : Ring.IsBlockIdempotent b)
    (he₀b : brauerRestrict F Q (principalBlockIdempotent F G) * b = b) :
    ∃ (R : Subgroup G) (_ : IsPGroup p R) (_ : Q < R) (_ : R ≤ Subgroup.normalizer (Q : Set G)),
      (∀ r : Subgroup.normalizer (Q : Set G), r.val ∈ R →
        MonoidAlgebra.domCongr F F (Subgroup.normalizerConjAut Q r) b = b) ∧
      ∃ c : Subgroup.centralizer (Q : Set G),
        (∀ r ∈ R, r * c.val * r⁻¹ = c.val) ∧ b.coeff c ≠ 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let C := Subgroup.centralizer (Q : Set G)
  have : Fintype C := Fintype.ofFinite C
  let b₀G := principalBlockIdempotent F G
  have hb₀G : Ring.IsBlockIdempotent b₀G := isBlockIdempotent_principalBlockIdempotent F G
  let e₀ : F[C] := brauerRestrict F Q b₀G
  let NQ := Subgroup.normalizer (Q : Set G)
  let T := blockStabSubgroup Q b
  let e : F[C] := blockOrbitSum Q b
  have hactN_e₀ : ∀ n : NQ, normalizerAlgAct F Q n e₀ = e₀ := fun n ↦ by
    ext c
    rw [normalizerAlgAct_coeff, brauerRestrict_coeff, brauerRestrict_coeff]
    have h := coeff_conj_eq_of_mem_center hb₀G.mem_center_subalgebra n.val⁻¹ c.val
    simpa using h
  have he₀e : e₀ * e = e := by
    have : Fintype (NQ ⧸ T) := Fintype.ofFinite _
    change e₀ * blockOrbitSum Q b = blockOrbitSum Q b
    rw [blockOrbitSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    rw [blockOrbitElem_mk, ← hactN_e₀ n, ← map_mul, he₀b]
  suffices hclaim : ∃ (R : Subgroup G) (_ : IsPGroup p R) (_ : Q < R) (_ : R ≤ T.map NQ.subtype),
      ∃ c : C, (∀ r ∈ R, r * c.val * r⁻¹ = c.val) ∧ b.coeff c ≠ 0 by
    obtain ⟨R, hRp, hQR, hRT, c₀, hc₀R, hb_c₀⟩ := hclaim
    refine ⟨R, hRp, hQR, hRT.trans (by rintro _ ⟨n, -, rfl⟩; exact n.property), ?_, c₀, hc₀R, hb_c₀⟩
    intro r hrR
    obtain ⟨n, hnT, hnr⟩ := hRT hrR
    have heq_r : r = n := Subtype.ext hnr.symm
    rw [heq_r]
    exact hnT
  by_contra hnone
  push Not at hnone
  have hQ_syl_supp : ∀ c : C, e.coeff c ≠ 0 →
      ∀ S : Subgroup G, IsPGroup p S → Q ≤ S →
        S ≤ Subgroup.centralizer ({c.val} : Set G) → S = Q := by
    intro c hcS S hSp hQS hSC
    by_contra hne
    have hQltS : Q < S := lt_of_le_of_ne hQS (Ne.symm hne)
    have hQsub_lt : Q.subgroupOf S < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      apply hQltS.ne
      refine le_antisymm hQS fun s hs ↦ ?_
      have hmem : (⟨s, hs⟩ : S) ∈ Q.subgroupOf S := by rw [htop]; exact Subgroup.mem_top _
      exact hmem
    have hN_gt : Q.subgroupOf S < Subgroup.normalizer (Q.subgroupOf S : Set S) := by
      have : Group.IsNilpotent S := hSp.isNilpotent
      exact Group.normalizerCondition_of_isNilpotent (Q.subgroupOf S) hQsub_lt
    let R : Subgroup G := (Subgroup.normalizer (Q.subgroupOf S : Set S)).map S.subtype
    have hRp : IsPGroup p R := (hSp.to_subgroup _).map S.subtype
    have hQR : Q < R := by
      have hle : Q ≤ R := fun q hq ↦ ⟨⟨q, hQS hq⟩, Subgroup.le_normalizer hq, rfl⟩
      refine lt_of_le_of_ne hle fun heq ↦ hN_gt.ne ?_
      ext ⟨s, hs⟩
      constructor
      · exact fun h ↦ Subgroup.le_normalizer h
      · intro hsN
        have hmem : s ∈ R := ⟨⟨s, hs⟩, hsN, rfl⟩
        rw [← heq] at hmem
        exact hmem
    have hRN : R ≤ NQ := by
      rintro _ ⟨⟨s, hs⟩, hsN, rfl⟩
      rw [Subgroup.mem_normalizer_iff]
      intro q
      constructor
      · intro hq; exact (Subgroup.mem_normalizer_iff.mp hsN ⟨q, hQS hq⟩).mp hq
      · intro hsq
        have hqs : q ∈ S := by
          have h1 : s * q * s⁻¹ ∈ S := hQS hsq
          have : q = s⁻¹ * (s * q * s⁻¹) * s := by group
          rw [this]; exact S.mul_mem (S.mul_mem (S.inv_mem hs) h1) hs
        exact (Subgroup.mem_normalizer_iff.mp hsN ⟨q, hqs⟩).mpr hsq
    have hcR : ∀ r ∈ R, r * c.val * r⁻¹ = c.val := by
      rintro _ ⟨⟨s, hs⟩, -, rfl⟩
      have hsc := hSC hs c.val rfl
      calc s * c.val * s⁻¹ = (c.val * s) * s⁻¹ := by rw [← hsc]
        _ = c.val := by group
    exact hcS (blockOrbitSum_coeff_eq_zero_of_pGroup_gt Q b hnone hRp hQR hRN c hcR)
  have he_conj_C : ∀ (c : C), e.coeff c ≠ 0 → ∀ (y : G) (hy : y * c.val * y⁻¹ ∈ C),
      e.coeff ⟨y * c.val * y⁻¹, hy⟩ = e.coeff c := fun c hcne y hy ↦ by
    obtain ⟨n, hn, hny⟩ :=
      conj_in_centralizer_eq_normalizer_conj c.property (hQ_syl_supp c hcne) hQ hy
    have hsub : (⟨y * c.val * y⁻¹, hy⟩ : C) = Subgroup.normalizerConjAut Q ⟨n, hn⟩ c :=
      Subtype.ext hny.symm
    calc e.coeff ⟨y * c.val * y⁻¹, hy⟩
        = (normalizerAlgAct F Q ⟨n, hn⟩ e).coeff (Subgroup.normalizerConjAut Q ⟨n, hn⟩ c) := by
          rw [blockOrbitSum_inv, hsub]
      _ = e.coeff c := by rw [normalizerAlgAct_coeff, MulEquiv.symm_apply_apply]
  have he_conj_all : ∀ (c : C) (y : G) (hy : y * c.val * y⁻¹ ∈ C),
      e.coeff ⟨y * c.val * y⁻¹, hy⟩ = e.coeff c := fun c y hy ↦ by
    by_cases hc0 : e.coeff c = 0
    · by_contra hne
      have hne' : e.coeff ⟨y * c.val * y⁻¹, hy⟩ ≠ 0 := by rwa [hc0] at hne
      have hback := he_conj_C ⟨y * c.val * y⁻¹, hy⟩ hne' y⁻¹ (by simp [mul_assoc])
      have heq_c : (⟨y⁻¹ * (y * c.val * y⁻¹) * y⁻¹⁻¹, by simp [mul_assoc]⟩ : C) = c :=
        Subtype.ext (by group)
      rw [heq_c] at hback
      exact hne' (hback.symm.trans hc0)
    · exact he_conj_C c hc0 y hy
  obtain ⟨a, hBr_a, ha_supp⟩ := exists_central_lift_of_conj_inv Q e he_conj_all
  have ha_sing : a ∈ pSingularClassIdeal p F G := by
    intro g hg
    obtain ⟨y, hy, hce⟩ := ha_supp g hg
    let c : C := ⟨y * g * y⁻¹, hy⟩
    obtain ⟨P, hQP⟩ := hQ.exists_le_sylow
    have hQltP : Q < P := lt_of_le_of_ne hQP fun hEq ↦ hQ_syl fun S hS hQS ↦ by
      have hle := P.maximal_isPGroup.le_of_ge hS (hEq ▸ hQS)
      exact le_antisymm (hEq ▸ hle) hQS
    have hQ_lt_card : Nat.card Q < Nat.card (P : Subgroup G) := card_lt_card_of_lt hQltP
    obtain ⟨kQ, hkQ⟩ := hQ.exists_card_eq
    obtain ⟨kP, hkP⟩ := P.isPGroup.exists_card_eq
    have hk_lt : kQ < kP := by
      rw [hkQ, hkP] at hQ_lt_card
      exact (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp hQ_lt_card
    let Cc := Subgroup.centralizer ({c.val} : Set G)
    have hQ_le_Cc : Q ≤ Cc := fun q hq ↦ by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact (c.property q hq).symm
    have hQ_sub_p : IsPGroup p (Q.subgroupOf Cc) := fun ⟨⟨q, _⟩, hq⟩ ↦ by
      obtain ⟨k, hk⟩ := hQ ⟨q, hq⟩
      have hval : q ^ p ^ k = 1 := by
        simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk
      refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using hval
    obtain ⟨Sc, hQSc⟩ := hQ_sub_p.exists_le_sylow
    have hSc_eq_Q : (Sc : Subgroup Cc).map Cc.subtype = Q :=
      hQ_syl_supp c hce _ (Sc.isPGroup.map _)
        (fun q hq ↦ ⟨⟨q, hQ_le_Cc hq⟩, hQSc hq, rfl⟩)
        (by rintro _ ⟨⟨w, hw⟩, -, rfl⟩; exact hw)
    have hSc_card : Nat.card (Sc : Subgroup Cc) = Nat.card Q := by
      rw [← hSc_eq_Q]
      exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ Cc.subtype_injective).toEquiv
    have hp_Cc : p ∣ Cc.index := by
      have hP_dvd : p ^ kP ∣ Nat.card G := hkP ▸ Subgroup.card_subgroup_dvd_card _
      have hSc_mul := Subgroup.card_mul_index (Sc : Subgroup Cc)
      have hCc_mul := Subgroup.card_mul_index Cc
      rw [hSc_card, hkQ] at hSc_mul
      have hG_fac : p ^ kQ * ((Sc : Subgroup Cc).index * Cc.index) = Nat.card G := by
        rw [← mul_assoc, hSc_mul, hCc_mul]
      have hp_prod : p ∣ (Sc : Subgroup Cc).index * Cc.index := by
        have hpow : p ^ kQ * p ∣ p ^ kP := by rw [← pow_succ]; exact Nat.pow_dvd_pow p hk_lt
        have hdvd := dvd_trans hpow hP_dvd
        rw [← hG_fac] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos kQ)).mp hdvd
      exact ((Fact.out : p.Prime).dvd_mul.mp hp_prod).resolve_left Sc.not_dvd_index
    have hidx_eq : (Subgroup.centralizer ({g} : Set G)).index = Cc.index := by
      have hcard_eq : Nat.card (Subgroup.centralizer ({g} : Set G)) = Nat.card Cc := by
        refine Nat.card_congr
          { toFun := fun ⟨x, hx⟩ ↦ ⟨y * x * y⁻¹, by
              rw [Subgroup.mem_centralizer_iff]
              intro z hz; rw [Set.mem_singleton_iff.mp hz]
              have hxg := hx g rfl
              change c.val * (y * x * y⁻¹) = (y * x * y⁻¹) * c.val
              calc (y * g * y⁻¹) * (y * x * y⁻¹) = y * (g * x) * y⁻¹ := by group
                _ = y * (x * g) * y⁻¹ := by rw [hxg]
                _ = (y * x * y⁻¹) * (y * g * y⁻¹) := by group⟩
            invFun := fun ⟨w, hw⟩ ↦ ⟨y⁻¹ * w * y, by
              rw [Subgroup.mem_centralizer_iff]
              intro z hz; rw [Set.mem_singleton_iff.mp hz]
              have hwc := hw c.val rfl
              calc g * (y⁻¹ * w * y) = y⁻¹ * (c.val * w) * y := by simp only [c]; group
                _ = y⁻¹ * (w * c.val) * y := by rw [hwc]
                _ = (y⁻¹ * w * y) * g := by simp only [c]; group⟩
            left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group)
            right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group) }
      have h1 := Subgroup.card_mul_index (Subgroup.centralizer ({g} : Set G))
      have h2 := Subgroup.card_mul_index Cc
      rw [hcard_eq] at h1
      exact mul_left_cancel₀ Nat.card_pos.ne' (h1.trans h2.symm)
    rwa [hidx_eq]
  obtain ⟨n, hn⟩ := isNilpotent_mul_principalBlockIdempotent_of_mem_pSingularClassIdeal ha_sing
  have he_idem := blockOrbitSum_mul_self Q hb
  have he_pow : ∀ k : ℕ, 1 ≤ k → e ^ k = e := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ihm =>
      by_cases hm : m = 0
      · subst hm; exact pow_one e
      · rw [pow_succ, ihm (by omega), he_idem]
  have he0 : e = 0 := by
    calc e = e ^ (n + 1) := (he_pow (n + 1) (Nat.succ_pos n)).symm
      _ = (e₀ * e) ^ (n + 1) := by rw [he₀e]
      _ = (brauerRestrict F Q (b₀G * a.val)) ^ (n + 1) := by
            rw [brauerRestrict_mul hQ hb₀G.mem_center_subalgebra a.property, hBr_a]
      _ = brauerRestrict F Q ((b₀G * a.val) ^ (n + 1)) :=
            (brauerRestrict_pow hQ (Subalgebra.mul_mem _ hb₀G.mem_center_subalgebra a.property)
              (n + 1)).symm
      _ = brauerRestrict F Q 0 := by rw [pow_succ, hn, zero_mul]
      _ = 0 := brauerRestrict_zero Q
  exact blockOrbitSum_ne_zero Q hb he0

open scoped MonoidAlgebra.Conj in
private lemma brauerRestrict_eq_zero_of_mem_centralRelTrace_aux {p : ℕ} [Fact p.Prime]
    {F G : Type*} [Field F] [CharP F p] [Group G] [Finite G] {P Q : Subgroup G}
    (hP : IsPGroup p P) (hnot : ∀ g : G, ¬ P ≤ MulAut.conj g • Q)
    {b : F[G]} (hbQ : b ∈ centralRelTrace F G Q) :
    brauerRestrict F P b = 0 := by
  classical
  have : Fintype (G ⧸ Q) := Fintype.ofFinite _
  have : (Q.subgroupOf (⊤ : Subgroup G)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨a, ha⟩ := mem_centralRelTrace_iff_sum_quotient.mp hbQ
  have hconj : ∀ (g : G) (z : F[G]), (TauCeti.conjRepresentation F G g) z = g • z := fun g z ↦ by
    rw [TauCeti.conjRepresentation_apply_eq_mul, MonoidAlgebra.conj_smul_eq_mul_single_inv,
      MonoidAlgebra.of_apply, MonoidAlgebra.of_apply]
  have ha_inv : (a : F[G]) ∈ TauCeti.conjInvariants F Q := by
    rw [TauCeti.mem_conjInvariants_iff]
    intro q hq
    rw [hconj q]
    exact (MulAction.mem_fixedPointsSubmodule_iff.mp a.property) ⟨q, hq⟩
  let a' : TauCeti.conjInvariants F Q := ⟨a.val, ha_inv⟩
  let s : (G ⧸ Q) → (⊤ : Subgroup G) := fun x ↦ ⟨Quotient.out x, Subgroup.mem_top _⟩
  have hbij : Function.Bijective (fun x : G ⧸ Q ↦
      (QuotientGroup.mk (s x) : (⊤ : Subgroup G) ⧸ Q.subgroupOf (⊤ : Subgroup G))) := by
    constructor
    · intro x₁ x₂ h
      have hq : (s x₁)⁻¹ * s x₂ ∈ Q.subgroupOf (⊤ : Subgroup G) := QuotientGroup.eq.mp h
      have hmk : (QuotientGroup.mk (Quotient.out x₁) : G ⧸ Q) =
          QuotientGroup.mk (Quotient.out x₂) := QuotientGroup.eq.mpr hq
      simpa only [Quotient.out_eq] using hmk
    · intro q
      obtain ⟨⟨g, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨QuotientGroup.mk g, QuotientGroup.eq.mpr ?_⟩
      change (Quotient.out (QuotientGroup.mk g : G ⧸ Q))⁻¹ * g ∈ Q
      exact QuotientGroup.eq.mp (Quotient.out_eq _)
  have hrel : ((TauCeti.relTrace F Q (⊤ : Subgroup G) a' :
      TauCeti.conjInvariants F (⊤ : Subgroup G)) : F[G]) = b := by
    rw [TauCeti.relTrace_apply_eq_sum_of_bijective s hbij a']
    simp_rw [s, hconj]
    exact ha
  have hbr := brauerRestrict_eq_zero_of_mem_relTraceIdeal hP (le_top : P ≤ ⊤) (le_top : Q ≤ ⊤)
    (fun g _ ↦ hnot g) (TauCeti.relTrace_mem_relTraceIdeal (le_top : Q ≤ ⊤) a')
  rwa [hrel] at hbr

end BrauerThirdMainHelpers

/-! ### 1. Brauer's Third Main Theorem and Principal Block Defect Groups -/

/-- **Brauer's Third Main Theorem**: for any field `F` of prime characteristic `p`, any finite
group `G`, and any `p`-subgroup `Q ≤ G`, `brauerRestrict F Q` sends the principal block idempotent
of `F[G]` to the principal block idempotent of `F[C_G(Q)]`. -/
theorem brauerRestrict_principalBlockIdempotent {p : ℕ} [Fact p.Prime] {F G : Type*}
    [Field F] [CharP F p] [Group G] [Finite G] (Q : Subgroup G) (hQ : IsPGroup p Q) :
    brauerRestrict F Q (principalBlockIdempotent F G) =
      principalBlockIdempotent F (Subgroup.centralizer (Q : Set G)) := by
  suffices hmain : ∀ d : ℕ, ∀ (Q : Subgroup G), IsPGroup p Q →
      Nat.card G - Nat.card Q = d →
      brauerRestrict F Q (principalBlockIdempotent F G) =
        principalBlockIdempotent F (Subgroup.centralizer (Q : Set G)) by
    exact hmain (Nat.card G - Nat.card Q) Q hQ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q hQ hd
    classical
    have : Fintype G := Fintype.ofFinite G
    set C := Subgroup.centralizer (Q : Set G)
    have : Fintype C := Fintype.ofFinite C
    set b₀G := principalBlockIdempotent F G
    have hb₀G : Ring.IsBlockIdempotent b₀G := isBlockIdempotent_principalBlockIdempotent F G
    set e₀ : F[C] := brauerRestrict F Q b₀G
    have he₀_cent : e₀ ∈ TauCeti.centralIdempotents F[C] :=
      brauerRestrict_mem_centralIdempotents hQ hb₀G.mem_centralIdempotents
    have he₀_aug : MonoidAlgebra.augmentation F C e₀ = 1 := by
      rw [augmentation_brauerRestrict hQ hb₀G.mem_center_subalgebra,
        augmentation_principalBlockIdempotent]
    set b₀C := principalBlockIdempotent F C
    have hb₀C : Ring.IsBlockIdempotent b₀C := isBlockIdempotent_principalBlockIdempotent F C
    by_cases hQ_syl : ∀ S : Subgroup G, IsPGroup p S → Q ≤ S → S = Q
    · exact brauerRestrict_principalBlockIdempotent_of_sylow Q hQ hQ_syl
    · have : Module.Finite F F[C] := Module.Finite.of_basis (MonoidAlgebra.basis C F)
      have : IsNoetherianRing F[C] := IsNoetherianRing.of_finite F F[C]
      obtain ⟨m, bi, hbi_comp, hbi_block⟩ :=
        Ring.exists_completeOrthogonalIdempotents_isBlockIdempotent F[C]
      suffices honly : ∀ b : F[C], Ring.IsBlockIdempotent b → e₀ * b = b → b = b₀C by
        have he₀_sum : e₀ = ∑ i : Fin m, e₀ * bi i := by
          rw [← Finset.mul_sum, hbi_comp.complete, mul_one]
        have hterm : ∀ i : Fin m, e₀ * bi i = if bi i = b₀C then b₀C else 0 := fun i ↦ by
          rcases (hbi_block i).mul_eq_zero_or_eq he₀_cent with h0 | h1
          · rw [h0]
            split_ifs with heq
            · exfalso
              have haug := congrArg (MonoidAlgebra.augmentation F C) h0
              rw [map_mul, he₀_aug, heq, augmentation_principalBlockIdempotent,
                mul_one, map_zero] at haug
              exact one_ne_zero haug
            · rfl
          · have hbi_eq : bi i = b₀C := honly (bi i) (hbi_block i) h1
            rw [hbi_eq] at h1
            simp [hbi_eq, h1]
        have hex : ∃ i₀ : Fin m, bi i₀ = b₀C := by
          by_contra hnone
          push Not at hnone
          have h0 : e₀ = 0 := by
            rw [he₀_sum]
            exact Finset.sum_eq_zero fun i _ ↦ by rw [hterm i]; simp [hnone i]
          rw [h0, map_zero] at he₀_aug
          exact zero_ne_one he₀_aug
        obtain ⟨i₀, hi₀⟩ := hex
        rw [he₀_sum, Finset.sum_eq_single i₀]
        · rw [hterm i₀]; simp [hi₀]
        · intro j _ hjne
          rw [hterm j]
          have hjne_b : bi j ≠ b₀C := fun hjb ↦ by
            have hmul : bi j * bi i₀ = 0 := hbi_comp.ortho hjne
            rw [hjb, hi₀, hb₀C.isIdempotentElem.eq] at hmul
            exact hb₀C.ne_zero hmul
          simp [hjne_b]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      intro b hb he₀b
      obtain ⟨R, hRp, hQR, hRN, hR_stab, c₀, hc₀R, hb_c₀⟩ :=
        exists_pGroup_gt_stabilizing_block Q hQ hQ_syl b hb he₀b
      let φR : R →* MulAut C := (Subgroup.normalizerConjAut Q).comp (Subgroup.inclusion hRN)
      have hR_fix_b : ∀ (r : R) (c : C), b.coeff (φR r c) = b.coeff c := fun r c ↦ by
        have hinv_b : MonoidAlgebra.domCongr F F (Subgroup.normalizerConjAut Q ⟨r.val⁻¹,
            (Subgroup.normalizer (Q : Set G)).inv_mem (hRN r.property)⟩) b = b :=
          hR_stab ⟨r.val⁻¹, (Subgroup.normalizer (Q : Set G)).inv_mem (hRN r.property)⟩
              (R.inv_mem r.property)
        have h4 := congrArg (fun w : F[C] ↦ w.coeff c) hinv_b
        rw [MonoidAlgebra.coeff_domCongr] at h4
        have heq_arg : (Subgroup.normalizerConjAut Q ⟨r.val⁻¹,
            (Subgroup.normalizer (Q : Set G)).inv_mem (hRN r.property)⟩).symm c = φR r c := by
          apply Subtype.ext
          change (r.val⁻¹)⁻¹ * c.val * r.val⁻¹ = r.val * c.val * r.val⁻¹
          rw [inv_inv]
        rw [← heq_arg]
        exact h4
      have hR_fix_e₀ : ∀ (r : R) (c : C), e₀.coeff (φR r c) = e₀.coeff c := fun r c ↦ by
        rw [brauerRestrict_coeff, brauerRestrict_coeff]
        exact coeff_conj_eq_of_mem_center hb₀G.mem_center_subalgebra r.val c.val
      let eFix := Subgroup.centralizerFixedEquivOfLe hQR.le hRN
      let algFix : F[MulAut.fixedSubgroup φR] ≃ₐ[F] F[Subgroup.centralizer (R : Set G)] :=
        MonoidAlgebra.domCongr F F eFix
      have halgFix_coeff :
          ∀ (z : F[MulAut.fixedSubgroup φR]) (x : Subgroup.centralizer (R : Set G)),
            (algFix z).coeff x = z.coeff (eFix.symm x) := fun z x ↦
        MonoidAlgebra.coeff_domCongr eFix z x
      set bR : F[Subgroup.centralizer (R : Set G)] := algFix (brauerRestrictAut F φR b)
      have hbR_ne : bR ≠ 0 := by
        intro h0
        have hc₀_in_CR : c₀.val ∈ Subgroup.centralizer (R : Set G) := by
          rw [Subgroup.mem_centralizer_iff]
          intro r hr
          have := hc₀R r hr
          calc r * c₀.val = (r * c₀.val * r⁻¹) * r := by group
            _ = c₀.val * r := by rw [this]
        have h := congrArg (fun w : F[Subgroup.centralizer (R : Set G)] ↦
          w.coeff ⟨c₀.val, hc₀_in_CR⟩) h0
        rw [halgFix_coeff, brauerRestrictAut_coeff, MonoidAlgebra.coeff_zero] at h
        exact hb_c₀ h
      have hbR_cent : bR ∈ TauCeti.centralIdempotents F[Subgroup.centralizer (R : Set G)] := by
        have hcent_aut := brauerRestrictAut_mem_center φR hb.mem_center_subalgebra
        have hidem_aut : brauerRestrictAut F φR b * brauerRestrictAut F φR b =
            brauerRestrictAut F φR b := by
          rw [← brauerRestrictAut_mul_of_inv hRp hR_fix_b hR_fix_b, hb.isIdempotentElem.eq]
        refine TauCeti.mem_centralIdempotents.mpr ⟨?_, ?_⟩
        · change algFix (brauerRestrictAut F φR b) * algFix (brauerRestrictAut F φR b) = _
          rw [← map_mul, hidem_aut]
        · refine Subring.mem_center_iff.mpr fun y ↦ ?_
          have h := Subalgebra.mem_center_iff.mp hcent_aut (algFix.symm y)
          simpa only [map_mul, AlgEquiv.apply_symm_apply] using congrArg algFix h
      have htrans : algFix (brauerRestrictAut F φR e₀) = brauerRestrict F R b₀G :=
        brauerRestrict_trans hQR.le hRN b₀G
      have hIH : brauerRestrict F R b₀G =
          principalBlockIdempotent F (Subgroup.centralizer (R : Set G)) := by
        have hlt : Nat.card G - Nat.card R < d := by
          have hcard_lt : Nat.card Q < Nat.card R := card_lt_card_of_lt hQR
          have hR_le : Nat.card R ≤ Nat.card G :=
            Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card R)
          omega
        exact ih (Nat.card G - Nat.card R) hlt R hRp rfl
      have hmul_bR :
          principalBlockIdempotent F (Subgroup.centralizer (R : Set G)) * bR = bR := by
        rw [← hIH, ← htrans, ← map_mul,
          ← brauerRestrictAut_mul_of_inv hRp hR_fix_e₀ hR_fix_b, he₀b]
      have hbR_eq : bR = principalBlockIdempotent F (Subgroup.centralizer (R : Set G)) := by
        have hb0R := isBlockIdempotent_principalBlockIdempotent F (Subgroup.centralizer (R : Set G))
        rcases hb0R.mul_eq_zero_or_eq hbR_cent with h0 | h1
        · rw [TauCeti.mul_comm_of_mem_centralIdempotents hb0R.mem_centralIdempotents] at hmul_bR
          exact absurd (hmul_bR.symm.trans h0) hbR_ne
        · rw [TauCeti.mul_comm_of_mem_centralIdempotents hb0R.mem_centralIdempotents] at hmul_bR
          exact hmul_bR.symm.trans h1
      have haug_b : MonoidAlgebra.augmentation F C b = 1 := by
        have haug_alg :
            MonoidAlgebra.augmentation F (Subgroup.centralizer (R : Set G)) bR =
            MonoidAlgebra.augmentation F (MulAut.fixedSubgroup φR)
              (brauerRestrictAut F φR b) := by
          dsimp only [bR]
          induction brauerRestrictAut F φR b using MonoidAlgebra.induction_linear with
          | zero => simp
          | add u v hu hv => simp [hu, hv]
          | single g r => simp [algFix]
        rw [← augmentation_brauerRestrictAut_of_inv hRp hR_fix_b, ← haug_alg, hbR_eq,
          augmentation_principalBlockIdempotent]
      exact eq_principalBlockIdempotent_iff.mpr ⟨hb, haug_b⟩

/-- For any `p`-subgroup `Q ≤ G`, `brauerRestrict F Q (principalBlockIdempotent F G) ≠ 0`. -/
theorem brauerRestrict_principalBlockIdempotent_ne_zero {p : ℕ} [Fact p.Prime] {F G : Type*}
    [Field F] [CharP F p] [Group G] [Finite G] (Q : Subgroup G) (hQ : IsPGroup p Q) :
    brauerRestrict F Q (principalBlockIdempotent F G) ≠ 0 := by
  rw [brauerRestrict_principalBlockIdempotent Q hQ]
  exact (isBlockIdempotent_principalBlockIdempotent F _).ne_zero

/-- Every Sylow `p`-subgroup of `G` is a defect group of `principalBlockIdempotent F G`. -/
theorem isDefectGroup_principalBlockIdempotent_sylow {p : ℕ} [Fact p.Prime] {F G : Type*}
    [Field F] [CharP F p] [Group G] [Finite G] (P : Sylow p G) :
    IsDefectGroup (principalBlockIdempotent F G) (P : Subgroup G) := by
  set b₀ := principalBlockIdempotent F G
  have hb₀ : Ring.IsBlockIdempotent b₀ := isBlockIdempotent_principalBlockIdempotent F G
  have hP_unit : IsUnit ((P : Subgroup G).index : F) := by
    refine Ne.isUnit fun h0 ↦ P.not_dvd_index ?_
    exact (CharP.cast_eq_zero_iff F p _).mp h0
  have hb₀_mem : b₀ ∈ centralRelTrace F G (P : Subgroup G) := by
    simpa only [mul_one] using mul_mem_centralRelTrace_of_mem_center_left
      hb₀.mem_center_subalgebra (one_mem_centralRelTrace_of_isUnit_index (P : Subgroup G) hP_unit)
  refine ⟨hb₀_mem, fun Q hQP hbQ ↦ ?_⟩
  by_contra hne
  have hQ_lt : Nat.card Q < Nat.card (P : Subgroup G) :=
    card_lt_card_of_lt (lt_of_le_of_ne hQP hne)
  have hnot : ∀ g : G, ¬ (P : Subgroup G) ≤ MulAut.conj g • Q := by
    intro g hle
    have hcard_conj : Nat.card (MulAut.conj g • Q : Subgroup G) = Nat.card Q :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective Q (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective).symm.toEquiv
    have hle_card : Nat.card (P : Subgroup G) ≤ Nat.card (MulAut.conj g • Q : Subgroup G) :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
    omega
  have hbr0 : brauerRestrict F (P : Subgroup G) b₀ = 0 :=
    brauerRestrict_eq_zero_of_mem_centralRelTrace_aux P.isPGroup hnot hbQ
  exact brauerRestrict_principalBlockIdempotent_ne_zero (P : Subgroup G) P.isPGroup hbr0

/-- A subgroup `D ≤ G` is a defect group of `principalBlockIdempotent F G` if and only if `D` is
a `p`-subgroup of `p'`-index (i.e. a Sylow `p`-subgroup of `G`). -/
theorem isDefectGroup_principalBlockIdempotent_iff {p : ℕ} [Fact p.Prime] {F G : Type*}
    [Field F] [CharP F p] [Group G] [Finite G] (D : Subgroup G) :
    IsDefectGroup (principalBlockIdempotent F G) D ↔ IsPGroup p D ∧ ¬ p ∣ D.index := by
  have hb₀ : Ring.IsBlockIdempotent (principalBlockIdempotent F G) :=
    isBlockIdempotent_principalBlockIdempotent F G
  refine ⟨fun hD ↦ ?_, fun ⟨hDp, hDidx⟩ ↦ ?_⟩
  · obtain ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
    have hP₀ := isDefectGroup_principalBlockIdempotent_sylow (F := F) P₀
    obtain ⟨g, hg⟩ := hP₀.exists_conj_eq hb₀ hD
    have hcard_eq : Nat.card D = Nat.card (P₀ : Subgroup G) := by
      rw [← hg]
      exact Nat.card_congr
        (Subgroup.equivMapOfInjective (P₀ : Subgroup G) (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective).symm.toEquiv
    have hidx_eq : D.index = (P₀ : Subgroup G).index := by
      have h1 := Subgroup.card_mul_index D
      have h2 := Subgroup.card_mul_index (P₀ : Subgroup G)
      rw [hcard_eq] at h1
      exact mul_left_cancel₀ Nat.card_pos.ne' (h1.trans h2.symm)
    exact ⟨hD.isPGroup p hb₀, hidx_eq ▸ P₀.not_dvd_index⟩
  · obtain ⟨P, hDP⟩ := hDp.exists_le_sylow
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hcop : Nat.Coprime (Nat.card (P : Subgroup G)) D.index := by
      rw [hk]
      exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hDidx).pow_left k
    have hdvd_prod : Nat.card (P : Subgroup G) ∣ Nat.card D * D.index := by
      rw [Subgroup.card_mul_index D]
      exact Subgroup.card_subgroup_dvd_card (P : Subgroup G)
    have hP_dvd_D : Nat.card (P : Subgroup G) ∣ Nat.card D :=
      hcop.dvd_of_dvd_mul_right hdvd_prod
    have hcard_le : Nat.card (P : Subgroup G) ≤ Nat.card D :=
      Nat.le_of_dvd Nat.card_pos hP_dvd_D
    have hD_eq_P : D = P := Subgroup.eq_of_le_of_card_ge hDP hcard_le
    exact hD_eq_P ▸ isDefectGroup_principalBlockIdempotent_sylow P

/-! ### 2. `[Nontrivial]` Witness -/

/-- `[Nontrivial]` witness for Brauer's Third Main Theorem and principal block defect groups:
on `Equiv.Perm (Fin 3)` over `ZMod 3` (`p = 3`) with `Q = alternatingGroup (Fin 3)`, `Q` is a
`3`-subgroup, `brauerRestrict (ZMod 3) Q (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3)))`
equals `principalBlockIdempotent (ZMod 3) C_G(Q)`, `Q` is a defect group of the principal block,
and `⊥` is not. -/
theorem brauerRestrict_principalBlockIdempotent_perm_fin_three_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsPGroup 3 (alternatingGroup (Fin 3)) ∧
      brauerRestrict (ZMod 3) (alternatingGroup (Fin 3))
        (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3))) =
        principalBlockIdempotent (ZMod 3)
          (Subgroup.centralizer ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) :
            Set (Equiv.Perm (Fin 3)))) ∧
      IsDefectGroup (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3)))
        (alternatingGroup (Fin 3)) ∧
      ¬ IsDefectGroup (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3))) ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := inferInstance
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have h2 : 2 * Fintype.card (alternatingGroup (Fin 3)) = Fintype.card (Equiv.Perm (Fin 3)) :=
      two_mul_card_alternatingGroup
    rw [Fintype.card_perm, Fintype.card_fin] at h2
    change 2 * Fintype.card (alternatingGroup (Fin 3)) = 6 at h2
    rw [Nat.card_eq_fintype_card]
    omega
  have hA3_p : IsPGroup 3 (alternatingGroup (Fin 3)) := by
    rw [IsPGroup.iff_card]
    exact ⟨1, by simpa using hcardA3⟩
  have hA3_idx : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  have hA3_def : IsDefectGroup (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3)))
      (alternatingGroup (Fin 3)) :=
    (isDefectGroup_principalBlockIdempotent_iff (p := 3) (F := ZMod 3) _).mpr
      ⟨hA3_p, by rw [hA3_idx]; decide⟩
  have hbot_ndef : ¬ IsDefectGroup (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3)))
      (⊥ : Subgroup (Equiv.Perm (Fin 3))) := by
    rw [isDefectGroup_principalBlockIdempotent_iff (p := 3) (F := ZMod 3)]
    rintro ⟨_, hndvd⟩
    apply hndvd
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  exact ⟨hnt, hA3_p, brauerRestrict_principalBlockIdempotent (alternatingGroup (Fin 3)) hA3_p,
    hA3_def, hbot_ndef⟩

end MonoidAlgebra
