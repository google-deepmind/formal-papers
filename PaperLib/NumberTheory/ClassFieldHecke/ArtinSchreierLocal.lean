/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldRay
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldSupport
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.LocalField.Units.Decomposition

/-!
# Local Characteristic-`p` Power Index and Idele-Class Filtration

This module proves the local and idele-theoretic preliminaries for the characteristic-`p`
Artin-Schreier existence step:

1. **Local char-`p` unit filtration and power index**: exact index
   `[Kˣ : (Kˣ)^p · U(K, r + 1)] = p · |𝓀[K]|^(r - ⌊r/p⌋)` and closedness of `(Kˣ)^p`.
2. **Char-`p` purity for `S`-units**: `F ∩ (F_P)^p = F^p` via `[F : F^p] = p`, yielding a modulus
   `r` with `U_S ∩ E_{S,r} = U_S^p`.
3. **Idele-class index of `E_{S,r}`**: exact index
   `[C_F : Ē_{S,r}] = p · |Fq|^(∑_{P ∈ S} (r_P - ⌊r_P/p⌋) deg P)` and containment
   `E_{S,r} ≤ H`.
-/

public section

noncomputable section

open Filter Topology TauCeti.AlgebraicGeometry
open scoped BigOperators ValuativeRel WithZero

namespace TauCeti.FunctionField

/-! ### 1. Local characteristic-`p` unit filtration and power index -/

section LocalCharP

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- For `m ≥ 1`, membership in `unitFiltration P.Completion m` is equivalent to
`u - 1 ∈ P.completionPlace.filtration m`. -/
theorem mem_unitFiltration_completion_iff_sub_one_mem_filtration (P : Place k F)
    [IsNonarchimedeanLocalField P.Completion] {m : ℕ} (hm : 1 ≤ m) {u : P.Completionˣ} :
    u ∈ TauCeti.unitFiltration P.Completion m ↔
      (u : P.Completion) - 1 ∈ P.completionPlace.filtration (m : ℤ) := by
  by_cases hu : u = 1
  · subst hu
    simp [OneMemClass.one_mem]
  · have hu0 : (u : P.Completion) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hu (Units.ext h)
    rw [TauCeti.mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one (by omega) hu,
      P.completionPlace.mem_filtration_iff_le_ord hu0, normalizedValuationWithZero_completion,
      ← P.completionPlace_valuation, P.completionPlace.valuation_eq_exp_neg_ord hu0,
      ← WithZero.exp_neg, neg_neg, WithZero.log_exp]

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem pow_mem_unitFiltration_succ_iff (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ)
    {u : Kˣ} (hu : u ∈ TauCeti.unitFiltration K 0) :
    u ^ p ∈ TauCeti.unitFiltration K (r + 1) ↔ u ∈ TauCeti.unitFiltration K (r / p + 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hsub : ((u ^ p : Kˣ) : K) - 1 = ((u : K) - 1) ^ p := by
    rw [Units.val_pow_eq_pow_val, sub_pow_char, one_pow]
  by_cases hu1 : u = 1
  · subst hu1
    simp [OneMemClass.one_mem]
  · have hu0 : (u : K) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hu1 (Units.ext h)
    have hup1 : u ^ p ≠ 1 := fun h ↦ by
      have h0 : ((u : K) - 1) ^ p = 0 := by rw [← hsub, h, Units.val_one, sub_self]
      exact hu0 (eq_zero_of_pow_eq_zero h0)
    rw [TauCeti.mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one
        (Nat.succ_ne_zero r) hup1,
      TauCeti.mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one
        (Nat.succ_ne_zero (r / p)) hu1, hsub]
    have hval0 : TauCeti.normalizedValuationWithZero K ((u : K) - 1) ≠ 0 :=
      (TauCeti.normalizedValuationWithZero_eq_zero_iff (K := K) ((u : K) - 1)).not.mpr hu0
    have hpow_log : WithZero.log (TauCeti.normalizedValuationWithZero K (((u : K) - 1) ^ p)) =
        (p : ℤ) * WithZero.log (TauCeti.normalizedValuationWithZero K ((u : K) - 1)) := by
      conv_lhs =>
        rw [map_pow, ← WithZero.exp_log hval0, ← WithZero.exp_nsmul, WithZero.log_exp,
          nsmul_eq_mul]
    rw [hpow_log]
    have _ := hu
    set x : ℤ := WithZero.log (TauCeti.normalizedValuationWithZero K ((u : K) - 1))
    have hdiv : (p : ℤ) * ((r / p : ℕ) : ℤ) + ((r % p : ℕ) : ℤ) = (r : ℤ) := by
      exact_mod_cast Nat.div_add_mod r p
    have hmod : ((r % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt r hp_pos
    have hmod0 : (0 : ℤ) ≤ ((r % p : ℕ) : ℤ) := Nat.cast_nonneg _
    have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have hxle : x ≤ ((r / p : ℕ) : ℤ) := by omega
      nlinarith
    · intro h
      nlinarith

private theorem index_prod_subgroup {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (A : Subgroup G₁) (B : Subgroup G₂) :
    (A.prod B).index = A.index * B.index := by
  let e : (G₁ × G₂) ⧸ A.prod B ≃ (G₁ ⧸ A) × (G₂ ⧸ B) :=
    { toFun := fun q ↦ Quotient.liftOn' q
        (fun x : G₁ × G₂ ↦ (QuotientGroup.mk x.1, QuotientGroup.mk x.2))
        fun x y h ↦ by
          rw [QuotientGroup.leftRel_apply] at h
          exact Prod.ext (QuotientGroup.eq.mpr h.1) (QuotientGroup.eq.mpr h.2)
      invFun := fun q ↦ Quotient.liftOn₂' q.1 q.2 (fun a b ↦ QuotientGroup.mk (a, b))
        fun a₁ b₁ a₂ b₂ ha hb ↦ QuotientGroup.eq.mpr
          ⟨(QuotientGroup.leftRel_apply).mp ha, (QuotientGroup.leftRel_apply).mp hb⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨q₁, q₂⟩ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ rfl }
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Subgroup.index_eq_card,
    Nat.card_congr e, Nat.card_prod]

private theorem sup_prod_subgroup {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    (A₁ A₂ : Subgroup G₁) (B₁ B₂ : Subgroup G₂) :
    (A₁.prod B₁) ⊔ (A₂.prod B₂) = (A₁ ⊔ A₂).prod (B₁ ⊔ B₂) := by
  ext ⟨a, b⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_sup]
  constructor
  · rintro ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, ⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, h⟩
    have ha : a₁ * a₂ = a := congrArg Prod.fst h
    have hb : b₁ * b₂ = b := congrArg Prod.snd h
    exact ⟨⟨a₁, ha₁, a₂, ha₂, ha⟩, ⟨b₁, hb₁, b₂, hb₂, hb⟩⟩
  · rintro ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, ⟨b₁, hb₁, b₂, hb₂, rfl⟩⟩
    exact ⟨(a₁, b₁), ⟨ha₁, hb₁⟩, (a₂, b₂), ⟨ha₂, hb₂⟩, rfl⟩

/-- Exact local index in characteristic `p`:
`[Kˣ : (Kˣ)^p · U(K, r + 1)] = p · |𝓀[K]|^(r - ⌊r/p⌋)`. -/
theorem index_pow_sup_unitFiltration_char (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) :
    ((powMonoidHom (α := Kˣ) p).range ⊔ TauCeti.unitFiltration K (r + 1)).index =
      p * (Nat.card 𝓀[K]) ^ (r - r / p) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := K)
  rw [TauCeti.isUniformizer_def] at hϖ
  let e : Kˣ ≃* Multiplicative ℤ × TauCeti.unitFiltration K 0 :=
    (TauCeti.unitsEquivIntProd K ϖ hϖ).toMulEquiv
  let U0 := TauCeti.unitFiltration K 0
  let N : Subgroup U0 := (TauCeti.unitFiltration K (r + 1)).subgroupOf U0
  let B : Subgroup U0 := (powMonoidHom (α := U0) p).range ⊔ N
  have hpow_map : (powMonoidHom (α := Kˣ) p).range.map e.toMonoidHom =
      (powMonoidHom (α := Multiplicative ℤ) p).range.prod (powMonoidHom (α := U0) p).range := by
    ext ⟨n, u⟩
    simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      have h1 : (e x).1 ^ p = n := by simpa [map_pow] using congrArg Prod.fst hx
      have h2 : (e x).2 ^ p = u := by simpa [map_pow] using congrArg Prod.snd hx
      exact ⟨⟨(e x).1, h1⟩, ⟨(e x).2, h2⟩⟩
    · rintro ⟨⟨a, rfl⟩, ⟨v, rfl⟩⟩
      refine ⟨(e.symm (a, v)) ^ p, ⟨e.symm (a, v), rfl⟩, ?_⟩
      change e (e.symm (a, v) ^ p) = (a ^ p, v ^ p)
      rw [map_pow, MulEquiv.apply_symm_apply]; rfl
  have hU_map : (TauCeti.unitFiltration K (r + 1)).map e.toMonoidHom =
      (⊥ : Subgroup (Multiplicative ℤ)).prod N := by
    ext ⟨n, u⟩
    simp only [Subgroup.mem_map, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_subgroupOf, N]
    constructor
    · rintro ⟨x, hx, hx_eq⟩
      have hx0 : x ∈ U0 := TauCeti.unitFiltration_antitone (Nat.zero_le _) hx
      have hnv : TauCeti.normalizedValuation K x = 1 := by
        have hker : x ∈ (TauCeti.normalizedValuation K).ker := by
          rwa [TauCeti.ker_normalizedValuation]
        exact hker
      have hn : n = 1 := by
        have := congrArg Prod.fst hx_eq
        simpa [e, hnv] using this.symm
      have hu : (u : Kˣ) = x := by
        have := congrArg (fun p : Multiplicative ℤ × U0 ↦ (p.2 : Kˣ)) hx_eq
        simpa [e, hnv] using this.symm
      exact ⟨hn, hu.symm ▸ hx⟩
    · rintro ⟨rfl, hu⟩
      refine ⟨u.val, hu, ?_⟩
      have hnv : TauCeti.normalizedValuation K u.val = 1 := by
        have hker : u.val ∈ (TauCeti.normalizedValuation K).ker := by
          rw [TauCeti.ker_normalizedValuation]; exact u.property
        exact hker
      apply Prod.ext
      · simp [e, hnv]
      · apply Subtype.ext; simp [e, hnv]
  have hmap_eq : ((powMonoidHom (α := Kˣ) p).range ⊔
      TauCeti.unitFiltration K (r + 1)).map e.toMonoidHom =
      (powMonoidHom (α := Multiplicative ℤ) p).range.prod B := by
    rw [Subgroup.map_sup, hpow_map, hU_map, sup_prod_subgroup, sup_bot_eq]
  have hidx_e : ((powMonoidHom (α := Kˣ) p).range ⊔ TauCeti.unitFiltration K (r + 1)).index =
      (powMonoidHom (α := Multiplicative ℤ) p).range.index * B.index := by
    rw [← index_prod_subgroup, ← hmap_eq]
    exact (Subgroup.index_map_equiv _ e).symm
  have hidx_Z : (powMonoidHom (α := Multiplicative ℤ) p).range.index = p := by
    let φ : Multiplicative ℤ →* Multiplicative (ZMod p) :=
      { toFun := fun z ↦ Multiplicative.ofAdd (z.toAdd : ZMod p)
        map_one' := by simp
        map_mul' := fun a b ↦ by simp }
    have hsurj : Function.Surjective φ := fun y ↦ by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective y.toAdd
      exact ⟨Multiplicative.ofAdd k, by simp [φ, hk]⟩
    have hker : φ.ker = (powMonoidHom (α := Multiplicative ℤ) p).range := by
      ext z
      rw [MonoidHom.mem_ker, MonoidHom.mem_range]
      change Multiplicative.ofAdd (z.toAdd : ZMod p) = 1 ↔ ∃ x : Multiplicative ℤ, x ^ p = z
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨Multiplicative.ofAdd k, ?_⟩
        apply Multiplicative.toAdd.injective
        simp [hk]
      · rintro ⟨w, rfl⟩
        exact ⟨w.toAdd, by simp⟩
    rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
      Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hidx_B : B.index = (Nat.card 𝓀[K]) ^ (r - r / p) := by
    let Q := U0 ⧸ N
    have _ : N.FiniteIndex :=
      ⟨(TauCeti.unitFiltration_isFiniteRelIndex_zero (K := K) (r + 1)).relIndex_ne_zero⟩
    have _ : Finite Q := Subgroup.finite_quotient_of_finiteIndex
    let q := QuotientGroup.mk' N
    have hcomap : (B.map q).comap q = B := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr le_sup_right]
    have hBidx : B.index = (B.map q).index := by
      conv_lhs => rw [← hcomap]
      exact Subgroup.index_comap_of_surjective (B.map q) (QuotientGroup.mk'_surjective N)
    have hBmap : B.map q = (powMonoidHom (α := Q) p).range := by
      ext y
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N y
      simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
      constructor
      · rintro ⟨v, hv, huv⟩
        rw [Subgroup.mem_sup] at hv
        obtain ⟨_, ⟨w, rfl⟩, n, hn, rfl⟩ := hv
        refine ⟨q w, ?_⟩
        have hqn : q n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
        rw [← map_pow, ← huv, powMonoidHom_apply, map_mul, hqn, mul_one]
      · rintro ⟨z, hz⟩
        obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective N z
        exact ⟨w ^ p, Subgroup.mem_sup_left ⟨w, rfl⟩, by rwa [map_pow]⟩
    have hcard_range_index :
        Nat.card (powMonoidHom (α := Q) p).range * (powMonoidHom (α := Q) p).range.index =
          Nat.card Q := Subgroup.card_mul_index _
    have hcard_ker_range :
        Nat.card (powMonoidHom (α := Q) p).ker * Nat.card (powMonoidHom (α := Q) p).range =
          Nat.card Q := by
      rw [← Subgroup.index_ker, mul_comm]
      exact Subgroup.index_mul_card _
    have hpos : 0 < Nat.card (powMonoidHom (α := Q) p).range := Nat.card_pos
    have hind_eq_ker :
        (powMonoidHom (α := Q) p).range.index = Nat.card (powMonoidHom (α := Q) p).ker :=
      Nat.eq_of_mul_eq_mul_left hpos (by linarith)
    let M : Subgroup U0 := (TauCeti.unitFiltration K (r / p + 1)).subgroupOf U0
    have hNM : N ≤ M := Subgroup.subgroupOf_mono U0
      (TauCeti.unitFiltration_antitone (by have := Nat.div_le_self r p; omega))
    have hker_eq : (powMonoidHom (α := Q) p).ker = M.map q := by
      ext y
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N y
      rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, SubmonoidClass.coe_pow,
        pow_mem_unitFiltration_succ_iff p r u.property]
      simp only [Subgroup.mem_map, QuotientGroup.mk'_apply, M, Subgroup.mem_subgroupOf]
      constructor
      · intro hu; exact ⟨u, hu, rfl⟩
      · rintro ⟨v, hv, hvu⟩
        have hdiff : v⁻¹ * u ∈ N := QuotientGroup.eq.mp hvu
        have hdiffM : v⁻¹ * u ∈ M := hNM hdiff
        have huM : u ∈ M := by simpa using M.mul_mem hv hdiffM
        exact huM
    have hcard_M : Nat.card (M.map q) =
        (TauCeti.unitFiltration K (r + 1)).relIndex (TauCeti.unitFiltration K (r / p + 1)) := by
      let ψ : M →* M.map q :=
        { toFun := fun x ↦ ⟨q x.val, x.val, x.property, rfl⟩
          map_one' := Subtype.ext (map_one q)
          map_mul' := fun a b ↦ Subtype.ext (map_mul q a.val b.val) }
      have hψ_surj : Function.Surjective ψ := fun ⟨_, u, hu, hq⟩ ↦
        ⟨⟨u, hu⟩, Subtype.ext hq⟩
      have hψ_ker : ψ.ker = N.subgroupOf M := by
        ext ⟨u, hu⟩
        rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
        exact QuotientGroup.eq_one_iff u
      have h1 : Nat.card (M.map q) = ψ.ker.index := by
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hψ_surj,
          Nat.card_congr Subgroup.topEquiv.toEquiv]
      rw [h1, hψ_ker]
      change N.relIndex M = _
      have hle1 : TauCeti.unitFiltration K (r + 1) ≤ U0 :=
        TauCeti.unitFiltration_antitone (Nat.zero_le _)
      have hle2 : TauCeti.unitFiltration K (r / p + 1) ≤ U0 :=
        TauCeti.unitFiltration_antitone (Nat.zero_le _)
      have hmap1 : N.map U0.subtype = TauCeti.unitFiltration K (r + 1) := by
        rw [Subgroup.map_subgroupOf_eq_of_le hle1]
      have hmap2 : M.map U0.subtype = TauCeti.unitFiltration K (r / p + 1) := by
        rw [Subgroup.map_subgroupOf_eq_of_le hle2]
      rw [← hmap1, ← hmap2, Subgroup.relIndex_map_map_of_injective N M U0.subtype_injective]
    rw [hBidx, hBmap, hind_eq_ker, hker_eq, hcard_M]
    have hadd : r / p + (r - r / p) + 1 = r + 1 := by
      have := Nat.div_le_self r p; omega
    rw [← hadd, TauCeti.relIndex_unitFiltration_add_succ_succ]
  rw [hidx_e, hidx_Z, hidx_B]

/-- In a nonarchimedean local field `K`, the subgroup `(Kˣ)^p` is closed in `Kˣ`. -/
theorem isClosed_range_powMonoidHom (p : ℕ) :
    IsClosed ((powMonoidHom (α := Kˣ) p).range : Set Kˣ) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := K)
  rw [TauCeti.isUniformizer_def] at hϖ
  let e := TauCeti.unitsEquivIntProd K ϖ hϖ
  let U0 := TauCeti.unitFiltration K 0
  have hU0_compact : CompactSpace U0 :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_unitFiltration (K := K) 0)
  have hS2_closed : IsClosed ((powMonoidHom (α := U0) p).range : Set U0) := by
    have hcomp : IsCompact (Set.range (powMonoidHom (α := U0) p)) :=
      isCompact_range (continuous_pow p)
    exact hcomp.isClosed
  have hS1_closed : IsClosed ((powMonoidHom (α := Multiplicative ℤ) p).range :
      Set (Multiplicative ℤ)) := isClosed_discrete _
  have hpre : ((powMonoidHom (α := Kˣ) p).range : Set Kˣ) =
      e ⁻¹' (((powMonoidHom (α := Multiplicative ℤ) p).range : Set (Multiplicative ℤ)) ×ˢ
        ((powMonoidHom (α := U0) p).range : Set U0)) := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_range, powMonoidHom_apply, Set.mem_preimage,
      Set.mem_prod]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨(e y).1, by simp [map_pow]⟩, ⟨(e y).2, by simp [map_pow]⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨v, hv⟩⟩
      refine ⟨e.symm (a, v), e.injective ?_⟩
      rw [map_pow, ContinuousMulEquiv.apply_symm_apply]
      exact Prod.ext ha hv
  rw [hpre]
  exact (hS1_closed.prod hS2_closed).preimage e.continuous

/-- Any element `a ∉ (Kˣ)^p` avoids `(Kˣ)^p ⊔ U(K, N)` for some `N : ℕ`. -/
theorem exists_notMem_pow_sup_unitFiltration (p : ℕ) {a : Kˣ}
    (ha : a ∉ (powMonoidHom (α := Kˣ) p).range) :
    ∃ N : ℕ, a ∉ (powMonoidHom (α := Kˣ) p).range ⊔ TauCeti.unitFiltration K N := by
  by_contra hall
  push Not at hall
  have hcl : a ∈ closure ((powMonoidHom (α := Kˣ) p).range : Set Kˣ) := by
    rw [← TauCeti.hasBasis_nhds_one_unitFiltration.iInter_mul_right_eq_closure, Set.mem_iInter₂]
    intro N _
    rw [← Subgroup.mul_normal]
    exact hall N
  rw [(isClosed_range_powMonoidHom p).closure_eq] at hcl
  exact ha hcl

end LocalCharP

/-! ### 2. Characteristic-`p` purity and compactness for `S`-units -/

section CharPPurity

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem place_ord_eq_valuation_ord (P : Place k F) (x : F) :
    P.ord x = P.valuation.ord x := by
  rw [Place.ord_def, Valuation.ord_def]

/-- Ultrametric lemma: if a `Fin p`-indexed sum of elements of a discretely valued field vanishes
and every nonzero summand has `v.ord (f i) % p = i`, then every summand is zero. -/
private theorem eq_zero_of_sum_eq_zero_of_ord_mod_eq {R : Type*} [Field R]
    (v : Valuation R ℤᵐ⁰) {p : ℕ} (f : Fin p → R)
    (hsum : ∑ i : Fin p, f i = 0)
    (hmod : ∀ i : Fin p, f i ≠ 0 → v.ord (f i) % (p : ℤ) = (i : ℤ))
    (hval_eq : ∀ x : R, x ≠ 0 → v x = WithZero.exp (-v.ord x)) :
    ∀ i : Fin p, f i = 0 := by
  classical
  by_contra hne
  push Not at hne
  let s : Finset (Fin p) := Finset.univ.filter fun i ↦ f i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀s, hmin⟩ := Finset.exists_min_image s (fun i ↦ v.ord (f i)) hs
  have hi₀0 : f i₀ ≠ 0 := (Finset.mem_filter.mp hi₀s).2
  have hstrict : ∀ j ∈ s.erase i₀, v (f j) < v (f i₀) := fun j hj ↦ by
    have hne_ji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
    have hj0 : f j ≠ 0 := (Finset.mem_filter.mp hjs).2
    have hle : v.ord (f i₀) ≤ v.ord (f j) := hmin j hjs
    have hneq : v.ord (f i₀) ≠ v.ord (f j) := fun heq ↦ by
      have hm1 := hmod i₀ hi₀0
      have hm2 := hmod j hj0
      rw [heq] at hm1
      have : (i₀ : ℕ) = (j : ℕ) := by omega
      exact hne_ji (Fin.ext this.symm)
    rw [hval_eq _ hj0, hval_eq _ hi₀0, WithZero.exp_lt_exp]
    omega
  have hsum_lt : ∀ t : Finset (Fin p), (∀ j ∈ t, v (f j) < v (f i₀)) →
      v (∑ j ∈ t, f j) < v (f i₀) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, map_zero, hval_eq _ hi₀0]
      exact WithZero.zero_lt_coe _
    | insert a t hat ih =>
      intro hlt
      rw [Finset.sum_insert hat]
      exact (v.map_add _ _).trans_lt (max_lt (hlt a (Finset.mem_insert_self a t))
        (ih fun j hj ↦ hlt j (Finset.mem_insert_of_mem hj)))
  have hsum_s : ∑ j ∈ s, f j = 0 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
      simpa [s] using hj
  have hf_eq : f i₀ = -(∑ j ∈ s.erase i₀, f j) := by
    have := Finset.add_sum_erase s f hi₀s
    rw [hsum_s] at this
    exact eq_neg_of_add_eq_zero_left this
  have hlt_self : v (f i₀) < v (f i₀) := by
    conv_lhs => rw [hf_eq, v.map_neg]
    exact hsum_lt (s.erase i₀) hstrict
  exact lt_irrefl _ hlt_self

/-- **Characteristic-`p` purity**: if `a : F` becomes a `p`-th power in `P.Completion`, then `a` is
already a `p`-th power in `F`. -/
theorem mem_range_frobenius_of_completionEmbedding [Finite k] (hF : IsFunctionField k F)
    (p : ℕ) [Fact p.Prime] [CharP F p] (P : Place k F) {a : F}
    (ha : ∃ z : P.Completion, z ^ p = P.completionEmbedding a) :
    ∃ b : F, b ^ p = a := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have _ : ExpChar F p := ExpChar.prime hp_prime
  have hfinrank : Module.finrank (frobenius F p).fieldRange F = p :=
    hF.finrank_fieldRange_frobenius p
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  let bvec : Fin p → F := fun i ↦ t ^ (i : ℕ)
  have hli : LinearIndependent (frobenius F p).fieldRange bvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ j : Fin p, (c j : F) * t ^ (j : ℕ) = 0 := hc
    have hzero := eq_zero_of_sum_eq_zero_of_ord_mod_eq P.valuation
      (fun j ↦ (c j : F) * t ^ (j : ℕ)) hsum
      (fun j hj ↦ by
        obtain ⟨d, hd⟩ := (c j).property
        have hd0 : d ≠ 0 := fun h ↦ hj (by rw [← hd, h, map_zero, zero_mul])
        have hcj : (c j : F) = d ^ p := by simpa [frobenius_def] using hd.symm
        rw [← place_ord_eq_valuation_ord, hcj,
          P.ord_mul (pow_ne_zero p hd0) (pow_ne_zero _ ht0), P.ord_pow, P.ord_pow, ht,
          mul_one, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _)
            (by exact_mod_cast j.isLt)])
      (fun x hx ↦ by rw [← place_ord_eq_valuation_ord]; exact P.valuation_eq_exp_neg_ord hx) i
    have hci : (c i : F) = 0 := (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ ht0)
    exact Subtype.ext hci
  have _ : FiniteDimensional (frobenius F p).fieldRange F :=
    Module.finite_of_finrank_pos (by omega)
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfinrank])
  let coeff := B.repr a
  have ha_eq : ∑ i : Fin p, (coeff i : F) * t ^ (i : ℕ) = a := by
    have h := B.sum_repr a
    have hB (i : Fin p) : B i = t ^ (i : ℕ) := by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB i]; rfl
  choose d hd using fun i : Fin p ↦ (coeff i).property
  have hcoeff (i : Fin p) : (coeff i : F) = d i ^ p := by
    simpa [frobenius_def] using (hd i).symm
  obtain ⟨z, hz⟩ := ha
  let ι := P.completionEmbedding
  let g : Fin p → P.Completion := fun i ↦
    if i.val = 0 then (z - ι (d i)) ^ p else -(ι (d i) ^ p * (ι t) ^ (i : ℕ))
  have hg_sum : ∑ i : Fin p, g i = 0 := by
    have h0 : (⟨0, hp_pos⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hterm0 : g ⟨0, hp_pos⟩ = z ^ p - ι (d ⟨0, hp_pos⟩) ^ p := by
      have _ : CharP P.Completion p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
        rw [← map_natCast ι, CharP.cast_eq_zero, map_zero])
      simp only [g, ↓reduceIte, sub_pow_char]
    have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hp_pos⟩, g i =
        -(∑ i ∈ Finset.univ.erase ⟨0, hp_pos⟩, ι (d i) ^ p * (ι t) ^ (i : ℕ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp only [g, hne, ↓reduceIte]
    have hιa : ι a = ι (d ⟨0, hp_pos⟩) ^ p +
        ∑ i ∈ Finset.univ.erase ⟨0, hp_pos⟩, ι (d i) ^ p * (ι t) ^ (i : ℕ) := by
      conv_lhs => rw [← ha_eq, map_sum]
      rw [← Finset.add_sum_erase _ _ h0]
      congr 1
      · simp only [pow_zero, mul_one, hcoeff, map_pow]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hcoeff, map_mul, map_pow]
    rw [hterm0, hrest, hz, hιa]
    ring
  have hg_zero := eq_zero_of_sum_eq_zero_of_ord_mod_eq P.completionPlace.valuation g hg_sum
    (fun i hi ↦ by
      by_cases hi0 : i.val = 0
      · have hgi : g i = (z - ι (d i)) ^ p := by simp only [g, hi0, ↓reduceIte]
        have hsub0 : z - ι (d i) ≠ 0 := fun h ↦ hi (by rw [hgi, h, zero_pow hp_prime.ne_zero])
        rw [← place_ord_eq_valuation_ord, hgi, P.completionPlace.ord_pow, Int.mul_emod_right,
          hi0, Nat.cast_zero]
      · have hgi : g i = -(ι (d i) ^ p * (ι t) ^ (i : ℕ)) := by
          simp only [g, hi0, ↓reduceIte]
        have hdi0 : ι (d i) ≠ 0 := fun h ↦
          hi (by rw [hgi, h, zero_pow hp_prime.ne_zero, zero_mul, neg_zero])
        have hιt0 : ι t ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ht0
        rw [← place_ord_eq_valuation_ord, hgi, P.completionPlace.ord_neg,
          P.completionPlace.ord_mul (pow_ne_zero p hdi0) (pow_ne_zero _ hιt0),
          P.completionPlace.ord_pow, P.completionPlace.ord_pow,
          Place.ord_completionEmbedding, Place.ord_completionEmbedding, ht, mul_one, add_comm,
          Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)])
    (fun x hx ↦ by
      rw [← place_ord_eq_valuation_ord]
      exact P.completionPlace.valuation_eq_exp_neg_ord hx)
  refine ⟨d ⟨0, hp_pos⟩, ?_⟩
  rw [← ha_eq]
  have h0 : (⟨0, hp_pos⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0]
  have hrest0 : ∑ i ∈ Finset.univ.erase ⟨0, hp_pos⟩, (coeff i : F) * t ^ (i : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hgi0 := hg_zero i
    simp only [g, hne, ↓reduceIte, neg_eq_zero] at hgi0
    have hιt0 : ι t ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ht0
    have hdi_pow : ι (d i) ^ p = 0 := (mul_eq_zero.mp hgi0).resolve_right (pow_ne_zero _ hιt0)
    have hdi0 : d i = 0 := ι.injective (by rw [map_zero]; exact eq_zero_of_pow_eq_zero hdi_pow)
    rw [hcoeff i, hdi0, zero_pow hp_prime.ne_zero, zero_mul]
  rw [hrest0, add_zero, hcoeff ⟨0, hp_pos⟩, pow_zero, mul_one]

/-- Increasing the modulus `m₀` at one place `P₀ ∈ S` ensures `U_S ∩ E_{S,r} = U_S^p`. -/
theorem exists_modulus_sUnit_inf_eq_pow [Finite k] (hF : IsFunctionField k F)
    (p : ℕ) [Fact p.Prime] [CharP F p] {S : Finset (Place k F)} (hS : S.Nonempty)
    (m₀ : Place k F → ℕ) :
    ∃ r : Place k F → ℕ, (∀ P ∈ S, m₀ P ≤ r P) ∧
      ∀ a ∈ ffSUnitSubgroup S,
        (∀ P ∈ S,
          have _ := isNonarchimedeanLocalField_completion hF P
          ideleCoordUnit P (functionFieldPrincipalIdeleHom hF a) ∈
            (powMonoidHom (α := P.Completionˣ) p).range ⊔
              TauCeti.unitFiltration P.Completion (r P + 1)) →
        a ∈ (ffSUnitSubgroup S).map (powMonoidHom (α := Fˣ) p) := by
  classical
  have hS_ne : S.Nonempty := hS
  obtain ⟨P₀, hP₀⟩ := hS
  have _ : IsNonarchimedeanLocalField P₀.Completion :=
    isNonarchimedeanLocalField_completion hF P₀
  let Up : Subgroup (ffSUnitSubgroup S) :=
    ((ffSUnitSubgroup S).map (powMonoidHom (α := Fˣ) p)).subgroupOf (ffSUnitSubgroup S)
  have hrel : Up.index = p ^ (S.card - 1) := relIndex_pow_ffSUnitSubgroup_char hF hS_ne p
  have _ : Up.FiniteIndex :=
    ⟨by rw [hrel]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let Q := ffSUnitSubgroup S ⧸ Up
  have _ : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  have hN_ex : ∀ q : {q : Q // q ≠ 1},
      ∃ (a : ffSUnitSubgroup S) (N : ℕ), QuotientGroup.mk a = q.val ∧
        ideleCoordUnit P₀ (functionFieldPrincipalIdeleHom hF a.val) ∉
          (powMonoidHom (α := P₀.Completionˣ) p).range ⊔
            TauCeti.unitFiltration P₀.Completion N := fun ⟨q, hq⟩ ↦ by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective q
    have ha_not : a.val ∉ (ffSUnitSubgroup S).map (powMonoidHom (α := Fˣ) p) := by
      intro hmem
      apply hq
      rw [← ha, QuotientGroup.eq_one_iff]
      exact hmem
    have ha_not_loc : ideleCoordUnit P₀ (functionFieldPrincipalIdeleHom hF a.val) ∉
        (powMonoidHom (α := P₀.Completionˣ) p).range := by
      rintro ⟨u, hu⟩
      have hu_val : (u : P₀.Completion) ^ p = P₀.completionEmbedding (a.val : F) := by
        have := congrArg Units.val hu
        simpa [ideleCoordUnit_val, functionFieldPrincipalIdeleHom_val_apply] using this
      obtain ⟨b, hb⟩ := mem_range_frobenius_of_completionEmbedding hF p P₀ ⟨u, hu_val⟩
      have hb0 : b ≠ 0 := fun h ↦
        a.val.ne_zero (by rw [← hb, h, zero_pow (Fact.out : p.Prime).ne_zero])
      let bu : Fˣ := Units.mk0 b hb0
      have hbu_mem : bu ∈ ffSUnitSubgroup S := by
        intro P hP
        have hord := a.property P hP
        rw [← hb, P.ord_pow] at hord
        exact (mul_eq_zero.mp hord).resolve_left (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      exact ha_not ⟨bu, hbu_mem, Units.ext (by simpa [bu] using hb)⟩
    obtain ⟨N, hN⟩ := exists_notMem_pow_sup_unitFiltration p ha_not_loc
    exact ⟨a, N, ha, hN⟩
  let Nmax : ℕ := max (m₀ P₀)
    (Finset.univ.sup fun q : {q : Q // q ≠ 1} ↦ (hN_ex q).choose_spec.choose)
  refine ⟨fun P ↦ if P = P₀ then Nmax else m₀ P, fun P _ ↦ ?_, fun a ha hloc ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · subst h; exact le_max_left _ _
    · exact le_rfl
  · by_contra hnot
    let q : Q := QuotientGroup.mk ⟨a, ha⟩
    have hq : q ≠ 1 := fun h ↦
      hnot ((QuotientGroup.eq_one_iff (⟨a, ha⟩ : ffSUnitSubgroup S)).mp h)
    let a' : ffSUnitSubgroup S := (hN_ex ⟨q, hq⟩).choose
    let N : ℕ := (hN_ex ⟨q, hq⟩).choose_spec.choose
    have ha'_mk : QuotientGroup.mk a' = q := (hN_ex ⟨q, hq⟩).choose_spec.choose_spec.1
    have ha'_not := (hN_ex ⟨q, hq⟩).choose_spec.choose_spec.2
    have hdiff : a'⁻¹ * ⟨a, ha⟩ ∈ Up := QuotientGroup.eq.mp ha'_mk
    obtain ⟨b, hb, hbp⟩ := hdiff
    have ha'_eq : a'.val = a * (b⁻¹) ^ p := by
      have h1 : a'.val⁻¹ * a = b ^ p := by simpa [powMonoidHom_apply] using hbp.symm
      rw [inv_pow]
      calc a'.val = a * (a'.val⁻¹ * a)⁻¹ := by group
        _ = a * (b ^ p)⁻¹ := by rw [h1]
    have hloc₀ := hloc P₀ hP₀
    simp only [↓reduceIte] at hloc₀
    have hN_le : N ≤ Nmax + 1 :=
      le_trans (Finset.le_sup (f := fun q : {q : Q // q ≠ 1} ↦ (hN_ex q).choose_spec.choose)
        (Finset.mem_univ (⟨q, hq⟩ : {q : Q // q ≠ 1})))
        (le_trans (le_max_right _ _) (Nat.le_succ _))
    have hsub : (powMonoidHom (α := P₀.Completionˣ) p).range ⊔
        TauCeti.unitFiltration P₀.Completion (Nmax + 1) ≤
        (powMonoidHom (α := P₀.Completionˣ) p).range ⊔
          TauCeti.unitFiltration P₀.Completion N :=
      sup_le_sup_left (TauCeti.unitFiltration_antitone hN_le) _
    have hmem' : ideleCoordUnit P₀ (functionFieldPrincipalIdeleHom hF a'.val) ∈
        (powMonoidHom (α := P₀.Completionˣ) p).range ⊔
          TauCeti.unitFiltration P₀.Completion N := by
      rw [ha'_eq, map_mul, map_mul, map_pow, map_pow]
      exact Subgroup.mul_mem _ (hsub hloc₀) (Subgroup.mem_sup_left ⟨_, rfl⟩)
    exact ha'_not hmem'

end CharPPurity

/-! ### 3. Idele-class index of `E_{S,r}` -/

section IdeleClassIndex

variable {Fq F : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]

/-- The open subgroup `E_{S,r} ≤ I_S` of `S`-ideles lying in `(F_Pˣ)^p · U_P(r_P + 1)` at every
`P ∈ S`. -/
@[expose] def powMulFiltrationIdele (hF : IsFunctionField Fq F) (p : ℕ)
    (S : Finset (Place Fq F)) (r : Place Fq F → ℕ) :
    Subgroup (FunctionFieldIdeleGroup Fq F) where
  carrier := {x | x ∈ ffSIdeleSubgroup S ∧ ∀ P ∈ S,
    have _ := isNonarchimedeanLocalField_completion hF P
    ideleCoordUnit P x ∈ (powMonoidHom (α := P.Completionˣ) p).range ⊔
      TauCeti.unitFiltration P.Completion (r P + 1)}
  one_mem' := ⟨OneMemClass.one_mem _, fun P _ ↦ by
    have _ := isNonarchimedeanLocalField_completion hF P
    rw [map_one]; exact OneMemClass.one_mem _⟩
  mul_mem' {x y} hx hy := ⟨(ffSIdeleSubgroup S).mul_mem hx.1 hy.1, fun P hP ↦ by
    have _ := isNonarchimedeanLocalField_completion hF P
    rw [map_mul]; exact Subgroup.mul_mem _ (hx.2 P hP) (hy.2 P hP)⟩
  inv_mem' {x} hx := ⟨(ffSIdeleSubgroup S).inv_mem hx.1, fun P hP ↦ by
    have _ := isNonarchimedeanLocalField_completion hF P
    rw [map_inv]; exact Subgroup.inv_mem _ (hx.2 P hP)⟩

theorem powMulFiltrationIdele_le_ffSIdeleSubgroup (hF : IsFunctionField Fq F) (p : ℕ)
    (S : Finset (Place Fq F)) (r : Place Fq F → ℕ) :
    powMulFiltrationIdele hF p S r ≤ ffSIdeleSubgroup S := fun _ hx ↦ hx.1

/-- If `H` contains `(𝔸_Fˣ)^p` and all ideles congruent to `1 (mod m₀)` on `S₀ ⊆ S` (units
outside `S₀`), and `m₀ P ≤ r P + 1` on `S₀`, then `E_{S,r} ≤ H`. -/
theorem powMulFiltrationIdele_le_of_open_nhd (hF : IsFunctionField Fq F) (p : ℕ)
    {H : Subgroup (FunctionFieldIdeleGroup Fq F)}
    (hH_pow : (powMonoidHom (α := FunctionFieldIdeleGroup Fq F) p).range ≤ H)
    {S₀ S : Finset (Place Fq F)} (hS₀S : S₀ ⊆ S) {m₀ r : Place Fq F → ℕ}
    (hr : ∀ P ∈ S₀, m₀ P ≤ r P + 1)
    (hopen : ∀ x : FunctionFieldIdeleGroup Fq F,
      (∀ P ∈ S₀, x.val P - 1 ∈ P.completionPlace.filtration (m₀ P)) →
      (∀ P ∉ S₀, P.completionPlace.ord (x.val P) = 0) → x ∈ H) :
    powMulFiltrationIdele hF p S r ≤ H := by
  classical
  intro x hx
  have hdecomp : ∀ P : S, ∃ (y u : P.val.Completionˣ),
      (have _ := isNonarchimedeanLocalField_completion hF P.val;
        u ∈ TauCeti.unitFiltration P.val.Completion (r P.val + 1)) ∧
      y ^ p * u = ideleCoordUnit P.val x := fun P ↦ by
    have _ := isNonarchimedeanLocalField_completion hF P.val
    obtain ⟨a, ha, u, hu, heq⟩ := Subgroup.mem_sup.mp (hx.2 P.val P.property)
    obtain ⟨y, rfl⟩ := ha
    exact ⟨y, u, hu, heq⟩
  let yP (P : Place Fq F) : P.Completionˣ :=
    if hP : P ∈ S then (hdecomp ⟨P, hP⟩).choose else 1
  let Y : FunctionFieldIdeleGroup Fq F := ∏ P ∈ S, ofPlaceCompletionUnits P (yP P)
  have hY_coord (Q : Place Fq F) : ideleCoordUnit Q Y = if Q ∈ S then yP Q else 1 := by
    rw [map_prod]
    by_cases hQS : Q ∈ S
    · simp only [hQS, ↓reduceIte]
      rw [Finset.prod_eq_single Q]
      · exact ideleCoordUnit_ofPlaceCompletionUnits_same Q (yP Q)
      · intro P _ hPQ; exact ideleCoordUnit_ofPlaceCompletionUnits_of_ne hPQ.symm (yP P)
      · intro hnot; exact (hnot hQS).elim
    · simp only [hQS, ↓reduceIte]
      exact Finset.prod_eq_one fun P hPS ↦
        ideleCoordUnit_ofPlaceCompletionUnits_of_ne (fun (h : Q = P) ↦ hQS (h ▸ hPS)) (yP P)
  let z : FunctionFieldIdeleGroup Fq F := x * (Y ^ p)⁻¹
  have hz_coord (Q : Place Fq F) (hQS : Q ∈ S) :
      have _ := isNonarchimedeanLocalField_completion hF Q
      ideleCoordUnit Q z ∈ TauCeti.unitFiltration Q.Completion (r Q + 1) := by
    have _ := isNonarchimedeanLocalField_completion hF Q
    set yQ := (hdecomp ⟨Q, hQS⟩).choose
    set uQ := (hdecomp ⟨Q, hQS⟩).choose_spec.choose
    have hu := (hdecomp ⟨Q, hQS⟩).choose_spec.choose_spec.1
    have heq : yQ ^ p * uQ = ideleCoordUnit Q x := (hdecomp ⟨Q, hQS⟩).choose_spec.choose_spec.2
    have hyQ : yP Q = yQ := by simp [yP, hQS, yQ]
    have hcz : ideleCoordUnit Q z = uQ := by
      have h1 : ideleCoordUnit Q z = ideleCoordUnit Q x * (yQ ^ p)⁻¹ := by
        rw [show z = x * (Y ^ p)⁻¹ from rfl, map_mul, map_inv, map_pow, hY_coord Q]
        simp only [hQS, ↓reduceIte, hyQ]
      rw [h1, ← heq, mul_comm (yQ ^ p), mul_inv_cancel_right]
    rwa [hcz]
  have hz_mem : z ∈ H := by
    refine hopen z (fun P hP₀ ↦ ?_) (fun P hP₀ ↦ ?_)
    · have _ := isNonarchimedeanLocalField_completion hF P
      have hPS : P ∈ S := hS₀S hP₀
      have h1 := (mem_unitFiltration_completion_iff_sub_one_mem_filtration P
        (Nat.succ_pos (r P))).mp (hz_coord P hPS)
      exact P.completionPlace.filtration_antitone (by exact_mod_cast hr P hP₀) h1
    · by_cases hPS : P ∈ S
      · have _ := isNonarchimedeanLocalField_completion hF P
        have h0 : ideleCoordUnit P z ∈ TauCeti.unitFiltration P.Completion 0 :=
          TauCeti.unitFiltration_antitone (Nat.zero_le _) (hz_coord P hPS)
        exact (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mp h0
      · have hcz : ideleCoordUnit P z = ideleCoordUnit P x := by
          simp only [z, map_mul, map_inv, map_pow, hY_coord P, hPS, ↓reduceIte, one_pow, inv_one,
            mul_one]
        have hval : z.val P = x.val P := congrArg Units.val hcz
        rw [hval]
        exact hx.1 P hPS
  have hx_eq : x = z * Y ^ p := by
    change x = x * (Y ^ p)⁻¹ * Y ^ p
    rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [hx_eq]
  exact H.mul_mem hz_mem (hH_pow ⟨Y, rfl⟩)

/-- Relative index `[I_S : E_{S,r}] = p^|S| · |Fq|^(∑_{P ∈ S} (r_P - ⌊r_P/p⌋) deg P)`. -/
theorem relIndex_powMulFiltrationIdele (hF : IsFunctionField Fq F)
    (p : ℕ) [Fact p.Prime] [CharP F p] (S : Finset (Place Fq F)) (r : Place Fq F → ℕ) :
    (powMulFiltrationIdele hF p S r).relIndex (ffSIdeleSubgroup S) =
      p ^ S.card * (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree) := by
  classical
  let Hloc (P : S) : Subgroup P.val.Completionˣ :=
    have _ := isNonarchimedeanLocalField_completion hF P.val
    (powMonoidHom (α := P.val.Completionˣ) p).range ⊔
      TauCeti.unitFiltration P.val.Completion (r P.val + 1)
  let φ : ffSIdeleSubgroup S →* ∀ P : S, P.val.Completionˣ ⧸ Hloc P :=
    { toFun := fun x P ↦ QuotientGroup.mk (ideleCoordUnit P.val x.val)
      map_one' := funext fun P ↦ by simp
      map_mul' := fun x y ↦ funext fun P ↦ by simp [map_mul] }
  have hsurj : Function.Surjective φ := fun g ↦ by
    choose u hu using fun P : S ↦ QuotientGroup.mk_surjective (g P)
    let x : FunctionFieldIdeleGroup Fq F :=
      ∏ P ∈ S.attach, ofPlaceCompletionUnits P.val (u P)
    have hx_coord (Q : Place Fq F) :
        ideleCoordUnit Q x = if hQ : Q ∈ S then u ⟨Q, hQ⟩ else 1 := by
      rw [map_prod]
      by_cases hQS : Q ∈ S
      · simp only [hQS, ↓reduceDIte]
        rw [Finset.prod_eq_single ⟨Q, hQS⟩]
        · exact ideleCoordUnit_ofPlaceCompletionUnits_same Q _
        · intro P _ hPQ
          exact ideleCoordUnit_ofPlaceCompletionUnits_of_ne (fun h ↦ hPQ (Subtype.ext h.symm)) _
        · intro hnot; exact (hnot (Finset.mem_attach S ⟨Q, hQS⟩)).elim
      · simp only [hQS, ↓reduceDIte]
        exact Finset.prod_eq_one fun P _ ↦
          ideleCoordUnit_ofPlaceCompletionUnits_of_ne (fun (h : Q = P.val) ↦ hQS (h ▸ P.property)) _
    have hx_mem : x ∈ ffSIdeleSubgroup S := fun Q hQ ↦ by
      have h1 : x.val Q = 1 := by simpa [hQ] using congrArg Units.val (hx_coord Q)
      rw [h1, Q.completionPlace.ord_one]
    refine ⟨⟨x, hx_mem⟩, funext fun P ↦ ?_⟩
    change QuotientGroup.mk (ideleCoordUnit P.val x) = g P
    simp [hx_coord, P.property, hu]
  have hker : φ.ker = (powMulFiltrationIdele hF p S r).subgroupOf (ffSIdeleSubgroup S) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      refine ⟨x.property, fun P hP ↦ ?_⟩
      have hP' := congrFun h ⟨P, hP⟩
      exact (QuotientGroup.eq_one_iff _).mp hP'
    · intro h
      exact funext fun P ↦ (QuotientGroup.eq_one_iff _).mpr (h.2 P.val P.property)
  have hidx_loc (P : S) : Nat.card (P.val.Completionˣ ⧸ Hloc P) =
      p * (Nat.card Fq) ^ ((r P.val - r P.val / p) * P.val.degree) := by
    have _ : IsNonarchimedeanLocalField P.val.Completion :=
      isNonarchimedeanLocalField_completion hF P.val
    have _ : CharP P.val.Completion p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
      rw [← map_natCast P.val.completionEmbedding, CharP.cast_eq_zero, map_zero])
    rw [← Subgroup.index_eq_card, index_pow_sup_unitFiltration_char p (r P.val),
      natCard_residueField_completion hF P.val, ← pow_mul, mul_comm P.val.degree]
  have hfin_loc (P : S) : Finite (P.val.Completionˣ ⧸ Hloc P) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hidx_loc P]
    exact mul_ne_zero (Fact.out : p.Prime).ne_zero (pow_ne_zero _ Nat.card_pos.ne')
  change ((powMulFiltrationIdele hF p S r).subgroupOf (ffSIdeleSubgroup S)).index = _
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_pi]
  simp_rw [hidx_loc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    ← Finset.prod_pow_eq_pow_sum, Finset.prod_coe_sort S
      (fun P ↦ (Nat.card Fq) ^ ((r P - r P / p) * P.degree)),
    Finset.prod_pow_eq_pow_sum]

/-- Idele-class index of `Ē_{S,r}` when `I_S ⊔ Fˣ = 𝔸_Fˣ` and `U_S ∩ E_{S,r} = U_S^p`. -/
theorem index_map_mk_powMulFiltrationIdele (hF : IsFunctionField Fq F)
    (p : ℕ) [Fact p.Prime] [CharP F p] {S : Finset (Place Fq F)} (hS : S.Nonempty)
    (hsup : ffSIdeleSubgroup S ⊔ (functionFieldPrincipalIdeleHom hF).range = ⊤)
    (r : Place Fq F → ℕ)
    (hinf : ∀ a ∈ ffSUnitSubgroup S,
      (∀ P ∈ S,
        have _ := isNonarchimedeanLocalField_completion hF P
        ideleCoordUnit P (functionFieldPrincipalIdeleHom hF a) ∈
          (powMonoidHom (α := P.Completionˣ) p).range ⊔
            TauCeti.unitFiltration P.Completion (r P + 1)) →
      a ∈ (ffSUnitSubgroup S).map (powMonoidHom (α := Fˣ) p)) :
    ((powMulFiltrationIdele hF p S r).map
      (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range)).index =
      p * (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree) := by
  have hmul := index_map_mk_mul_relIndex_sUnit hF S hsup (powMulFiltrationIdele hF p S r)
    (powMulFiltrationIdele_le_ffSIdeleSubgroup hF p S r)
  have hcomap_eq :
      ((powMulFiltrationIdele hF p S r).comap
        (functionFieldPrincipalIdeleHom hF)).subgroupOf (ffSUnitSubgroup S) =
      ((ffSUnitSubgroup S).map (powMonoidHom (α := Fˣ) p)).subgroupOf (ffSUnitSubgroup S) := by
    ext ⟨a, ha⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    constructor
    · intro h; exact hinf a ha h.2
    · rintro ⟨b, hb, rfl⟩
      refine ⟨(principalIdele_mem_ffSIdeleSubgroup_iff hF S _).mpr ha, fun P _ ↦ ?_⟩
      have _ := isNonarchimedeanLocalField_completion hF P
      simp only [powMonoidHom_apply, map_pow]
      exact Subgroup.mem_sup_left ⟨_, rfl⟩
  have hrel_sunit :
      ((powMulFiltrationIdele hF p S r).comap (functionFieldPrincipalIdeleHom hF)).relIndex
        (ffSUnitSubgroup S) = p ^ (S.card - 1) := by
    change (((powMulFiltrationIdele hF p S r).comap
      (functionFieldPrincipalIdeleHom hF)).subgroupOf (ffSUnitSubgroup S)).index = _
    rw [hcomap_eq]
    exact relIndex_pow_ffSUnitSubgroup_char hF hS p
  rw [hrel_sunit, relIndex_powMulFiltrationIdele hF p S r] at hmul
  have hcard : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (Finset.one_le_card.mpr hS)
  have hp_ne : p ^ (S.card - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp_ne)
  calc ((powMulFiltrationIdele hF p S r).map
          (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range)).index *
        p ^ (S.card - 1)
      = p ^ S.card * (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree) := hmul
    _ = p ^ (S.card - 1 + 1) *
        (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree) := by rw [hcard]
    _ = p * (Nat.card Fq) ^ (∑ P ∈ S, (r P - r P / p) * P.degree) * p ^ (S.card - 1) := by
        rw [pow_succ]; ring

end IdeleClassIndex

end TauCeti.FunctionField

end
