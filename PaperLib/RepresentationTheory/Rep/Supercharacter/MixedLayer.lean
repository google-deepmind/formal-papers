module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.HallComplement

/-!
# Prime-Power Gap Elimination and Full ZMod Cyclic Classification

This module eliminates interior prime-power supernormality gaps by strong induction on `n` and
completes the Leung--Man and Hendrickson classification on `C_n = Multiplicative (ZMod n)`
(`all_subgroups_isSupernormal` and `zmod_cyclic_classification`)
.
-/

public section

open scoped Pointwise
open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

/-! ### 1. Characteristic Subgroup Supernormality and ZMod Lattice Transport -/

theorem isSupernormal_of_isAutomorphismOrbit {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hAut : 𝒯.IsAutomorphismOrbit) (H : Subgroup (Multiplicative (ZMod n))) :
    𝒯.IsSupernormal H := by
  obtain ⟨U, rfl⟩ := SupercharacterTheory.isAutomorphismOrbit_iff.mp hAut
  obtain ⟨_, hH_eq⟩ := eq_zmodSubgroup_card H
  rw [hH_eq, SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset]
  set d := Nat.card H
  intro K hK ⟨x, hxK, hxd⟩ y hyK
  rw [SupercharacterTheory.ofSubgroupAut_superclasses, mem_autSuperclasses_iff] at hK
  obtain ⟨g₀, rfl⟩ := hK
  rcases hxK with ⟨φ₁, _, hc₁⟩
  rcases hyK with ⟨φ₂, _, hc₂⟩
  have heq₁ : φ₁ g₀ = x := by
    rcases hc₁ with ⟨u, hu⟩
    have hm : (u : Multiplicative (ZMod n)) * φ₁ g₀ = x * u := hu
    exact mul_right_cancel ((mul_comm _ _).trans hm)
  have heq₂ : φ₂ g₀ = y := by
    rcases hc₂ with ⟨u, hu⟩
    have hm : (u : Multiplicative (ZMod n)) * φ₂ g₀ = y * u := hu
    exact mul_right_cancel ((mul_comm _ _).trans hm)
  have hy_eq : y = φ₂ (φ₁⁻¹ x) := by
    rw [← heq₂, ← heq₁, MulAut.inv_apply_self]
  rw [SetLike.mem_coe, mem_zmodSubgroup_iff, hy_eq, ← map_pow, ← map_pow,
    (mem_zmodSubgroup_iff _ _ _).mp hxd, map_one, map_one]

private theorem zmodSubgroup_inf_eq_gcd {n a b : ℕ} :
    zmodSubgroup n a ⊓ zmodSubgroup n b = zmodSubgroup n (Nat.gcd a b) := by
  ext x
  simp only [Subgroup.mem_inf, mem_zmodSubgroup_iff, ← orderOf_dvd_iff_pow_eq_one,
    Nat.dvd_gcd_iff]

private theorem map_subtype_zmodSubgroup {n m d : ℕ} [NeZero n] [NeZero m]
    (hm : m ∣ n) (hd : d ∣ m) :
    ((zmodSubgroup m d).map
      (zmodSubgroupMulEquiv hm : Multiplicative (ZMod m) →* zmodSubgroup n m)).map
      (zmodSubgroup n m).subtype = zmodSubgroup n d := by
  let S := ((zmodSubgroup m d).map
    (zmodSubgroupMulEquiv hm : Multiplicative (ZMod m) →* zmodSubgroup n m)).map
    (zmodSubgroup n m).subtype
  have hcard : Nat.card S = d := by
    dsimp only [S]
    rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _),
      Subgroup.card_map_of_injective (zmodSubgroupMulEquiv hm).injective,
      card_zmodSubgroup hd]
  exact (eq_zmodSubgroup_card S).2.trans (congrArg (zmodSubgroup n) hcard)

private theorem isSupernormal_zmodSubgroup_of_restrict {n m d : ℕ} [NeZero n] [NeZero m]
    (hm : m ∣ n) (hd : d ∣ m)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hM : 𝒯.IsSupernormal (zmodSubgroup n m))
    (hD : (((𝒯.restrict (zmodSubgroup n m) hM).map
      (zmodSubgroupMulEquiv hm).symm)).IsSupernormal (zmodSubgroup m d)) :
    𝒯.IsSupernormal (zmodSubgroup n d) := by
  let e := zmodSubgroupMulEquiv hm
  let 𝒮 := (𝒯.restrict (zmodSubgroup n m) hM).map e.symm
  have hcancel : 𝒮.map e = 𝒯.restrict (zmodSubgroup n m) hM := by
    have h := SupercharacterTheory.map_symm_map e.symm (𝒯.restrict (zmodSubgroup n m) hM)
    simpa only [MulEquiv.symm_symm] using h
  have h1 : (𝒯.restrict (zmodSubgroup n m) hM).IsSupernormal
      ((zmodSubgroup m d).map (e : Multiplicative (ZMod m) →* zmodSubgroup n m)) := by
    rw [← hcancel]
    exact (SupercharacterTheory.isSupernormal_map_iff e 𝒮 (zmodSubgroup m d)).mpr hD
  rw [← map_subtype_zmodSubgroup hm hd]
  exact isSupernormal_map_subtype_of_restrict hM h1

private theorem card_subgroupOf_of_le {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, h y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem isSupernormal_restrict_of_zmodSubgroup {n m d : ℕ} [NeZero n] [NeZero m]
    (hm : m ∣ n) (hd : d ∣ m)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hM : 𝒯.IsSupernormal (zmodSubgroup n m))
    (hD : 𝒯.IsSupernormal (zmodSubgroup n d)) :
    (((𝒯.restrict (zmodSubgroup n m) hM).map
      (zmodSubgroupMulEquiv hm).symm)).IsSupernormal (zmodSubgroup m d) := by
  let H_sub : Subgroup (zmodSubgroup n m) := (zmodSubgroup n d).subgroupOf (zmodSubgroup n m)
  have hle : zmodSubgroup n d ≤ zmodSubgroup n m := fun x hx ↦ by
    obtain ⟨t, ht⟩ := hd
    rw [mem_zmodSubgroup_iff, ht, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hx, one_pow]
  have hH_sup : (𝒯.restrict (zmodSubgroup n m) hM).IsSupernormal H_sub := by
    rw [SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset]
    intro K hK ⟨x, hxK, hxH⟩ y hyK
    rw [SupercharacterTheory.restrict_superclasses, Set.mem_ofPred_eq] at hK
    have hsub := SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset.mp hD
      _ hK ⟨x.val, ⟨x, hxK, rfl⟩, hxH⟩
    exact hsub ⟨y, hyK, rfl⟩
  let H_m : Subgroup (Multiplicative (ZMod m)) :=
    H_sub.map (zmodSubgroupMulEquiv hm).symm.toMonoidHom
  have hHm_sup : (((𝒯.restrict (zmodSubgroup n m) hM).map
      (zmodSubgroupMulEquiv hm).symm)).IsSupernormal H_m :=
    (SupercharacterTheory.isSupernormal_map_iff (zmodSubgroupMulEquiv hm).symm _ H_sub).mpr hH_sup
  have hHm_card : Nat.card H_m = d := by
    dsimp only [H_m]
    rw [Subgroup.card_map_of_injective (zmodSubgroupMulEquiv hm).symm.injective,
      card_subgroupOf_of_le hle, card_zmodSubgroup (dvd_trans hd hm)]
  have hHm_eq : H_m = zmodSubgroup m d :=
    (eq_zmodSubgroup_card H_m).2.trans (congrArg (zmodSubgroup m) hHm_card)
  rwa [← hHm_eq]

/-! ### 2. Deflation Transport and Coprime Direct-Product Decomposition -/

private theorem isSupernormal_comap_mk'_of_deflate {G : Type*} [Group G] [Finite G]
    {𝒮 : SupercharacterTheory G} {N : Subgroup G} [N.Normal] (hN : 𝒮.IsSupernormal N)
    {H : Subgroup (G ⧸ N)} (hH : (𝒮.deflate N hN).IsSupernormal H) :
    𝒮.IsSupernormal (H.comap (QuotientGroup.mk' N)) := by
  rw [SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset] at hH ⊢
  intro K hK ⟨x, hxK, hxH⟩ y hyK
  have himg : (QuotientGroup.mk' N) '' K ∈ (𝒮.deflate N hN).superclasses := by
    rw [SupercharacterTheory.deflate_superclasses]; exact ⟨K, hK, rfl⟩
  exact hH _ himg ⟨QuotientGroup.mk' N x, ⟨x, hxK, rfl⟩, hxH⟩ ⟨y, hyK, rfl⟩

private theorem isSupernormal_map_mk'_of_deflate {G : Type*} [Group G] [Finite G]
    {𝒮 : SupercharacterTheory G} {N H : Subgroup G} [N.Normal]
    (hN : 𝒮.IsSupernormal N) (hH : 𝒮.IsSupernormal H) (hNH : N ≤ H) :
    (𝒮.deflate N hN).IsSupernormal (H.map (QuotientGroup.mk' N)) := by
  rw [SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset,
    SupercharacterTheory.deflate_superclasses]
  rintro _ ⟨K, hK, rfl⟩ ⟨_, ⟨x, hxK, rfl⟩, hxH_map⟩ _ ⟨y, hyK, rfl⟩
  rcases hxH_map with ⟨h, hhH, hxh⟩
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hxh
  have hxH : x ∈ H := (show x = h * (h⁻¹ * x) by group) ▸ H.mul_mem hhH (hNH hxh)
  have hKH := SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset.mp hH K hK
    ⟨x, hxK, hxH⟩
  exact ⟨y, hKH hyK, rfl⟩

private theorem le_radSubgroup_of_deflate {G : Type*} [CommGroup G] [Finite G]
    {𝒮 : SupercharacterTheory G} {N P : Subgroup G} (_hN : 𝒮.IsSupernormal N)
    {K : Set G} (_hK : K ∈ 𝒮.superclasses) (hN_rad : N ≤ radSubgroup K)
    (hP_rad : P.map (QuotientGroup.mk' N) ≤ radSubgroup ((QuotientGroup.mk' N) '' K)) :
    P ≤ radSubgroup K := by
  intro p hp
  rw [mem_radSubgroup_iff]
  intro x hxK
  have hπ_in : QuotientGroup.mk' N (x * p) ∈ (QuotientGroup.mk' N) '' K := by
    rw [map_mul]
    exact mem_radSubgroup_iff.mp (hP_rad ⟨p, hp, rfl⟩) _ ⟨x, hxK, rfl⟩
  obtain ⟨y, hyK, hyx⟩ := hπ_in
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hyx
  have hmul : x * p = y * (y⁻¹ * (x * p)) := by group
  rw [hmul]
  exact mem_radSubgroup_iff.mp (hN_rad hyx) y hyK

private theorem coprime_directProduct_decomp {m : ℕ} [NeZero m]
    {𝒮 : SupercharacterTheory (Multiplicative (ZMod m))}
    (hprod : 𝒮.IsNontrivialDirectProduct) :
    ∃ n₁ n₂ : ℕ, 1 < n₁ ∧ 1 < n₂ ∧ n₁ * n₂ = m ∧ n₁.Coprime n₂ ∧
      𝒮.IsSupernormal (zmodSubgroup m n₁) ∧
      𝒮.IsSupernormal (zmodSubgroup m n₂) ∧
      ∀ K ∈ 𝒮.superclasses, ∃ A ∈ 𝒮.superclasses, ∃ B ∈ 𝒮.superclasses,
        A ⊆ (zmodSubgroup m n₁ : Set _) ∧ B ⊆ (zmodSubgroup m n₂ : Set _) ∧ K = A * B := by
  let C_m := Multiplicative (ZMod m)
  obtain ⟨H₁, H₂, hnt₁, hnt₂, e, 𝒯₁, 𝒯₂, h𝒮⟩ :=
    SupercharacterTheory.isNontrivialDirectProduct_iff.mp hprod
  have _ : Nontrivial H₁ := hnt₁
  have _ : Nontrivial H₂ := hnt₂
  let M₁ : Subgroup C_m := (MonoidHom.range (MonoidHom.inl H₁ H₂)).map e.toMonoidHom
  let M₂ : Subgroup C_m := (MonoidHom.range (MonoidHom.inr H₁ H₂)).map e.toMonoidHom
  let e₁ : H₁ ≃* M₁ :=
    { toFun := fun x ↦ ⟨e (x, 1), ⟨(x, 1), ⟨x, MonoidHom.inl_apply x⟩, rfl⟩⟩
      invFun := fun m ↦ (e.symm m.val).1
      left_inv := fun x ↦ by
        change (e.symm (e (x, 1))).1 = x
        rw [e.symm_apply_apply]
      right_inv := fun ⟨g, h, ⟨x, hinx⟩, hmap⟩ ↦ Subtype.ext <| by
        rw [MonoidHom.inl_apply] at hinx
        have hg : g = e (x, 1) := hmap.symm.trans (congrArg e hinx.symm)
        change e ((e.symm g).1, 1) = g
        rw [hg, e.symm_apply_apply]
      map_mul' := fun a b ↦ Subtype.ext <| by
        change e (a * b, 1) = e (a, 1) * e (b, 1)
        rw [← map_mul]; simp }
  let e₂ : H₂ ≃* M₂ :=
    { toFun := fun y ↦ ⟨e (1, y), ⟨(1, y), ⟨y, MonoidHom.inr_apply y⟩, rfl⟩⟩
      invFun := fun m ↦ (e.symm m.val).2
      left_inv := fun y ↦ by
        change (e.symm (e (1, y))).2 = y
        rw [e.symm_apply_apply]
      right_inv := fun ⟨g, h, ⟨y, hiny⟩, hmap⟩ ↦ Subtype.ext <| by
        rw [MonoidHom.inr_apply] at hiny
        have hg : g = e (1, y) := hmap.symm.trans (congrArg e hiny.symm)
        change e (1, (e.symm g).2) = g
        rw [hg, e.symm_apply_apply]
      map_mul' := fun a b ↦ Subtype.ext <| by
        change e (1, a * b) = e (1, a) * e (1, b)
        rw [← map_mul]; simp }
  have hn₁_gt : 1 < Nat.card M₁ := by
    rw [← Nat.card_congr e₁.toEquiv]; exact Finite.one_lt_card
  have hn₂_gt : 1 < Nat.card M₂ := by
    rw [← Nat.card_congr e₂.toEquiv]; exact Finite.one_lt_card
  set n₁ := Nat.card M₁
  set n₂ := Nat.card M₂
  have hm_eq : n₁ * n₂ = m := by
    have hc : Nat.card (H₁ × H₂) = Nat.card C_m := Nat.card_congr e.toEquiv
    have hCm : Nat.card C_m = m := by rw [Nat.card_eq_fintype_card]; simp [C_m, ZMod.card]
    rw [Nat.card_prod, Nat.card_congr e₁.toEquiv, Nat.card_congr e₂.toEquiv, hCm] at hc
    exact hc
  have hinf_bot : M₁ ⊓ M₂ = ⊥ := by
    ext g; simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    refine ⟨fun ⟨hg₁, hg₂⟩ ↦ ?_, fun h1 ↦ h1 ▸ ⟨M₁.one_mem, M₂.one_mem⟩⟩
    obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := hg₁
    obtain ⟨_, ⟨x₂, rfl⟩, hx₂⟩ := hg₂
    have heq := e.injective (hx₁.trans hx₂.symm)
    have hx₁_one : x₁ = 1 := (Prod.ext_iff.mp heq).1
    rw [← hx₁, hx₁_one, map_one, map_one]
  obtain ⟨hd₁, hM₁_eq⟩ := eq_zmodSubgroup_card M₁
  obtain ⟨_, hM₂_eq⟩ := eq_zmodSubgroup_card M₂
  have hcop : n₁.Coprime n₂ := by
    rw [Nat.Coprime]
    by_contra hne1
    have hpos : 0 < Nat.gcd n₁ n₂ := Nat.gcd_pos_of_pos_left n₂ (by omega)
    have hgt1 : 1 < Nat.gcd n₁ n₂ := by omega
    have hbot : zmodSubgroup m (Nat.gcd n₁ n₂) = ⊥ := by
      rw [← zmodSubgroup_inf_eq_gcd, ← hM₁_eq, ← hM₂_eq, hinf_bot]
    have hc := congrArg (fun H : Subgroup C_m ↦ Nat.card H) hbot
    rw [card_zmodSubgroup (dvd_trans (Nat.gcd_dvd_left n₁ n₂) hd₁), Subgroup.card_bot] at hc
    omega
  let μ : M₁ × M₂ ≃* C_m :=
    MulEquiv.ofBijective
      ({ toFun := fun p ↦ p.1.val * p.2.val
         map_one' := mul_one 1
         map_mul' := fun p q ↦ by simp [mul_left_comm, mul_comm] } : M₁ × M₂ →* C_m)
      (by
        have hinj : Function.Injective (fun p : M₁ × M₂ ↦ p.1.val * p.2.val) := by
          rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
          dsimp only at h
          have heq : b₁.val⁻¹ * a₁.val = (a₂.val * b₂.val⁻¹)⁻¹ := by
            calc b₁.val⁻¹ * a₁.val = b₁.val⁻¹ * (a₁.val * a₂.val) * a₂.val⁻¹ := by group
              _ = b₁.val⁻¹ * (b₁.val * b₂.val) * a₂.val⁻¹ := by rw [h]
              _ = b₂.val * a₂.val⁻¹ := by group
              _ = (a₂.val * b₂.val⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
          have h1 : b₁.val⁻¹ * a₁.val = 1 := Subgroup.mem_bot.mp (hinf_bot ▸
            ⟨M₁.mul_mem (M₁.inv_mem b₁.property) a₁.property,
             heq ▸ M₂.inv_mem (M₂.mul_mem a₂.property (M₂.inv_mem b₂.property))⟩)
          have ha₁b₁ : a₁ = b₁ := Subtype.ext (eq_of_inv_mul_eq_one h1).symm
          subst ha₁b₁
          exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
        let _ : Fintype (M₁ × M₂) := Fintype.ofFinite _
        have hcard_eq : Fintype.card (M₁ × M₂) = Fintype.card C_m := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
            show Nat.card C_m = m by rw [Nat.card_eq_fintype_card]; simp [C_m, ZMod.card]]
          exact hm_eq
        exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩)
  have h𝒮_μ : 𝒮 = (((𝒯₁.map e₁).prod (𝒯₂.map e₂)).map μ) := by
    rw [h𝒮, ← SupercharacterTheory.map_prodCongr_prod, ← SupercharacterTheory.map_trans]
    refine congrArg (fun f ↦ SupercharacterTheory.map f (𝒯₁.prod 𝒯₂)) (MulEquiv.ext fun ⟨x, y⟩ ↦ ?_)
    have hp_eq : (e₁.prodCongr e₂) (x, y) = (e₁ x, e₂ y) := rfl
    rw [MulEquiv.trans_apply, hp_eq]
    calc e (x, y) = e ((x, 1) * (1, y)) := by simp
      _ = e (x, 1) * e (1, y) := map_mul e (x, 1) (1, y)
      _ = (e₁ x : C_m) * (e₂ y : C_m) := rfl
      _ = μ (e₁ x, e₂ y) := (by simp [μ] : μ (e₁ x, e₂ y) = (e₁ x : C_m) * (e₂ y : C_m)).symm
  have hM₁_sup : 𝒮.IsSupernormal M₁ := by
    rw [h𝒮_μ, SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset]
    intro K hK hne g hg
    rw [SupercharacterTheory.map_superclasses] at hK
    obtain ⟨_, hP₀, rfl⟩ := hK
    obtain ⟨C₁, _, C₂, hC₂, rfl⟩ := (SupercharacterTheory.mem_prod_superclasses_iff _ _).mp hP₀
    obtain ⟨_, ⟨⟨m₁, m₂⟩, ⟨_, hm₂⟩, rfl⟩, hprod_mem⟩ := hne
    obtain ⟨⟨m₁', m₂'⟩, ⟨_, hm₂'⟩, rfl⟩ := hg
    have hm₂_mem1 : (m₂ : C_m) ∈ M₁ := by
        simpa [μ] using M₁.mul_mem (M₁.inv_mem m₁.property) hprod_mem
    have hm₂_1 : m₂ = 1 := Subtype.ext (Subgroup.mem_bot.mp (hinf_bot ▸ ⟨hm₂_mem1, m₂.property⟩))
    have hC₂_1 : C₂ = {1} := Setoid.eq_of_mem_eqv_class (𝒯₂.map e₂).isPartition_superclasses.2
      hC₂ (hm₂_1 ▸ hm₂) (𝒯₂.map e₂).singleton_one_mem_superclasses (Set.mem_singleton 1)
    have hm₂'_1 : m₂' = 1 := Set.mem_singleton_iff.mp (hC₂_1 ▸ hm₂')
    change m₁'.val * m₂'.val ∈ M₁; rw [hm₂'_1]; simp [m₁'.property]
  have hM₂_sup : 𝒮.IsSupernormal M₂ := by
    rw [h𝒮_μ, SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset]
    intro K hK hne g hg
    rw [SupercharacterTheory.map_superclasses] at hK
    obtain ⟨_, hP₀, rfl⟩ := hK
    obtain ⟨C₁, hC₁, C₂, _, rfl⟩ := (SupercharacterTheory.mem_prod_superclasses_iff _ _).mp hP₀
    obtain ⟨_, ⟨⟨m₁, m₂⟩, ⟨hm₁, _⟩, rfl⟩, hprod_mem⟩ := hne
    obtain ⟨⟨m₁', m₂'⟩, ⟨hm₁', _⟩, rfl⟩ := hg
    have hm₁_mem2 : (m₁ : C_m) ∈ M₂ := by
        simpa [μ] using M₂.mul_mem hprod_mem (M₂.inv_mem m₂.property)
    have hm₁_1 : m₁ = 1 := Subtype.ext (Subgroup.mem_bot.mp (hinf_bot ▸ ⟨m₁.property, hm₁_mem2⟩))
    have hC₁_1 : C₁ = {1} := Setoid.eq_of_mem_eqv_class (𝒯₁.map e₁).isPartition_superclasses.2
      hC₁ (hm₁_1 ▸ hm₁) (𝒯₁.map e₁).singleton_one_mem_superclasses (Set.mem_singleton 1)
    have hm₁'_1 : m₁' = 1 := Set.mem_singleton_iff.mp (hC₁_1 ▸ hm₁')
    change m₁'.val * m₂'.val ∈ M₂; rw [hm₁'_1]; simp [m₂'.property]
  refine ⟨n₁, n₂, hn₁_gt, hn₂_gt, hm_eq, hcop, hM₁_eq ▸ hM₁_sup, hM₂_eq ▸ hM₂_sup, ?_⟩
  intro K hK
  have hK' := hK
  rw [h𝒮_μ, SupercharacterTheory.map_superclasses] at hK'
  obtain ⟨_, hP₀, rfl⟩ := hK'
  obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := (SupercharacterTheory.mem_prod_superclasses_iff _ _).mp hP₀
  let A : Set C_m := μ '' (C₁ ×ˢ {1})
  let B : Set C_m := μ '' ({1} ×ˢ C₂)
  have hA_mem : A ∈ 𝒮.superclasses := by
    rw [h𝒮_μ, SupercharacterTheory.map_superclasses]
    exact ⟨C₁ ×ˢ {1}, (SupercharacterTheory.mem_prod_superclasses_iff _ _).mpr
      ⟨C₁, hC₁, {1}, (𝒯₂.map e₂).singleton_one_mem_superclasses, rfl⟩, rfl⟩
  have hB_mem : B ∈ 𝒮.superclasses := by
    rw [h𝒮_μ, SupercharacterTheory.map_superclasses]
    exact ⟨{1} ×ˢ C₂, (SupercharacterTheory.mem_prod_superclasses_iff _ _).mpr
      ⟨{1}, (𝒯₁.map e₁).singleton_one_mem_superclasses, C₂, hC₂, rfl⟩, rfl⟩
  have hA_sub : A ⊆ (zmodSubgroup m n₁ : Set C_m) := by
    rw [← hM₁_eq]; rintro _ ⟨⟨x₁, x₂⟩, ⟨_, hx₂⟩, rfl⟩
    have hx₂' : x₂ = 1 := Set.mem_singleton_iff.mp hx₂
    rw [hx₂']; change x₁.val * 1 ∈ M₁; rw [mul_one]; exact x₁.property
  have hB_sub : B ⊆ (zmodSubgroup m n₂ : Set C_m) := by
    rw [← hM₂_eq]; rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, _⟩, rfl⟩
    have hx₁' : x₁ = 1 := Set.mem_singleton_iff.mp hx₁
    rw [hx₁']; change 1 * x₂.val ∈ M₂; rw [one_mul]; exact x₂.property
  refine ⟨A, hA_mem, B, hB_mem, hA_sub, hB_sub, ?_⟩
  ext z; constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨μ (x₁, 1), ⟨(x₁, 1), ⟨hx₁, Set.mem_singleton 1⟩, rfl⟩,
      μ (1, x₂), ⟨(1, x₂), ⟨Set.mem_singleton 1, hx₂⟩, rfl⟩,
      by simp [μ]⟩
  · rintro ⟨_, ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂1⟩, rfl⟩, _, ⟨⟨y₁, y₂⟩, ⟨hy₁1, hy₂⟩, rfl⟩, rfl⟩
    have hx₂' : x₂ = 1 := Set.mem_singleton_iff.mp hx₂1
    have hy₁' : y₁ = 1 := Set.mem_singleton_iff.mp hy₁1
    rw [hx₂', hy₁']
    exact ⟨(x₁, y₂), ⟨hx₁, hy₂⟩, by simp [μ]⟩

/-! ### 3. General Prime-Power Gap Radical Lemma -/

private theorem gap_prime_le_radSubgroup_aux {p i j q_top : ℕ} (hp : p.Prime) (hi1 : 1 ≤ i)
    (hij : i + 2 ≤ j)
    (hclass : ∀ (m : ℕ) [NeZero m] [Nontrivial (Multiplicative (ZMod m))],
      m ≤ p ^ j * q_top →
      ∀ (𝒰 : SupercharacterTheory (Multiplicative (ZMod m))),
        𝒰 ≠ SupercharacterTheory.maximal (Multiplicative (ZMod m)) →
        𝒰.IsAutomorphismOrbit ∨ 𝒰.IsNontrivialDirectProduct ∨ 𝒰.IsNontrivialDeltaProduct) :
    ∀ (q' : ℕ), 0 < q' → q' ≤ q_top → ¬ p ∣ q' →
      ∀ [NeZero (p ^ j * q')]
        (𝒮 : SupercharacterTheory (Multiplicative (ZMod (p ^ j * q')))),
        𝒮.IsSupernormal (zmodSubgroup (p ^ j * q') (p ^ i)) →
        𝒮.IsSupernormal (zmodSubgroup (p ^ j * q') (p ^ j)) →
        𝒮.IsSupernormal (zmodSubgroup (p ^ j * q') q') →
        (∀ k, i < k → k < j → ¬ 𝒮.IsSupernormal (zmodSubgroup (p ^ j * q') (p ^ k))) →
        ∀ K₁ ∈ 𝒮.superclasses,
          ¬ K₁ ⊆ (zmodSubgroup (p ^ j * q') (p ^ i * q') : Set _) →
          zmodSubgroup (p ^ j * q') p ≤ radSubgroup K₁ := by
  intro q'
  induction q' using Nat.strong_induction_on with
  | _ q' ih =>
    intro hq'0 hq'_le hp_not_q' _ 𝒮 hPi hPj hCq hgap K₁ hK₁ hK₁_not
    let m := p ^ j * q'
    let C_m := Multiplicative (ZMod m)
    have hj3 : 3 ≤ j := by omega
    have hpj_ge8 : 8 ≤ p ^ j := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj3
    have hm_gt1 : 1 < m := by dsimp only [m]; nlinarith
    have hCm_card : Nat.card C_m = m := by rw [Nat.card_eq_fintype_card]; simp [C_m, ZMod.card]
    have hnt_m : Nontrivial C_m := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hpi_m : p ^ i ∣ m := dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : i ≤ j)) q'
    have h𝒮_ne_max : 𝒮 ≠ SupercharacterTheory.maximal C_m := fun hmax ↦ by
      have hcard_Pi : Nat.card (zmodSubgroup m (p ^ i)) = p ^ i := card_zmodSubgroup hpi_m
      have hPi_gt1 : 1 < p ^ i := one_lt_pow₀ hp.one_lt (by omega)
      have hPi_lt_m : p ^ i < m := by
        have hlt_pj : p ^ i < p ^ j := Nat.pow_lt_pow_right hp.one_lt (by omega)
        dsimp only [m]; nlinarith
      have hne_bot : zmodSubgroup m (p ^ i) ≠ ⊥ := fun hb ↦ by
        have hc := congrArg (fun H : Subgroup C_m ↦ Nat.card H) hb
        rw [hcard_Pi, Subgroup.card_bot] at hc; omega
      obtain ⟨x, hxPi, hx1⟩ : ∃ x ∈ zmodSubgroup m (p ^ i), x ≠ 1 := by
        by_contra hall1; push Not at hall1
        exact hne_bot (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall1 x hx))
      have hcompl_mem : ({1}ᶜ : Set C_m) ∈ 𝒮.superclasses := by
        rw [hmax, @SupercharacterTheory.maximal_superclasses C_m _ _ hnt_m]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have hsub := SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset.mp hPi
        ({1}ᶜ) hcompl_mem ⟨x, hx1, hxPi⟩
      have htop : zmodSubgroup m (p ^ i) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        by_cases hz1 : z = 1
        · rw [hz1]; exact Subgroup.one_mem _
        · exact hsub hz1
      have hc := congrArg (fun H : Subgroup C_m ↦ Nat.card H) htop
      rw [hcard_Pi, Subgroup.card_top, hCm_card] at hc; omega
    have hm_le_top : m ≤ p ^ j * q_top := Nat.mul_le_mul_left (p ^ j) hq'_le
    rcases @hclass m _ hnt_m hm_le_top 𝒮 h𝒮_ne_max with hAut | hProd | hDelta
    · -- Case 1: `IsAutomorphismOrbit` contradicts `hgap (i + 1)`:
      exact False.elim (hgap (i + 1) (by omega) (by omega)
        (isSupernormal_of_isAutomorphismOrbit hAut _))
    · -- Case 2: `IsNontrivialDirectProduct` restricts to smaller `q₁ < q'`:
      obtain ⟨n₁, n₂, hn₁1, hn₂1, hn12_eq, hcop12, hM₁_sup, hM₂_sup, hfac⟩ :=
        coprime_directProduct_decomp hProd
      have hpj_or : p ^ j ∣ n₁ ∨ p ^ j ∣ n₂ := by
        have hdvd_prod : p ^ j ∣ n₁ * n₂ := hn12_eq.symm ▸ dvd_mul_right (p ^ j) q'
        by_cases hp_n₁ : p ∣ n₁
        · have hp_not_n₂ : ¬ p ∣ n₂ := fun hp_n₂ ↦
            hp.not_dvd_one (hcop12.gcd_eq_one ▸ Nat.dvd_gcd hp_n₁ hp_n₂)
          exact Or.inl (((hp.coprime_iff_not_dvd.mpr hp_not_n₂).pow_left j).dvd_of_dvd_mul_right
            hdvd_prod)
        · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hp_n₁).pow_left j).dvd_of_dvd_mul_left
            hdvd_prod)
      -- Unify the two symmetric cases `p ^ j ∣ n₁` and `p ^ j ∣ n₂`:
      have hsymm : ∀ a₁ a₂ : ℕ, 1 < a₁ → 1 < a₂ → a₁ * a₂ = m → p ^ j ∣ a₁ →
          𝒮.IsSupernormal (zmodSubgroup m a₁) →
          (∃ A ∈ 𝒮.superclasses, ∃ B ∈ 𝒮.superclasses,
            A ⊆ (zmodSubgroup m a₁ : Set C_m) ∧ B ⊆ (zmodSubgroup m a₂ : Set C_m) ∧ K₁ = A * B) →
          zmodSubgroup m p ≤ radSubgroup K₁ := by
        intro a₁ a₂ _ ha₂1 ha12 hpj_a₁ hMa₁ ⟨A, hA, B, _, hA_sub, hB_sub, hKAB⟩
        obtain ⟨q₁, hq₁_eq⟩ := hpj_a₁
        have hq'eq : q₁ * a₂ = q' := by
          have h1 : p ^ j * (q₁ * a₂) = p ^ j * q' := by rw [← mul_assoc, ← hq₁_eq, ha12]
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) h1
        have hq₁0 : 0 < q₁ := Nat.pos_of_mul_pos_right (by omega : 0 < q₁ * a₂)
        have hq₁_lt : q₁ < q' := by nlinarith
        have hq₁_q' : q₁ ∣ q' := ⟨a₂, hq'eq.symm⟩
        have ha₂_q' : a₂ ∣ q' := ⟨q₁, by rw [← hq'eq, mul_comm]⟩
        have hp_not_q₁ : ¬ p ∣ q₁ := fun hd ↦ hp_not_q' (dvd_trans hd hq₁_q')
        have ha₁_m : a₁ ∣ m := ⟨a₂, ha12.symm⟩
        have _ : NeZero a₁ := ⟨(by nlinarith [pow_pos hp.pos j] : 0 < a₁).ne'⟩
        have _ : NeZero (p ^ j * q₁) := ⟨hq₁_eq ▸ NeZero.ne a₁⟩
        subst hq₁_eq
        let e_sub := zmodSubgroupMulEquiv ha₁_m
        let 𝒮₁ := (𝒮.restrict (zmodSubgroup m (p ^ j * q₁)) hMa₁).map e_sub.symm
        have hPi₁ : 𝒮₁.IsSupernormal (zmodSubgroup (p ^ j * q₁) (p ^ i)) :=
          isSupernormal_restrict_of_zmodSubgroup ha₁_m
            (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : i ≤ j)) q₁) hMa₁ hPi
        have hPj₁ : 𝒮₁.IsSupernormal (zmodSubgroup (p ^ j * q₁) (p ^ j)) :=
          isSupernormal_restrict_of_zmodSubgroup ha₁_m (dvd_mul_right (p ^ j) q₁) hMa₁ hPj
        have hCq₁_m : 𝒮.IsSupernormal (zmodSubgroup m q₁) := by
          have hg : Nat.gcd (p ^ j * q₁) q' = q₁ := by
            obtain ⟨t, ht⟩ := hq₁_q'
            have hcop_pjt : (p ^ j).Coprime t :=
              (hp.coprime_iff_not_dvd.mpr fun hd ↦
                hp_not_q' (ht ▸ dvd_mul_of_dvd_right hd q₁)).pow_left j
            rw [ht, mul_comm q₁ t, Nat.gcd_mul_right, hcop_pjt.gcd_eq_one, one_mul]
          rw [← hg, ← zmodSubgroup_inf_eq_gcd]
          exact isSupernormal_inf hMa₁ hCq
        have hCq₁ : 𝒮₁.IsSupernormal (zmodSubgroup (p ^ j * q₁) q₁) :=
          isSupernormal_restrict_of_zmodSubgroup ha₁_m (dvd_mul_left q₁ (p ^ j)) hMa₁ hCq₁_m
        have hgap₁ : ∀ k, i < k → k < j → ¬ 𝒮₁.IsSupernormal (zmodSubgroup (p ^ j * q₁) (p ^ k)) :=
          fun k hik hkj hk_sup ↦ hgap k hik hkj
            (isSupernormal_zmodSubgroup_of_restrict ha₁_m
              (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : k ≤ j)) q₁) hMa₁ hk_sup)
        -- Map `A` into `𝒮₁`:
        let A_pre : Set (zmodSubgroup m (p ^ j * q₁)) := (Subtype.val) ⁻¹' A
        have hA_img : (Subtype.val : zmodSubgroup m (p ^ j * q₁) → C_m) '' A_pre = A :=
          Set.image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hA_sub hx⟩, rfl⟩
        have hA_res : A_pre ∈ (𝒮.restrict (zmodSubgroup m (p ^ j * q₁)) hMa₁).superclasses := by
          rw [SupercharacterTheory.restrict_superclasses, Set.mem_ofPred_eq, hA_img]; exact hA
        let A₁ : Set (Multiplicative (ZMod (p ^ j * q₁))) := e_sub.symm '' A_pre
        have hA₁_mem : A₁ ∈ 𝒮₁.superclasses := by
          rw [SupercharacterTheory.map_superclasses]; exact ⟨A_pre, hA_res, rfl⟩
        have hA₁_not : ¬ A₁ ⊆ (zmodSubgroup (p ^ j * q₁) (p ^ i * q₁) : Set _) := fun hsub₁ ↦ by
          apply hK₁_not
          rw [hKAB]
          rintro _ ⟨a, haA, b, hbB, rfl⟩
          have ha_pre : (⟨a, hA_sub haA⟩ : zmodSubgroup m (p ^ j * q₁)) ∈ A_pre := haA
          have ha_sub₁ : e_sub.symm ⟨a, hA_sub haA⟩ ∈ zmodSubgroup (p ^ j * q₁) (p ^ i * q₁) :=
            hsub₁ ⟨_, ha_pre, rfl⟩
          have ha_piq : a ∈ zmodSubgroup m (p ^ i * q₁) := by
            rw [mem_zmodSubgroup_iff]
            have h1 := (mem_zmodSubgroup_iff _ _ _).mp ha_sub₁
            have h2 := congrArg (fun u ↦ (e_sub u).val) h1
            simpa [map_pow, map_one] using h2
          have ha_piq' : a ∈ zmodSubgroup m (p ^ i * q') := by
            obtain ⟨t, ht⟩ := hq₁_q'
            rw [mem_zmodSubgroup_iff, ht, ← mul_assoc, pow_mul,
              (mem_zmodSubgroup_iff _ _ _).mp ha_piq, one_pow]
          have hb_piq' : b ∈ zmodSubgroup m (p ^ i * q') := by
            obtain ⟨t, ht⟩ := ha₂_q'
            have hb' := (mem_zmodSubgroup_iff _ _ _).mp (hB_sub hbB)
            rw [mem_zmodSubgroup_iff, ht,
              show p ^ i * (a₂ * t) = a₂ * (p ^ i * t) by ring, pow_mul, hb', one_pow]
          exact Subgroup.mul_mem _ ha_piq' hb_piq'
        have hrad₁ := ih q₁ hq₁_lt hq₁0 (le_trans hq₁_lt.le hq'_le) hp_not_q₁ 𝒮₁
          hPi₁ hPj₁ hCq₁ hgap₁ A₁ hA₁_mem hA₁_not
        -- Transport `zmodSubgroup (p ^ j * q₁) p ≤ radSubgroup A₁` back to `A * B = K₁`:
        have hP_le_sub : zmodSubgroup m p ≤ zmodSubgroup m (p ^ j * q₁) := fun h hh ↦ by
          have hp_div : p ∣ p ^ j * q₁ :=
            dvd_mul_of_dvd_left (by simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ j)) q₁
          obtain ⟨t, ht⟩ := hp_div
          rw [mem_zmodSubgroup_iff, ht, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hh, one_pow]
        intro h hhP
        rw [mem_radSubgroup_iff, hKAB]
        rintro _ ⟨a, haA, b, hbB, rfl⟩
        have hh₁ : e_sub.symm ⟨h, hP_le_sub hhP⟩ ∈ zmodSubgroup (p ^ j * q₁) p := by
          rw [mem_zmodSubgroup_iff, ← map_pow]
          have h1 : (⟨h, hP_le_sub hhP⟩ : zmodSubgroup m (p ^ j * q₁)) ^ p = 1 :=
            Subtype.ext ((mem_zmodSubgroup_iff _ _ _).mp hhP)
          rw [h1, map_one]
        have ha₁ : e_sub.symm ⟨a, hA_sub haA⟩ ∈ A₁ := ⟨⟨a, hA_sub haA⟩, haA, rfl⟩
        have hmul₁ := mem_radSubgroup_iff.mp (hrad₁ hh₁) _ ha₁
        rw [← map_mul] at hmul₁
        rcases hmul₁ with ⟨u, huA, hu_eq⟩
        have hu_eq' : u = ⟨a, hA_sub haA⟩ * ⟨h, hP_le_sub hhP⟩ := e_sub.symm.injective hu_eq
        have hah_A : a * h ∈ A := by
          have h1 : (u : C_m) ∈ A := huA
          rwa [hu_eq', Subgroup.coe_mul] at h1
        exact ⟨a * h, hah_A, b, hbB, by rw [mul_right_comm]⟩
      rcases hpj_or with hpj1 | hpj2
      · exact hsymm n₁ n₂ hn₁1 hn₂1 hn12_eq hpj1 hM₁_sup (hfac K₁ hK₁)
      · obtain ⟨A, hA, B, hB, hAs, hBs, hKAB⟩ := hfac K₁ hK₁
        exact hsymm n₂ n₁ hn₂1 hn₁1 (mul_comm n₂ n₁ ▸ hn12_eq) hpj2 hM₂_sup
          ⟨B, hB, A, hA, hBs, hAs, hKAB.trans (mul_comm A B)⟩
    · -- Case 3: `IsNontrivialDeltaProduct` over `(N₀, M₀)`:
      obtain ⟨N₀, M₀, _, hN₀_bot, hM₀_top, hN₀_sup, hM₀_sup, hcoset⟩ :=
        SupercharacterTheory.isNontrivialDeltaProduct_iff_supernormal.mp hDelta
      obtain ⟨hdM_m, hM₀_eq⟩ := eq_zmodSubgroup_card M₀
      obtain ⟨hdN_m, hN₀_eq⟩ := eq_zmodSubgroup_card N₀
      have hcop_pjq : (p ^ j).Coprime q' := (hp.coprime_iff_not_dvd.mpr hp_not_q').pow_left j
      -- Factor `Nat.card M₀ = p ^ m_e * d_M` with `m_e ≤ j` and `d_M ∣ q'`:
      let d_M := Nat.gcd (Nat.card M₀) q'
      obtain ⟨m_e, hm_e_le, hgM_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right _ (p ^ j))
      have hdM_q' : d_M ∣ q' := Nat.gcd_dvd_right _ q'
      have hM_card_fac : Nat.card M₀ = p ^ m_e * d_M := by
        rw [← hgM_eq]
        have h1 : Nat.card M₀ = Nat.gcd (Nat.card M₀) (p ^ j * q') :=
          (Nat.gcd_eq_left hdM_m).symm
        rw [h1]
        exact hcop_pjq.gcd_mul (Nat.card M₀)
      have hPme_sup : 𝒮.IsSupernormal (zmodSubgroup m (p ^ m_e)) := by
        have hg : Nat.gcd (Nat.card M₀) (p ^ j) = p ^ m_e := hgM_eq
        rw [← hg, ← zmodSubgroup_inf_eq_gcd, ← hM₀_eq]
        exact isSupernormal_inf hM₀_sup hPj
      have hme_dich : m_e ≤ i ∨ m_e = j := by
        by_contra hneither
        exact hgap m_e (by omega) (by omega) hPme_sup
      by_cases hK₁_M₀ : K₁ ⊆ (M₀ : Set C_m)
      · -- Subcase 3a: `K₁ ⊆ M₀` forces `m_e = j` and `d_M < q'`:
        rcases hme_dich with hme_le_i | hme_eq_j
        · exfalso; apply hK₁_not
          refine hK₁_M₀.trans ?_
          rw [hM₀_eq, hM_card_fac]
          intro x hx
          have hdvd_iq : p ^ m_e * d_M ∣ p ^ i * q' :=
            Nat.mul_dvd_mul (pow_dvd_pow p hme_le_i) hdM_q'
          obtain ⟨t, ht⟩ := hdvd_iq
          rw [SetLike.mem_coe, mem_zmodSubgroup_iff, ht, pow_mul,
            (mem_zmodSubgroup_iff _ _ _).mp hx, one_pow]
        · rw [hme_eq_j] at hM_card_fac
          have hdM0 : 0 < d_M := Nat.gcd_pos_of_pos_right _ hq'0
          have hdM_lt : d_M < q' := by
            refine lt_of_le_of_ne (Nat.le_of_dvd hq'0 hdM_q') fun hEq ↦ hM₀_top ?_
            apply Subgroup.eq_top_of_card_eq
            rw [hM_card_fac, hEq, hCm_card]
          have hp_not_dM : ¬ p ∣ d_M := fun hd ↦ hp_not_q' (dvd_trans hd hdM_q')
          have _ : NeZero (p ^ j * d_M) := ⟨(mul_pos (pow_pos hp.pos j) hdM0).ne'⟩
          have hpjdM_m : p ^ j * d_M ∣ m := Nat.mul_dvd_mul_left (p ^ j) hdM_q'
          have hM₀_z_sup : 𝒮.IsSupernormal (zmodSubgroup m (p ^ j * d_M)) :=
            hM_card_fac ▸ hM₀_eq ▸ hM₀_sup
          let e_sub := zmodSubgroupMulEquiv hpjdM_m
          let 𝒮_M := (𝒮.restrict (zmodSubgroup m (p ^ j * d_M)) hM₀_z_sup).map e_sub.symm
          have hPi_M : 𝒮_M.IsSupernormal (zmodSubgroup (p ^ j * d_M) (p ^ i)) :=
            isSupernormal_restrict_of_zmodSubgroup hpjdM_m
              (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : i ≤ j)) d_M) hM₀_z_sup hPi
          have hPj_M : 𝒮_M.IsSupernormal (zmodSubgroup (p ^ j * d_M) (p ^ j)) :=
            isSupernormal_restrict_of_zmodSubgroup hpjdM_m (dvd_mul_right (p ^ j) d_M)
              hM₀_z_sup hPj
          have hCdM_m : 𝒮.IsSupernormal (zmodSubgroup m d_M) := by
            have hg : Nat.gcd (Nat.card M₀) q' = d_M := rfl
            rw [← hg, ← zmodSubgroup_inf_eq_gcd, ← hM₀_eq]
            exact isSupernormal_inf hM₀_sup hCq
          have hCdM : 𝒮_M.IsSupernormal (zmodSubgroup (p ^ j * d_M) d_M) :=
            isSupernormal_restrict_of_zmodSubgroup hpjdM_m (dvd_mul_left d_M (p ^ j))
              hM₀_z_sup hCdM_m
          have hgap_M : ∀ k, i < k → k < j → ¬ 𝒮_M.IsSupernormal
              (zmodSubgroup (p ^ j * d_M) (p ^ k)) :=
            fun k hik hkj hk_sup ↦ hgap k hik hkj
              (isSupernormal_zmodSubgroup_of_restrict hpjdM_m
                (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : k ≤ j)) d_M) hM₀_z_sup hk_sup)
          have hK₁_sub : K₁ ⊆ (zmodSubgroup m (p ^ j * d_M) : Set C_m) := by
            rwa [← hM_card_fac, ← hM₀_eq]
          let K_pre : Set (zmodSubgroup m (p ^ j * d_M)) := Subtype.val ⁻¹' K₁
          have hK_img : (Subtype.val : zmodSubgroup m (p ^ j * d_M) → C_m) '' K_pre = K₁ :=
            Set.image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hK₁_sub hx⟩, rfl⟩
          have hK_res :
              K_pre ∈ (𝒮.restrict (zmodSubgroup m (p ^ j * d_M)) hM₀_z_sup).superclasses :=
            by rw [SupercharacterTheory.restrict_superclasses, Set.mem_ofPred_eq, hK_img]; exact hK₁
          let K_M : Set (Multiplicative (ZMod (p ^ j * d_M))) := e_sub.symm '' K_pre
          have hKM_mem : K_M ∈ 𝒮_M.superclasses := by
            rw [SupercharacterTheory.map_superclasses]; exact ⟨K_pre, hK_res, rfl⟩
          have hKM_not : ¬ K_M ⊆ (zmodSubgroup (p ^ j * d_M) (p ^ i * d_M) : Set _) := fun hsub ↦
            hK₁_not fun x hx ↦ by
              have hx_sub : e_sub.symm ⟨x, hK₁_sub hx⟩ ∈
                  zmodSubgroup (p ^ j * d_M) (p ^ i * d_M) := hsub ⟨⟨x, hK₁_sub hx⟩, hx, rfl⟩
              have hx_pidM : x ∈ zmodSubgroup m (p ^ i * d_M) := by
                rw [mem_zmodSubgroup_iff]
                have h1 := congrArg (fun u ↦ (e_sub u).val) ((mem_zmodSubgroup_iff _ _ _).mp hx_sub)
                simpa [map_pow, map_one] using h1
              obtain ⟨t, ht⟩ := hdM_q'
              have hexp_eq : p ^ i * q' = (p ^ i * d_M) * t := by rw [ht, mul_assoc]
              rw [SetLike.mem_coe, mem_zmodSubgroup_iff, hexp_eq, pow_mul,
                (mem_zmodSubgroup_iff _ _ _).mp hx_pidM, one_pow]
          have hrad_M := ih d_M hdM_lt hdM0 (le_trans hdM_lt.le hq'_le) hp_not_dM 𝒮_M
            hPi_M hPj_M hCdM hgap_M K_M hKM_mem hKM_not
          have hP_le : zmodSubgroup m p ≤ zmodSubgroup m (p ^ j * d_M) := fun h hh ↦ by
            obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left
              (by simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ j)) d_M
            rw [mem_zmodSubgroup_iff, ht, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hh, one_pow]
          intro h hhP
          rw [mem_radSubgroup_iff]
          intro x hxK
          have hh_M : e_sub.symm ⟨h, hP_le hhP⟩ ∈ zmodSubgroup (p ^ j * d_M) p := by
            rw [mem_zmodSubgroup_iff, ← map_pow]
            have h1 : (⟨h, hP_le hhP⟩ : zmodSubgroup m (p ^ j * d_M)) ^ p = 1 :=
              Subtype.ext ((mem_zmodSubgroup_iff _ _ _).mp hhP)
            rw [h1, map_one]
          have hx_M : e_sub.symm ⟨x, hK₁_sub hxK⟩ ∈ K_M := ⟨⟨x, hK₁_sub hxK⟩, hxK, rfl⟩
          have hmul := mem_radSubgroup_iff.mp (hrad_M hh_M) _ hx_M
          rw [← map_mul] at hmul
          rcases hmul with ⟨u, huK, hu_eq⟩
          have hu_eq' : u = ⟨x, hK₁_sub hxK⟩ * ⟨h, hP_le hhP⟩ := e_sub.symm.injective hu_eq
          have h1 : (u : C_m) ∈ K₁ := huK
          rwa [hu_eq', Subgroup.coe_mul] at h1
      · -- Subcase 3b: `¬ K₁ ⊆ M₀`, so `N₀ ≤ radSubgroup K₁`:
        have hN₀_rad : N₀ ≤ radSubgroup K₁ := fun n₀ hn₀ ↦
          mem_radSubgroup_iff.mpr fun x hx ↦ hcoset K₁ hK₁ hK₁_M₀ x hx n₀ hn₀
        by_cases hp_N₀ : p ∣ Nat.card N₀
        · have hP_N₀ : zmodSubgroup m p ≤ N₀ := by
            rw [hN₀_eq]
            obtain ⟨t, ht⟩ := hp_N₀
            intro h hh
            rw [mem_zmodSubgroup_iff, ht, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hh, one_pow]
          exact hP_N₀.trans hN₀_rad
        · -- `N₀` has order `d_N` coprime to `p`, so `d_N ∣ q'` and `d_N > 1`:
          set d_N := Nat.card N₀
          have hdN_gt1 : 1 < d_N := by
            have h0 : 0 < d_N := Nat.card_pos
            have hne1 : d_N ≠ 1 := fun h1 ↦ hN₀_bot (Subgroup.card_eq_one.mp h1)
            omega
          have hdN_q' : d_N ∣ q' :=
            (((hp.coprime_iff_not_dvd.mpr hp_N₀).pow_left j).symm).dvd_of_dvd_mul_left hdN_m
          let q'' := q' / d_N
          have hq''_mul : q'' * d_N = q' := Nat.div_mul_cancel hdN_q'
          have hq''0 : 0 < q'' := Nat.div_pos (Nat.le_of_dvd hq'0 hdN_q') (by omega)
          have hq''_lt : q'' < q' := Nat.div_lt_self hq'0 hdN_gt1
          have hp_not_q'' : ¬ p ∣ q'' := fun hd ↦
            hp_not_q' (hq''_mul ▸ dvd_mul_of_dvd_left hd d_N)
          have hm_div : p ^ j * q'' ∣ m := Nat.mul_dvd_mul_left (p ^ j) (Nat.div_dvd_of_dvd hdN_q')
          have hm_quot_eq : m / (p ^ j * q'') = d_N := by
            have h1 : m = (p ^ j * q'') * d_N := by dsimp only [m]; rw [mul_assoc, hq''_mul]
            rw [h1, Nat.mul_div_cancel_left _ (mul_pos (pow_pos hp.pos j) hq''0)]
          have _ : NeZero (p ^ j * q'') := ⟨(mul_pos (pow_pos hp.pos j) hq''0).ne'⟩
          have hdN_sup : 𝒮.IsSupernormal (zmodSubgroup m (m / (p ^ j * q''))) := by
            rw [hm_quot_eq, ← hN₀_eq]; exact hN₀_sup
          let e_q := zmodQuotientMulEquiv hm_div
          let π := QuotientGroup.mk' (zmodSubgroup m (m / (p ^ j * q'')))
          let 𝒬 := (𝒮.deflate (zmodSubgroup m (m / (p ^ j * q''))) hdN_sup).map e_q
          -- Helper identifying `(H_bar.comap π)` via cardinality:
          have hcomap_eq : ∀ d : ℕ, d ∣ p ^ j * q'' →
              ((zmodSubgroup (p ^ j * q'') d).comap e_q.toMonoidHom).comap π =
                zmodSubgroup m (d * d_N) := fun d hd_div ↦ by
            let H_c := ((zmodSubgroup (p ^ j * q'') d).comap e_q.toMonoidHom).comap π
            have hker_le : zmodSubgroup m (m / (p ^ j * q'')) ≤ H_c := fun x hx ↦ by
              change e_q (π x) ∈ zmodSubgroup (p ^ j * q'') d
              have h1 : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
              rw [h1, map_one]; exact Subgroup.one_mem _
            have hmap_Hc : H_c.map π = (zmodSubgroup (p ^ j * q'') d).comap e_q.toMonoidHom :=
              Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _
            have hcard_Hc : Nat.card H_c = d * d_N := by
              let Q_sub := H_c ⧸ (zmodSubgroup m (m / (p ^ j * q''))).subgroupOf H_c
              have heq1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
                ((zmodSubgroup m (m / (p ^ j * q''))).subgroupOf H_c)
              have hcard_ker : Nat.card ((zmodSubgroup m (m / (p ^ j * q''))).subgroupOf H_c) =
                  d_N := by
                rw [card_subgroupOf_of_le hker_le, hm_quot_eq, card_zmodSubgroup hdN_m]
              have hcard_quot : Nat.card Q_sub = d := by
                rw [Nat.card_congr (quotientSubgroupOfMulEquiv _ H_c).toEquiv, hmap_Hc]
                let e_sub_q : ((zmodSubgroup (p ^ j * q'') d).comap e_q.toMonoidHom) ≃*
                    zmodSubgroup (p ^ j * q'') d :=
                  MulEquiv.ofBijective
                    ({ toFun := fun u ↦ ⟨e_q u.val, u.property⟩
                       map_one' := Subtype.ext (map_one e_q)
                       map_mul' := fun u v ↦ Subtype.ext (map_mul e_q u.val v.val) } :
                      ((zmodSubgroup (p ^ j * q'') d).comap e_q.toMonoidHom) →*
                        zmodSubgroup (p ^ j * q'') d)
                    ⟨fun u v h ↦ Subtype.ext (e_q.injective (congrArg Subtype.val h)),
                     fun ⟨y, hy⟩ ↦ ⟨⟨e_q.symm y, by simp [hy]⟩,
                       Subtype.ext (e_q.apply_symm_apply y)⟩⟩
                rw [Nat.card_congr e_sub_q.toEquiv, card_zmodSubgroup hd_div]
              rw [heq1, hcard_quot, hcard_ker]
            exact (eq_zmodSubgroup_card H_c).2.trans (congrArg (zmodSubgroup m) hcard_Hc)
          -- Helper pushing `𝒮.IsSupernormal (zmodSubgroup m (d * d_N))` to `𝒬`:
          have hpush_𝒬 : ∀ d : ℕ, d ∣ p ^ j * q'' →
              𝒮.IsSupernormal (zmodSubgroup m (d * d_N)) →
              𝒬.IsSupernormal (zmodSubgroup (p ^ j * q'') d) := fun d hd_div hsup_d ↦ by
            have hle_ker : zmodSubgroup m (m / (p ^ j * q'')) ≤ zmodSubgroup m (d * d_N) := by
              rw [hm_quot_eq]; intro x hx
              rw [mem_zmodSubgroup_iff, mul_comm, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hx,
                one_pow]
            have h1 := isSupernormal_map_mk'_of_deflate hdN_sup hsup_d hle_ker
            have h2 := (SupercharacterTheory.isSupernormal_map_iff e_q _ _).mpr h1
            have hcoe_eq : (e_q : _ →* _) = e_q.toMonoidHom := MonoidHom.ext fun _ ↦ rfl
            change 𝒬.IsSupernormal (((zmodSubgroup m (d * d_N)).map π).map (e_q : _ →* _)) at h2
            rw [hcoe_eq] at h2
            have heq_sub : ((zmodSubgroup m (d * d_N)).map π).map e_q.toMonoidHom =
                zmodSubgroup (p ^ j * q'') d := by
              rw [← hcomap_eq d hd_div,
                Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _),
                Subgroup.map_comap_eq_self_of_surjective e_q.surjective]
            rwa [heq_sub] at h2
          have hcop_pdN : ∀ k : ℕ, (p ^ k).Coprime d_N :=
            fun k ↦ (hp.coprime_iff_not_dvd.mpr hp_N₀).pow_left k
          have hPi_𝒬 : 𝒬.IsSupernormal (zmodSubgroup (p ^ j * q'') (p ^ i)) := by
            refine hpush_𝒬 (p ^ i) (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : i ≤ j)) q'') ?_
            obtain ⟨_, hsup_eq, _⟩ := inf_and_sup_zmodSubgroup_coprime hpi_m hdN_m (hcop_pdN i)
            rw [← hsup_eq, ← hN₀_eq]
            exact isSupernormal_sup_of_commGroup hPi hN₀_sup
          have hPj_𝒬 : 𝒬.IsSupernormal (zmodSubgroup (p ^ j * q'') (p ^ j)) := by
            refine hpush_𝒬 (p ^ j) (dvd_mul_right (p ^ j) q'') ?_
            obtain ⟨_, hsup_eq, _⟩ :=
              inf_and_sup_zmodSubgroup_coprime (dvd_mul_right (p ^ j) q') hdN_m (hcop_pdN j)
            rw [← hsup_eq, ← hN₀_eq]
            exact isSupernormal_sup_of_commGroup hPj hN₀_sup
          have hCq''_𝒬 : 𝒬.IsSupernormal (zmodSubgroup (p ^ j * q'') q'') :=
            hpush_𝒬 q'' (dvd_mul_left q'' (p ^ j)) (hq''_mul.symm ▸ hCq)
          have hgap_𝒬 : ∀ k, i < k → k < j →
              ¬ 𝒬.IsSupernormal (zmodSubgroup (p ^ j * q'') (p ^ k)) :=
            fun k hik hkj hk_𝒬 ↦ hgap k hik hkj <| by
              have hpre1 : ((𝒮.deflate _ hdN_sup)).IsSupernormal
                  ((zmodSubgroup (p ^ j * q'') (p ^ k)).comap e_q.toMonoidHom) := by
                have h1 := (SupercharacterTheory.isSupernormal_map_iff e_q.symm 𝒬
                  (zmodSubgroup (p ^ j * q'') (p ^ k))).mpr hk_𝒬
                have hcancel : 𝒬.map e_q.symm = 𝒮.deflate _ hdN_sup :=
                  SupercharacterTheory.map_symm_map e_q _
                rw [hcancel] at h1
                have hcoe_symm : (e_q.symm : _ →* _) = e_q.symm.toMonoidHom :=
                  MonoidHom.ext fun _ ↦ rfl
                rw [hcoe_symm] at h1
                have hmap_eq : (zmodSubgroup (p ^ j * q'') (p ^ k)).map e_q.symm.toMonoidHom =
                    (zmodSubgroup (p ^ j * q'') (p ^ k)).comap e_q.toMonoidHom := by
                  ext u; simp only [Subgroup.mem_map, Subgroup.mem_comap]
                  exact ⟨fun ⟨v, hv, hvu⟩ ↦ by rw [← hvu]; simpa using hv,
                    fun hu ↦ ⟨e_q u, hu, e_q.symm_apply_apply u⟩⟩
                rwa [hmap_eq] at h1
              have hpre2 := isSupernormal_comap_mk'_of_deflate hdN_sup hpre1
              rw [hcomap_eq (p ^ k) (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : k ≤ j)) q'')]
                at hpre2
              have hg : Nat.gcd (p ^ k * d_N) (p ^ j) = p ^ k := by
                have h1 : p ^ j = p ^ k * p ^ (j - k) := by
                  rw [← pow_add, show k + (j - k) = j by omega]
                rw [h1, mul_comm (p ^ k) d_N, mul_comm (p ^ k) (p ^ (j - k)), Nat.gcd_mul_right,
                  ((hcop_pdN (j - k)).symm).gcd_eq_one, one_mul]
              rw [← hg, ← zmodSubgroup_inf_eq_gcd]
              exact isSupernormal_inf hpre2 hPj
          let L₁ : Set (Multiplicative (ZMod (p ^ j * q''))) := e_q '' (π '' K₁)
          have hL₁_mem : L₁ ∈ 𝒬.superclasses := by
            rw [SupercharacterTheory.map_superclasses, SupercharacterTheory.deflate_superclasses]
            exact ⟨π '' K₁, ⟨K₁, hK₁, rfl⟩, rfl⟩
          have hL₁_not : ¬ L₁ ⊆ (zmodSubgroup (p ^ j * q'') (p ^ i * q'') : Set _) := fun hsub ↦
            hK₁_not fun x hx ↦ by
              have h1 : e_q (π x) ∈ zmodSubgroup (p ^ j * q'') (p ^ i * q'') :=
                hsub ⟨π x, ⟨x, hx, rfl⟩, rfl⟩
              have h2 : x ∈ ((zmodSubgroup (p ^ j * q'') (p ^ i * q'')).comap
                  e_q.toMonoidHom).comap π := h1
              rw [hcomap_eq (p ^ i * q'') (Nat.mul_dvd_mul_right
                (pow_dvd_pow p (by omega : i ≤ j)) q''), mul_assoc, hq''_mul] at h2
              exact h2
          have hrad_L := ih q'' hq''_lt hq''0 (le_trans hq''_lt.le hq'_le) hp_not_q'' 𝒬
            hPi_𝒬 hPj_𝒬 hCq''_𝒬 hgap_𝒬 L₁ hL₁_mem hL₁_not
          have hN₀_rad' : zmodSubgroup m (m / (p ^ j * q'')) ≤ radSubgroup K₁ := by
            rwa [hm_quot_eq, ← hN₀_eq]
          refine le_radSubgroup_of_deflate hdN_sup hK₁ hN₀_rad' ?_
          intro q_bar hq_bar
          rcases hq_bar with ⟨h, hhP, rfl⟩
          rw [mem_radSubgroup_iff]
          rintro _ ⟨x, hxK, rfl⟩
          have hh_L : e_q (π h) ∈ zmodSubgroup (p ^ j * q'') p := by
            rw [mem_zmodSubgroup_iff, ← map_pow, ← map_pow,
              (mem_zmodSubgroup_iff _ _ _).mp hhP, map_one, map_one]
          have hmul_L := mem_radSubgroup_iff.mp (hrad_L hh_L) (e_q (π x)) ⟨π x, ⟨x, hxK, rfl⟩, rfl⟩
          rw [← map_mul] at hmul_L
          rcases hmul_L with ⟨u, hu_img, hu_eq⟩
          exact e_q.injective hu_eq ▸ hu_img

/-! ### 4. Strong-Induction Proof of ZMod Cyclic Classification and Subgroup Supernormality -/

/-- **ZMod cyclic supercharacter classification** (Leung--Man 1996, 1998; Hendrickson 2012):
every non-maximal supercharacter theory of `Multiplicative (ZMod n)` (`n ≥ 2`) is an
automorphism-orbit theory, a nontrivial direct-product theory, or a nontrivial `Δ`-product. -/
private theorem zmod_cyclic_classification_aux :
    ∀ (n : ℕ) [NeZero n] [Nontrivial (Multiplicative (ZMod n))]
      (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))),
      𝒯 ≠ SupercharacterTheory.maximal (Multiplicative (ZMod n)) →
      𝒯.IsAutomorphismOrbit ∨ 𝒯.IsNontrivialDirectProduct ∨ 𝒯.IsNontrivialDeltaProduct := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro _ _ 𝒯 h𝒯
    let C_n := Multiplicative (ZMod n)
    have hCn_card : Nat.card C_n = n := by rw [Nat.card_eq_fintype_card]; simp [C_n, ZMod.card]
    have hn_gt1 : 1 < n := hCn_card ▸ Finite.one_lt_card
    by_cases hn_pr : n.Prime
    · have hPure : IsPureLayer 𝒯 := isPureLayer_iff.mpr fun H ↦ by
        obtain ⟨hd, _⟩ := eq_zmodSubgroup_card H
        rcases hn_pr.eq_one_or_self_of_dvd _ hd with h1 | hn_eq
        · rw [Subgroup.card_eq_one.mp h1]; exact 𝒯.isSupernormal_bot
        · rw [Subgroup.eq_top_of_card_eq H (hn_eq.trans hCn_card.symm)]
          exact 𝒯.isSupernormal_top
      rcases pureLayer_classification hPure with hAut | hDelta
      · exact Or.inl hAut
      · exact Or.inr (Or.inr hDelta)
    · have hn4 : 4 ≤ n := by
        by_contra hlt4
        rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
        · exact hn_pr Nat.prime_two
        · exact hn_pr Nat.prime_three
      by_cases hprod : 𝒯.IsNontrivialDirectProduct
      · exact Or.inr (Or.inl hprod)
      by_cases hdelta : 𝒯.IsNontrivialDeltaProduct
      · exact Or.inr (Or.inr hdelta)
      -- Prove `IsPureLayer 𝒯` under `(h𝒯, hprod, hdelta)`:
      -- Step 1: Prime-order subgroups are supernormal for any theory satisfying the hypotheses:
      have hprime_sup_gen : ∀ (𝒮 : SupercharacterTheory C_n),
          𝒮 ≠ SupercharacterTheory.maximal C_n →
          ¬ 𝒮.IsNontrivialDirectProduct → ¬ 𝒮.IsNontrivialDeltaProduct →
          ∀ p : ℕ, p.Prime → p ∣ n → 𝒮.IsSupernormal (zmodSubgroup n p) := by
        intro 𝒮 h𝒮_max h𝒮_prod h𝒮_delta
        have hrec_d : ∀ d : ℕ, 0 < d → d ∣ n → 𝒮.IsSupernormal (zmodSubgroup n d) →
            ∀ p : ℕ, p.Prime → p ∣ d → 𝒮.IsSupernormal (zmodSubgroup n p) := by
          intro d
          induction d using Nat.strong_induction_on with
          | _ d ih_d =>
            intro hd0 hd_n hCd_sup p hp hp_d
            -- Choose a minimal nontrivial `𝒮`-supernormal subgroup `M₁ ≤ zmodSubgroup n d`:
            classical
            let Cand := {H : Subgroup C_n | 𝒮.IsSupernormal H ∧ H ≠ ⊥ ∧ H ≤ zmodSubgroup n d}
            have hex_card : ∃ c, ∃ H ∈ Cand, Nat.card H = c := by
              have hd_ne_bot : zmodSubgroup n d ≠ ⊥ := fun hb ↦ by
                have hc := congrArg (fun H : Subgroup C_n ↦ Nat.card H) hb
                rw [card_zmodSubgroup hd_n, Subgroup.card_bot] at hc
                have := Nat.le_of_dvd hd0 hp_d; have := hp.two_le; omega
              exact ⟨Nat.card (zmodSubgroup n d), zmodSubgroup n d,
                ⟨hCd_sup, hd_ne_bot, le_rfl⟩, rfl⟩
            set c_min := Nat.find hex_card
            obtain ⟨M₁, ⟨hM₁_sup, hM₁_bot, hM₁_le⟩, hM₁_card⟩ := Nat.find_spec hex_card
            have hM₁_min : ∀ H : Subgroup C_n, 𝒮.IsSupernormal H → H ≠ ⊥ → H ≤ M₁ → H = M₁ :=
              fun H hHs hHb hHle ↦ by
                have hle_c : c_min ≤ Nat.card H :=
                  Nat.find_min' hex_card ⟨H, ⟨hHs, hHb, hHle.trans hM₁_le⟩, rfl⟩
                have hdvd_c : Nat.card H ∣ Nat.card M₁ := Subgroup.card_dvd_of_le hHle
                have heq_c : Nat.card H = Nat.card M₁ :=
                  le_antisymm (Nat.le_of_dvd Nat.card_pos hdvd_c) (hM₁_card.symm ▸ hle_c)
                obtain ⟨_, h1⟩ := eq_zmodSubgroup_card H
                obtain ⟨_, h2⟩ := eq_zmodSubgroup_card M₁
                exact h1.trans ((congrArg (zmodSubgroup n) heq_c).trans h2.symm)
            have hp₁_pr : (Nat.card M₁).Prime :=
              prime_card_of_minimal_isSupernormal hn4 hn_pr h𝒮_max h𝒮_prod h𝒮_delta hM₁_sup
                hM₁_bot hM₁_min
            set p₁ := Nat.card M₁
            obtain ⟨hp₁_n, hM₁_eq⟩ := eq_zmodSubgroup_card M₁
            have hp₁_sup : 𝒮.IsSupernormal (zmodSubgroup n p₁) := hM₁_eq ▸ hM₁_sup
            by_cases hpp₁ : p = p₁
            · exact hpp₁ ▸ hp₁_sup
            · obtain ⟨a₁, q₁, ha₁1, hq₁0, hp₁_q₁, hn_fac₁⟩ :=
                exists_prime_pow_mul_pure (by omega) hp₁_pr hp₁_n
              have hcop₁ : (p₁ ^ a₁).Coprime q₁ :=
                (hp₁_pr.coprime_iff_not_dvd.mpr hp₁_q₁).pow_left a₁
              have hp_q₁ : p ∣ q₁ :=
                ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hpp₁
                  ((Nat.prime_dvd_prime_iff_eq hp hp₁_pr).mp hd)).pow_right a₁).dvd_of_dvd_mul_left
                  (hn_fac₁ ▸ dvd_trans hp_d hd_n)
              have hq₁_gt1 : 1 < q₁ := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hq₁0 hp_q₁)
              have hCq₁_sup : 𝒮.IsSupernormal (zmodSubgroup n q₁) :=
                isSupernormal_hall_complement_of_prime hp₁_pr ha₁1 hq₁_gt1 hn_fac₁.symm hcop₁
                  h𝒮_delta hp₁_sup
              let d' := Nat.gcd d q₁
              have hd'0 : 0 < d' := Nat.gcd_pos_of_pos_left q₁ hd0
              have hd'_d : d' ∣ d := Nat.gcd_dvd_left d q₁
              have hp₁_d : p₁ ∣ d := by
                have h := Subgroup.card_dvd_of_le hM₁_le
                rwa [card_zmodSubgroup hd_n] at h
              have hd'_lt : d' < d := by
                refine lt_of_le_of_ne (Nat.le_of_dvd hd0 hd'_d) fun hEq ↦ hp₁_q₁ ?_
                have hd'_q₁ : d' ∣ q₁ := Nat.gcd_dvd_right d q₁
                rw [hEq] at hd'_q₁
                exact dvd_trans hp₁_d hd'_q₁
              have hCd'_sup : 𝒮.IsSupernormal (zmodSubgroup n d') := by
                rw [← zmodSubgroup_inf_eq_gcd]
                exact isSupernormal_inf hCd_sup hCq₁_sup
              exact ih_d d' hd'_lt hd'0 (dvd_trans hd'_d hd_n) hCd'_sup p hp
                (Nat.dvd_gcd hp_d hp_q₁)
        have htop_eq : zmodSubgroup n n = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [card_zmodSubgroup (dvd_refl n), hCn_card])
        exact hrec_d n (by omega) (dvd_refl n) (htop_eq.symm ▸ 𝒮.isSupernormal_top)
      have hP_sup := hprime_sup_gen 𝒯 h𝒯 hprod hdelta
      have hdual_max : dualTheory 𝒯 ≠ SupercharacterTheory.maximal C_n := fun heq ↦ h𝒯 <| by
        have h1 := congrArg dualTheory heq
        rwa [dualTheory_dualTheory, dualTheory_maximal] at h1
      have hP_dual_sup := hprime_sup_gen (dualTheory 𝒯) hdual_max
        (mt isNontrivialDirectProduct_dualTheory_iff.mp hprod)
        (mt isNontrivialDeltaProduct_dualTheory_iff.mp hdelta)
      -- Step 2: Every prime-power subgroup `zmodSubgroup n (p ^ k)` (`k ≤ a`) is `𝒯`-supernormal:
      have hppow_sup : ∀ p : ℕ, p.Prime → (hp_n : p ∣ n) →
          ∀ a q : ℕ, 1 ≤ a → 0 < q → ¬ p ∣ q → n = p ^ a * q →
          ∀ k ≤ a, 𝒯.IsSupernormal (zmodSubgroup n (p ^ k)) := by
        intro p hp hp_n a q ha1 hq0 hp_not_q hn_fac
        have hcop_paq : (p ^ a).Coprime q := (hp.coprime_iff_not_dvd.mpr hp_not_q).pow_left a
        have hCq_sup : 𝒯.IsSupernormal (zmodSubgroup n q) := by
          rcases eq_or_ne q 1 with rfl | hq_ne1
          · have hb : zmodSubgroup n 1 = ⊥ :=
              Subgroup.card_eq_one.mp (card_zmodSubgroup (one_dvd n))
            rw [hb]; exact 𝒯.isSupernormal_bot
          · exact isSupernormal_hall_complement_of_prime hp ha1 (by omega) hn_fac.symm hcop_paq
              hdelta (hP_sup p hp hp_n)
        -- Intersect Hall complements to get `𝒯.IsSupernormal (zmodSubgroup n (p ^ a))`:
        have hCpa_sup : 𝒯.IsSupernormal (zmodSubgroup n (p ^ a)) := by
          suffices hrec_s : ∀ s : ℕ, 0 < s → s ∣ q → 𝒯.IsSupernormal (zmodSubgroup n (p ^ a * s)) →
              𝒯.IsSupernormal (zmodSubgroup n (p ^ a)) by
            have htop_eq : zmodSubgroup n n = ⊤ :=
              Subgroup.eq_top_of_card_eq _ (by rw [card_zmodSubgroup (dvd_refl n), hCn_card])
            exact hrec_s q hq0 (dvd_refl q) (hn_fac ▸ htop_eq.symm ▸ 𝒯.isSupernormal_top)
          intro s
          induction s using Nat.strong_induction_on with
          | _ s ih_s =>
            intro hs0 hs_q hpas_sup
            rcases eq_or_ne s 1 with rfl | hs_ne1
            · rwa [mul_one] at hpas_sup
            · let ℓ := s.minFac
              have hℓ : ℓ.Prime := Nat.minFac_prime hs_ne1
              have hℓ_s : ℓ ∣ s := Nat.minFac_dvd s
              have hℓ_n : ℓ ∣ n := hn_fac ▸ dvd_mul_of_dvd_right (dvd_trans hℓ_s hs_q) (p ^ a)
              obtain ⟨b, q_ℓ, hb1, hqℓ0, hℓ_not_qℓ, hn_fac_ℓ⟩ :=
                exists_prime_pow_mul_pure (by omega) hℓ hℓ_n
              have hcop_ℓ : (ℓ ^ b).Coprime q_ℓ :=
                (hℓ.coprime_iff_not_dvd.mpr hℓ_not_qℓ).pow_left b
              have hℓ_ne_p : ℓ ≠ p := fun heq ↦ hp_not_q (heq ▸ dvd_trans hℓ_s hs_q)
              have hpa_qℓ : p ^ a ∣ q_ℓ :=
                (((hp.coprime_iff_not_dvd.mpr fun hd ↦ hℓ_ne_p
                  ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm).pow_left a).pow_right
                  b).dvd_of_dvd_mul_left (hn_fac_ℓ ▸ hn_fac ▸ dvd_mul_right (p ^ a) q)
              have hqℓ_gt1 : 1 < q_ℓ :=
                lt_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega : a ≠ 0))
                  (Nat.le_of_dvd hqℓ0 hpa_qℓ)
              obtain ⟨t_ℓ, ht_ℓ⟩ := hpa_qℓ
              have hCqℓ_sup : 𝒯.IsSupernormal (zmodSubgroup n q_ℓ) :=
                isSupernormal_hall_complement_of_prime hℓ hb1 hqℓ_gt1 hn_fac_ℓ.symm hcop_ℓ hdelta
                  (hP_sup ℓ hℓ hℓ_n)
              let s' := Nat.gcd s t_ℓ
              have hs'0 : 0 < s' :=
                Nat.gcd_pos_of_pos_left t_ℓ hs0
              have hs'_lt : s' < s := by
                refine lt_of_le_of_ne (Nat.le_of_dvd hs0 (Nat.gcd_dvd_left s t_ℓ)) fun hEq ↦
                  hℓ_not_qℓ ?_
                have hs'_t : s' ∣ t_ℓ := Nat.gcd_dvd_right s t_ℓ
                rw [hEq] at hs'_t
                exact ht_ℓ ▸ dvd_mul_of_dvd_right (dvd_trans hℓ_s hs'_t) (p ^ a)
              have hgcd_eq : Nat.gcd (p ^ a * s) q_ℓ = p ^ a * s' := by
                rw [ht_ℓ, Nat.gcd_mul_left]
              have hpas'_sup : 𝒯.IsSupernormal (zmodSubgroup n (p ^ a * s')) := by
                rw [← hgcd_eq, ← zmodSubgroup_inf_eq_gcd]
                exact isSupernormal_inf hpas_sup hCqℓ_sup
              exact ih_s s' hs'_lt hs'0 (dvd_trans (Nat.gcd_dvd_left s t_ℓ) hs_q) hpas'_sup
        -- Dual prime subgroup gives `𝒯.IsSupernormal (zmodSubgroup n (p ^ (a - 1)))`:
        have hCnp_sup : 𝒯.IsSupernormal (zmodSubgroup n (n / p)) := by
          rw [← zmodAnnihilator_zmodSubgroup hp_n, ← isSupernormal_dualTheory_iff]
          exact hP_dual_sup p hp hp_n
        have hCpa1_sup : 𝒯.IsSupernormal (zmodSubgroup n (p ^ (a - 1))) := by
          have hnp_eq : n / p = p ^ (a - 1) * q := by
            have hpa_split : p ^ a = p * p ^ (a - 1) := by
              conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
            rw [hn_fac, hpa_split, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
          have hgcd_pa1 : Nat.gcd (p ^ a) (n / p) = p ^ (a - 1) := by
            have hpa_split : p ^ a = p ^ (a - 1) * p := by
              conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
            have hcop_pq : p.Coprime q := (hp.coprime_iff_not_dvd.mpr hp_not_q)
            rw [hnp_eq, hpa_split, Nat.gcd_mul_left, hcop_pq.gcd_eq_one, mul_one]
          rw [← hgcd_pa1, ← zmodSubgroup_inf_eq_gcd]
          exact isSupernormal_inf hCpa_sup hCnp_sup
        have h0_sup : 𝒯.IsSupernormal (zmodSubgroup n (p ^ 0)) := by
          have hb : zmodSubgroup n 1 = ⊥ :=
            Subgroup.card_eq_one.mp (card_zmodSubgroup (one_dvd n))
          simpa only [pow_zero, hb] using 𝒯.isSupernormal_bot
        -- Eliminate any interior gap `1 ≤ i < k₀ < j ≤ a - 1`:
        by_contra hnot_all
        push Not at hnot_all
        obtain ⟨k₀, hk₀_le, hk₀_not⟩ := hnot_all
        have hk₀_ne0 : k₀ ≠ 0 := fun h ↦ hk₀_not (h ▸ h0_sup)
        have hk₀_ne1 : k₀ ≠ 1 := fun h ↦ hk₀_not (by rw [h, pow_one]; exact hP_sup p hp hp_n)
        have hk₀_nea1 : k₀ ≠ a - 1 := fun h ↦ hk₀_not (h ▸ hCpa1_sup)
        have hk₀_nea : k₀ ≠ a := fun h ↦ hk₀_not (h ▸ hCpa_sup)
        have ha4 : 4 ≤ a := by omega
        -- Largest supernormal index `i < k₀` and smallest supernormal index `j > k₀` (`j ≤ a - 1`):
        classical
        let S_lo := (Finset.range k₀).filter fun k ↦ 𝒯.IsSupernormal (zmodSubgroup n (p ^ k))
        have h1_lo : 1 ∈ S_lo := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by rw [pow_one]; exact hP_sup p hp hp_n⟩
        let i := S_lo.max' ⟨1, h1_lo⟩
        have hi_mem : i ∈ S_lo := S_lo.max'_mem ⟨1, h1_lo⟩
        have hi_sup : 𝒯.IsSupernormal (zmodSubgroup n (p ^ i)) := (Finset.mem_filter.mp hi_mem).2
        have hi_lt : i < k₀ := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
        have hi1 : 1 ≤ i := Finset.le_max' S_lo 1 h1_lo
        have hex_hi : ∃ j, k₀ < j ∧ j ≤ a - 1 ∧ 𝒯.IsSupernormal (zmodSubgroup n (p ^ j)) :=
          ⟨a - 1, by omega, le_rfl, hCpa1_sup⟩
        set j := Nat.find hex_hi
        obtain ⟨hk₀_lt_j, hj_le_a1, hj_sup⟩ := Nat.find_spec hex_hi
        have hgap : ∀ k, i < k → k < j → ¬ 𝒯.IsSupernormal (zmodSubgroup n (p ^ k)) :=
          fun k hik hkj hk_sup ↦ by
            rcases lt_trichotomy k k₀ with hlt | rfl | hgt
            · have hle := Finset.le_max' S_lo k
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hk_sup⟩)
              omega
            · exact hk₀_not hk_sup
            · have hge := Nat.find_min' hex_hi (m := k) ⟨hgt, by omega, hk_sup⟩
              omega
        have hij : i + 2 ≤ j := by omega
        have hj_lt_a : j < a := by omega
        have hpjq_lt_n : p ^ j * q < n := by
          rw [hn_fac]
          exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt hj_lt_a) hq0
        have hpjq_n : p ^ j * q ∣ n :=
          hn_fac ▸ Nat.mul_dvd_mul_right (pow_dvd_pow p hj_lt_a.le) q
        have _ : NeZero (p ^ j * q) := ⟨(mul_pos (pow_pos hp.pos j) hq0).ne'⟩
        have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
        have _ : NeZero q := ⟨hq0.ne'⟩
        have hCpjq_sup : 𝒯.IsSupernormal (zmodSubgroup n (p ^ j * q)) := by
          obtain ⟨_, hsup_eq, _⟩ := inf_and_sup_zmodSubgroup_coprime
            (hn_fac ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hj_lt_a.le) q)
            (hn_fac ▸ dvd_mul_left q (p ^ a))
            ((hp.coprime_iff_not_dvd.mpr hp_not_q).pow_left j)
          rw [← hsup_eq]
          exact isSupernormal_sup_of_commGroup hj_sup hCq_sup
        -- Apply `gap_prime_le_radSubgroup_aux` on `zmodSubgroup n (p ^ j * q)`:
        let e_pjq := zmodSubgroupMulEquiv hpjq_n
        let 𝒮_pjq := (𝒯.restrict (zmodSubgroup n (p ^ j * q)) hCpjq_sup).map e_pjq.symm
        have hrad_on_pjq : ∀ K₁ ∈ 𝒯.superclasses,
            K₁ ⊆ (zmodSubgroup n (p ^ j * q) : Set C_n) →
            ¬ K₁ ⊆ (zmodSubgroup n (p ^ i * q) : Set C_n) →
            zmodSubgroup n p ≤ radSubgroup K₁ := by
          intro K₁ hK₁ hK₁_sub hK₁_not
          have hclass_le : ∀ (m : ℕ) [NeZero m] [Nontrivial (Multiplicative (ZMod m))],
              m ≤ p ^ j * q →
              ∀ (𝒰 : SupercharacterTheory (Multiplicative (ZMod m))),
                𝒰 ≠ SupercharacterTheory.maximal _ →
                𝒰.IsAutomorphismOrbit ∨ 𝒰.IsNontrivialDirectProduct ∨
                  𝒰.IsNontrivialDeltaProduct :=
            fun m _ _ hm_le 𝒰 h𝒰 ↦ ih m (lt_of_le_of_lt hm_le hpjq_lt_n) 𝒰 h𝒰
          have hPi_s := isSupernormal_restrict_of_zmodSubgroup hpjq_n
            (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : i ≤ j)) q) hCpjq_sup hi_sup
          have hPj_s := isSupernormal_restrict_of_zmodSubgroup hpjq_n
            (dvd_mul_right (p ^ j) q) hCpjq_sup hj_sup
          have hCq_s := isSupernormal_restrict_of_zmodSubgroup hpjq_n
            (dvd_mul_left q (p ^ j)) hCpjq_sup hCq_sup
          have hgap_s : ∀ k, i < k → k < j →
              ¬ 𝒮_pjq.IsSupernormal (zmodSubgroup (p ^ j * q) (p ^ k)) :=
            fun k hik hkj hk_s ↦ hgap k hik hkj
              (isSupernormal_zmodSubgroup_of_restrict hpjq_n
                (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : k ≤ j)) q) hCpjq_sup hk_s)
          let K_pre : Set (zmodSubgroup n (p ^ j * q)) := Subtype.val ⁻¹' K₁
          have hK_img : (Subtype.val : zmodSubgroup n (p ^ j * q) → C_n) '' K_pre = K₁ :=
            Set.image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hK₁_sub hx⟩, rfl⟩
          have hK_res : K_pre ∈
              (𝒯.restrict (zmodSubgroup n (p ^ j * q)) hCpjq_sup).superclasses := by
            rw [SupercharacterTheory.restrict_superclasses, Set.mem_ofPred_eq, hK_img]; exact hK₁
          let K_s : Set (Multiplicative (ZMod (p ^ j * q))) := e_pjq.symm '' K_pre
          have hKs_mem : K_s ∈ 𝒮_pjq.superclasses := by
            rw [SupercharacterTheory.map_superclasses]; exact ⟨K_pre, hK_res, rfl⟩
          have hKs_not : ¬ K_s ⊆ (zmodSubgroup (p ^ j * q) (p ^ i * q) : Set _) := fun hsub ↦
            hK₁_not fun x hx ↦ by
              have hx_s : e_pjq.symm ⟨x, hK₁_sub hx⟩ ∈ zmodSubgroup (p ^ j * q) (p ^ i * q) :=
                hsub ⟨⟨x, hK₁_sub hx⟩, hx, rfl⟩
              rw [SetLike.mem_coe, mem_zmodSubgroup_iff]
              have h1 := congrArg (fun u ↦ (e_pjq u).val) ((mem_zmodSubgroup_iff _ _ _).mp hx_s)
              simpa [map_pow, map_one] using h1
          have hrad_s := gap_prime_le_radSubgroup_aux hp hi1 hij hclass_le q hq0 le_rfl
            hp_not_q 𝒮_pjq hPi_s hPj_s hCq_s hgap_s K_s hKs_mem hKs_not
          have hP_le : zmodSubgroup n p ≤ zmodSubgroup n (p ^ j * q) := fun h hh ↦ by
            obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left
              (by simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ j)) q
            rw [mem_zmodSubgroup_iff, ht, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hh, one_pow]
          intro h hhP
          rw [mem_radSubgroup_iff]
          intro x hxK
          have hh_s : e_pjq.symm ⟨h, hP_le hhP⟩ ∈ zmodSubgroup (p ^ j * q) p := by
            rw [mem_zmodSubgroup_iff, ← map_pow]
            have h1 : (⟨h, hP_le hhP⟩ : zmodSubgroup n (p ^ j * q)) ^ p = 1 :=
              Subtype.ext ((mem_zmodSubgroup_iff _ _ _).mp hhP)
            rw [h1, map_one]
          have hmul := mem_radSubgroup_iff.mp (hrad_s hh_s) _ ⟨⟨x, hK₁_sub hxK⟩, hxK, rfl⟩
          rw [← map_mul] at hmul
          rcases hmul with ⟨u, huK, hu_eq⟩
          have hu_eq' : u = ⟨x, hK₁_sub hxK⟩ * ⟨h, hP_le hhP⟩ := e_pjq.symm.injective hu_eq
          have h1 : (u : C_n) ∈ K₁ := huK
          rwa [hu_eq', Subgroup.coe_mul] at h1
        -- Test `(zmodSubgroup n p, zmodSubgroup n (p ^ j * q))` on `C_n` (`n = p ^ a * q`):
        subst hn_fac
        have hCpjq_top : zmodSubgroup (p ^ a * q) (p ^ j * q) ≠ ⊤ := fun ht ↦ by
          have hc := congrArg (fun H : Subgroup (Multiplicative (ZMod (p ^ a * q))) ↦ Nat.card H) ht
          rw [card_zmodSubgroup hpjq_n, Subgroup.card_top, hCn_card] at hc
          omega
        have hP_bot : zmodSubgroup (p ^ a * q) p ≠ ⊥ := fun hb ↦ hp.ne_one <| by
          have hc := congrArg (fun H : Subgroup (Multiplicative (ZMod (p ^ a * q))) ↦ Nat.card H) hb
          rwa [card_zmodSubgroup hp_n, Subgroup.card_bot] at hc
        have hP_Cpjq : zmodSubgroup (p ^ a * q) p ≤ zmodSubgroup (p ^ a * q) (p ^ j * q) :=
          fun h hh ↦ by
            obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left
              (by simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ j)) q
            rw [mem_zmodSubgroup_iff, ht, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hh, one_pow]
        have hex_viol : ∃ K ∈ 𝒯.superclasses,
            ¬ K ⊆ (zmodSubgroup (p ^ a * q) (p ^ j * q) : Set _) ∧
            ¬ zmodSubgroup (p ^ a * q) p ≤ radSubgroup K := by
          by_contra hall_rad; push Not at hall_rad
          exact hdelta (isNontrivialDeltaProduct_of_forall_le_radSubgroup hCpjq_sup hCpjq_top
            hP_Cpjq hP_bot hall_rad)
        have hmem_pkq_iff : ∀ (k : ℕ), k ≤ a → ∀ (z : Multiplicative (ZMod (p ^ a * q))),
            z ∈ zmodSubgroup (p ^ a * q) (p ^ k * q) ↔ pPartExp hp hcop_paq z ≤ k :=
          fun k hk z ↦ by
            rw [mem_zmodSubgroup_mul_iff_prod hcop_paq (pow_dvd_pow p hk) (dvd_refl q),
              pPartExp_le_iff, mem_zmodSubgroup_iff]
            refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩
            rw [mem_zmodSubgroup_iff]
            have hc : Nat.card (Multiplicative (ZMod q)) = q := by
              rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
            have hz_pow : (zmodProdMulEquiv hcop_paq z).2 ^
                Nat.card (Multiplicative (ZMod q)) = 1 := pow_card_eq_one'
            rwa [hc] at hz_pow
        let Bad : ℕ → Prop := fun c ↦
          ∃ K ∈ 𝒯.superclasses, ¬ K ⊆ (zmodSubgroup (p ^ a * q) (p ^ j * q) : Set _) ∧
            ¬ zmodSubgroup (p ^ a * q) p ≤ radSubgroup K ∧
            ∃ x ∈ K, pPartExp hp hcop_paq x = c
        have hex_bad : ∃ c, Bad c := by
          obtain ⟨K₀, hK₀, hK₀_not, hK₀_rad⟩ := hex_viol
          obtain ⟨x₀, hx₀⟩ := 𝒯.nonempty_of_mem_superclasses hK₀
          exact ⟨pPartExp hp hcop_paq x₀, K₀, hK₀, hK₀_not, hK₀_rad, x₀, hx₀, rfl⟩
        set k' := Nat.find hex_bad
        obtain ⟨K, hK, hK_not, hK_not_rad, x₀, hx₀K, hx₀_exp⟩ := Nat.find_spec hex_bad
        have hx₀_exp' : pPartExp hp hcop_paq x₀ = k' := hx₀_exp
        have hK_disj : Disjoint K (zmodSubgroup (p ^ a * q) (p ^ j * q) : Set _) :=
          (SupercharacterTheory.subset_or_disjoint_of_isSupernormal hCpjq_sup hK).resolve_left
            hK_not
        have hj_lt_k' : j < k' := by
          have hx₀_out : ¬ pPartExp hp hcop_paq x₀ ≤ j := fun hle ↦
            Set.disjoint_left.mp hK_disj hx₀K ((hmem_pkq_iff j hj_lt_a.le x₀).mpr hle)
          omega
        have hk'_ge4 : 4 ≤ k' := by omega
        have hca : k' ≤ a := hx₀_exp' ▸ pPartExp_le hp hcop_paq x₀
        have hP_sup' : 𝒯.IsSupernormal (zmodSubgroup (p ^ a * q) p) := hP_sup p hp hp_n
        have hP_card : Nat.card (zmodSubgroup (p ^ a * q) p) = p := card_zmodSubgroup hp_n
        have hroot : ∀ h ∈ zmodSubgroup (p ^ a * q) p, ∃ z ∈ K, z ^ p = x₀ ^ p * h := by
          let P₀ := zmodSubgroup (p ^ a * q) p
          have hm_pos : 0 < Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P₀ : Set _)) :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀K, 1, P₀.one_mem, mul_one x₀⟩
          have hP₀_ncard : (P₀ : Set (Multiplicative (ZMod (p ^ a * q)))).ncard = p :=
            (Nat.card_coe_set_eq (P₀ : Set (Multiplicative (ZMod (p ^ a * q))))).symm.trans hP_card
          have hm_le : Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P₀ : Set _)) ≤ p :=
            (Set.ncard_le_ncard Set.inter_subset_right).trans_eq
              ((Set.ncard_image_of_injective _ (mul_right_injective x₀)).trans hP₀_ncard)
          have hm_ne : Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P₀ : Set _)) ≠ p := fun hp_eq ↦
            hK_not_rad ((le_radSubgroup_iff_exists_ncard_inter_coset_eq hP_sup' hK).mpr
              ⟨x₀, hx₀K, hp_eq.trans hP_card.symm⟩)
          have hy₀_F : x₀ ^ p ∈ pPowFlat p K :=
            (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
              (fun y ↦ (mem_zmodSubgroup_iff _ p y).symm) K x₀).mpr
              ⟨hm_pos, lt_of_le_of_ne hm_le hm_ne⟩
          let K₁ := zmodSuperclassOf 𝒯 (x₀ ^ p)
          have hK₁_mem : K₁ ∈ 𝒯.superclasses := zmodSuperclassOf_mem 𝒯 (x₀ ^ p)
          have hy₀_K₁ : x₀ ^ p ∈ K₁ := self_mem_zmodSuperclassOf 𝒯 (x₀ ^ p)
          have hK₁_F : K₁ ⊆ pPowFlat p K :=
            (isSuperclassUnion_pPowFlat hp
              (isSuperclassUnion_of_mem_superclasses hK)).subset_of_inter_nonempty hK₁_mem
              ⟨x₀ ^ p, hy₀_K₁, hy₀_F⟩
          have hP_rad_K₁ : P₀ ≤ radSubgroup K₁ := by
            by_cases hK₁_sub : K₁ ⊆ (zmodSubgroup (p ^ a * q) (p ^ j * q) : Set _)
            · refine hrad_on_pjq K₁ hK₁_mem hK₁_sub fun hsub_i ↦ ?_
              have hle_i : pPartExp hp hcop_paq (x₀ ^ p) ≤ i :=
                (hmem_pkq_iff i (by omega) (x₀ ^ p)).mp (hsub_i hy₀_K₁)
              rw [pPartExp_pow_prime, hx₀_exp'] at hle_i; omega
            · by_contra hnot1
              have hge := Nat.find_min' hex_bad
                ⟨K₁, hK₁_mem, hK₁_sub, hnot1, x₀ ^ p, hy₀_K₁, rfl⟩
              rw [pPartExp_pow_prime, hx₀_exp'] at hge; omega
          intro h hhP
          obtain ⟨z, hzK, hzp⟩ :=
            pPowFlat_subset_pow p K (hK₁_F (mem_radSubgroup_iff.mp (hP_rad_K₁ hhP) _ hy₀_K₁))
          exact ⟨z, hzK, hzp⟩
        exact false_of_pPowFlat_rad_of_three_le_or_four_le hp (by omega) hca (Or.inr hk'_ge4)
          hcop_paq hP_sup' hK hK_not_rad hx₀K hx₀_exp' hroot
      -- Step 3: Deduce `IsPureLayer 𝒯` by taking joins across prime powers:
      have hall_div_sup : ∀ d : ℕ, 0 < d → d ∣ n → 𝒯.IsSupernormal (zmodSubgroup n d) := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih_d =>
          intro hd0 hd_n
          rcases eq_or_ne d 1 with rfl | hd_ne1
          · have hb : zmodSubgroup n 1 = ⊥ :=
              Subgroup.card_eq_one.mp (card_zmodSubgroup (one_dvd n))
            rw [hb]; exact 𝒯.isSupernormal_bot
          · let p := d.minFac
            have hp : p.Prime := Nat.minFac_prime hd_ne1
            have hp_d : p ∣ d := Nat.minFac_dvd d
            have hp_n : p ∣ n := dvd_trans hp_d hd_n
            obtain ⟨k, d', hk1, hd'0, hp_not_d', hd_fac⟩ :=
              exists_prime_pow_mul_pure hd0 hp hp_d
            obtain ⟨a, q, ha1, hq0, hp_not_q, hn_fac⟩ :=
              exists_prime_pow_mul_pure (by omega) hp hp_n
            have hk_le_a : k ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
              (((hp.coprime_iff_not_dvd.mpr hp_not_q).pow_left k).dvd_of_dvd_mul_right
                (hn_fac ▸ dvd_trans ⟨d', hd_fac⟩ hd_n))
            have hpk_sup : 𝒯.IsSupernormal (zmodSubgroup n (p ^ k)) :=
              hppow_sup p hp hp_n a q ha1 hq0 hp_not_q hn_fac k hk_le_a
            have hd'_lt : d' < d := by
              have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
              rw [hd_fac]; nlinarith
            have hd'_n : d' ∣ n := dvd_trans ⟨p ^ k, by rw [hd_fac, mul_comm]⟩ hd_n
            have hd'_sup : 𝒯.IsSupernormal (zmodSubgroup n d') := ih_d d' hd'_lt hd'0 hd'_n
            obtain ⟨_, hsup_eq, _⟩ := inf_and_sup_zmodSubgroup_coprime
              (dvd_trans ⟨d', hd_fac⟩ hd_n) hd'_n
              ((hp.coprime_iff_not_dvd.mpr hp_not_d').pow_left k)
            rw [hd_fac, ← hsup_eq]
            exact isSupernormal_sup_of_commGroup hpk_sup hd'_sup
      have hPure : IsPureLayer 𝒯 := isPureLayer_iff.mpr fun H ↦ by
        obtain ⟨hd, hH_eq⟩ := eq_zmodSubgroup_card H
        rw [hH_eq]
        exact hall_div_sup (Nat.card H) Nat.card_pos hd
      rcases pureLayer_classification hPure with hAut | hDelta
      · exact Or.inl hAut
      · exact Or.inr (Or.inr hDelta)

/-- **ZMod cyclic supercharacter classification** (Leung--Man 1996, 1998; Hendrickson 2012):
every non-maximal supercharacter theory of `Multiplicative (ZMod n)` (`n ≥ 2`) is an
automorphism-orbit theory, a nontrivial direct-product theory, or a nontrivial `Δ`-product. -/
theorem zmod_cyclic_classification (n : ℕ) [NeZero n] [Nontrivial (Multiplicative (ZMod n))]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n)))
    (h𝒯 : 𝒯 ≠ SupercharacterTheory.maximal (Multiplicative (ZMod n))) :
    𝒯.IsAutomorphismOrbit ∨ 𝒯.IsNontrivialDirectProduct ∨ 𝒯.IsNontrivialDeltaProduct :=
  zmod_cyclic_classification_aux n 𝒯 h𝒯

/-- If `𝒯 ≠ maximal C_n` is neither a nontrivial direct-product theory nor a nontrivial
`Δ`-product, then `𝒯` is pure-layer (every subgroup of `C_n` is `𝒯`-supernormal). -/
theorem all_subgroups_isSupernormal (n : ℕ) [NeZero n] [Nontrivial (Multiplicative (ZMod n))]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (h𝒯 : 𝒯 ≠ SupercharacterTheory.maximal (Multiplicative (ZMod n)))
    (hnot_prod : ¬ 𝒯.IsNontrivialDirectProduct)
    (hnot_delta : ¬ 𝒯.IsNontrivialDeltaProduct) :
    IsPureLayer 𝒯 := by
  rcases zmod_cyclic_classification n 𝒯 h𝒯 with hAut | hProd | hDelta
  · exact isPureLayer_iff.mpr (isSupernormal_of_isAutomorphismOrbit hAut)
  · exact False.elim (hnot_prod hProd)
  · exact False.elim (hnot_delta hDelta)

end PaperLib.RepresentationTheory.Rep.Supercharacter
