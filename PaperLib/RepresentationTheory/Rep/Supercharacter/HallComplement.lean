module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.MinimalSupernormal

/-!
# Universal Hall-Complement Delta Criterion Including Dyadic Level Three

This module proves the universal Hall-complement `Δ`-product criterion
(`isNontrivialDeltaProduct_hall_complement_of_prime` and its contrapositive
`isSupernormal_hall_complement_of_prime`) for `C_n = Multiplicative (ZMod n)` (`n = p ^ a * q`,
`p` prime, `1 ≤ a`, `1 < q`, `gcd(p ^ a, q) = 1`), together with the reusable degree-two kernel
obstruction `false_of_pPowFlat_rad_of_three_le_or_four_le`
.
-/

public section

open scoped Pointwise
open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

/-! ### 1. Reusable Degree-Two Kernel Obstruction and Klein Four-Orbit Divisibility -/

/-- If `3 ≤ c ≤ a`, `3 ≤ p ∨ 4 ≤ c`, `x₀ ∈ K` has `pPartExp = c`, and
`x₀ ^ p * P_p ⊆ {z ^ p | z ∈ K}`, then `¬ P_p ≤ radSubgroup K` is impossible. -/
theorem false_of_pPowFlat_rad_of_three_le_or_four_le {p a R c : ℕ}
    [NeZero (p ^ a * R)]
    (hp : p.Prime) (hc3 : 3 ≤ c) (hca : c ≤ a) (hpc : 3 ≤ p ∨ 4 ≤ c)
    (hcop : (p ^ a).Coprime R)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod (p ^ a * R)))}
    (hP_sup : 𝒯.IsSupernormal (zmodSubgroup (p ^ a * R) p))
    {K : Set (Multiplicative (ZMod (p ^ a * R)))} (hK : K ∈ 𝒯.superclasses)
    (hP_not_rad : ¬ zmodSubgroup (p ^ a * R) p ≤ radSubgroup K)
    {x₀ : Multiplicative (ZMod (p ^ a * R))} (hx₀K : x₀ ∈ K)
    (hx₀_exp : pPartExp hp hcop x₀ = c)
    (hroot : ∀ h ∈ zmodSubgroup (p ^ a * R) p, ∃ z ∈ K, z ^ p = x₀ ^ p * h) :
    False := by
  have _ : NeZero R := ⟨fun h ↦ NeZero.ne (p ^ a * R) (by simp [h])⟩
  let n := p ^ a * R
  let C_n := Multiplicative (ZMod n)
  let P := zmodSubgroup n p
  have hp_pa : p ∣ p ^ a := by simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ a)
  have hp_n : p ∣ n := dvd_mul_of_dvd_left hp_pa R
  have hc2 : 2 ≤ c := by omega
  let v₀ := crtLeftUnit hcop (primePowShiftUnit (a := a) hp hc2)
  have hdich := crtShiftUnit_superclass_dichotomy hp hc2 hca hcop hK
  have hv₀_not : v₀ ∉ zmodSetStab K := fun hv₀_in ↦ hP_not_rad <| by
    have hsub : (fun h ↦ x₀ * h) '' (P : Set C_n) ⊆ K := hdich.1 hv₀_in x₀ hx₀K hx₀_exp
    refine (le_radSubgroup_iff_exists_ncard_inter_coset_eq hP_sup hK).mpr ⟨x₀, hx₀K, ?_⟩
    rw [Set.inter_eq_right.mpr hsub]
    exact (Set.ncard_image_of_injective _ (mul_right_injective x₀)).trans
      (Nat.card_coe_set_eq (P : Set C_n)).symm
  have hv₀p_stab : v₀ ^ p ∈ zmodSetStab K := by
    rw [← crtLeftUnit_pow]
    exact crtLeftUnit_mem_zmodSetStab_of_exists_le hp hcop hca hK hx₀K hx₀_exp.le
      (primePowShiftUnit_pow_prime_proj hp hc2 hca)
  let g_p := zmodLayerGen n p
  have hgp_ord : orderOf g_p = p := mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hp_n)
  have hgp_P : g_p ∈ P :=
    (mem_zmodSubgroup_iff n p g_p).mpr (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hgp_ord))
  have hgp_ne1 : g_p ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hgp_ord; exact hp.ne_one hgp_ord.symm
  obtain ⟨z₁, hz₁K, hz₁p⟩ := hroot g_p hgp_P
  have hz₁_p2 : z₁ ∈ (fun h ↦ x₀ * h) '' (zmodSubgroup n (p ^ 2) : Set C_n) := by
    refine ⟨x₀⁻¹ * z₁, ?_, by group⟩
    rw [SetLike.mem_coe, mem_zmodSubgroup_iff, sq, pow_mul, mul_pow, inv_pow, hz₁p,
      inv_mul_cancel_left]
    exact (mem_zmodSubgroup_iff n p g_p).mp hgp_P
  have hz₁_not_p : z₁ ∉ (fun h ↦ x₀ * h) '' (P : Set C_n) := by
    rintro ⟨h, hhP, heq⟩
    dsimp only at heq
    have hpow : z₁ ^ p = x₀ ^ p := by
      rw [← heq, mul_pow, (mem_zmodSubgroup_iff n p h).mp hhP, mul_one]
    exact hgp_ne1 (mul_left_cancel (hz₁p.symm.trans (hpow.trans (mul_one _).symm)))
  obtain ⟨s, u₂, hps_not, hu₂_act, hu₂_pow_proj⟩ :=
    exists_crtKerTwo_unit_of_coset hp hc3 hca hpc hcop hx₀_exp hz₁_p2 hz₁_not_p
  have hu₂_stab : crtLeftUnit hcop u₂ ∈ zmodSetStab K := by
    rw [mem_zmodSetStab_iff]
    exact Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
      (image_zmodMulAutHom_mem_superclasses hK _) ⟨x₀, hx₀K, hu₂_act⟩ hK hz₁K
  have hu₂p_stab : crtLeftUnit hcop (u₂ ^ p) ∈ zmodSetStab K := by
    rw [crtLeftUnit_pow]; exact (zmodSetStab K).pow_mem hu₂_stab p
  have hquot_proj : ZMod.unitsMap (pow_dvd_pow p hca)
      ((u₂ ^ p)⁻¹ * primePowShiftUnit (a := a) hp hc2 ^ s) = 1 := by
    rw [map_mul, map_inv, hu₂_pow_proj, inv_mul_cancel]
  have hquot_stab : crtLeftUnit hcop
      ((u₂ ^ p)⁻¹ * primePowShiftUnit (a := a) hp hc2 ^ s) ∈ zmodSetStab K :=
    crtLeftUnit_mem_zmodSetStab_of_exists_le hp hcop hca hK hx₀K hx₀_exp.le hquot_proj
  have hv₀s_stab : v₀ ^ s ∈ zmodSetStab K := by
    dsimp only [v₀]
    rw [← crtLeftUnit_pow]
    have hmul := (zmodSetStab K).mul_mem hu₂p_stab hquot_stab
    rwa [← crtLeftUnit_mul, mul_inv_cancel_left] at hmul
  have hcop_sp : s.Coprime p := (hp.coprime_iff_not_dvd.mpr hps_not).symm
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let t_u : (ZMod p)ˣ := (ZMod.unitOfCoprime s hcop_sp)⁻¹
  have hmod1 : (s * (t_u : ZMod p).val) % p = 1 := by
    have hm : (s : ZMod p) * (t_u : ZMod p) = 1 := by dsimp only [t_u]; simp
    have hv := congrArg ZMod.val hm
    rwa [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, ZMod.val_one'' hp.ne_one] at hv
  have hst_eq : s * (t_u : ZMod p).val = 1 + p * ((s * (t_u : ZMod p).val) / p) := by
    have h := (Nat.mod_add_div (s * (t_u : ZMod p).val) p).symm
    rwa [hmod1] at h
  have hvst : v₀ ^ (s * (t_u : ZMod p).val) ∈ zmodSetStab K := by
    rw [pow_mul]; exact (zmodSetStab K).pow_mem hv₀s_stab _
  rw [hst_eq, pow_add, pow_one, pow_mul] at hvst
  have hvpq : (v₀ ^ p) ^ ((s * (t_u : ZMod p).val) / p) ∈ zmodSetStab K :=
    (zmodSetStab K).pow_mem hv₀p_stab _
  have hv₀_in : v₀ ∈ zmodSetStab K := by
    have h := (zmodSetStab K).mul_mem hvst ((zmodSetStab K).inv_mem hvpq)
    rwa [mul_inv_cancel_right] at h
  exact hv₀_not hv₀_in

private theorem four_dvd_card_of_klein_orbits {α : Type*}
    (σ τ : α → α) (S : Finset α)
    (hσS : ∀ x ∈ S, σ x ∈ S) (hτS : ∀ x ∈ S, τ x ∈ S)
    (hσ2 : ∀ x ∈ S, σ (σ x) = x) (hτ2 : ∀ x ∈ S, τ (τ x) = x)
    (hcomm : ∀ x ∈ S, σ (τ x) = τ (σ x))
    (h12 : ∀ x ∈ S, x ≠ σ x) (h13 : ∀ x ∈ S, x ≠ τ x)
    (h14 : ∀ x ∈ S, x ≠ σ (τ x)) :
    4 ∣ S.card := by
  classical
  suffices hrec : ∀ k : ℕ, ∀ T : Finset α, T ⊆ S → T.card = k →
      (∀ x ∈ T, σ x ∈ T) → (∀ x ∈ T, τ x ∈ T) → 4 ∣ k from
    hrec S.card S Finset.Subset.rfl rfl hσS hτS
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hTS hTk hσT hτT
    by_cases hne : T.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hxS : x ∈ S := hTS hx
      have hτxS : τ x ∈ S := hτS x hxS
      let O : Finset α := {x, σ x, τ x, σ (τ x)}
      have hO_sub : O ⊆ T := by
        intro y hy
        simp only [O, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hx
        · exact hσT x hx
        · exact hτT x hx
        · exact hσT _ (hτT x hx)
      have hn1 : x ∉ ({σ x, τ x, σ (τ x)} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · exact h12 x hxS h
        · exact h13 x hxS h
        · exact h14 x hxS h
      have hn2 : σ x ∉ ({τ x, σ (τ x)} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · have h' := congrArg σ h; rw [hσ2 x hxS] at h'; exact h14 x hxS h'
        · have h' := congrArg σ h
          rw [hσ2 x hxS, hσ2 (τ x) hτxS] at h'
          exact h13 x hxS h'
      have hn3 : τ x ∉ ({σ (τ x)} : Finset α) := by
        simp only [Finset.mem_singleton]
        exact h12 (τ x) hτxS
      have hO_card : O.card = 4 := by
        dsimp only [O]
        rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
          Finset.card_insert_of_notMem hn3, Finset.card_singleton]
      have h4_le : 4 ≤ k := hTk ▸ hO_card ▸ Finset.card_le_card hO_sub
      have hO_σ : ∀ y ∈ O, σ y ∈ O := by
        intro y hy
        simp only [O, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · rw [hσ2 x hxS]; exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hσ2 (τ x) hτxS]; exact Or.inr (Or.inr (Or.inl rfl))
      have hO_τ : ∀ y ∈ O, τ y ∈ O := by
        intro y hy
        simp only [O, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [← hcomm x hxS]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hτ2 x hxS]; exact Or.inl rfl
        · rw [← hcomm (τ x) hτxS, hτ2 x hxS]; exact Or.inr (Or.inl rfl)
      have hsdiff_add : (T \ O).card + O.card = T.card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hO_sub]
      have hsdiff_card : (T \ O).card = k - 4 := by omega
      have hσ_sd : ∀ y ∈ T \ O, σ y ∈ T \ O := fun y hy ↦ by
        obtain ⟨hyT, hyO⟩ := Finset.mem_sdiff.mp hy
        exact Finset.mem_sdiff.mpr ⟨hσT y hyT, fun h ↦ hyO (hσ2 y (hTS hyT) ▸ hO_σ (σ y) h)⟩
      have hτ_sd : ∀ y ∈ T \ O, τ y ∈ T \ O := fun y hy ↦ by
        obtain ⟨hyT, hyO⟩ := Finset.mem_sdiff.mp hy
        exact Finset.mem_sdiff.mpr ⟨hτT y hyT, fun h ↦ hyO (hτ2 y (hTS hyT) ▸ hO_τ (τ y) h)⟩
      have hdvd := ih (k - 4) (by omega) (T \ O) (Finset.sdiff_subset.trans hTS)
        hsdiff_card hσ_sd hτ_sd
      have hk_eq : k = (k - 4) + 4 := (Nat.sub_add_cancel h4_le).symm
      rw [hk_eq]
      exact dvd_add hdvd (dvd_refl 4)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hTk
      rw [← hTk]; exact dvd_zero 4

/-! ### 2. Modulo-4 Square-Sum Exclusion of Dyadic Level `p = 2, k' = 3` -/

private theorem exists_fin8_pow_of_pow_eight {a : ℕ} [NeZero (2 ^ a)] (ha3 : 3 ≤ a)
    {x₂ w : Multiplicative (ZMod (2 ^ a))} (hx₂_ord : orderOf x₂ = 8) (hw8 : w ^ 8 = 1) :
    ∃ i : Fin 8, w = x₂ ^ i.val := by
  have h8_dvd : 8 ∣ 2 ^ a := by change 2 ^ 3 ∣ 2 ^ a; exact pow_dvd_pow 2 ha3
  have hx₂_pow : x₂ ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hx₂_ord)
  let f : Fin 8 → zmodSubgroup (2 ^ a) 8 := fun i ↦
    ⟨x₂ ^ i.val, (mem_zmodSubgroup_iff _ _ _).mpr
      (by rw [← pow_mul, mul_comm, pow_mul, hx₂_pow, one_pow])⟩
  have hinj : Function.Injective f := fun i₁ i₂ h ↦ by
    have hv := congrArg Subtype.val h
    dsimp only [f] at hv
    rw [pow_inj_mod, hx₂_ord, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hv
    exact Fin.ext hv
  let _ : Fintype (zmodSubgroup (2 ^ a) 8) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 8) = Fintype.card (zmodSubgroup (2 ^ a) 8) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_zmodSubgroup h8_dvd]
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2
    ⟨w, (mem_zmodSubgroup_iff _ _ _).mpr hw8⟩
  exact ⟨i, (congrArg Subtype.val hi).symm⟩

private theorem false_of_dyadic_level_three {a q q_star : ℕ}
    [NeZero (2 ^ a)] [NeZero q] [NeZero (2 ^ a * q)]
    (ha3 : 3 ≤ a) (hcop : (2 ^ a).Coprime q) (hqstar_q : q_star ∣ q)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod (2 ^ a * q)))}
    (hP_sup : 𝒯.IsSupernormal (zmodSubgroup (2 ^ a * q) 2))
    {K : Set (Multiplicative (ZMod (2 ^ a * q)))} (hK : K ∈ 𝒯.superclasses)
    (hP_not_rad : ¬ zmodSubgroup (2 ^ a * q) 2 ≤ radSubgroup K)
    {x₀ : Multiplicative (ZMod (2 ^ a * q))} (hx₀K : x₀ ∈ K)
    (hx₀_not : x₀ ∉ zmodSubgroup (2 ^ a * q) (2 ^ a * q_star))
    (hx₀_exp : pPartExp Nat.prime_two hcop x₀ = 3)
    (hmin_exp : ∀ K' ∈ 𝒯.superclasses, ¬ zmodSubgroup (2 ^ a * q) 2 ≤ radSubgroup K' →
      ∀ z ∈ K', z ∉ zmodSubgroup (2 ^ a * q) (2 ^ a * q_star) →
        3 ≤ pPartExp Nat.prime_two hcop z)
    (hroot : ∀ h ∈ zmodSubgroup (2 ^ a * q) 2, ∃ z ∈ K, z ^ 2 = x₀ ^ 2 * h) :
    False := by
  classical
  let hp := Nat.prime_two
  let n := 2 ^ a * q
  let C_n := Multiplicative (ZMod n)
  let P := zmodSubgroup n 2
  let M_amb := zmodSubgroup n (2 ^ a * q_star)
  let e := zmodProdMulEquiv hcop
  have h2_pa : 2 ∣ 2 ^ a := by simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1 ≤ a)
  have h2_q : (2 : ℕ).Coprime q := hcop.coprime_dvd_left h2_pa
  have h2_n : 2 ∣ n := dvd_mul_of_dvd_left h2_pa q
  have hP_card : Nat.card P = 2 := card_zmodSubgroup h2_n
  -- 1. Every `P`-coset meeting `K` meets `K` in a singleton:
  have hcos_single : ∀ z ∈ K, K ∩ (fun h ↦ z * h) '' (P : Set C_n) = {z} := fun z hz ↦ by
    have hpos : 1 ≤ Set.ncard (K ∩ (fun h ↦ z * h) '' (P : Set C_n)) :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hz, 1, P.one_mem, mul_one z⟩
    have hle2 : Set.ncard (K ∩ (fun h ↦ z * h) '' (P : Set C_n)) ≤ 2 :=
      (Set.ncard_le_ncard Set.inter_subset_right).trans_eq
        ((Set.ncard_image_of_injective _ (mul_right_injective z)).trans
          ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card))
    have hne2 : Set.ncard (K ∩ (fun h ↦ z * h) '' (P : Set C_n)) ≠ 2 := fun h2 ↦
      hP_not_rad ((le_radSubgroup_iff_exists_ncard_inter_coset_eq hP_sup hK).mpr
        ⟨z, hz, h2.trans hP_card.symm⟩)
    have hcard1 : Set.ncard (K ∩ (fun h ↦ z * h) '' (P : Set C_n)) = 1 := by omega
    have hsub1 : ({z} : Set C_n) ⊆ K ∩ (fun h ↦ z * h) '' (P : Set C_n) :=
      Set.singleton_subset_iff.mpr ⟨hz, ⟨1, P.one_mem, mul_one z⟩⟩
    exact (Set.eq_of_subset_of_ncard_le hsub1 (by rw [hcard1, Set.ncard_singleton])).symm
  -- 2. Every `z ∈ K` has `pPartExp ≤ 3`, and `z ∉ M_amb → pPartExp z = 3`:
  have hexp_le3 : ∀ z ∈ K, pPartExp hp hcop z ≤ 3 := fun z hz ↦ by
    by_contra hgt
    have hca : pPartExp hp hcop z ≤ a := pPartExp_le hp hcop z
    have hc2 : 2 ≤ pPartExp hp hcop z := by omega
    let v_c := crtLeftUnit hcop (primePowShiftUnit (a := a) hp hc2)
    have hv_in : v_c ∈ zmodSetStab K :=
      crtLeftUnit_mem_zmodSetStab_of_exists_le hp hcop
        (Nat.le_trans (Nat.sub_le _ 1) hca) hK hx₀K (by omega)
        (primePowShiftUnit_proj_sub_one hp hc2 hca)
    have hsub := (crtShiftUnit_superclass_dichotomy hp hc2 hca hcop hK).1 hv_in z hz rfl
    have hc_eq : Set.ncard (K ∩ (fun h ↦ z * h) '' (P : Set C_n)) = 2 := by
      rw [Set.inter_eq_right.mpr hsub]
      exact (Set.ncard_image_of_injective _ (mul_right_injective z)).trans
        ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card)
    rw [hcos_single z hz, Set.ncard_singleton] at hc_eq; omega
  have hexp_eq3 : ∀ z ∈ K, z ∉ M_amb → pPartExp hp hcop z = 3 := fun z hz hnot ↦
    le_antisymm (hexp_le3 z hz) (hmin_exp K hK hP_not_rad z hz hnot)
  have hmem_Mamb_iff : ∀ z : C_n, z ∈ M_amb ↔ (e z).2 ∈ zmodSubgroup q q_star := fun z ↦ by
    dsimp only [M_amb, e]
    rw [mem_zmodSubgroup_mul_iff_prod hcop (dvd_refl (2 ^ a)) hqstar_q]
    refine ⟨fun h ↦ h.2, fun h2 ↦ ⟨?_, h2⟩⟩
    rw [mem_zmodSubgroup_iff]
    have hc : Nat.card (Multiplicative (ZMod (2 ^ a))) = 2 ^ a := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
    simpa [hc] using (pow_card_eq_one' (x := (zmodProdMulEquiv hcop z).1))
  have hsq_inj_q : ∀ u₁ u₂ : Multiplicative (ZMod q), u₁ ^ 2 = u₂ ^ 2 → u₁ = u₂ :=
    fun u₁ u₂ hsq ↦ by
      have hdiff2 : (u₁ * u₂⁻¹) ^ 2 = 1 := by rw [mul_pow, inv_pow, hsq, mul_inv_cancel]
      have hdiffq : (u₁ * u₂⁻¹) ^ q = 1 := by
        have hc : Nat.card (Multiplicative (ZMod q)) = q := by
          rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
        simpa [hc] using (pow_card_eq_one' (x := u₁ * u₂⁻¹))
      have hd0 : orderOf (u₁ * u₂⁻¹) ∣ 1 := h2_q.gcd_eq_one ▸
        Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hdiff2)
          (orderOf_dvd_iff_pow_eq_one.mpr hdiffq)
      exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd0))
  -- 3. Construct `h₂ ∈ P \ {1}`, `z₁ ∈ K`, and involution `φ` stabilizing `K`:
  let x₂ := (e x₀).1
  let x_q := (e x₀).2
  have hx₂_ord : orderOf x₂ = 8 := by
    have h := orderOf_fst_eq_pow_pPartExp hp hcop x₀; rwa [hx₀_exp] at h
  have hx₂_pow8 : x₂ ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hx₂_ord)
  have hx₂4_ne1 : x₂ ^ 4 ≠ 1 := fun h1 ↦ by
    have hd := hx₂_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd; omega
  let h₂ : C_n := e.symm (x₂ ^ 4, 1)
  have hh₂_P : h₂ ∈ P := by
    have hh₂' : h₂ ∈ zmodSubgroup (2 ^ a * q) (2 * 1) ↔ _ :=
      mem_zmodSubgroup_mul_iff_prod hcop h2_pa (one_dvd q) h₂
    refine hh₂'.mpr ?_
    change (e h₂).1 ∈ zmodSubgroup (2 ^ a) 2 ∧ (e h₂).2 ∈ zmodSubgroup q 1
    simp only [h₂, MulEquiv.apply_symm_apply, mem_zmodSubgroup_iff, pow_one, and_true]
    rw [← pow_mul]; exact hx₂_pow8
  obtain ⟨z₁, hz₁K, hz₁_sq⟩ := hroot h₂ hh₂_P
  have hz₁_snd : (e z₁).2 = x_q := by
    apply hsq_inj_q
    have hmap := congrArg (fun w ↦ (e w).2) hz₁_sq
    simpa [e, h₂, x_q, map_mul, map_pow] using hmap
  have hz₁_pow8 : (e z₁).1 ^ 8 = 1 := (pPartExp_le_iff hp hcop z₁ 3).mp (hexp_le3 z₁ hz₁K)
  obtain ⟨i_z, hiz_eq⟩ := exists_fin8_pow_of_pow_eight ha3 hx₂_ord hz₁_pow8
  set t := i_z.val
  have ht_37 : t = 3 ∨ t = 7 := by
    have hfst := congrArg (fun w ↦ (e w).1) hz₁_sq
    simp only [e, h₂, map_mul, map_pow, MulEquiv.apply_symm_apply, Prod.fst_mul,
      Prod.pow_def] at hfst
    change (e z₁).1 ^ 2 = x₂ ^ 2 * x₂ ^ 4 at hfst
    rw [hiz_eq, ← pow_mul, ← pow_add] at hfst
    have hmod := pow_eq_pow_iff_modEq.mp hfst
    rw [hx₂_ord] at hmod
    change (t * 2) % 8 = 6 % 8 at hmod
    have hilt : t < 8 := i_z.isLt; omega
  have ht_cop : t.Coprime (2 ^ a) := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm.pow_right a
    rcases ht_37 with h3 | h7 <;> omega
  let u_base : (ZMod (2 ^ a))ˣ := ZMod.unitOfCoprime t ht_cop
  have hub_val : (u_base : ZMod (2 ^ a)).val = t := by
    have h8_le : 8 ≤ 2 ^ a := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3
    exact ZMod.val_natCast_of_lt (lt_of_lt_of_le i_z.isLt h8_le)
  let u₀ := crtLeftUnit hcop u_base
  let φ : C_n ≃* C_n := zmodMulAutHom n u₀
  have hφ_components : ∀ w : C_n, e (φ w) = ((e w).1 ^ t, (e w).2) := fun w ↦ by
    dsimp only [e, φ, u₀]
    rw [zmodProdMulEquiv_zmodMulAutHom, zmodCrtUnits_crtLeftUnit, map_one, MulAut.one_apply,
      zmodMulAutHom_eq_pow, hub_val]
  have hφ_x₀ : φ x₀ = z₁ := by
    apply e.injective; rw [hφ_components]; exact Prod.ext hiz_eq.symm hz₁_snd.symm
  have hu₀_stab : u₀ ∈ zmodSetStab K := by
    rw [mem_zmodSetStab_iff]
    exact Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
      (image_zmodMulAutHom_mem_superclasses hK u₀) ⟨x₀, hx₀K, hφ_x₀⟩ hK hz₁K
  have hφ_mem_K : ∀ w ∈ K, φ w ∈ K := fun w hw ↦
    mem_zmodSetStab_iff.mp hu₀_stab ▸ ⟨w, hw, rfl⟩
  have hφ_inv_le3 : ∀ w : C_n, pPartExp hp hcop w ≤ 3 → φ (φ w) = w := fun w hw ↦ by
    apply e.injective
    rw [hφ_components, hφ_components, ← pow_mul]
    refine Prod.ext ?_ rfl
    have hw8 : (e w).1 ^ 8 = 1 := (pPartExp_le_iff hp hcop w 3).mp hw
    have htm : (t * t) % 8 = 1 := by
      rcases ht_37 with h3 | h7
      · rw [h3]
      · rw [h7]
    conv_lhs =>
      rw [← Nat.mod_add_div (t * t) 8, htm, pow_add, pow_one, pow_mul, hw8, one_pow, mul_one]
  have hφ_fix_le1 : ∀ w : C_n, pPartExp hp hcop w ≤ 1 → φ w = w := fun w hw ↦ by
    apply e.injective
    rw [hφ_components]
    refine Prod.ext ?_ rfl
    have hw2 : (e w).1 ^ 2 = 1 := (pPartExp_le_iff hp hcop w 1).mp hw
    have htm : t % 2 = 1 := by rcases ht_37 with h3 | h7 <;> omega
    conv_lhs =>
      rw [← Nat.mod_add_div t 2, htm, pow_add, pow_one, pow_mul, hw2, one_pow, mul_one]
  have hφ_ne_eq3 : ∀ w : C_n, pPartExp hp hcop w = 3 → φ w ≠ w := fun w hw heq ↦ by
    have h1 := congrArg (fun z ↦ (e z).1) heq
    rw [hφ_components] at h1
    dsimp only at h1
    have hord : orderOf (e w).1 = 8 := by
      have h := orderOf_fst_eq_pow_pPartExp hp hcop w; rwa [hw] at h
    conv_rhs at h1 => rw [← pow_one (e w).1]
    have hmod := pow_eq_pow_iff_modEq.mp h1
    rw [hord] at hmod
    change t % 8 = 1 % 8 at hmod
    rcases ht_37 with h3 | h7 <;> omega
  have hx₀_ne_z₁ : x₀ ≠ z₁ := fun h ↦ hφ_ne_eq3 x₀ hx₀_exp (hφ_x₀.trans h.symm)
  have hz₁_not : z₁ ∉ M_amb := fun hm ↦ hx₀_not <| by
    rw [hmem_Mamb_iff]; change x_q ∈ _
    rw [← hz₁_snd]; exact (hmem_Mamb_iff z₁).mp hm
  have hz₁_exp : pPartExp hp hcop z₁ = 3 := hexp_eq3 z₁ hz₁K hz₁_not
  -- 4. Exact fiber `K ∩ {z | (e z).2 = x_q} = {x₀, z₁}`:
  have hfiber_xq : ∀ z ∈ K, (e z).2 = x_q → z = x₀ ∨ z = z₁ := fun z hz hzq ↦ by
    have hz_not : z ∉ M_amb := fun hm ↦ hx₀_not <| by
      rw [hmem_Mamb_iff]; change x_q ∈ _
      rw [← hzq]; exact (hmem_Mamb_iff z).mp hm
    have hz_exp : pPartExp hp hcop z = 3 := hexp_eq3 z hz hz_not
    have hz_ord : orderOf (e z).1 = 8 := by
      have h := orderOf_fst_eq_pow_pPartExp hp hcop z; rwa [hz_exp] at h
    have hz_pow8 : (e z).1 ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hz_ord)
    obtain ⟨j, hj_eq⟩ := exists_fin8_pow_of_pow_eight ha3 hx₂_ord hz_pow8
    have hj_odd : j.val = 1 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 7 := by
      have hdiv : 8 / Nat.gcd 8 j.val = 8 := by
        have hj_ne0 : j.val ≠ 0 := fun h0 ↦ by
          rw [hj_eq, h0, pow_zero, orderOf_one] at hz_ord; omega
        have ho := orderOf_pow' x₂ hj_ne0
        rwa [← hj_eq, hz_ord, hx₂_ord, eq_comm] at ho
      exact (by decide : ∀ k : Fin 8, 8 / Nat.gcd 8 k.val = 8 →
        k.val = 1 ∨ k.val = 3 ∨ k.val = 5 ∨ k.val = 7) j hdiv
    rcases hj_odd with hj1 | hj3 | hj5 | hj7
    · left; apply e.injective
      exact Prod.ext (hj_eq.trans (by rw [hj1, pow_one])) hzq
    · rcases ht_37 with ht3 | ht7
      · right; apply e.injective
        exact Prod.ext (hj_eq.trans (by rw [hj3, ← ht3, ← hiz_eq])) (hzq.trans hz₁_snd.symm)
      · right
        have hz_in : z ∈ K ∩ (fun h ↦ z₁ * h) '' (P : Set C_n) := by
          refine ⟨hz, h₂, hh₂_P, e.injective ?_⟩
          rw [map_mul]
          simp only [h₂, MulEquiv.apply_symm_apply, Prod.mul_def, mul_one]
          refine Prod.ext ?_ (hz₁_snd.trans hzq.symm)
          rw [hiz_eq, ht7, hj_eq, hj3, ← pow_add]
          calc x₂ ^ 11 = x₂ ^ (8 + 3) := rfl
            _ = x₂ ^ 8 * x₂ ^ 3 := pow_add x₂ 8 3
            _ = x₂ ^ 3 := by rw [hx₂_pow8, one_mul]
        exact Set.mem_singleton_iff.mp (hcos_single z₁ hz₁K ▸ hz_in)
    · left
      have hz_in : z ∈ K ∩ (fun h ↦ x₀ * h) '' (P : Set C_n) := by
        refine ⟨hz, h₂, hh₂_P, e.injective ?_⟩
        rw [map_mul]
        simp only [h₂, MulEquiv.apply_symm_apply, Prod.mul_def, mul_one]
        refine Prod.ext ?_ hzq.symm
        change x₂ * x₂ ^ 4 = (e z).1
        calc x₂ * x₂ ^ 4 = x₂ ^ 1 * x₂ ^ 4 := by rw [pow_one]
          _ = x₂ ^ 5 := by rw [← pow_add]
          _ = (e z).1 := by rw [hj_eq, hj5]
      exact Set.mem_singleton_iff.mp (hcos_single x₀ hx₀K ▸ hz_in)
    · rcases ht_37 with ht3 | ht7
      · right
        have hz_in : z ∈ K ∩ (fun h ↦ z₁ * h) '' (P : Set C_n) := by
          refine ⟨hz, h₂, hh₂_P, e.injective ?_⟩
          rw [map_mul]
          simp only [h₂, MulEquiv.apply_symm_apply, Prod.mul_def, mul_one]
          refine Prod.ext ?_ (hz₁_snd.trans hzq.symm)
          rw [hiz_eq, ht3, hj_eq, hj7, ← pow_add]
        exact Set.mem_singleton_iff.mp (hcos_single z₁ hz₁K ▸ hz_in)
      · right; apply e.injective
        exact Prod.ext (hj_eq.trans (by rw [hj7, ← ht7, ← hiz_eq])) (hzq.trans hz₁_snd.symm)
  -- 5. `g₀ := (1, x_q ^ 2)` and `g₁ := (x₂ ^ 4, x_q ^ 2)` lie in the same superclass:
  let g₀ : C_n := e.symm (1, x_q ^ 2)
  let g₁ : C_n := e.symm (x₂ ^ 4, x_q ^ 2)
  have hg₀_ne_g₁ : g₀ ≠ g₁ := fun h ↦ hx₂4_ne1 (by
    have hf := congrArg (fun w ↦ (e w).1) h.symm
    simpa [g₀, g₁] using hf)
  have hg₁_eq : g₁ = g₀ * h₂ := by
    apply e.injective; rw [map_mul]; simp [g₀, g₁, h₂]
  have hg₀_not : g₀ ∉ M_amb := fun hm ↦ by
    have hxq2_in : x_q ^ 2 ∈ zmodSubgroup q q_star := by
      have h := (hmem_Mamb_iff g₀).mp hm; simpa [g₀] using h
    have hxq_q : x_q ∈ zmodSubgroup q (q_star * (q / q_star)) := by
      rw [Nat.mul_div_cancel' hqstar_q, mem_zmodSubgroup_iff]
      have hc : Nat.card (Multiplicative (ZMod q)) = q := by
        rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
      simpa [hc] using (pow_card_eq_one' (x := x_q))
    have hxq_in : x_q ∈ zmodSubgroup q q_star :=
      pow_mem_zmodSubgroup_of_coprime (h2_q.coprime_dvd_right (Nat.div_dvd_of_dvd hqstar_q))
        hxq_q hxq2_in
    exact hx₀_not ((hmem_Mamb_iff x₀).mpr hxq_in)
  have hg₁_not : g₁ ∉ M_amb := fun hm ↦ hg₀_not <| by
    have hh₂_M : h₂ ∈ M_amb := by rw [hmem_Mamb_iff]; simp [h₂]
    have h1 : g₀ = g₁ * h₂⁻¹ := by rw [hg₁_eq]; group
    rw [h1]; exact M_amb.mul_mem hm (M_amb.inv_mem hh₂_M)
  have hg₀_exp : pPartExp hp hcop g₀ = 0 := by rw [pPartExp_eq_zero_iff]; simp [g₀, e]
  have hg₀_le1 : pPartExp hp hcop g₀ ≤ 1 := by omega
  have hg₁_exp : pPartExp hp hcop g₁ ≤ 1 := by
    rw [pPartExp_le_iff]; simp only [g₁, e, MulEquiv.apply_symm_apply, pow_one]
    rw [← pow_mul]; exact hx₂_pow8
  let K_g := zmodSuperclassOf 𝒯 g₀
  have hKg_mem : K_g ∈ 𝒯.superclasses := zmodSuperclassOf_mem 𝒯 g₀
  have hg₀_Kg : g₀ ∈ K_g := self_mem_zmodSuperclassOf 𝒯 g₀
  have hP_rad_Kg : P ≤ radSubgroup K_g := by
    by_contra hnot
    have h3 := hmin_exp K_g hKg_mem hnot g₀ hg₀_Kg hg₀_not; omega
  have hg₁_Kg : g₁ ∈ K_g := hg₁_eq ▸ mem_radSubgroup_iff.mp (hP_rad_Kg hh₂_P) g₀ hg₀_Kg
  -- 6. Square-sum `W_sq := setSum ℂ K * setSum ℂ K` has equal coefficients on `g₀` and `g₁`:
  let _ : Fintype K := Fintype.ofFinite K
  let W_sq := setSum ℂ K * setSum ℂ K
  have hW_mem : W_sq ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
    (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
      (Submodule.subset_span ⟨K, hK, rfl⟩) _ (Submodule.subset_span ⟨K, hK, rfl⟩)
  let S_all : C_n → Finset (C_n × C_n) := fun g ↦
    (K.toFinset ×ˢ K.toFinset).filter fun p ↦ p.1 * p.2 = g
  have hcard_eq : (S_all g₀).card = (S_all g₁).card := by
    have hc := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hW_mem K_g hKg_mem
      g₀ hg₀_Kg g₁ hg₁_Kg
    dsimp only [W_sq] at hc
    rw [coeff_setSum_mul_eq_card_filter, coeff_setSum_mul_eq_card_filter] at hc
    exact Nat.cast_injective hc
  let S_eq : C_n → Finset (C_n × C_n) := fun g ↦ (S_all g).filter fun p ↦ (e p.1).2 = (e p.2).2
  let S_ne : C_n → Finset (C_n × C_n) := fun g ↦ (S_all g).filter fun p ↦ (e p.1).2 ≠ (e p.2).2
  have hsplit : ∀ g : C_n, (S_all g).card = (S_eq g).card + (S_ne g).card := fun g ↦ by
    have hu : S_eq g ∪ S_ne g = S_all g := Finset.filter_union_filter_not_eq _ (S_all g)
    have hd : Disjoint (S_eq g) (S_ne g) := Finset.disjoint_filter_filter_not _ _ _
    rw [← Finset.card_union_of_disjoint hd, hu]
  -- Show `4 ∣ (S_ne g).card` whenever `g ∉ M_amb` and `pPartExp g ≤ 1`:
  have h4_dvd_ne : ∀ g : C_n, g ∉ M_amb → pPartExp hp hcop g ≤ 1 → 4 ∣ (S_ne g).card :=
    fun g hg_not hg_exp ↦ by
      let σ : C_n × C_n → C_n × C_n := fun p ↦ (p.2, p.1)
      let τ : C_n × C_n → C_n × C_n := fun p ↦ (φ p.1, φ p.2)
      have hφ_g : φ g = g := hφ_fix_le1 g hg_exp
      have hexp3_pair : ∀ p ∈ S_ne g,
          pPartExp hp hcop p.1 = 3 ∧ pPartExp hp hcop p.2 = 3 := fun p hp_mem ↦ by
        obtain ⟨hp_all, _⟩ := Finset.mem_filter.mp hp_mem
        obtain ⟨hp_prod, hmul_g⟩ := Finset.mem_filter.mp hp_all
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        have h1K := Set.mem_toFinset.mp hp1
        have h2K := Set.mem_toFinset.mp hp2
        have hle1 := hexp_le3 p.1 h1K
        have hle2 := hexp_le3 p.2 h2K
        have hor_not : p.1 ∉ M_amb ∨ p.2 ∉ M_amb := by
          by_contra hboth; push Not at hboth
          exact hg_not (hmul_g ▸ M_amb.mul_mem hboth.1 hboth.2)
        rcases hor_not with hn1 | hn2
        · have he1 := hexp_eq3 p.1 h1K hn1
          refine ⟨he1, ?_⟩
          by_contra hne3
          have hlt : pPartExp hp hcop p.2 < pPartExp hp hcop p.1 := by omega
          have hmul_exp : pPartExp hp hcop (p.2 * p.1) = 3 :=
            (pPartExp_mul_eq_right_of_lt hp hcop hlt).trans he1
          rw [mul_comm p.2 p.1, hmul_g] at hmul_exp; omega
        · have he2 := hexp_eq3 p.2 h2K hn2
          refine ⟨?_, he2⟩
          by_contra hne3
          have hlt : pPartExp hp hcop p.1 < pPartExp hp hcop p.2 := by omega
          have hmul_exp : pPartExp hp hcop (p.1 * p.2) = 3 :=
            (pPartExp_mul_eq_right_of_lt hp hcop hlt).trans he2
          rw [hmul_g] at hmul_exp; omega
      refine four_dvd_card_of_klein_orbits σ τ (S_ne g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a', b'⟩ hp_mem
        obtain ⟨hp_all, hneq⟩ := Finset.mem_filter.mp hp_mem
        obtain ⟨hp_prod, hmul_g⟩ := Finset.mem_filter.mp hp_all
        obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hp_prod
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hb', ha'⟩, (mul_comm b' a').trans hmul_g⟩, hneq.symm⟩
      · rintro ⟨a', b'⟩ hp_mem
        obtain ⟨hp_all, hneq⟩ := Finset.mem_filter.mp hp_mem
        obtain ⟨hp_prod, hmul_g⟩ := Finset.mem_filter.mp hp_all
        obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hp_prod
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Set.mem_toFinset.mpr (hφ_mem_K a' (Set.mem_toFinset.mp ha')),
             Set.mem_toFinset.mpr (hφ_mem_K b' (Set.mem_toFinset.mp hb'))⟩, ?_⟩, ?_⟩
        · rw [← map_mul φ, hmul_g, hφ_g]
        · have hs1 : (e (φ a')).2 = (e a').2 := by rw [hφ_components]
          have hs2 : (e (φ b')).2 = (e b').2 := by rw [hφ_components]
          rwa [hs1, hs2]
      · rintro ⟨_, _⟩ _; rfl
      · rintro ⟨a', b'⟩ hp_mem
        obtain ⟨he1, he2⟩ := hexp3_pair (a', b') hp_mem
        exact Prod.ext (hφ_inv_le3 a' he1.le) (hφ_inv_le3 b' he2.le)
      · rintro ⟨_, _⟩ _; rfl
      · rintro ⟨a', b'⟩ hp_mem hEq
        exact (Finset.mem_filter.mp hp_mem).2 (congrArg (fun x ↦ (e x).2) (Prod.ext_iff.mp hEq).1)
      · rintro ⟨a', b'⟩ hp_mem hEq
        exact hφ_ne_eq3 a' (hexp3_pair (a', b') hp_mem).1 (Prod.ext_iff.mp hEq).1.symm
      · rintro ⟨a', b'⟩ hp_mem hEq
        have hs2 : (e (φ b')).2 = (e b').2 := by rw [hφ_components]
        have hab := congrArg (fun x ↦ (e x).2) (Prod.ext_iff.mp hEq).1
        rw [hs2] at hab
        exact (Finset.mem_filter.mp hp_mem).2 hab
  -- Evaluate `S_eq g` for `g ∈ {g₀, g₁}`:
  let pair_xz : Finset (C_n × C_n) := {(x₀, z₁), (z₁, x₀)}
  have hpair_card : pair_xz.card = 2 := by
    dsimp only [pair_xz]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
    exact fun h _ ↦ hx₀_ne_z₁ h
  have hSeq_eval : ∀ g : C_n, (e g).2 = x_q ^ 2 → pPartExp hp hcop g ≤ 1 →
      (g = x₀ * z₁ → S_eq g = pair_xz) ∧ (g ≠ x₀ * z₁ → S_eq g = ∅) :=
    fun g hgsnd hg_exp ↦ by
      have hmem_iff : ∀ a' b' : C_n, (a', b') ∈ S_eq g ↔
          ((a' = x₀ ∧ b' = z₁) ∨ (a' = z₁ ∧ b' = x₀)) ∧ x₀ * z₁ = g := fun a' b' ↦ by
        simp only [S_eq, S_all, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset]
        constructor
        · rintro ⟨⟨⟨haK, hbK⟩, hab_g⟩, heq_snd⟩
          have ha_sq : (e a').2 ^ 2 = x_q ^ 2 := by
            calc (e a').2 ^ 2 = (e a').2 * (e b').2 := by rw [sq, heq_snd]
              _ = (e (a' * b')).2 := by rw [map_mul]; rfl
              _ = x_q ^ 2 := by rw [hab_g, hgsnd]
          have ha_xq : (e a').2 = x_q := hsq_inj_q _ _ ha_sq
          have hb_xq : (e b').2 = x_q := heq_snd.symm.trans ha_xq
          rcases hfiber_xq a' haK ha_xq with ha_eq | ha_eq <;>
            rcases hfiber_xq b' hbK hb_xq with hb_eq | hb_eq
          · exfalso
            rw [ha_eq, hb_eq] at hab_g
            have hexp2 : pPartExp hp hcop (x₀ * x₀) = 2 := by
              rw [← sq, pPartExp_pow_prime, hx₀_exp]
            rw [hab_g] at hexp2; omega
          · rw [ha_eq, hb_eq] at hab_g
            exact ⟨Or.inl ⟨ha_eq, hb_eq⟩, hab_g⟩
          · rw [ha_eq, hb_eq] at hab_g
            exact ⟨Or.inr ⟨ha_eq, hb_eq⟩, (mul_comm x₀ z₁).trans hab_g⟩
          · exfalso
            rw [ha_eq, hb_eq] at hab_g
            have hexp2 : pPartExp hp hcop (z₁ * z₁) = 2 := by
              rw [← sq, pPartExp_pow_prime, hz₁_exp]
            rw [hab_g] at hexp2; omega
        · rintro ⟨(⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩), hxz_g⟩
          · rw [ha_eq, hb_eq]
            exact ⟨⟨⟨hx₀K, hz₁K⟩, hxz_g⟩, hz₁_snd.symm⟩
          · rw [ha_eq, hb_eq]
            exact ⟨⟨⟨hz₁K, hx₀K⟩, (mul_comm z₁ x₀).trans hxz_g⟩, hz₁_snd⟩
      constructor
      · intro hg_eq
        ext ⟨a', b'⟩
        rw [hmem_iff]
        simp [pair_xz, hg_eq.symm]
      · intro hg_ne
        ext ⟨a', b'⟩
        rw [hmem_iff]
        simp [hg_ne.symm]
  obtain ⟨m₀, hm₀⟩ := h4_dvd_ne g₀ hg₀_not hg₀_le1
  obtain ⟨m₁, hm₁⟩ := h4_dvd_ne g₁ hg₁_not hg₁_exp
  have hg₀_snd : (e g₀).2 = x_q ^ 2 := by simp [g₀, e]
  have hg₁_snd : (e g₁).2 = x_q ^ 2 := by simp [g₁, e]
  rcases ht_37 with ht3 | ht7
  · have hxz_g₁ : x₀ * z₁ = g₁ := by
      apply e.injective
      rw [map_mul]
      dsimp only [g₁]
      rw [MulEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · change x₂ * (e z₁).1 = x₂ ^ 4
        calc x₂ * (e z₁).1 = x₂ ^ 1 * x₂ ^ 3 := by rw [pow_one, hiz_eq, ht3]
          _ = x₂ ^ 4 := by rw [← pow_add]
      · change x_q * (e z₁).2 = x_q ^ 2
        rw [hz₁_snd, sq]
    have hc0 : (S_eq g₀).card = 0 := by
      rw [(hSeq_eval g₀ hg₀_snd hg₀_le1).2 (hxz_g₁ ▸ hg₀_ne_g₁), Finset.card_empty]
    have hc1 : (S_eq g₁).card = 2 := by
      rw [(hSeq_eval g₁ hg₁_snd hg₁_exp).1 hxz_g₁.symm, hpair_card]
    rw [hsplit g₀, hsplit g₁, hc0, hc1, hm₀, hm₁] at hcard_eq
    omega
  · have hxz_g₀ : x₀ * z₁ = g₀ := by
      apply e.injective
      rw [map_mul]
      dsimp only [g₀]
      rw [MulEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · change x₂ * (e z₁).1 = 1
        calc x₂ * (e z₁).1 = x₂ ^ 1 * x₂ ^ 7 := by rw [pow_one, hiz_eq, ht7]
          _ = x₂ ^ 8 := by rw [← pow_add]
          _ = 1 := hx₂_pow8
      · change x_q * (e z₁).2 = x_q ^ 2
        rw [hz₁_snd, sq]
    have hc0 : (S_eq g₀).card = 2 := by
      rw [(hSeq_eval g₀ hg₀_snd hg₀_le1).1 hxz_g₀.symm, hpair_card]
    have hc1 : (S_eq g₁).card = 0 := by
      rw [(hSeq_eval g₁ hg₁_snd hg₁_exp).2 (hxz_g₀ ▸ hg₀_ne_g₁.symm), Finset.card_empty]
    rw [hsplit g₀, hsplit g₁, hc0, hc1, hm₀, hm₁] at hcard_eq
    omega

/-! ### 3. Universal Hall-Complement Delta-Product Criterion -/

/-- **Universal Hall-complement `Δ`-product criterion**: if `n = p ^ a * q` with `p` prime,
`1 ≤ a`, `1 < q`, and `gcd(p ^ a, q) = 1`, and `P_p` is `𝒯`-supernormal while `C_q` is not
`𝒯`-supernormal, then `𝒯` is a nontrivial `Δ`-product. -/
theorem isNontrivialDeltaProduct_hall_complement_of_prime {p a q : ℕ}
    [NeZero (p ^ a)] [NeZero q] [NeZero (p ^ a * q)]
    (hp : p.Prime) (ha1 : 1 ≤ a) (hq1 : 1 < q) (hcop : (p ^ a).Coprime q)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod (p ^ a * q)))}
    (hP_sup : 𝒯.IsSupernormal (zmodSubgroup (p ^ a * q) p))
    (hCq_not : ¬ 𝒯.IsSupernormal (zmodSubgroup (p ^ a * q) q)) :
    𝒯.IsNontrivialDeltaProduct := by
  classical
  let n := p ^ a * q
  let C_n := Multiplicative (ZMod n)
  let P := zmodSubgroup n p
  let C_q := zmodSubgroup n q
  let e := zmodProdMulEquiv hcop
  have hp_pa : p ∣ p ^ a := by simpa only [pow_one] using pow_dvd_pow p ha1
  have hp_q : p.Coprime q := hcop.coprime_dvd_left hp_pa
  have hp_n : p ∣ n := dvd_mul_of_dvd_left hp_pa q
  have hq_n : q ∣ n := dvd_mul_left q (p ^ a)
  have hP_card : Nat.card P = p := card_zmodSubgroup hp_n
  have hP_bot : P ≠ ⊥ := fun hb ↦ hp.ne_one <| by
    have hc := congrArg (fun H : Subgroup C_n ↦ Nat.card H) hb
    rwa [hP_card, Subgroup.card_bot] at hc
  have hP_prod : ∀ w : C_n,
      w ∈ P ↔ (e w).1 ∈ zmodSubgroup (p ^ a) p ∧ (e w).2 ∈ zmodSubgroup q 1 :=
    fun w ↦ by
      change w ∈ zmodSubgroup (p ^ a * q) p ↔ _
      rw [show zmodSubgroup (p ^ a * q) p = zmodSubgroup (p ^ a * q) (p * 1) by rw [mul_one]]
      exact mem_zmodSubgroup_mul_iff_prod hcop hp_pa (one_dvd q) w
  -- Largest `𝒯`-supernormal subgroup `Q_sub < C_q`:
  let Q_sub := ⨆ (H : {H : Subgroup C_n // H ≤ C_q ∧ 𝒯.IsSupernormal H}), H.val
  have hQ_sup : 𝒯.IsSupernormal Q_sub := isSupernormal_iSup_of_commGroup fun H ↦ H.property.2
  have hQ_le : Q_sub ≤ C_q := iSup_le fun H ↦ H.property.1
  have hQ_max : ∀ H : Subgroup C_n, 𝒯.IsSupernormal H → H ≤ C_q → H ≤ Q_sub :=
    fun H hHs hHle ↦
      le_iSup (fun (S₀ : {H : Subgroup C_n // H ≤ C_q ∧ 𝒯.IsSupernormal H}) ↦ S₀.val)
        ⟨H, hHle, hHs⟩
  obtain ⟨hqstar_n, hQ_eq⟩ := eq_zmodSubgroup_card Q_sub
  set q_star := Nat.card Q_sub
  have hqstar_q : q_star ∣ q := by
    have h := Subgroup.card_dvd_of_le hQ_le
    rwa [card_zmodSubgroup hq_n] at h
  have hqstar_lt : q_star < q := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqstar_q) fun hEq ↦ hCq_not ?_
    have hEq_sub : Q_sub = C_q := hQ_eq.trans (congrArg (zmodSubgroup n) hEq)
    change 𝒯.IsSupernormal C_q
    rwa [← hEq_sub]
  -- Largest `𝒯`-supernormal subgroup `M ≤ M_amb := zmodSubgroup n (p ^ a * q_star)`:
  let M_amb := zmodSubgroup n (p ^ a * q_star)
  have hpaq_n : p ^ a * q_star ∣ n := Nat.mul_dvd_mul_left (p ^ a) hqstar_q
  have hMamb_top : M_amb ≠ ⊤ := fun ht ↦ by
    have hc := congrArg (fun H : Subgroup C_n ↦ Nat.card H) ht
    have hCn : Nat.card C_n = p ^ a * q := by
      rw [Nat.card_eq_fintype_card]; simp [C_n, n, ZMod.card]
    rw [card_zmodSubgroup hpaq_n, Subgroup.card_top, hCn] at hc
    have hpa0 : 0 < p ^ a := pow_pos hp.pos a
    nlinarith
  let M := ⨆ (H : {H : Subgroup C_n // H ≤ M_amb ∧ 𝒯.IsSupernormal H}), H.val
  have hM_sup : 𝒯.IsSupernormal M := isSupernormal_iSup_of_commGroup fun H ↦ H.property.2
  have hM_le : M ≤ M_amb := iSup_le fun H ↦ H.property.1
  have hM_top : M ≠ ⊤ := fun ht ↦ hMamb_top (top_unique (ht ▸ hM_le))
  have hM_max : ∀ H : Subgroup C_n, 𝒯.IsSupernormal H → H ≤ M_amb → H ≤ M :=
    fun H hHs hHle ↦
      le_iSup (fun (S₀ : {H : Subgroup C_n // H ≤ M_amb ∧ 𝒯.IsSupernormal H}) ↦ S₀.val)
        ⟨H, hHle, hHs⟩
  have hP_Mamb : P ≤ M_amb := fun w hw ↦ by
    obtain ⟨t, ht_eq⟩ := dvd_trans hp_pa (dvd_mul_right (p ^ a) q_star)
    rw [mem_zmodSubgroup_iff, ht_eq, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hw, one_pow]
  have hPM : P ≤ M := hM_max P hP_sup hP_Mamb
  refine isNontrivialDeltaProduct_of_forall_le_radSubgroup hM_sup hM_top hPM hP_bot ?_
  by_contra hviol
  push Not at hviol
  obtain ⟨K_init, hK_init, hK_init_notM, hK_init_notRad⟩ := hviol
  have hex_not_Mamb : ∀ K' ∈ 𝒯.superclasses, ¬ K' ⊆ (M : Set C_n) →
      ∃ x ∈ K', x ∉ M_amb := fun K' hK' hnotM ↦ by
    by_contra hall_in
    push Not at hall_in
    have hcl_M : Subgroup.closure K' ≤ M :=
      hM_max _ (isSupernormal_closure (isSuperclassUnion_of_mem_superclasses hK'))
        ((Subgroup.closure_le _).mpr hall_in)
    exact hnotM fun x hx ↦ hcl_M (Subgroup.subset_closure hx)
  let Bad : ℕ → Prop := fun c ↦
    ∃ K ∈ 𝒯.superclasses, ¬ P ≤ radSubgroup K ∧
      ∃ x ∈ K, x ∉ M_amb ∧ pPartExp hp hcop x = c
  have hex_bad : ∃ c, Bad c := by
    obtain ⟨x_i, hx_iK, hx_inot⟩ := hex_not_Mamb K_init hK_init hK_init_notM
    exact ⟨pPartExp hp hcop x_i, K_init, hK_init, hK_init_notRad, x_i, hx_iK, hx_inot, rfl⟩
  classical
  set k' := Nat.find hex_bad
  obtain ⟨K, hK, hP_not_rad, x₀, hx₀K, hx₀_not, hx₀_exp⟩ := Nat.find_spec hex_bad
  have hmin_exp : ∀ K' ∈ 𝒯.superclasses, ¬ P ≤ radSubgroup K' →
      ∀ z ∈ K', z ∉ M_amb → k' ≤ pPartExp hp hcop z :=
    fun K' hK' hnot' z hzK' hznot' ↦
      Nat.find_min' hex_bad ⟨K', hK', hnot', z, hzK', hznot', rfl⟩
  have hpow_not_Mamb : ∀ z : C_n, z ∉ M_amb → z ^ p ∉ M_amb := fun z hznot hzp ↦ hznot <| by
    have hzn : z ∈ zmodSubgroup n ((p ^ a * q_star) * (q / q_star)) := by
      have hmul : (p ^ a * q_star) * (q / q_star) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hqstar_q]
      rw [hmul, mem_zmodSubgroup_iff]
      have hc : Nat.card C_n = n := by rw [Nat.card_eq_fintype_card]; simp [C_n, ZMod.card]
      have hz_pow : z ^ Nat.card C_n = 1 := pow_card_eq_one'
      rwa [hc] at hz_pow
    exact pow_mem_zmodSubgroup_of_coprime (hp_q.coprime_dvd_right (Nat.div_dvd_of_dvd hqstar_q))
      hzn hzp
  -- Case split on `k'`:
  rcases eq_or_ne k' 0 with hk'0 | hk'_pos
  · -- Case `k' = 0`:
    have hx₀_exp0 : pPartExp hp hcop x₀ = 0 := hx₀_exp.trans hk'0
    have hx₀_fst1 : (e x₀).1 = 1 := (pPartExp_eq_zero_iff hp hcop x₀).mp hx₀_exp0
    have hall_u_stab : ∀ u : (ZMod (p ^ a))ˣ, crtLeftUnit hcop u ∈ zmodSetStab K := fun u ↦ by
      rw [mem_zmodSetStab_iff]
      have hfix : zmodMulAutHom n (crtLeftUnit hcop u) x₀ = x₀ := by
        apply e.injective
        dsimp only [e, n]
        rw [zmodProdMulEquiv_zmodMulAutHom, zmodCrtUnits_crtLeftUnit, map_one]
        refine Prod.ext ?_ rfl
        change zmodMulAutHom (p ^ a) u (e x₀).1 = (e x₀).1
        rw [hx₀_fst1, map_one]
      exact Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
        (image_zmodMulAutHom_mem_superclasses hK _) ⟨x₀, hx₀K, hfix⟩ hK hx₀K
    -- Show `|K ∩ x₀ P| = 1`:
    have hmK_one : Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P : Set C_n)) = 1 := by
      have hpos : 1 ≤ Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P : Set C_n)) :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀K, 1, P.one_mem, mul_one x₀⟩
      by_contra hne1
      have hge2 : 2 ≤ Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P : Set C_n)) := by omega
      have hsub_single : ¬ K ∩ (fun h ↦ x₀ * h) '' (P : Set C_n) ⊆ {x₀} := fun hs ↦ by
        have hle := (Set.ncard_le_ncard hs).trans_eq (Set.ncard_singleton x₀); omega
      obtain ⟨y, ⟨hyK, h₁, hh₁P, rfl⟩, hy_ne⟩ := Set.not_subset.mp hsub_single
      have hh₁_ne1 : h₁ ≠ 1 := fun h1 ↦ hy_ne (by dsimp only; rw [h1, mul_one]; rfl)
      have hh₁_prod := (hP_prod h₁).mp hh₁P
      have hh₁_snd : (e h₁).2 = 1 := by
        have h := (mem_zmodSubgroup_iff q 1 _).mp hh₁_prod.2; rwa [pow_one] at h
      have hh₁_ord : (e h₁).1 ∈ zmodOrderLayer (p ^ a) p := by
        rw [mem_zmodOrderLayer_iff]
        have hd := orderOf_dvd_iff_pow_eq_one.mpr ((mem_zmodSubgroup_iff _ _ _).mp hh₁_prod.1)
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
        · exfalso; apply hh₁_ne1; apply e.injective
          rw [map_one]; exact Prod.ext (orderOf_eq_one_iff.mp h1) hh₁_snd
        · exact hp_eq
      have hcos_sub : (fun h ↦ x₀ * h) '' (P : Set C_n) ⊆ K := by
        rintro _ ⟨h, hhP, rfl⟩
        dsimp only
        by_cases hh1 : h = 1
        · rw [hh1, mul_one]; exact hx₀K
        · have hh_prod := (hP_prod h).mp hhP
          have hh_snd : (e h).2 = 1 := by
            have h' := (mem_zmodSubgroup_iff q 1 _).mp hh_prod.2; rwa [pow_one] at h'
          have hh_ord : (e h).1 ∈ zmodOrderLayer (p ^ a) p := by
            rw [mem_zmodOrderLayer_iff]
            have hd := orderOf_dvd_iff_pow_eq_one.mpr ((mem_zmodSubgroup_iff _ _ _).mp hh_prod.1)
            rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
            · exfalso; apply hh1; apply e.injective
              rw [map_one]; exact Prod.ext (orderOf_eq_one_iff.mp h1) hh_snd
            · exact hp_eq
          obtain ⟨v, hv⟩ := exists_unit_pow_eq_of_mem_zmodOrderLayer hp_pa hh₁_ord hh_ord
          obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective hp_pa v
          have hact : zmodMulAutHom n (crtLeftUnit hcop u) (x₀ * h₁) = x₀ * h := by
            apply e.injective
            dsimp only [e, n] at hh₁_snd hh_snd hx₀_fst1 ⊢
            rw [zmodProdMulEquiv_zmodMulAutHom, zmodCrtUnits_crtLeftUnit, map_one,
              map_mul, map_mul, Prod.mul_def, Prod.mul_def, hx₀_fst1, hh₁_snd, hh_snd,
              one_mul, one_mul, mul_one]
            refine Prod.ext ?_ rfl
            rw [zmodMulAutHom_eq_pow_unitsMap hp_pa u ((mem_zmodSubgroup_iff _ _ _).mp hh₁_prod.1),
              hv]
          rw [← hact, ← mem_zmodSetStab_iff.mp (hall_u_stab u)]
          exact ⟨x₀ * h₁, hyK, rfl⟩
      exact hP_not_rad ((le_radSubgroup_iff_exists_ncard_inter_coset_eq hP_sup hK).mpr
        ⟨x₀, hx₀K, by
          rw [Set.inter_eq_right.mpr hcos_sub]
          exact (Set.ncard_image_of_injective _ (mul_right_injective x₀)).trans
            (Nat.card_coe_set_eq (P : Set C_n)).symm⟩)
    -- Hence every `z ∈ K` has `pPartExp z ≤ 1`:
    have hall_le1 : ∀ z ∈ K, pPartExp hp hcop z ≤ 1 := fun z hz ↦ by
      by_contra hgt
      have hc2 : 2 ≤ pPartExp hp hcop z := by omega
      have hca : pPartExp hp hcop z ≤ a := pPartExp_le hp hcop z
      have hsub := (crtShiftUnit_superclass_dichotomy hp hc2 hca hcop hK).1
        (hall_u_stab _) z hz rfl
      have hcz : Set.ncard (K ∩ (fun h ↦ z * h) '' (P : Set C_n)) = p := by
        rw [Set.inter_eq_right.mpr hsub]
        exact (Set.ncard_image_of_injective _ (mul_right_injective z)).trans
          ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card)
      rw [card_inter_coset_eq_of_isSupernormal hP_sup hK hz hx₀K, hmK_one] at hcz
      exact hp.ne_one hcz.symm
    -- `pPowFlat p K ⊆ C_q` contains `x₀ ^ p`, forcing `x₀ ^ p ∈ Q_sub ≤ M_amb`:
    have hx₀p_F : x₀ ^ p ∈ pPowFlat p K :=
      (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
        (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) K x₀).mpr
        ⟨by rw [hmK_one]; exact zero_lt_one, by rw [hmK_one]; exact hp.one_lt⟩
    have hF_Cq : pPowFlat p K ⊆ (C_q : Set C_n) := by
      intro w hw
      obtain ⟨z, hzK, rfl⟩ := pPowFlat_subset_pow p K hw
      dsimp only [C_q, n]
      rw [SetLike.mem_coe, show zmodSubgroup (p ^ a * q) q = zmodSubgroup (p ^ a * q) (1 * q) by
        rw [one_mul], mem_zmodSubgroup_mul_iff_prod hcop (one_dvd (p ^ a)) (dvd_refl q)]
      refine ⟨?_, ?_⟩
      · rw [mem_zmodSubgroup_iff, pow_one, ← pPartExp_eq_zero_iff hp hcop, pPartExp_pow_prime]
        have := hall_le1 z hzK; omega
      · rw [mem_zmodSubgroup_iff]
        have hc : Nat.card (Multiplicative (ZMod q)) = q := by
          rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
        simpa [hc] using (pow_card_eq_one' (x := (zmodProdMulEquiv hcop (z ^ p)).2))
    have hcl_Q : Subgroup.closure (pPowFlat p K) ≤ Q_sub :=
      hQ_max _ (isSupernormal_closure (isSuperclassUnion_pPowFlat hp
        (isSuperclassUnion_of_mem_superclasses hK))) ((Subgroup.closure_le _).mpr hF_Cq)
    have hQ_Mamb : Q_sub ≤ M_amb := by
      rw [hQ_eq]
      intro w hw
      rw [mem_zmodSubgroup_iff, mul_comm, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hw, one_pow]
    exact hpow_not_Mamb x₀ hx₀_not (hQ_Mamb (hcl_Q (Subgroup.subset_closure hx₀p_F)))
  · -- Case `1 ≤ k'`: first establish `hroot : ∀ h ∈ P, ∃ z ∈ K, z ^ p = x₀ ^ p * h`:
    have hk'1 : 1 ≤ k' := by omega
    have hroot : ∀ h ∈ P, ∃ z ∈ K, z ^ p = x₀ ^ p * h := by
      have hm_pos : 0 < Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P : Set C_n)) :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀K, 1, P.one_mem, mul_one x₀⟩
      have hm_le : Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P : Set C_n)) ≤ p :=
        (Set.ncard_le_ncard Set.inter_subset_right).trans_eq
          ((Set.ncard_image_of_injective _ (mul_right_injective x₀)).trans
            ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card))
      have hm_ne : Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P : Set C_n)) ≠ p := fun hp_eq ↦
        hP_not_rad ((le_radSubgroup_iff_exists_ncard_inter_coset_eq hP_sup hK).mpr
          ⟨x₀, hx₀K, hp_eq.trans hP_card.symm⟩)
      have hm_lt : Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (P : Set C_n)) < p :=
        lt_of_le_of_ne hm_le hm_ne
      have hy₀_F : x₀ ^ p ∈ pPowFlat p K :=
        (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
          (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) K x₀).mpr ⟨hm_pos, hm_lt⟩
      let K₁ := zmodSuperclassOf 𝒯 (x₀ ^ p)
      have hK₁_mem : K₁ ∈ 𝒯.superclasses := zmodSuperclassOf_mem 𝒯 (x₀ ^ p)
      have hy₀_K₁ : x₀ ^ p ∈ K₁ := self_mem_zmodSuperclassOf 𝒯 (x₀ ^ p)
      have hK₁_F : K₁ ⊆ pPowFlat p K :=
        (isSuperclassUnion_pPowFlat hp
          (isSuperclassUnion_of_mem_superclasses hK)).subset_of_inter_nonempty hK₁_mem
          ⟨x₀ ^ p, hy₀_K₁, hy₀_F⟩
      have hP_rad_K₁ : P ≤ radSubgroup K₁ := by
        by_contra hnot1
        have hge := hmin_exp K₁ hK₁_mem hnot1 (x₀ ^ p) hy₀_K₁ (hpow_not_Mamb x₀ hx₀_not)
        rw [pPartExp_pow_prime, hx₀_exp] at hge; omega
      intro h hhP
      obtain ⟨z, hzK, hzp⟩ :=
        pPowFlat_subset_pow p K (hK₁_F (mem_radSubgroup_iff.mp (hP_rad_K₁ hhP) _ hy₀_K₁))
      exact ⟨z, hzK, hzp⟩
    rcases eq_or_ne k' 1 with hk'1_eq | hk'_ne1
    · -- Subcase `k' = 1`:
      have hx₀_1 : pPartExp hp hcop x₀ = 1 := hx₀_exp.trans hk'1_eq
      let g_p := zmodLayerGen n p
      have hgp_ord : orderOf g_p = p :=
        mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hp_n)
      have hgp_P : g_p ∈ P :=
        (mem_zmodSubgroup_iff n p g_p).mpr (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hgp_ord))
      have hgp_ne1 : g_p ≠ 1 := fun h1 ↦ by
        rw [h1, orderOf_one] at hgp_ord; exact hp.ne_one hgp_ord.symm
      have hgp_exp : pPartExp hp hcop g_p = 1 := by
        have hprod := (hP_prod g_p).mp hgp_P
        have hle1 : pPartExp hp hcop g_p ≤ 1 :=
          (pPartExp_le_iff hp hcop g_p 1).mpr
            (by rw [pow_one]; exact (mem_zmodSubgroup_iff _ _ _).mp hprod.1)
        have hne0 : pPartExp hp hcop g_p ≠ 0 := fun h0 ↦ hgp_ne1 <| by
          apply e.injective
          have hsnd : (e g_p).2 = 1 := by
            have h := (mem_zmodSubgroup_iff q 1 _).mp hprod.2; rwa [pow_one] at h
          rw [map_one]
          exact Prod.ext ((pPartExp_eq_zero_iff hp hcop g_p).mp h0) hsnd
        omega
      obtain ⟨z₁, hz₁K, hz₁p⟩ := hroot g_p hgp_P
      have hx₀p_exp : pPartExp hp hcop (x₀ ^ p) = 0 := by rw [pPartExp_pow_prime, hx₀_1]
      have hz₁p_exp : pPartExp hp hcop (z₁ ^ p) = 1 := by
        rw [hz₁p, pPartExp_mul_eq_right_of_lt hp hcop (by omega), hgp_exp]
      have hz₁_exp2 : pPartExp hp hcop z₁ = 2 := by
        rw [pPartExp_pow_prime] at hz₁p_exp; omega
      have h2a : 2 ≤ a := hz₁_exp2 ▸ pPartExp_le hp hcop z₁
      let v₂ := crtLeftUnit hcop (primePowShiftUnit (a := a) hp le_rfl)
      have hv₂_in : v₂ ∈ zmodSetStab K :=
        crtLeftUnit_mem_zmodSetStab_of_exists_le hp hcop
          (Nat.le_trans (Nat.sub_le 2 1) h2a) hK hx₀K (by omega)
          (primePowShiftUnit_proj_sub_one hp le_rfl h2a)
      have hsub := (crtShiftUnit_superclass_dichotomy hp le_rfl h2a hcop hK).1 hv₂_in z₁ hz₁K
        hz₁_exp2
      exact hP_not_rad ((le_radSubgroup_iff_exists_ncard_inter_coset_eq hP_sup hK).mpr
        ⟨z₁, hz₁K, by
          rw [Set.inter_eq_right.mpr hsub]
          exact (Set.ncard_image_of_injective _ (mul_right_injective z₁)).trans
            (Nat.card_coe_set_eq (P : Set C_n)).symm⟩)
    · rcases eq_or_ne k' 2 with hk'2_eq | hk'_ne2
      · -- Subcase `k' = 2`:
        have hx₀_2 : pPartExp hp hcop x₀ = 2 := hx₀_exp.trans hk'2_eq
        let h₀ : C_n := (e.symm ((e x₀).1 ^ p, 1))⁻¹
        have hh₀_P : h₀ ∈ P := by
          rw [hP_prod]
          simp only [h₀, e, map_inv, MulEquiv.apply_symm_apply, Prod.fst_inv, Prod.snd_inv,
            inv_one, mem_zmodSubgroup_iff, one_pow, and_true, inv_pow, inv_eq_one, ← pow_mul, ← sq]
          exact (pPartExp_le_iff hp hcop x₀ 2).mp hx₀_2.le
        obtain ⟨z₀, hz₀K, hz₀p⟩ := hroot h₀ hh₀_P
        have hz₀_not : z₀ ∉ M_amb := fun hm ↦ by
          have hzp_M : z₀ ^ p ∈ M_amb := M_amb.pow_mem hm p
          have hx₀p_M : x₀ ^ p ∈ M_amb := by
            have h1 : x₀ ^ p = z₀ ^ p * h₀⁻¹ := by rw [hz₀p]; group
            rw [h1]; exact M_amb.mul_mem hzp_M (M_amb.inv_mem (hP_Mamb hh₀_P))
          exact hpow_not_Mamb x₀ hx₀_not hx₀p_M
        have hz₀p_exp0 : pPartExp hp hcop (z₀ ^ p) = 0 := by
          rw [pPartExp_eq_zero_iff, hz₀p]
          change (e (x₀ ^ p * h₀)).1 = 1
          simp [h₀, map_mul, map_pow]
        have hz₀_le1 : pPartExp hp hcop z₀ ≤ 1 := by
          have h := pPartExp_pow_prime hp hcop z₀; omega
        have hge2 := hmin_exp K hK hP_not_rad z₀ hz₀K hz₀_not
        omega
      · -- Subcase `3 ≤ k'`:
        have hk'3 : 3 ≤ k' := by omega
        have hx₀_exp' : pPartExp hp hcop x₀ = k' := hx₀_exp
        have hca : k' ≤ a := hx₀_exp' ▸ pPartExp_le hp hcop x₀
        by_cases hpc : 3 ≤ p ∨ 4 ≤ k'
        · exact false_of_pPowFlat_rad_of_three_le_or_four_le hp hk'3 hca hpc hcop hP_sup hK
            hP_not_rad hx₀K hx₀_exp' hroot
        · have hp2_eq : p = 2 := by have := hp.two_le; omega
          have hk'3_eq : k' = 3 := by omega
          subst hp2_eq
          have hx₀_3 : pPartExp Nat.prime_two hcop x₀ = 3 := hx₀_exp'.trans hk'3_eq
          exact false_of_dyadic_level_three (hk'3_eq ▸ hca) hcop hqstar_q hP_sup hK hP_not_rad
            hx₀K hx₀_not hx₀_3
            (fun K' hK' hn' z hz' hzn' ↦ hk'3_eq ▸ hmin_exp K' hK' hn' z hz' hzn') hroot

/-- Contrapositive Hall-complement supernormality theorem for arbitrary `n = p ^ a * q`. -/
theorem isSupernormal_hall_complement_of_prime {n p a q : ℕ} [NeZero n]
    (hp : p.Prime) (ha1 : 1 ≤ a) (hq1 : 1 < q) (hN : p ^ a * q = n) (hcop : (p ^ a).Coprime q)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hnot_delta : ¬ 𝒯.IsNontrivialDeltaProduct)
    (hP_sup : 𝒯.IsSupernormal (zmodSubgroup n p)) :
    𝒯.IsSupernormal (zmodSubgroup n q) := by
  subst hN
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have _ : NeZero q := ⟨by omega⟩
  by_contra hCq_not
  exact hnot_delta
    (isNontrivialDeltaProduct_hall_complement_of_prime hp ha1 hq1 hcop hP_sup hCq_not)

end PaperLib.RepresentationTheory.Rep.Supercharacter
