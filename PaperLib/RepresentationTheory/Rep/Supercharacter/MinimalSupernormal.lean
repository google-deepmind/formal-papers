module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.PrimePowerMultiplier

import PaperLib.GroupTheory.GroupAction.FreeAction

/-!
# Coset-Intersection Variance and Minimal Supernormal Subgroups

This module proves the coset-intersection quadratic variance identity (`coset_variance_nonneg`) and
shows that for any non-maximal supercharacter theory of `C_n = Multiplicative (ZMod n)` that is
neither a nontrivial direct-product theory nor a nontrivial `Δ`-product, every minimal nontrivial
supernormal subgroup has prime cardinality (`prime_card_of_minimal_isSupernormal`) and every maximal
proper supernormal subgroup has prime index (`prime_index_of_maximal_isSupernormal`)
.
-/

public section

open scoped Pointwise
open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

open PaperLib.MulAction (card_subgroup_dvd_ncard_of_mul_mem)

/-! ### 1. Coset-Intersection Quadratic Variance Identity -/

/-- **Coset-intersection quadratic variance identity**: for `2 ≤ k`, `2 ≤ p`, `r ≤ k`, `s₁ < p`,
and `1 ≤ r * p + s₁ ≤ k * p`, the integer variance functional
`F = p * ((k - 1) * s₁ * (s₁ - 1) + r * (p - 1) * ((k - r) * p - 2 * s₁))` is nonnegative and
vanishes if and only if `r * p + s₁ ∈ {1, k * p - 1, k * p}`. -/
theorem coset_variance_nonneg {k p r s₁ : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p)
    (hr : r ≤ k) (hs₁ : s₁ < p) (hpos : 1 ≤ r * p + s₁) (hle : r * p + s₁ ≤ k * p) :
    let F : ℤ := (p : ℤ) * (((k : ℤ) - 1) * (s₁ : ℤ) * ((s₁ : ℤ) - 1) +
      (r : ℤ) * ((p : ℤ) - 1) * (((k : ℤ) - (r : ℤ)) * (p : ℤ) - 2 * (s₁ : ℤ)))
    0 ≤ F ∧ (F = 0 ↔ r * p + s₁ = 1 ∨ r * p + s₁ = k * p - 1 ∨ r * p + s₁ = k * p) := by
  dsimp only
  have hkp_ge : 2 * p ≤ k * p := Nat.mul_le_mul_right p hk
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zero_mul, zero_add] at hpos ⊢
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rcases eq_or_ne s₁ 1 with rfl | hs₁1
    · simp
    · have hs₁2 : 2 ≤ s₁ := by omega
      have hposF : 0 < (p : ℤ) * (((k : ℤ) - 1) * (s₁ : ℤ) * ((s₁ : ℤ) - 1)) := by
        have h1 : 0 < (p : ℤ) := by omega
        have h2 : 0 < ((k : ℤ) - 1) := by omega
        have h3 : 0 < (s₁ : ℤ) := by omega
        have h4 : 0 < ((s₁ : ℤ) - 1) := by omega
        positivity
      exact ⟨hposF.le, ⟨fun h0 ↦ absurd h0 hposF.ne', fun hor ↦ by omega⟩⟩
  · rcases eq_or_ne r k with rfl | hrk
    · have hs0 : s₁ = 0 := by omega
      subst hs0
      simp only [Nat.cast_zero, mul_zero, sub_self, zero_mul, add_zero, le_refl, true_and, true_iff]
      exact Or.inr (Or.inr trivial)
    · rcases eq_or_ne r (k - 1) with hr_km1 | hr_lt_km1
      · have hr_cast : (r : ℤ) = (k : ℤ) - 1 := by omega
        have hfac : (p : ℤ) * (((k : ℤ) - 1) * (s₁ : ℤ) * ((s₁ : ℤ) - 1) +
            (r : ℤ) * ((p : ℤ) - 1) * (((k : ℤ) - (r : ℤ)) * (p : ℤ) - 2 * (s₁ : ℤ))) =
            (p : ℤ) * ((k : ℤ) - 1) * ((p : ℤ) - (s₁ : ℤ)) * ((p : ℤ) - 1 - (s₁ : ℤ)) := by
          rw [hr_cast]; ring
        rw [hfac]
        have hk_split : (k - 1) * p + p = k * p := by
          rw [Nat.sub_one_mul]
          exact Nat.sub_add_cancel (le_trans (by omega : p ≤ 2 * p) hkp_ge)
        rcases eq_or_ne s₁ (p - 1) with hs_pm1 | hs_lt_pm1
        · have hs_cast : (p : ℤ) - 1 - (s₁ : ℤ) = 0 := by omega
          rw [hs_cast, mul_zero]
          exact ⟨le_refl 0, ⟨fun _ ↦ Or.inr (Or.inl (by rw [hr_km1, hs_pm1]; omega)), fun _ ↦ rfl⟩⟩
        · have hposF : 0 < (p : ℤ) * ((k : ℤ) - 1) * ((p : ℤ) - (s₁ : ℤ)) *
              ((p : ℤ) - 1 - (s₁ : ℤ)) := by
            have h1 : 0 < (p : ℤ) := by omega
            have h2 : 0 < (k : ℤ) - 1 := by omega
            have h3 : 0 < (p : ℤ) - (s₁ : ℤ) := by omega
            have h4 : 0 < (p : ℤ) - 1 - (s₁ : ℤ) := by omega
            positivity
          have hge_p : p ≤ r * p := hr_km1 ▸ le_mul_of_one_le_left (Nat.zero_le p) (by omega)
          refine ⟨hposF.le, ⟨fun h0 ↦ absurd h0 hposF.ne', fun hor ↦ ?_⟩⟩
          rw [hr_km1] at hor hge_p; omega
      · have hr_le_km2 : r + 2 ≤ k := by omega
        have hs_nonneg : 0 ≤ ((k : ℤ) - 1) * (s₁ : ℤ) * ((s₁ : ℤ) - 1) := by
          rcases eq_or_ne s₁ 0 with rfl | hs0
          · simp
          · have h1 : 0 ≤ (k : ℤ) - 1 := by omega
            have h2 : 0 ≤ (s₁ : ℤ) := by omega
            have h3 : 0 ≤ (s₁ : ℤ) - 1 := by omega
            positivity
        have hgap : 2 ≤ ((k : ℤ) - (r : ℤ)) * (p : ℤ) - 2 * (s₁ : ℤ) := by
          have hkr : 2 ≤ (k : ℤ) - (r : ℤ) := by omega
          nlinarith
        have hrp_pos : 1 ≤ (r : ℤ) * ((p : ℤ) - 1) := by
          have h1 : 1 ≤ (r : ℤ) := by omega
          have h2 : 1 ≤ (p : ℤ) - 1 := by omega
          nlinarith
        have hposF : 0 < (p : ℤ) * (((k : ℤ) - 1) * (s₁ : ℤ) * ((s₁ : ℤ) - 1) +
            (r : ℤ) * ((p : ℤ) - 1) * (((k : ℤ) - (r : ℤ)) * (p : ℤ) - 2 * (s₁ : ℤ))) := by
          have hp0 : 0 < (p : ℤ) := by omega
          have hinner : 0 < ((k : ℤ) - 1) * (s₁ : ℤ) * ((s₁ : ℤ) - 1) +
              (r : ℤ) * ((p : ℤ) - 1) * (((k : ℤ) - (r : ℤ)) * (p : ℤ) - 2 * (s₁ : ℤ)) := by
            nlinarith
          positivity
        have hlo : p ≤ r * p := le_mul_of_one_le_left (Nat.zero_le p) (by omega)
        have hhi : (r + 2) * p ≤ k * p := Nat.mul_le_mul_right p hr_le_km2
        refine ⟨hposF.le, ⟨fun h0 ↦ absurd h0 hposF.ne', fun hor ↦ ?_⟩⟩
        rw [add_mul] at hhi; omega

/-! ### 2. Coprime Coset-Size Dichotomy -/

private theorem coprime_coset_inter_card {n m₁ q_cop : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hm₁4 : 4 ≤ m₁) (hcomp_m₁ : ¬ m₁.Prime) (hm₁_dvd : m₁ ∣ n) (hcop : m₁.Coprime q_cop)
    (hM₁_sup : 𝒯.IsSupernormal (zmodSubgroup n m₁))
    (hmin : ∀ H : Subgroup (Multiplicative (ZMod n)),
      𝒯.IsSupernormal H → H ≠ ⊥ → H ≤ zmodSubgroup n m₁ → H = zmodSubgroup n m₁)
    (hS_mem : ((zmodSubgroup n m₁ : Set (Multiplicative (ZMod n))) \ {1}) ∈ 𝒯.superclasses)
    {K : Set (Multiplicative (ZMod n))} (hK : K ∈ 𝒯.superclasses)
    (hK_H₁ : K ⊆ (zmodSubgroup n (m₁ * q_cop) : Set (Multiplicative (ZMod n))))
    {x₀ : Multiplicative (ZMod n)} (hx₀ : x₀ ∈ K) :
    let s_K := Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (zmodSubgroup n m₁ : Set _))
    s_K = 1 ∨ s_K = m₁ - 1 ∨ s_K = m₁ := by
  classical
  let C_n := Multiplicative (ZMod n)
  let M₁ := zmodSubgroup n m₁
  let S : Set C_n := (M₁ : Set C_n) \ {1}
  let s_K := Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (M₁ : Set C_n))
  change s_K = 1 ∨ s_K = m₁ - 1 ∨ s_K = m₁
  let p := m₁.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_m₁ : p ∣ m₁ := Nat.minFac_dvd m₁
  let k := m₁ / p
  have hk_mul : k * p = m₁ := Nat.div_mul_cancel hp_m₁
  have hk2 : 2 ≤ k := by
    have hk0 : 0 < k := Nat.pos_of_mul_pos_right (by omega : 0 < k * p)
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [hk1, one_mul] at hk_mul
    exact hcomp_m₁ (hk_mul ▸ hp)
  have hp_n : p ∣ n := dvd_trans hp_m₁ hm₁_dvd
  let P := zmodSubgroup n p
  have hPM₁ : P ≤ M₁ := fun x hx ↦ by
    dsimp only [P, M₁] at hx ⊢
    rw [mem_zmodSubgroup_iff, ← hk_mul, mul_comm, pow_mul,
      (mem_zmodSubgroup_iff _ _ _).mp hx, one_pow]
  have hP_card : Nat.card P = p := card_zmodSubgroup hp_n
  have hM₁_card : Nat.card M₁ = m₁ := card_zmodSubgroup hm₁_dvd
  have hP_ne_bot : P ≠ ⊥ := fun hb ↦ hp.ne_one <| by
    have hc := congrArg (fun H : Subgroup C_n ↦ Nat.card H) hb
    rwa [hP_card, Subgroup.card_bot] at hc
  -- 1. Difference support of `F := pPowFlat p K` is disjoint from `S`:
  let F := pPowFlat p K
  have hF_sup : IsSuperclassUnion 𝒯 F :=
    isSuperclassUnion_pPowFlat hp (isSuperclassUnion_of_mem_superclasses hK)
  have hF_pair : ∀ x₁ ∈ K, ∀ x₂ ∈ K, x₁ ^ p ∈ F → x₂ ^ p ∈ F →
      x₁⁻¹ * x₂ ∈ M₁ → x₁ ^ p = x₂ ^ p := by
    intro x₁ hx₁ x₂ hx₂ hx₁F hx₂F hdiffM
    by_contra hne
    let D : Set C_n := {g : C_n | (setSum ℂ F⁻¹ * setSum ℂ F).coeff g ≠ 0}
    have hD_sup : IsSuperclassUnion 𝒯 D := by
      refine isSuperclassUnion_levelSet ?_ (· ≠ 0)
      exact (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
        (isSuperclassUnion_iff_setSum_mem.mp hF_sup.inv) _
        (isSuperclassUnion_iff_setSum_mem.mp hF_sup)
    have hg₀_D : (x₁ ^ p)⁻¹ * x₂ ^ p ∈ D :=
      coeff_setSum_mul_ne_zero_of_mem (Set.inv_mem_inv.mpr hx₁F) hx₂F
    have hg₀_S : (x₁ ^ p)⁻¹ * x₂ ^ p ∈ S :=
      ⟨by rw [← inv_pow, ← mul_pow]; exact M₁.pow_mem hdiffM p,
       fun h1 ↦ hne (inv_mul_eq_one.mp h1)⟩
    have hS_sub_D : S ⊆ D := hD_sup.subset_of_inter_nonempty hS_mem ⟨_, hg₀_S, hg₀_D⟩
    have hgen_S : zmodLayerGen n m₁ ∈ S := by
      have hord := mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hm₁_dvd)
      refine ⟨?_, fun h1 ↦ by rw [h1, orderOf_one] at hord; omega⟩
      dsimp only [M₁]; rw [SetLike.mem_coe, mem_zmodSubgroup_iff]
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hord)
    obtain ⟨u, hu, v, hv, huv⟩ := exists_mem_mul_of_coeff_setSum_mul_ne_zero (hS_sub_D hgen_S)
    obtain ⟨y₁, hy₁K, hy₁u⟩ := pPowFlat_subset_pow p K (Set.mem_inv.mp hu)
    obtain ⟨y₂, hy₂K, rfl⟩ := pPowFlat_subset_pow p K hv
    dsimp only at hy₁u huv
    have hu_eq : u = (y₁ ^ p)⁻¹ := by rw [hy₁u, inv_inv]
    rw [hu_eq, ← inv_pow, ← mul_pow] at huv
    have hy_H₁ : y₁⁻¹ * y₂ ∈ zmodSubgroup n (m₁ * q_cop) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (hK_H₁ hy₁K)) (hK_H₁ hy₂K)
    have hyp_M₁ : (y₁⁻¹ * y₂) ^ p ∈ M₁ := huv.symm ▸ hgen_S.1
    have hy_M₁ : y₁⁻¹ * y₂ ∈ M₁ :=
      pow_mem_zmodSubgroup_of_coprime (hcop.coprime_dvd_left hp_m₁) hy_H₁ hyp_M₁
    have hgen_k : (zmodLayerGen n m₁) ^ k = 1 := by
      rw [← huv, ← pow_mul, mul_comm p k, hk_mul]; exact (mem_zmodSubgroup_iff _ _ _).mp hy_M₁
    have hord := mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hm₁_dvd)
    have hle_k : m₁ ≤ k := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hgen_k)
    nlinarith [hp.two_le]
  -- 2. Analyze coset intersection sizes `s_K = r * p + s₁`:
  have hs_pos : 1 ≤ s_K :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀, 1, M₁.one_mem, mul_one x₀⟩
  have hs_le : s_K ≤ m₁ := by
    calc s_K ≤ Set.ncard ((fun h ↦ x₀ * h) '' (M₁ : Set C_n)) :=
          Set.ncard_le_ncard Set.inter_subset_right
      _ = m₁ := (Set.ncard_image_of_injective _ (mul_right_injective x₀)).trans
          ((Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans hM₁_card)
  let r := s_K / p
  let s₁ := s_K % p
  have hrs_eq : r * p + s₁ = s_K := by
    dsimp only [r, s₁]; rw [mul_comm, Nat.div_add_mod]
  have hs₁_lt : s₁ < p := Nat.mod_lt s_K hp.pos
  have hr_le : r ≤ k := by
    have h1 : r * p ≤ k * p := by omega
    exact Nat.le_of_mul_le_mul_right h1 hp.pos
  let b : C_n → ℕ := fun x ↦ Set.ncard (K ∩ (fun h ↦ x * h) '' (P : Set C_n))
  have hb_le : ∀ x ∈ K, 1 ≤ b x ∧ b x ≤ p := fun x hx ↦
    ⟨(Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx, 1, P.one_mem, mul_one x⟩,
     (Set.ncard_le_ncard Set.inter_subset_right).trans_eq
       ((Set.ncard_image_of_injective _ (mul_right_injective x)).trans
         ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card))⟩
  have hb_lt_imp_F : ∀ x ∈ K, b x < p → x ^ p ∈ F := fun x hx hlt ↦
    (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
      (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) K x).mpr
      ⟨(hb_le x hx).1, hlt⟩
  have hP_coset_sub : ∀ x ∈ K, b x = p → (fun h ↦ x * h) '' (P : Set C_n) ⊆ K := fun x _ hbp ↦ by
    have hc : Set.ncard ((fun h ↦ x * h) '' (P : Set C_n)) = p :=
      (Set.ncard_image_of_injective _ (mul_right_injective x)).trans
        ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card)
    have hEq := Set.eq_of_subset_of_ncard_le Set.inter_subset_right (hc.symm ▸ hbp.ge)
    exact hEq ▸ Set.inter_subset_left
  -- Partition any `C_M := K ∩ x * M₁` into full `P`-cosets and at most one partial `P`-coset:
  have hcoset_profile : ∀ z ∈ K,
      (∀ x ∈ K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n), b x = p) ∨
      (∃ y ∈ K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n), b y = s₁ ∧ 1 ≤ s₁ ∧
        (∀ x ∈ K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n),
          x ∈ (fun h ↦ y * h) '' (P : Set C_n) → b x = s₁) ∧
        (∀ x ∈ K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n),
          x ∉ (fun h ↦ y * h) '' (P : Set C_n) → b x = p)) := by
    intro z hz
    have hz_card : Set.ncard (K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)) = s_K :=
      card_inter_coset_eq_of_isSupernormal hM₁_sup hK hz hx₀
    by_cases hall : ∀ x ∈ K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n), b x = p
    · exact Or.inl hall
    · push Not at hall
      obtain ⟨y, hyCM, hy_ne⟩ := hall
      have hylt : b y < p := lt_of_le_of_ne (hb_le y hyCM.1).2 hy_ne
      have hyF : y ^ p ∈ F := hb_lt_imp_F y hyCM.1 hylt
      have hsame_P : ∀ x ∈ K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n),
          x ∉ (fun h ↦ y * h) '' (P : Set C_n) → b x = p := by
        intro x hxCM hx_not
        by_contra hbx_ne
        have hxlt : b x < p := lt_of_le_of_ne (hb_le x hxCM.1).2 hbx_ne
        have hxF : x ^ p ∈ F := hb_lt_imp_F x hxCM.1 hxlt
        rcases hyCM.2 with ⟨m₁', hm₁', rfl⟩
        rcases hxCM.2 with ⟨m₂', hm₂', rfl⟩
        have hdiff : (z * m₁')⁻¹ * (z * m₂') ∈ M₁ := by
          have h1 : (z * m₁')⁻¹ * (z * m₂') = m₁'⁻¹ * m₂' := by group
          rw [h1]; exact M₁.mul_mem (M₁.inv_mem hm₁') hm₂'
        have hp_eq := hF_pair _ hyCM.1 _ hxCM.1 hyF hxF hdiff
        have hdiffP : (z * m₁')⁻¹ * (z * m₂') ∈ P := by
          dsimp only [P]
          rw [mem_zmodSubgroup_iff, mul_pow, inv_pow, hp_eq, inv_mul_cancel]
        exact hx_not ⟨(z * m₁')⁻¹ * (z * m₂'), hdiffP, by group⟩
      have hsub_P_M : (fun h ↦ y * h) '' (P : Set C_n) ⊆ (fun h ↦ z * h) '' (M₁ : Set C_n) := by
        rcases hyCM.2 with ⟨m₁', hm₁', rfl⟩
        rintro _ ⟨h, hhP, rfl⟩
        exact ⟨m₁' * h, M₁.mul_mem hm₁' (hPM₁ hhP), by group⟩
      have hinter_y : (K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)) ∩
          (fun h ↦ y * h) '' (P : Set C_n) = K ∩ (fun h ↦ y * h) '' (P : Set C_n) := by
        ext w; exact ⟨fun ⟨⟨hwK, _⟩, hwP⟩ ↦ ⟨hwK, hwP⟩, fun ⟨hwK, hwP⟩ ↦ ⟨⟨hwK, hsub_P_M hwP⟩, hwP⟩⟩
      let R_set := (K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)) \ (fun h ↦ y * h) '' (P : Set C_n)
      have hsplit_card : s_K = Set.ncard R_set + b y := by
        rw [← hz_card]
        have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard
          (K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)) ((fun h ↦ y * h) '' (P : Set C_n))
        rw [hinter_y] at h1; dsimp only [R_set, b]; omega
      -- Show `p ∣ Set.ncard R_set` via right `P`-action on `R_set`:
      have hR_inv : ∀ w ∈ R_set, ∀ h ∈ P, w * h ∈ R_set := by
        rintro w ⟨hwCM, hw_not⟩ h hhP
        have hwhK : w * h ∈ K := hP_coset_sub w hwCM.1 (hsame_P w hwCM hw_not) ⟨h, hhP, rfl⟩
        rcases hwCM.2 with ⟨mw, hmw, rfl⟩
        refine ⟨⟨hwhK, ⟨mw * h, M₁.mul_mem hmw (hPM₁ hhP), by group⟩⟩, fun ⟨h', hh'P, heq⟩ ↦ ?_⟩
        dsimp only at heq
        refine hw_not ⟨h' * h⁻¹, P.mul_mem hh'P (P.inv_mem hhP), ?_⟩
        dsimp only; calc y * (h' * h⁻¹) = (y * h') * h⁻¹ := by group
          _ = (z * mw * h) * h⁻¹ := by rw [heq]
          _ = z * mw := by group
      obtain ⟨r', hr'⟩ : p ∣ Set.ncard R_set :=
        hP_card ▸ card_subgroup_dvd_ncard_of_mul_mem P hR_inv
      have hby_mod : b y % p = s₁ := by dsimp only [s₁]; rw [hsplit_card, hr', Nat.mul_add_mod]
      have hby_eq : b y = s₁ := (Nat.mod_eq_of_lt hylt).symm.trans hby_mod
      refine Or.inr ⟨y, hyCM, hby_eq, hby_eq ▸ (hb_le y hyCM.1).1, fun x _ hxP ↦ ?_, hsame_P⟩
      have hcos_eq : (fun h ↦ x * h) '' (P : Set C_n) = (fun h ↦ y * h) '' (P : Set C_n) := by
        rcases hxP with ⟨h₀, hh₀P, rfl⟩; ext w; constructor
        · rintro ⟨h, hh, rfl⟩; exact ⟨h₀ * h, P.mul_mem hh₀P hh, by group⟩
        · rintro ⟨h, hh, rfl⟩; exact ⟨h₀⁻¹ * h, P.mul_mem (P.inv_mem hh₀P) hh, by group⟩
      dsimp only [b]; rw [hcos_eq]; exact hby_eq
  rcases eq_or_ne s₁ 0 with hs₁0 | hs₁_ne0
  · -- When `s₁ = 0`, every `x ∈ K` has `b x = p`, so `P ≤ radSubgroup K`, forcing `M₁ ≤ rad K`:
    have hall_p : ∀ x ∈ K, b x = p := fun x hx ↦ by
      rcases hcoset_profile x hx with hall | ⟨_, _, _, hs₁_pos, _, _⟩
      · exact hall x ⟨hx, 1, M₁.one_mem, mul_one x⟩
      · omega
    have hP_rad : P ≤ radSubgroup K := fun h hhP ↦ mem_radSubgroup_iff.mpr fun x hxK ↦
      hP_coset_sub x hxK (hall_p x hxK) ⟨h, hhP, rfl⟩
    have hrad_M₁ : radSubgroup K ⊓ M₁ = M₁ :=
      hmin (radSubgroup K ⊓ M₁)
        (isSupernormal_inf (isSupernormal_radSubgroup (isSuperclassUnion_of_mem_superclasses hK))
          hM₁_sup)
        (fun hb ↦ hP_ne_bot (le_bot_iff.mp (hb ▸ le_inf hP_rad hPM₁)))
        inf_le_right
    have hM₁_rad : M₁ ≤ radSubgroup K := le_inf_iff.mp hrad_M₁.ge |>.1
    have hsub_M₁ : (fun h ↦ x₀ * h) '' (M₁ : Set C_n) ⊆ K := by
      rintro _ ⟨h, hhM, rfl⟩
      exact mem_radSubgroup_iff.mp (hM₁_rad hhM) x₀ hx₀
    right; right
    dsimp only [s_K]
    rw [Set.inter_eq_right.mpr hsub_M₁]
    exact (Set.ncard_image_of_injective _ (mul_right_injective x₀)).trans
      ((Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans hM₁_card)
  · -- When `1 ≤ s₁ < p`, double-count `W := setSum ℂ K⁻¹ * setSum ℂ K` on `S` and `P \ {1}`:
    let _ : Fintype K := Fintype.ofFinite K
    let _ : Fintype (K⁻¹ : Set C_n) := Fintype.ofFinite _
    let W := setSum ℂ K⁻¹ * setSum ℂ K
    have hW_mem : W ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
      (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
        (Submodule.subset_span ⟨K⁻¹, inv_mem_superclasses hK, rfl⟩) _
        (Submodule.subset_span ⟨K, hK, rfl⟩)
    let pairCnt : C_n → ℕ := fun g ↦
      ((K.toFinset ×ˢ K.toFinset).filter fun q : C_n × C_n ↦ q.1⁻¹ * q.2 = g).card
    have hW_coeff : ∀ g : C_n, W.coeff g = (pairCnt g : ℂ) := fun g ↦ by
      dsimp only [W]
      rw [coeff_setSum_mul_eq_card_filter]
      congr 1
      refine Finset.card_bij (fun q _ ↦ (q.1⁻¹, q.2))
        (fun q hq ↦ by
          obtain ⟨hq12, hmul⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq12
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Set.mem_toFinset.mpr (Set.mem_inv.mp (Set.mem_toFinset.mp hq1)), hq2⟩, ?_⟩
          simpa using hmul)
        (fun q₁ _ q₂ _ h ↦ Prod.ext (inv_injective (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
        (fun q hq ↦ by
          obtain ⟨hq12, hmul⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq12
          exact ⟨(q.1⁻¹, q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Set.mem_toFinset.mpr (Set.inv_mem_inv.mpr (Set.mem_toFinset.mp hq1)), hq2⟩, hmul⟩,
            by simp⟩)
    have hpair_const : ∀ g₁ ∈ S, ∀ g₂ ∈ S, pairCnt g₁ = pairCnt g₂ := fun g₁ hg₁ g₂ hg₂ ↦ by
      have hc := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hW_mem S hS_mem g₁ hg₁ g₂ hg₂
      rw [hW_coeff, hW_coeff] at hc
      exact Nat.cast_injective hc
    -- Pick a generator `g_P ∈ P \ {1} ⊆ S` to define `c_K := pairCnt g_P`:
    have hgP_mem : zmodLayerGen n p ∈ (P : Set C_n) \ {1} := by
      have hord := mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hp_n)
      refine ⟨?_, fun h1 ↦ by rw [h1, orderOf_one] at hord; omega⟩
      dsimp only [P]
      rw [SetLike.mem_coe, mem_zmodSubgroup_iff]
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hord)
    let c_K := pairCnt (zmodLayerGen n p)
    have hpair_eq_cK : ∀ g ∈ S, pairCnt g = c_K := fun g hg ↦
      hpair_const g hg _ ⟨hPM₁ hgP_mem.1, hgP_mem.2⟩
    let _ : Fintype S := Fintype.ofFinite S
    have hM₁_scard : Set.ncard (M₁ : Set C_n) = m₁ :=
      (Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans hM₁_card
    have hP_scard : Set.ncard (P : Set C_n) = p :=
      (Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card
    have hS_card : S.toFinset.card = k * p - 1 := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      dsimp only [S]
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr M₁.one_mem), Set.ncard_singleton,
        hM₁_scard, hk_mul]
    -- Count pairs `(x, y) ∈ K × K` with `x⁻¹ * y ∈ S`:
    have hsum_S : (k * p - 1) * c_K = K.toFinset.card * (s_K - 1) := by
      have lhs_eq : ∑ g ∈ S.toFinset, pairCnt g = (k * p - 1) * c_K := by
        rw [Finset.sum_congr rfl fun g hg ↦ hpair_eq_cK g (Set.mem_toFinset.mp hg),
          Finset.sum_const, hS_card, smul_eq_mul]
      rw [← lhs_eq]
      dsimp only [pairCnt]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_product]
      have hx_term : ∀ x ∈ K.toFinset,
          ∑ y ∈ K.toFinset, (∑ g ∈ S.toFinset, if x⁻¹ * y = g then 1 else 0) = s_K - 1 := by
        intro x hx
        have hxK := Set.mem_toFinset.mp hx
        have hy_ite : ∀ y ∈ K.toFinset,
            (∑ g ∈ S.toFinset, if x⁻¹ * y = g then 1 else 0) =
              if y ∈ (K ∩ (fun h ↦ x * h) '' (M₁ : Set C_n)) \ {x} then 1 else 0 := by
          intro y hy
          have hyK := Set.mem_toFinset.mp hy
          simp_rw [eq_comm (a := x⁻¹ * y), Finset.sum_ite_eq', Set.mem_toFinset]
          have hiff_mem : (x⁻¹ * y ∈ S) ↔
              y ∈ (K ∩ (fun h ↦ x * h) '' (M₁ : Set C_n)) \ {x} := by
            constructor
            · intro hmem
              exact ⟨⟨hyK, x⁻¹ * y, hmem.1, by group⟩, fun hyx ↦ hmem.2
                (by rw [Set.mem_singleton_iff.mp hyx, inv_mul_cancel]; exact Set.mem_singleton 1)⟩
            · rintro ⟨⟨_, h, hhM, rfl⟩, hne⟩
              refine ⟨by simpa using hhM, fun h1 ↦ hne ?_⟩
              have hh1 : h = 1 := by simpa using h1
              simp [hh1]
          exact if_congr hiff_mem rfl rfl
        rw [Finset.sum_congr rfl hy_ite, ← Finset.card_filter]
        let C_x := (K ∩ (fun h ↦ x * h) '' (M₁ : Set C_n)) \ {x}
        let _ : Fintype C_x := Fintype.ofFinite C_x
        have hfilt_eq : K.toFinset.filter (· ∈ C_x) = C_x.toFinset := by
          ext y; simp only [Finset.mem_filter, Set.mem_toFinset, C_x, Set.mem_sdiff,
            Set.mem_inter_iff]; tauto
        rw [hfilt_eq, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        dsimp only [C_x]
        have hsub_x : ({x} : Set C_n) ⊆ K ∩ (fun h ↦ x * h) '' (M₁ : Set C_n) :=
          Set.singleton_subset_iff.mpr ⟨hxK, ⟨1, M₁.one_mem, mul_one x⟩⟩
        rw [Set.ncard_sdiff hsub_x, Set.ncard_singleton,
          card_inter_coset_eq_of_isSupernormal hM₁_sup hK hxK hx₀]
      rw [Finset.sum_congr rfl hx_term, Finset.sum_const, smul_eq_mul]
    -- Count pairs `(x, y) ∈ K × K` with `x⁻¹ * y ∈ P \ {1}`:
    let P_nz : Set C_n := (P : Set C_n) \ {1}
    let _ : Fintype P_nz := Fintype.ofFinite P_nz
    have hPnz_card : P_nz.toFinset.card = p - 1 := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      dsimp only [P_nz]
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr P.one_mem), Set.ncard_singleton, hP_scard]
    have hsum_P_raw : (p - 1) * c_K = ∑ x ∈ K.toFinset, (b x - 1) := by
      have lhs_eq : ∑ g ∈ P_nz.toFinset, pairCnt g = (p - 1) * c_K := by
        have hterm : ∀ g ∈ P_nz.toFinset, pairCnt g = c_K := fun g hg ↦ by
          have hg' : g ∈ P_nz := Set.mem_toFinset.mp hg
          exact hpair_eq_cK g ⟨hPM₁ hg'.1, hg'.2⟩
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hPnz_card, smul_eq_mul]
      rw [← lhs_eq]; dsimp only [pairCnt]; simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxK := Set.mem_toFinset.mp hx
      have hy_ite : ∀ y ∈ K.toFinset,
          (∑ g ∈ P_nz.toFinset, if x⁻¹ * y = g then 1 else 0) =
            if y ∈ (K ∩ (fun h ↦ x * h) '' (P : Set C_n)) \ {x} then 1 else 0 := by
        intro y hy
        have hyK := Set.mem_toFinset.mp hy
        simp_rw [eq_comm (a := x⁻¹ * y), Finset.sum_ite_eq', Set.mem_toFinset]
        have hiff_mem : (x⁻¹ * y ∈ P_nz) ↔
            y ∈ (K ∩ (fun h ↦ x * h) '' (P : Set C_n)) \ {x} := by
          constructor
          · intro hmem
            exact ⟨⟨hyK, x⁻¹ * y, hmem.1, by group⟩, fun hyx ↦ hmem.2
              (by rw [Set.mem_singleton_iff.mp hyx, inv_mul_cancel]; exact Set.mem_singleton 1)⟩
          · rintro ⟨⟨_, h, hhP, rfl⟩, hne⟩
            refine ⟨by simpa using hhP, fun h1 ↦ hne ?_⟩
            have hh1 : h = 1 := by simpa using h1
            simp [hh1]
        exact if_congr hiff_mem rfl rfl
      rw [Finset.sum_congr rfl hy_ite, ← Finset.card_filter]
      let D_x := (K ∩ (fun h ↦ x * h) '' (P : Set C_n)) \ {x}
      let _ : Fintype D_x := Fintype.ofFinite D_x
      have hfilt_eq : K.toFinset.filter (· ∈ D_x) = D_x.toFinset := by
        ext y; simp only [Finset.mem_filter, Set.mem_toFinset, D_x, Set.mem_sdiff,
          Set.mem_inter_iff]; tauto
      rw [hfilt_eq, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      dsimp only [D_x, b]
      have hsub_x : ({x} : Set C_n) ⊆ K ∩ (fun h ↦ x * h) '' (P : Set C_n) :=
        Set.singleton_subset_iff.mpr ⟨hxK, ⟨1, P.one_mem, mul_one x⟩⟩
      rw [Set.ncard_sdiff hsub_x, Set.ncard_singleton]
    -- Double-sum `∑ z ∈ K, ∑ x ∈ K ∩ z M₁, (b x - 1)` to get `s_K * (p - 1) * c_K`:
    have hcoset_sum_b : ∀ z ∈ K,
        ∑ x ∈ K.toFinset.filter (fun x ↦ x ∈ (fun h ↦ z * h) '' (M₁ : Set C_n)), (b x - 1) =
          r * p * (p - 1) + s₁ * (s₁ - 1) := by
      intro z hz
      rcases hcoset_profile z hz with hall | ⟨y, hyCM, hby, _, h_in, h_out⟩
      · exfalso
        have hz_card : Set.ncard (K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)) = s_K :=
          card_inter_coset_eq_of_isSupernormal hM₁_sup hK hz hx₀
        -- Every `w` in `C_z := K ∩ z M₁` has `b w = p`, so `P` acts on `C_z`, giving `p ∣ s_K`:
        let C_z := K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)
        have hCz_inv : ∀ w ∈ C_z, ∀ h ∈ P, w * h ∈ C_z := by
          rintro w hw h hhP
          have hwhK := hP_coset_sub w hw.1 (hall w hw) ⟨h, hhP, rfl⟩
          rcases hw.2 with ⟨mw, hmw, rfl⟩
          exact ⟨hwhK, mw * h, M₁.mul_mem hmw (hPM₁ hhP), by group⟩
        have hp_dvd_s : p ∣ s_K := by
          rw [← hz_card, ← hP_card]
          exact card_subgroup_dvd_ncard_of_mul_mem P hCz_inv
        exact hs₁_ne0 (Nat.dvd_iff_mod_eq_zero.mp hp_dvd_s)
      · let F_z := K.toFinset.filter (fun x ↦ x ∈ (fun h ↦ z * h) '' (M₁ : Set C_n))
        let F_in := F_z.filter (fun x ↦ x ∈ (fun h ↦ y * h) '' (P : Set C_n))
        let F_out := F_z.filter (fun x ↦ x ∉ (fun h ↦ y * h) '' (P : Set C_n))
        have hF_union : F_z = F_in ∪ F_out := (Finset.filter_union_filter_not_eq _ F_z).symm
        have hF_disj : Disjoint F_in F_out := Finset.disjoint_filter_filter_not F_z F_z _
        have hFz_card : F_z.card = s_K := by
          let C_z := K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)
          let _ : Fintype C_z := Fintype.ofFinite C_z
          have heq : F_z = C_z.toFinset := by
            ext w; simp only [F_z, Finset.mem_filter, Set.mem_toFinset, C_z, Set.mem_inter_iff]
          rw [heq, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          exact card_inter_coset_eq_of_isSupernormal hM₁_sup hK hz hx₀
        have hFin_card : F_in.card = s₁ := by
          let C_y := K ∩ (fun h ↦ y * h) '' (P : Set C_n)
          let _ : Fintype C_y := Fintype.ofFinite C_y
          have hsub_y : (fun h ↦ y * h) '' (P : Set C_n) ⊆ (fun h ↦ z * h) '' (M₁ : Set C_n) := by
            rcases hyCM.2 with ⟨my, hmy, rfl⟩
            rintro _ ⟨h, hhP, rfl⟩; exact ⟨my * h, M₁.mul_mem hmy (hPM₁ hhP), by group⟩
          have heq : F_in = C_y.toFinset := by
            ext w
            simp only [F_in, F_z, Finset.mem_filter, Set.mem_toFinset, C_y, Set.mem_inter_iff]
            exact ⟨fun ⟨⟨hwK, _⟩, hwP⟩ ↦ ⟨hwK, hwP⟩, fun ⟨hwK, hwP⟩ ↦ ⟨⟨hwK, hsub_y hwP⟩, hwP⟩⟩
          rw [heq, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          exact hby
        have hFout_card : F_out.card = r * p := by
          have h1 : F_z.card = F_in.card + F_out.card := by
            rw [hF_union, Finset.card_union_of_disjoint hF_disj]
          omega
        change ∑ x ∈ F_z, (b x - 1) = _
        rw [hF_union, Finset.sum_union hF_disj]
        have hsum1 : ∑ x ∈ F_in, (b x - 1) = s₁ * (s₁ - 1) := by
          have h1 : ∀ x ∈ F_in, b x - 1 = s₁ - 1 := fun x hx ↦ by
            obtain ⟨hxFz, hxP⟩ := Finset.mem_filter.mp hx
            obtain ⟨hxK, hxM⟩ := Finset.mem_filter.mp hxFz
            rw [h_in x ⟨Set.mem_toFinset.mp hxK, hxM⟩ hxP]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, hFin_card, smul_eq_mul]
        have hsum2 : ∑ x ∈ F_out, (b x - 1) = r * p * (p - 1) := by
          have h1 : ∀ x ∈ F_out, b x - 1 = p - 1 := fun x hx ↦ by
            obtain ⟨hxFz, hxP⟩ := Finset.mem_filter.mp hx
            obtain ⟨hxK, hxM⟩ := Finset.mem_filter.mp hxFz
            rw [h_out x ⟨Set.mem_toFinset.mp hxK, hxM⟩ hxP]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, hFout_card, smul_eq_mul]
        rw [hsum1, hsum2, add_comm]
    have hdouble : K.toFinset.card * (r * p * (p - 1) + s₁ * (s₁ - 1)) =
        s_K * ((p - 1) * c_K) := by
      have lhs_eq : ∑ z ∈ K.toFinset,
          ∑ x ∈ K.toFinset.filter (fun x ↦ x ∈ (fun h ↦ z * h) '' (M₁ : Set C_n)), (b x - 1) =
          K.toFinset.card * (r * p * (p - 1) + s₁ * (s₁ - 1)) := by
        rw [Finset.sum_congr rfl fun z hz ↦ hcoset_sum_b z (Set.mem_toFinset.mp hz),
          Finset.sum_const, smul_eq_mul]
      rw [← lhs_eq, hsum_P_raw]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have hx_cnt : ∀ x ∈ K.toFinset,
          (∑ z ∈ K.toFinset, if x ∈ (fun h ↦ z * h) '' (M₁ : Set C_n) then b x - 1 else 0) =
            s_K * (b x - 1) := fun x hx ↦ by
        have hxK := Set.mem_toFinset.mp hx
        have hsymm : ∀ z : C_n,
            (x ∈ (fun h ↦ z * h) '' (M₁ : Set C_n)) ↔ z ∈ (fun h ↦ x * h) '' (M₁ : Set C_n) :=
          fun z ↦
            ⟨fun ⟨h, hhM, hzh⟩ ↦
              ⟨h⁻¹, M₁.inv_mem hhM, by dsimp only at hzh ⊢; rw [← hzh]; group⟩,
             fun ⟨h, hhM, hxh⟩ ↦
              ⟨h⁻¹, M₁.inv_mem hhM, by dsimp only at hxh ⊢; rw [← hxh]; group⟩⟩
        rw [Finset.sum_congr rfl fun z _ ↦ if_congr (hsymm z) rfl rfl]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        let C_x := K ∩ (fun h ↦ x * h) '' (M₁ : Set C_n)
        let _ : Fintype C_x := Fintype.ofFinite C_x
        have heq : K.toFinset.filter (fun z ↦ z ∈ (fun h ↦ x * h) '' (M₁ : Set C_n)) =
            C_x.toFinset := by
          ext z; simp only [Finset.mem_filter, Set.mem_toFinset, C_x, Set.mem_inter_iff]
        rw [heq, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact card_inter_coset_eq_of_isSupernormal hM₁_sup hK hxK hx₀
      rw [Finset.sum_congr rfl hx_cnt, ← Finset.mul_sum]
    -- Apply `coset_variance_nonneg`:
    have hK_card_pos : 0 < K.toFinset.card := Finset.card_pos.mpr ⟨x₀, Set.mem_toFinset.mpr hx₀⟩
    have hF_zero : (p : ℤ) * (((k : ℤ) - 1) * (s₁ : ℤ) * ((s₁ : ℤ) - 1) +
        (r : ℤ) * ((p : ℤ) - 1) * (((k : ℤ) - (r : ℤ)) * (p : ℤ) - 2 * (s₁ : ℤ))) = 0 := by
      have h1 : (K.toFinset.card : ℤ) * ((r * p * (p - 1) + s₁ * (s₁ - 1) : ℕ) : ℤ) =
          (s_K : ℤ) * (((p - 1 : ℕ) : ℤ) * (c_K : ℤ)) := by exact_mod_cast hdouble
      have h2 : (((k * p - 1 : ℕ) : ℤ)) * (c_K : ℤ) =
          (K.toFinset.card : ℤ) * (((s_K - 1 : ℕ) : ℤ)) := by exact_mod_cast hsum_S
      have hp2 := hp.two_le
      have hs₁1 : 1 ≤ s₁ := by omega
      have hkp1 : 1 ≤ k * p := by nlinarith
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.pos,
        Nat.cast_sub hs₁1, Nat.cast_one] at h1
      rw [Nat.cast_sub hkp1, Nat.cast_mul, Nat.cast_sub hs_pos, Nat.cast_one] at h2
      have hrs_z : (s_K : ℤ) = (r : ℤ) * (p : ℤ) + (s₁ : ℤ) := by exact_mod_cast hrs_eq.symm
      have hprod0 : (K.toFinset.card : ℤ) *
          ((p : ℤ) * (((k : ℤ) - 1) * (s₁ : ℤ) * ((s₁ : ℤ) - 1) +
            (r : ℤ) * ((p : ℤ) - 1) * (((k : ℤ) - (r : ℤ)) * (p : ℤ) - 2 * (s₁ : ℤ)))) = 0 := by
        calc (K.toFinset.card : ℤ) *
              ((p : ℤ) * (((k : ℤ) - 1) * (s₁ : ℤ) * ((s₁ : ℤ) - 1) +
                (r : ℤ) * ((p : ℤ) - 1) * (((k : ℤ) - (r : ℤ)) * (p : ℤ) - 2 * (s₁ : ℤ))))
            = ((k : ℤ) * (p : ℤ) - 1) *
                ((K.toFinset.card : ℤ) *
                  ((r : ℤ) * (p : ℤ) * ((p : ℤ) - 1) + (s₁ : ℤ) * ((s₁ : ℤ) - 1))) -
              (s_K : ℤ) * ((p : ℤ) - 1) * ((K.toFinset.card : ℤ) * ((s_K : ℤ) - 1)) := by
              rw [hrs_z]; ring
          _ = ((k : ℤ) * (p : ℤ) - 1) * ((s_K : ℤ) * (((p : ℤ) - 1) * (c_K : ℤ))) -
              (s_K : ℤ) * ((p : ℤ) - 1) * ((((k : ℤ) * (p : ℤ) - 1)) * (c_K : ℤ)) := by
              rw [h1, ← h2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hprod0).resolve_left (by positivity)
    have hiff := (coset_variance_nonneg hk2 hp.two_le hr_le hs₁_lt
      (hrs_eq.symm ▸ hs_pos) (hk_mul.symm ▸ hrs_eq.symm ▸ hs_le)).2.mp hF_zero
    rwa [hrs_eq, hk_mul] at hiff

/-! ### 3. Direct-Product Structure on `M₁ ⊔ Q₁` and Exclusion of `E = 1` -/

private theorem superclasses_in_coprime_sup {n m₁ q₁ q_cop : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hm₁4 : 4 ≤ m₁) (hcomp_m₁ : ¬ m₁.Prime) (hm₁_dvd : m₁ ∣ n) (hq_dvd : q_cop ∣ n)
    (hq₁_q : q₁ ∣ q_cop) (hcop : m₁.Coprime q_cop)
    (hM₁_sup : 𝒯.IsSupernormal (zmodSubgroup n m₁))
    (hQ₁_sup : 𝒯.IsSupernormal (zmodSubgroup n q₁))
    (hmin : ∀ H : Subgroup (Multiplicative (ZMod n)),
      𝒯.IsSupernormal H → H ≠ ⊥ → H ≤ zmodSubgroup n m₁ → H = zmodSubgroup n m₁)
    (hS_mem : ((zmodSubgroup n m₁ : Set (Multiplicative (ZMod n))) \ {1}) ∈ 𝒯.superclasses) :
    (∀ K ∈ 𝒯.superclasses, K ⊆ (zmodSubgroup n (m₁ * q₁) : Set (Multiplicative (ZMod n))) →
      K ⊆ (zmodSubgroup n q₁ : Set (Multiplicative (ZMod n))) ∨
      ∃ L ∈ 𝒯.superclasses, L ⊆ (zmodSubgroup n q₁ : Set (Multiplicative (ZMod n))) ∧
        K = ((zmodSubgroup n m₁ : Set (Multiplicative (ZMod n))) \ {1}) * L) ∧
    (¬ 𝒯.IsNontrivialDirectProduct → zmodSubgroup n m₁ ≠ ⊤ →
      zmodSubgroup n (m₁ * q₁) ≠ ⊤) := by
  classical
  let C_n := Multiplicative (ZMod n)
  let M₁ := zmodSubgroup n m₁
  let Q₁ := zmodSubgroup n q₁
  let S : Set C_n := (M₁ : Set C_n) \ {1}
  have hq₁_dvd : q₁ ∣ n := dvd_trans hq₁_q hq_dvd
  have hcop₁ : m₁.Coprime q₁ := hcop.coprime_dvd_right hq₁_q
  obtain ⟨hinf, hsup, hbij⟩ := inf_and_sup_zmodSubgroup_coprime hm₁_dvd hq₁_dvd hcop₁
  have hpart : ∀ K ∈ 𝒯.superclasses, K ⊆ (zmodSubgroup n (m₁ * q₁) : Set C_n) →
      K ⊆ (Q₁ : Set C_n) ∨ ∃ L ∈ 𝒯.superclasses, L ⊆ (Q₁ : Set C_n) ∧ K = S * L := by
    intro K hK hK_sub
    by_cases hKQ : K ⊆ (Q₁ : Set C_n)
    · exact Or.inl hKQ
    · right
      have hdisj_Q : Disjoint K (Q₁ : Set C_n) :=
        (SupercharacterTheory.subset_or_disjoint_of_isSupernormal hQ₁_sup hK).resolve_left hKQ
      by_cases hKM : K ⊆ (M₁ : Set C_n)
      · refine ⟨{1}, 𝒯.singleton_one_mem_superclasses,
          Set.singleton_subset_iff.mpr Q₁.one_mem, ?_⟩
        obtain ⟨z₀, hz₀⟩ := 𝒯.nonempty_of_mem_superclasses hK
        have hz₀1 : z₀ ≠ 1 := fun h1 ↦ Set.disjoint_left.mp hdisj_Q hz₀ (h1 ▸ Q₁.one_mem)
        have hKS : K = S := Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
          hK hz₀ hS_mem ⟨hKM hz₀, hz₀1⟩
        ext x; simp [hKS]
      · obtain ⟨z₀, hz₀K⟩ := 𝒯.nonempty_of_mem_superclasses hK
        obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hbij.2 ⟨z₀, hK_sub hz₀K⟩
        have hz₀_eq : x₀.val * y₀.val = z₀ := congrArg Subtype.val hxy₀
        let L := zmodSuperclassOf 𝒯 y₀.val
        have hL_mem : L ∈ 𝒯.superclasses := zmodSuperclassOf_mem 𝒯 y₀.val
        have hy₀L : y₀.val ∈ L := self_mem_zmodSuperclassOf 𝒯 y₀.val
        have hL_sub_Q : L ⊆ (Q₁ : Set C_n) :=
          (SupercharacterTheory.subset_or_disjoint_of_isSupernormal hQ₁_sup hL_mem).resolve_right
            (Set.not_disjoint_iff.mpr ⟨y₀.val, hy₀L, y₀.property⟩)
        -- `U_ML := {g | (setSum ℂ M₁ * setSum ℂ L).coeff g ≠ 0}` contains `z₀`, so `K ⊆ S * L`:
        let U_ML : Set C_n := {g : C_n | (setSum ℂ (M₁ : Set C_n) * setSum ℂ L).coeff g ≠ 0}
        have hU_ML : IsSuperclassUnion 𝒯 U_ML :=
          isSuperclassUnion_levelSet
            ((isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
              (isSuperclassUnion_iff_setSum_mem.mp
                (isSupernormal_iff_isSuperclassUnion.mp hM₁_sup)) _
              (Submodule.subset_span ⟨L, hL_mem, rfl⟩)) (· ≠ 0)
        have hz₀_UML : z₀ ∈ U_ML :=
          hz₀_eq ▸ coeff_setSum_mul_ne_zero_of_mem x₀.property hy₀L
        have hK_UML : K ⊆ U_ML := hU_ML.subset_of_inter_nonempty hK ⟨z₀, hz₀K, hz₀_UML⟩
        have hK_SL : K ⊆ S * L := fun z hz ↦ by
          obtain ⟨m, hm, l, hl, rfl⟩ := exists_mem_mul_of_coeff_setSum_mul_ne_zero (hK_UML hz)
          refine ⟨m, ⟨hm, fun hm1 ↦ ?_⟩, l, hl, rfl⟩
          rw [hm1, one_mul] at hz
          exact Set.disjoint_left.mp hdisj_Q hz (hL_sub_Q hl)
        have hK_H₁ : K ⊆ (zmodSubgroup n (m₁ * q_cop) : Set C_n) := fun z hz ↦ by
          have hz' := hK_sub hz
          rw [SetLike.mem_coe, mem_zmodSubgroup_iff] at hz' ⊢
          obtain ⟨t, rfl⟩ := hq₁_q
          calc z ^ (m₁ * (q₁ * t)) = (z ^ (m₁ * q₁)) ^ t := by rw [← mul_assoc, pow_mul]
            _ = 1 := by rw [hz', one_pow]
        have hs_or := coprime_coset_inter_card hm₁4 hcomp_m₁ hm₁_dvd hcop hM₁_sup hmin hS_mem hK
          hK_H₁ hz₀K
        let s_K := Set.ncard (K ∩ (fun h ↦ z₀ * h) '' (M₁ : Set C_n))
        have hs_ne_m₁ : s_K ≠ m₁ := fun hEq ↦ by
          have hc : Set.ncard ((fun h ↦ z₀ * h) '' (M₁ : Set C_n)) = m₁ :=
            (Set.ncard_image_of_injective _ (mul_right_injective z₀)).trans
              ((Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans (card_zmodSubgroup hm₁_dvd))
          have hcos := Set.eq_of_subset_of_ncard_le Set.inter_subset_right (hc.symm ▸ hEq.ge)
          have hy₀_in : y₀.val ∈ (fun h ↦ z₀ * h) '' (M₁ : Set C_n) :=
            ⟨x₀.val⁻¹, M₁.inv_mem x₀.property, by
              dsimp only; rw [← hz₀_eq, mul_comm x₀.val y₀.val]; group⟩
          rw [← hcos] at hy₀_in
          exact Set.disjoint_left.mp hdisj_Q hy₀_in.1 y₀.property
        -- Exclude `s_K = 1`:
        have hs_ne1 : s_K ≠ 1 := fun hs1 ↦ by
          -- First show every `x ∈ S` appears as the `M₁`-component of some element of `K`:
          let Z₁ := setSum ℂ K * setSum ℂ L⁻¹
          have hZ₁_mem : Z₁ ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
            (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
              (Submodule.subset_span ⟨K, hK, rfl⟩) _
              (Submodule.subset_span ⟨L⁻¹, inv_mem_superclasses hL_mem, rfl⟩)
          have hx₀_S : x₀.val ∈ S :=
            ⟨x₀.property, fun hx1 ↦ Set.disjoint_left.mp hdisj_Q hz₀K
              (by rw [← hz₀_eq, hx1, one_mul]; exact y₀.property)⟩
          have hZ₁_x₀ : Z₁.coeff x₀.val ≠ 0 := by
            have hmul : z₀ * y₀.val⁻¹ = x₀.val := by rw [← hz₀_eq]; group
            exact hmul ▸ coeff_setSum_mul_ne_zero_of_mem hz₀K (Set.inv_mem_inv.mpr hy₀L)
          let g_m := zmodLayerGen n m₁
          have hgm_ord : orderOf g_m = m₁ :=
            mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hm₁_dvd)
          have hgm_S : g_m ∈ S :=
            ⟨by dsimp only [M₁]; rw [SetLike.mem_coe, mem_zmodSubgroup_iff]
                exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hgm_ord),
             fun h1 ↦ by rw [h1, orderOf_one] at hgm_ord; omega⟩
          have hZ₁_gm : Z₁.coeff g_m ≠ 0 := by
            rw [← (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hZ₁_mem S hS_mem
              x₀.val hx₀_S g_m hgm_S]
            exact hZ₁_x₀
          obtain ⟨z₁, hz₁K, l₁_inv, hl₁_inv, hzl_eq⟩ :=
            exists_mem_mul_of_coeff_setSum_mul_ne_zero hZ₁_gm
          obtain ⟨x₁, hx₁S, y₁, hy₁L, rfl⟩ := hK_SL hz₁K
          dsimp only at hzl_eq
          have hl₁L : l₁_inv⁻¹ ∈ L := Set.mem_inv.mp hl₁_inv
          have hpair_eq : (⟨x₁, hx₁S.1⟩ : M₁) = ⟨g_m, hgm_S.1⟩ ∧
              (⟨y₁, hL_sub_Q hy₁L⟩ : Q₁) = ⟨l₁_inv⁻¹, hL_sub_Q hl₁L⟩ := by
            have hm1 : x₁ * y₁ = g_m * l₁_inv⁻¹ := by rw [← hzl_eq]; group
            exact Prod.ext_iff.mp
              (@hbij.1 (⟨x₁, hx₁S.1⟩, ⟨y₁, hL_sub_Q hy₁L⟩)
                (⟨g_m, hgm_S.1⟩, ⟨l₁_inv⁻¹, hL_sub_Q hl₁L⟩) (Subtype.ext hm1))
          have hx₁_gm : x₁ = g_m := congrArg Subtype.val hpair_eq.1
          subst hx₁_gm
          let p := m₁.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          have hp_m₁ : p ∣ m₁ := Nat.minFac_dvd m₁
          let k := m₁ / p
          have hk_mul : k * p = m₁ := Nat.div_mul_cancel hp_m₁
          have hk2 : 2 ≤ k := by
            have hk0 : 0 < k := Nat.pos_of_mul_pos_right (by omega : 0 < k * p)
            by_contra hlt; have hk1 : k = 1 := by omega
            rw [hk1, one_mul] at hk_mul; exact hcomp_m₁ (hk_mul ▸ hp)
          let P := zmodSubgroup n p
          have hPM₁ : P ≤ M₁ := fun w hw ↦ by
            dsimp only [P, M₁] at hw ⊢
            rw [mem_zmodSubgroup_iff, ← hk_mul, mul_comm, pow_mul,
              (mem_zmodSubgroup_iff _ _ _).mp hw, one_pow]
          have hP_card : Nat.card P = p := card_zmodSubgroup (dvd_trans hp_m₁ hm₁_dvd)
          have hz₁_cardM : Set.ncard (K ∩ (fun h ↦ (g_m * y₁) * h) '' (M₁ : Set C_n)) = 1 :=
            (card_inter_coset_eq_of_isSupernormal hM₁_sup hK hz₁K hz₀K).trans hs1
          have hz₁_cardP : Set.ncard (K ∩ (fun h ↦ (g_m * y₁) * h) '' (P : Set C_n)) ≤ 1 :=
            hz₁_cardM ▸ Set.ncard_le_ncard (Set.inter_subset_inter_right K
              (Set.image_mono hPM₁))
          have hz₁_posP : 0 < Set.ncard (K ∩ (fun h ↦ (g_m * y₁) * h) '' (P : Set C_n)) :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨g_m * y₁, hz₁K, 1, P.one_mem, mul_one _⟩
          have hz₁p_F : (g_m * y₁) ^ p ∈ pPowFlat p K :=
            (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
              (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) K (g_m * y₁)).mpr
              ⟨hz₁_posP, lt_of_le_of_lt hz₁_cardP hp.one_lt⟩
          let U_FQ : Set C_n :=
            {g : C_n | (setSum ℂ (pPowFlat p K) * setSum ℂ (Q₁ : Set C_n)).coeff g ≠ 0}
          have hUFQ : IsSuperclassUnion 𝒯 U_FQ :=
            isSuperclassUnion_levelSet
              ((isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
                (isSuperclassUnion_iff_setSum_mem.mp
                  (isSuperclassUnion_pPowFlat hp (isSuperclassUnion_of_mem_superclasses hK))) _
                (isSuperclassUnion_iff_setSum_mem.mp
                  (isSupernormal_iff_isSuperclassUnion.mp hQ₁_sup))) (· ≠ 0)
          have hgmp_UFQ : g_m ^ p ∈ U_FQ := by
            have hmul : (g_m * y₁) ^ p * (y₁ ^ p)⁻¹ = g_m ^ p := by rw [mul_pow]; group
            exact hmul ▸ coeff_setSum_mul_ne_zero_of_mem hz₁p_F
              (Q₁.inv_mem (Q₁.pow_mem (hL_sub_Q hy₁L) p))
          have hgmp_S : g_m ^ p ∈ S := ⟨M₁.pow_mem hgm_S.1 p, fun h1 ↦ by
            have hd := hgm_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1
            have hle := Nat.le_of_dvd hp.pos hd
            nlinarith [hk_mul, hk2, hp.two_le]⟩
          have hgm_UFQ : g_m ∈ U_FQ :=
            (hUFQ.subset_of_inter_nonempty hS_mem ⟨g_m ^ p, hgmp_S, hgmp_UFQ⟩) hgm_S
          obtain ⟨w, hwF, q, hqQ, hwq⟩ := exists_mem_mul_of_coeff_setSum_mul_ne_zero hgm_UFQ
          obtain ⟨z₂, hz₂K, rfl⟩ := pPowFlat_subset_pow p K hwF
          obtain ⟨x₂, hx₂S, y₂, hy₂L, rfl⟩ := hK_SL hz₂K
          dsimp only at hwq
          have hpair2 : (⟨x₂ ^ p, M₁.pow_mem hx₂S.1 p⟩ : M₁) = ⟨g_m, hgm_S.1⟩ ∧
              (⟨y₂ ^ p * q, Q₁.mul_mem (Q₁.pow_mem (hL_sub_Q hy₂L) p) hqQ⟩ : Q₁) = 1 := by
            refine Prod.ext_iff.mp
              (@hbij.1 (⟨x₂ ^ p, M₁.pow_mem hx₂S.1 p⟩,
                ⟨y₂ ^ p * q, Q₁.mul_mem (Q₁.pow_mem (hL_sub_Q hy₂L) p) hqQ⟩)
                (⟨g_m, hgm_S.1⟩, 1) (Subtype.ext ?_))
            dsimp only at hwq ⊢
            rw [Subgroup.coe_one, mul_one, ← hwq, mul_pow, mul_assoc]
          have hgmk : g_m ^ k = 1 := by
            have hx2_eq : x₂ ^ p = g_m := congrArg Subtype.val hpair2.1
            rw [← hx2_eq, ← pow_mul, mul_comm p k, hk_mul]
            exact (mem_zmodSubgroup_iff _ _ _).mp hx₂S.1
          have hd_k := hgm_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hgmk
          have hle_k := Nat.le_of_dvd (by omega) hd_k
          nlinarith [hk_mul, hk2, hp.two_le]
        have hs_eq : s_K = m₁ - 1 :=
          hs_or.elim (fun h1 ↦ absurd h1 hs_ne1) (fun h ↦ h.elim id fun h3 ↦ absurd h3 hs_ne_m₁)
        -- Now `Z₂ := setSum ℂ M₁ * setSum ℂ K` is nonzero on `y₀ ∈ L`, hence on all `y ∈ L`:
        let Z₂ := setSum ℂ (M₁ : Set C_n) * setSum ℂ K
        have hZ₂_mem : Z₂ ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
          (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
            (isSuperclassUnion_iff_setSum_mem.mp
              (isSupernormal_iff_isSuperclassUnion.mp hM₁_sup)) _
            (Submodule.subset_span ⟨K, hK, rfl⟩)
        have hZ₂_y₀ : Z₂.coeff y₀.val ≠ 0 := by
          have hmul : x₀.val⁻¹ * z₀ = y₀.val := by rw [← hz₀_eq]; group
          exact hmul ▸ coeff_setSum_mul_ne_zero_of_mem (M₁.inv_mem x₀.property) hz₀K
        refine ⟨L, hL_mem, hL_sub_Q, Set.Subset.antisymm hK_SL ?_⟩
        rintro _ ⟨x, hxS, y, hyL, rfl⟩
        have hZ₂_y : Z₂.coeff y ≠ 0 := by
          rwa [← (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hZ₂_mem L hL_mem
            y₀.val hy₀L y hyL]
        obtain ⟨m₀, hm₀M, z_y, hzyK, hmzy⟩ := exists_mem_mul_of_coeff_setSum_mul_ne_zero hZ₂_y
        have hcos_eq : (fun h ↦ z_y * h) '' (M₁ : Set C_n) =
            (fun h ↦ y * h) '' (M₁ : Set C_n) := by
          ext w; constructor
          · rintro ⟨h, hhM, rfl⟩
            exact ⟨m₀⁻¹ * h, M₁.mul_mem (M₁.inv_mem hm₀M) hhM,
              by dsimp only; rw [← hmzy, mul_comm m₀ z_y]; group⟩
          · rintro ⟨h, hhM, rfl⟩
            exact ⟨m₀ * h, M₁.mul_mem hm₀M hhM,
              by dsimp only; rw [← hmzy, ← mul_assoc, mul_comm z_y m₀]⟩
        have hcard_zy : Set.ncard (K ∩ (fun h ↦ y * h) '' (M₁ : Set C_n)) = m₁ - 1 :=
          hcos_eq ▸ (card_inter_coset_eq_of_isSupernormal hM₁_sup hK hzyK hz₀K).trans hs_eq
        have hsub_yS : K ∩ (fun h ↦ y * h) '' (M₁ : Set C_n) ⊆ (fun h ↦ y * h) '' S := by
          rintro w ⟨hwK, h, hhM, rfl⟩
          refine ⟨h, ⟨hhM, fun hh1 ↦ ?_⟩, rfl⟩
          dsimp only at hwK; rw [hh1, mul_one] at hwK
          exact Set.disjoint_left.mp hdisj_Q hwK (hL_sub_Q hyL)
        have hcard_yS : Set.ncard ((fun h ↦ y * h) '' S) = m₁ - 1 := by
          have hM₁_sc : Set.ncard (M₁ : Set C_n) = m₁ :=
            (Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans (card_zmodSubgroup hm₁_dvd)
          rw [Set.ncard_image_of_injective _ (mul_right_injective y)]
          dsimp only [S]
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr M₁.one_mem), Set.ncard_singleton,
            hM₁_sc]
        have hEq_cos := Set.eq_of_subset_of_ncard_le hsub_yS (hcard_yS.symm ▸ hcard_zy.ge)
        have hxy_in : x * y ∈ (fun h ↦ y * h) '' S := ⟨x, hxS, mul_comm y x⟩
        rw [← hEq_cos] at hxy_in
        exact hxy_in.1
  refine ⟨hpart, fun hnot_prod hM₁_top htop ↦ hnot_prod ?_⟩
  have hQ₁_bot : Q₁ ≠ ⊥ := fun hb ↦ hM₁_top <| by
    dsimp only [Q₁] at hb
    rw [← htop, ← hsup, hb, sup_bot_eq]
  have hnt_M₁ : Nontrivial M₁ := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [card_zmodSubgroup hm₁_dvd]; omega)
  have hnt_Q₁ : Nontrivial Q₁ := (Subgroup.nontrivial_iff_ne_bot Q₁).mpr hQ₁_bot
  let φ_top : M₁ × Q₁ →* zmodSubgroup n (m₁ * q₁) :=
    { toFun := fun p : M₁ × Q₁ ↦ ⟨p.1.val * p.2.val, htop.symm ▸ Set.mem_univ _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q ↦ Subtype.ext (by simp [mul_mul_mul_comm]) }
  let e_top : M₁ × Q₁ ≃* C_n :=
    (MulEquiv.ofBijective φ_top hbij).trans
      ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)
  rw [SupercharacterTheory.isNontrivialDirectProduct_iff]
  refine ⟨M₁, Q₁, hnt_M₁, hnt_Q₁, e_top, SupercharacterTheory.maximal M₁,
    𝒯.restrict Q₁ hQ₁_sup, ?_⟩
  apply SupercharacterTheory.ext_superclasses
  ext K
  rw [SupercharacterTheory.mem_map_superclasses_iff]
  simp only [SupercharacterTheory.mem_prod_superclasses_iff,
    @SupercharacterTheory.maximal_superclasses M₁ _ _ hnt_M₁,
    SupercharacterTheory.restrict_superclasses,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro hK
    rcases hpart K hK (htop.symm ▸ fun _ _ ↦ Set.mem_univ _) with hKQ | ⟨L, hL, hLQ, rfl⟩
    · refine ⟨{(1 : M₁)} ×ˢ ((Subtype.val : Q₁ → C_n) ⁻¹' K),
        ⟨{1}, Or.inl rfl, (Subtype.val : Q₁ → C_n) ⁻¹' K, ?_, rfl⟩, ?_⟩
      · rwa [Set.image_preimage_eq_of_subset (fun x hx ↦ ⟨⟨x, hKQ hx⟩, rfl⟩)]
      · ext z; constructor
        · rintro ⟨⟨x, y⟩, ⟨hx1, hyK⟩, rfl⟩
          have hx_eq : x = 1 := Set.mem_singleton_iff.mp hx1
          change x.val * y.val ∈ K
          rw [hx_eq, Subgroup.coe_one, one_mul]; exact hyK
        · intro hzK
          exact ⟨(1, ⟨z, hKQ hzK⟩), ⟨Set.mem_singleton 1, hzK⟩, one_mul z⟩
    · refine ⟨({(1 : M₁)}ᶜ) ×ˢ ((Subtype.val : Q₁ → C_n) ⁻¹' L),
        ⟨{1}ᶜ, Or.inr rfl, (Subtype.val : Q₁ → C_n) ⁻¹' L, ?_, rfl⟩, ?_⟩
      · rwa [Set.image_preimage_eq_of_subset (fun x hx ↦ ⟨⟨x, hLQ hx⟩, rfl⟩)]
      · ext z; constructor
        · rintro ⟨⟨x, y⟩, ⟨hx1, hyL⟩, rfl⟩
          exact ⟨x.val, ⟨x.property, fun h1 ↦ hx1 (Subtype.ext h1)⟩, y.val, hyL, rfl⟩
        · rintro ⟨x, ⟨hxM, hx1⟩, y, hyL, rfl⟩
          exact ⟨(⟨x, hxM⟩, ⟨y, hLQ hyL⟩), ⟨fun h1 ↦ hx1 (congrArg Subtype.val h1), hyL⟩, rfl⟩
  · rintro ⟨P₀, ⟨K₁, hK₁, K₂, hK₂, rfl⟩, rfl⟩
    rcases hK₁ with rfl | rfl
    · have himg : e_top '' ({(1 : M₁)} ×ˢ K₂) = (Subtype.val : Q₁ → C_n) '' K₂ := by
        ext z; constructor
        · rintro ⟨⟨x, y⟩, ⟨hx1, hy2⟩, rfl⟩
          have hx_eq : x = 1 := Set.mem_singleton_iff.mp hx1
          exact ⟨y, hy2, by change y.val = x.val * y.val; rw [hx_eq, Subgroup.coe_one, one_mul]⟩
        · rintro ⟨y, hy2, rfl⟩
          exact ⟨(1, y), ⟨Set.mem_singleton 1, hy2⟩, one_mul y.val⟩
      rwa [himg]
    · have himg : e_top '' (({(1 : M₁)}ᶜ) ×ˢ K₂) = S * ((Subtype.val : Q₁ → C_n) '' K₂) := by
        ext z; constructor
        · rintro ⟨⟨x, y⟩, ⟨hx1, hy2⟩, rfl⟩
          exact ⟨x.val, ⟨x.property, fun h1 ↦ hx1 (Subtype.ext h1)⟩, y.val, ⟨y, hy2, rfl⟩, rfl⟩
        · rintro ⟨x, ⟨hxM, hx1⟩, _, ⟨y, hy2, rfl⟩, rfl⟩
          exact ⟨(⟨x, hxM⟩, y), ⟨fun h1 ↦ hx1 (congrArg Subtype.val h1), hy2⟩, rfl⟩
      rw [himg]
      obtain ⟨y₀, hy₀⟩ := 𝒯.nonempty_of_mem_superclasses hK₂
      obtain ⟨x₀, hx₀S⟩ : S.Nonempty := by
        refine ⟨zmodLayerGen n m₁, ?_, ?_⟩
        · have ho := mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hm₁_dvd)
          dsimp only [M₁]
          rw [SetLike.mem_coe, mem_zmodSubgroup_iff]
          exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ho)
        · intro h1
          have ho := mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hm₁_dvd)
          rw [h1, orderOf_one] at ho; omega
      obtain ⟨C, ⟨hC, hxyC⟩, -⟩ := 𝒯.isPartition_superclasses.2 (x₀ * y₀)
      have hC_sub : C ⊆ (zmodSubgroup n (m₁ * q₁) : Set C_n) := by
        have hsup_sub : 𝒯.IsSupernormal (zmodSubgroup n (m₁ * q₁)) :=
          hsup ▸ isSupernormal_sup_of_commGroup hM₁_sup hQ₁_sup
        refine (SupercharacterTheory.subset_or_disjoint_of_isSupernormal hsup_sub hC).resolve_right
          ?_
        refine Set.not_disjoint_iff.mpr ⟨x₀ * y₀, hxyC, ?_⟩
        rw [← hsup]
        obtain ⟨y₀', _, rfl⟩ := hy₀
        exact Subgroup.mul_mem _
          ((le_sup_left (a := M₁)) hx₀S.1)
          ((le_sup_right (b := Q₁)) y₀'.property)
      rcases hpart C hC hC_sub with hCQ | ⟨L, hL, hLQ, hCSL⟩
      · exfalso
        have hxyQ := hCQ hxyC
        obtain ⟨y₀', _, rfl⟩ := hy₀
        have hx₀Q : x₀ ∈ Q₁ := by
          have h1 : x₀ = (x₀ * y₀'.val) * y₀'.val⁻¹ := by group
          rw [h1]; exact Q₁.mul_mem hxyQ (Q₁.inv_mem y₀'.property)
        have hx₀1 : x₀ = 1 := Subgroup.mem_bot.mp (hinf ▸ ⟨hx₀S.1, hx₀Q⟩)
        exact hx₀S.2 hx₀1
      · rw [hCSL] at hxyC
        rcases hxyC with ⟨x₁, hx₁S, y₁, hy₁L, heq⟩
        dsimp only at heq
        obtain ⟨y₀', hy₀'K₂, rfl⟩ := hy₀
        have hpair : (⟨x₁, hx₁S.1⟩ : M₁) = ⟨x₀, hx₀S.1⟩ ∧
            (⟨y₁, hLQ hy₁L⟩ : Q₁) = y₀' :=
          Prod.ext_iff.mp
            (@hbij.1 (⟨x₁, hx₁S.1⟩, ⟨y₁, hLQ hy₁L⟩) (⟨x₀, hx₀S.1⟩, y₀') (Subtype.ext heq))
        have hy_eq : y₁ = y₀'.val := congrArg Subtype.val hpair.2
        have hL_eq : (Subtype.val : Q₁ → C_n) '' K₂ = L :=
          Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
            hK₂ ⟨y₀', hy₀'K₂, rfl⟩ hL (hy_eq ▸ hy₁L)
        rw [hL_eq, ← hCSL]
        exact hC

private theorem forall_le_rad_on_H₁ {n m₁ q₁ q_cop : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hm₁4 : 4 ≤ m₁) (hcomp_m₁ : ¬ m₁.Prime) (hm₁_dvd : m₁ ∣ n) (hq_dvd : q_cop ∣ n)
    (hq₁_q : q₁ ∣ q_cop) (hcop : m₁.Coprime q_cop)
    (hM₁_sup : 𝒯.IsSupernormal (zmodSubgroup n m₁))
    (hQ₁_sup : 𝒯.IsSupernormal (zmodSubgroup n q₁))
    (hQ₁_max : ∀ H : Subgroup (Multiplicative (ZMod n)),
      𝒯.IsSupernormal H → H ≤ zmodSubgroup n q_cop → H ≤ zmodSubgroup n q₁)
    (hmin : ∀ H : Subgroup (Multiplicative (ZMod n)),
      𝒯.IsSupernormal H → H ≠ ⊥ → H ≤ zmodSubgroup n m₁ → H = zmodSubgroup n m₁)
    (hS_mem : ((zmodSubgroup n m₁ : Set (Multiplicative (ZMod n))) \ {1}) ∈ 𝒯.superclasses)
    {K : Set (Multiplicative (ZMod n))} (hK : K ∈ 𝒯.superclasses)
    (hK_H₁ : K ⊆ (zmodSubgroup n (m₁ * q_cop) : Set (Multiplicative (ZMod n))))
    (hK_not_M : ¬ K ⊆ (zmodSubgroup n (m₁ * q₁) : Set (Multiplicative (ZMod n)))) :
    zmodSubgroup n m₁ ≤ radSubgroup K := by
  classical
  let C_n := Multiplicative (ZMod n)
  let M₁ := zmodSubgroup n m₁
  let Q₁ := zmodSubgroup n q₁
  let M_star := zmodSubgroup n (m₁ * q₁)
  have hq₁_dvd : q₁ ∣ n := dvd_trans hq₁_q hq_dvd
  have hcop₁ : m₁.Coprime q₁ := hcop.coprime_dvd_right hq₁_q
  obtain ⟨_, hsup, _⟩ := inf_and_sup_zmodSubgroup_coprime hm₁_dvd hq₁_dvd hcop₁
  have hsup' : M₁ ⊔ Q₁ = M_star := hsup
  have hMstar_sup : 𝒯.IsSupernormal M_star :=
    hsup' ▸ isSupernormal_sup_of_commGroup hM₁_sup hQ₁_sup
  by_contra hnot_rad
  have hK_disj_Mstar : Disjoint K (M_star : Set C_n) :=
    (SupercharacterTheory.subset_or_disjoint_of_isSupernormal hMstar_sup hK).resolve_left hK_not_M
  have hM₁_le_Mstar : M₁ ≤ M_star := by rw [← hsup']; exact le_sup_left
  obtain ⟨x₀, hx₀K⟩ := 𝒯.nonempty_of_mem_superclasses hK
  have hs_or := coprime_coset_inter_card hm₁4 hcomp_m₁ hm₁_dvd hcop hM₁_sup hmin hS_mem hK
    hK_H₁ hx₀K
  have hs_ne_m₁ : Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (M₁ : Set C_n)) ≠ m₁ := fun hEq ↦
    hnot_rad ((le_radSubgroup_iff_exists_ncard_inter_coset_eq hM₁_sup hK).mpr
      ⟨x₀, hx₀K, hEq.trans (card_zmodSubgroup hm₁_dvd).symm⟩)
  -- Obtain a nonempty `𝒯`-superclass union `A₀ ⊆ H₁ \ M_star` meeting every `M₁`-coset in `≤ 1`:
  have hex_A₀ : ∃ A₀ : Set C_n, IsSuperclassUnion 𝒯 A₀ ∧ A₀.Nonempty ∧
      A₀ ⊆ (zmodSubgroup n (m₁ * q_cop) : Set C_n) ∧ Disjoint A₀ (M_star : Set C_n) ∧
      ∀ z : C_n, Set.ncard (A₀ ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)) ≤ 1 := by
    rcases hs_or with hs1 | hsm1 | hsm
    · refine ⟨K, isSuperclassUnion_of_mem_superclasses hK, ⟨x₀, hx₀K⟩, hK_H₁, hK_disj_Mstar,
        fun z ↦ ?_⟩
      by_cases hne : (K ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)).Nonempty
      · obtain ⟨y, hyK, hyM⟩ := hne
        have hcos : (fun h ↦ z * h) '' (M₁ : Set C_n) = (fun h ↦ y * h) '' (M₁ : Set C_n) := by
          rcases hyM with ⟨m, hm, rfl⟩
          ext w; constructor
          · rintro ⟨h, hh, rfl⟩; exact ⟨m⁻¹ * h, M₁.mul_mem (M₁.inv_mem hm) hh, by group⟩
          · rintro ⟨h, hh, rfl⟩; exact ⟨m * h, M₁.mul_mem hm hh, by group⟩
        rw [hcos, card_inter_coset_eq_of_isSupernormal hM₁_sup hK hyK hx₀K, hs1]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact zero_le_one
    · let MK : Set C_n :=
        {g : C_n | (setSum ℂ (M₁ : Set C_n) * setSum ℂ K).coeff g ≠ 0}
      have hMK_sup : IsSuperclassUnion 𝒯 MK :=
        isSuperclassUnion_levelSet
          ((isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
            (isSuperclassUnion_iff_setSum_mem.mp
              (isSupernormal_iff_isSuperclassUnion.mp hM₁_sup)) _
            (Submodule.subset_span ⟨K, hK, rfl⟩)) (· ≠ 0)
      have hMK_eq : MK = (M₁ : Set C_n) * K := by
        ext g; constructor
        · intro hg; obtain ⟨m, hm, k, hk, rfl⟩ := exists_mem_mul_of_coeff_setSum_mul_ne_zero hg
          exact ⟨m, hm, k, hk, rfl⟩
        · rintro ⟨m, hm, k, hk, rfl⟩; exact coeff_setSum_mul_ne_zero_of_mem hm hk
      let A₀ := MK \ K
      have hA₀_sup : IsSuperclassUnion 𝒯 A₀ :=
        hMK_sup.sdiff (isSuperclassUnion_of_mem_superclasses hK)
      have hcos_sub_MK : (fun h ↦ x₀ * h) '' (M₁ : Set C_n) ⊆ MK := by
        rw [hMK_eq]; rintro _ ⟨h, hh, rfl⟩; exact ⟨h, hh, x₀, hx₀K, mul_comm h x₀⟩
      have hA₀_ne : A₀.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have hc : Set.ncard (K ∩ (fun h ↦ x₀ * h) '' (M₁ : Set C_n)) = m₁ := by
          rw [Set.inter_eq_right.mpr (hcos_sub_MK.trans hempty)]
          exact (Set.ncard_image_of_injective _ (mul_right_injective x₀)).trans
            ((Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans (card_zmodSubgroup hm₁_dvd))
        omega
      refine ⟨A₀, hA₀_sup, hA₀_ne, ?_, ?_, fun z ↦ ?_⟩
      · intro g hg
        rcases hMK_eq ▸ hg.1 with ⟨m, hm, k, hk, rfl⟩
        have hmH : m ∈ zmodSubgroup n (m₁ * q_cop) := by
          rw [mem_zmodSubgroup_iff, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hm, one_pow]
        exact Subgroup.mul_mem _ hmH (hK_H₁ hk)
      · rw [Set.disjoint_left]; intro g hg gm
        rcases hMK_eq ▸ hg.1 with ⟨m, hm, k, hk, rfl⟩
        have hkM : k ∈ M_star := by
          rw [show k = m⁻¹ * (m * k) by group]
          exact M_star.mul_mem (hM₁_le_Mstar (M₁.inv_mem hm)) gm
        exact Set.disjoint_left.mp hK_disj_Mstar hk hkM
      · by_cases hne : (MK ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)).Nonempty
        · obtain ⟨w, hwMK, hwz⟩ := hne
          rw [hMK_eq] at hwMK
          rcases hwMK with ⟨m₁', hm₁', k₁, hk₁K, hmk_eq⟩
          have hcos : (fun h ↦ z * h) '' (M₁ : Set C_n) =
              (fun h ↦ k₁ * h) '' (M₁ : Set C_n) := by
            rcases hwz with ⟨m₂', hm₂', heq⟩
            dsimp only at hmk_eq heq
            have hzeq : m₁' * k₁ = z * m₂' := hmk_eq.trans heq.symm
            ext u; constructor
            · rintro ⟨h, hh, rfl⟩
              refine ⟨m₁' * m₂'⁻¹ * h,
                M₁.mul_mem (M₁.mul_mem hm₁' (M₁.inv_mem hm₂')) hh, ?_⟩
              dsimp only
              calc k₁ * (m₁' * m₂'⁻¹ * h) = (m₁' * k₁) * m₂'⁻¹ * h := by rw [mul_comm m₁' k₁]; group
                _ = (z * m₂') * m₂'⁻¹ * h := by rw [hzeq]
                _ = z * h := by group
            · rintro ⟨h, hh, rfl⟩
              refine ⟨m₂' * m₁'⁻¹ * h,
                M₁.mul_mem (M₁.mul_mem hm₂' (M₁.inv_mem hm₁')) hh, ?_⟩
              dsimp only
              calc z * (m₂' * m₁'⁻¹ * h) = (z * m₂') * m₁'⁻¹ * h := by group
                _ = (m₁' * k₁) * m₁'⁻¹ * h := by rw [← hzeq]
                _ = k₁ * h := by rw [mul_comm m₁' k₁]; group
          rw [hcos]
          have hcos_sub : (fun h ↦ k₁ * h) '' (M₁ : Set C_n) ⊆ MK := by
            rw [hMK_eq]
            rintro _ ⟨h, hh, rfl⟩
            exact ⟨h, hh, k₁, hk₁K, mul_comm h k₁⟩
          have hinter_eq : A₀ ∩ (fun h ↦ k₁ * h) '' (M₁ : Set C_n) =
              ((fun h ↦ k₁ * h) '' (M₁ : Set C_n)) \ (K ∩ (fun h ↦ k₁ * h) '' (M₁ : Set C_n)) := by
            ext u
            simp only [A₀, Set.mem_inter_iff, Set.mem_sdiff]
            exact ⟨fun ⟨⟨_, huK⟩, huM⟩ ↦ ⟨huM, fun ⟨huK', _⟩ ↦ huK huK'⟩,
              fun ⟨huM, hunot⟩ ↦ ⟨⟨hcos_sub huM, fun huK ↦ hunot ⟨huK, huM⟩⟩, huM⟩⟩
          rw [hinter_eq, Set.ncard_sdiff Set.inter_subset_right,
            (Set.ncard_image_of_injective _ (mul_right_injective k₁)).trans
              ((Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans (card_zmodSubgroup hm₁_dvd)),
            card_inter_coset_eq_of_isSupernormal hM₁_sup hK hk₁K hx₀K, hsm1]
          omega
        · have hem : A₀ ∩ (fun h ↦ z * h) '' (M₁ : Set C_n) = ∅ :=
            Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
              (Set.not_nonempty_iff_eq_empty.mp hne)
          rw [hem, Set.ncard_empty]; exact zero_le_one
    · exact absurd hsm hs_ne_m₁
  obtain ⟨A₀, hA₀_sup, hA₀_ne, hA₀_H₁, hA₀_disj, hA₀_cos⟩ := hex_A₀
  -- Strong induction on `d ∣ m₁` down to `d = 1`:
  suffices hrec : ∀ d : ℕ, 0 < d → d ∣ m₁ →
      ∀ A : Set C_n, IsSuperclassUnion 𝒯 A → A.Nonempty →
        A ⊆ (zmodSubgroup n (d * q_cop) : Set C_n) →
        Disjoint A (M_star : Set C_n) →
        (∀ z : C_n, Set.ncard (A ∩ (fun h ↦ z * h) '' (zmodSubgroup n d : Set C_n)) ≤ 1) →
        False by
    exact hrec m₁ (by omega) (dvd_refl m₁) A₀ hA₀_sup hA₀_ne hA₀_H₁ hA₀_disj hA₀_cos
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd0 hd_m₁ A hA_sup hA_ne hA_sub hA_disj hA_cos
    rcases eq_or_ne d 1 with rfl | hd1
    · rw [one_mul] at hA_sub
      have hcl_sup : 𝒯.IsSupernormal (Subgroup.closure A) := isSupernormal_closure hA_sup
      have hcl_le : Subgroup.closure A ≤ zmodSubgroup n q_cop :=
        (Subgroup.closure_le _).mpr hA_sub
      have hcl_Q₁ : Subgroup.closure A ≤ Q₁ := hQ₁_max _ hcl_sup hcl_le
      obtain ⟨a₀, ha₀⟩ := hA_ne
      have ha₀_M : a₀ ∈ M_star := by
        rw [← hsup']
        exact (le_sup_right (b := Q₁)) (hcl_Q₁ (Subgroup.subset_closure ha₀))
      exact Set.disjoint_left.mp hA_disj ha₀ ha₀_M
    · let p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hp_d : p ∣ d := Nat.minFac_dvd d
      have hp_n : p ∣ n := dvd_trans hp_d (dvd_trans hd_m₁ hm₁_dvd)
      let P := zmodSubgroup n p
      have hP_card : Nat.card P = p := card_zmodSubgroup hp_n
      have hPd : P ≤ zmodSubgroup n d := fun w hw ↦ by
        dsimp only [P] at hw
        obtain ⟨k, hk_eq⟩ := hp_d
        rw [mem_zmodSubgroup_iff, hk_eq, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hw, one_pow]
      let A' := pPowFlat p A
      have hA'_sup : IsSuperclassUnion 𝒯 A' := isSuperclassUnion_pPowFlat hp hA_sup
      have hA'_ne : A'.Nonempty := by
        obtain ⟨a₀, ha₀⟩ := hA_ne
        refine ⟨a₀ ^ p, (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
          (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) A a₀).mpr ⟨?_, ?_⟩⟩
        · exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨a₀, ha₀, 1, P.one_mem, mul_one a₀⟩
        · exact lt_of_le_of_lt
            ((Set.ncard_le_ncard (Set.inter_subset_inter_right A (Set.image_mono hPd))).trans
              (hA_cos a₀))
            hp.one_lt
      have hA'_sub : A' ⊆ (zmodSubgroup n ((d / p) * q_cop) : Set C_n) := by
        intro w hw
        obtain ⟨a, haA, rfl⟩ := pPowFlat_subset_pow p A hw
        dsimp only
        rw [SetLike.mem_coe, mem_zmodSubgroup_iff, ← pow_mul, ← mul_assoc,
          Nat.mul_div_cancel' hp_d]
        exact (mem_zmodSubgroup_iff _ _ _).mp (hA_sub haA)
      have hA'_disj : Disjoint A' (M_star : Set C_n) := by
        rw [Set.disjoint_left]
        intro w hw hwM
        obtain ⟨a, haA, rfl⟩ := pPowFlat_subset_pow p A hw
        dsimp only at hwM
        have ha_H₁ : a ∈ zmodSubgroup n (m₁ * q_cop) := by
          obtain ⟨t, ht_eq⟩ := hd_m₁
          have ha' : a ^ (d * q_cop) = 1 := (mem_zmodSubgroup_iff _ _ _).mp (hA_sub haA)
          rw [mem_zmodSubgroup_iff, ht_eq]
          calc a ^ (d * t * q_cop) = (a ^ (d * q_cop)) ^ t := by
                rw [show d * t * q_cop = d * q_cop * t by ring, pow_mul]
            _ = 1 := by rw [ha', one_pow]
        obtain ⟨k_q, hkq_eq⟩ := hq₁_q
        have hpk_cop : p.Coprime k_q :=
          (hcop.coprime_dvd_left (dvd_trans hp_d hd_m₁)).coprime_dvd_right
            ⟨q₁, by rw [hkq_eq, mul_comm]⟩
        have ha_M : a ∈ M_star :=
          pow_mem_zmodSubgroup_of_coprime hpk_cop
            (by
              rw [mem_zmodSubgroup_iff]
              have h1 := (mem_zmodSubgroup_iff _ _ _).mp ha_H₁
              rwa [hkq_eq, ← mul_assoc] at h1)
            hwM
        exact Set.disjoint_left.mp hA_disj haA ha_M
      have hA'_cos : ∀ z : C_n,
          Set.ncard (A' ∩ (fun h ↦ z * h) '' (zmodSubgroup n (d / p) : Set C_n)) ≤ 1 := by
        intro z
        refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {w₁ w₂} hw₁ hw₂ ↦ ?_
        obtain ⟨a₁, ha₁A, rfl⟩ := pPowFlat_subset_pow p A hw₁.1
        obtain ⟨a₂, ha₂A, rfl⟩ := pPowFlat_subset_pow p A hw₂.1
        rcases hw₁.2 with ⟨h₁, hh₁, heq₁⟩
        rcases hw₂.2 with ⟨h₂, hh₂, heq₂⟩
        dsimp only at heq₁ heq₂ ⊢
        have hdiff_p : (a₁ ^ p)⁻¹ * a₂ ^ p = h₁⁻¹ * h₂ := by
          rw [← heq₁, ← heq₂]; group
        have hdiff_d : a₁⁻¹ * a₂ ∈ zmodSubgroup n d := by
          rw [mem_zmodSubgroup_iff, ← Nat.mul_div_cancel' hp_d, pow_mul, mul_pow, inv_pow,
            hdiff_p]
          exact (mem_zmodSubgroup_iff _ _ _).mp
            (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₁) hh₂)
        have ha₂_in : a₂ ∈ A ∩ (fun h ↦ a₁ * h) '' (zmodSubgroup n d : Set C_n) :=
          ⟨ha₂A, a₁⁻¹ * a₂, hdiff_d, by group⟩
        have ha₁_in : a₁ ∈ A ∩ (fun h ↦ a₁ * h) '' (zmodSubgroup n d : Set C_n) :=
          ⟨ha₁A, 1, Subgroup.one_mem _, mul_one a₁⟩
        have ha_eq := (Set.ncard_le_one_iff (Set.toFinite _)).mp (hA_cos a₁) ha₂_in ha₁_in
        rw [ha_eq]
      exact ih (d / p) (Nat.div_lt_self hd0 hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hd0 hp_d) hp.pos)
        (dvd_trans (Nat.div_dvd_of_dvd hp_d) hd_m₁) A' hA'_sup hA'_ne hA'_sub hA'_disj hA'_cos

/-! ### 4. Minimal Supernormal Cardinality and Dual Maximal Index Theorems -/

/-- **Minimal nontrivial supernormal subgroups have prime cardinality**: if `4 ≤ n` is composite
and `𝒯` is a non-maximal supercharacter theory of `Multiplicative (ZMod n)` that is neither a
nontrivial direct-product theory nor a nontrivial `Δ`-product, then every minimal nontrivial
`𝒯`-supernormal subgroup `M₁` has prime cardinality. -/
theorem prime_card_of_minimal_isSupernormal {n : ℕ} [NeZero n]
    [Nontrivial (Multiplicative (ZMod n))] (hn4 : 4 ≤ n) (hcomp_n : ¬ n.Prime)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (h𝒯 : 𝒯 ≠ SupercharacterTheory.maximal (Multiplicative (ZMod n)))
    (hnot_prod : ¬ 𝒯.IsNontrivialDirectProduct)
    (hnot_delta : ¬ 𝒯.IsNontrivialDeltaProduct)
    {M₁ : Subgroup (Multiplicative (ZMod n))} (hM₁ : 𝒯.IsSupernormal M₁) (hM₁_bot : M₁ ≠ ⊥)
    (hmin : ∀ H : Subgroup (Multiplicative (ZMod n)),
      𝒯.IsSupernormal H → H ≠ ⊥ → H ≤ M₁ → H = M₁) :
    (Nat.card M₁).Prime := by
  classical
  let C_n := Multiplicative (ZMod n)
  obtain ⟨hm₁_dvd, hM₁_eq⟩ := eq_zmodSubgroup_card M₁
  set m₁ := Nat.card M₁
  have hm₁_gt1 : 1 < m₁ := by
    have h0 : 0 < m₁ := Nat.card_pos
    have hne1 : m₁ ≠ 1 := fun h1 ↦ hM₁_bot (Subgroup.card_eq_one.mp h1)
    omega
  by_contra hcomp_m₁
  have hm₁4 : 4 ≤ m₁ := by
    by_contra hlt4
    rcases (by omega : m₁ = 2 ∨ m₁ = 3) with h2 | h3
    · exact hcomp_m₁ (h2 ▸ Nat.prime_two)
    · exact hcomp_m₁ (h3 ▸ Nat.prime_three)
  obtain ⟨hM₁_top, hS_mem⟩ := restrict_minimal_eq_maximal hn4 hcomp_n h𝒯 hM₁ hM₁_bot hmin
    hm₁4 hcomp_m₁
  have hM₁_z_sup : 𝒯.IsSupernormal (zmodSubgroup n m₁) := hM₁_eq ▸ hM₁
  have hM₁_z_top : zmodSubgroup n m₁ ≠ ⊤ := hM₁_eq ▸ hM₁_top
  have hS_z_mem : ((zmodSubgroup n m₁ : Set C_n) \ {1}) ∈ 𝒯.superclasses := hM₁_eq ▸ hS_mem
  have hmin_z : ∀ H : Subgroup C_n, 𝒯.IsSupernormal H → H ≠ ⊥ →
      H ≤ zmodSubgroup n m₁ → H = zmodSubgroup n m₁ :=
    fun H hHs hHb hHle ↦ hM₁_eq ▸ hmin H hHs hHb (hM₁_eq.symm ▸ hHle)
  -- Split `n = N₁ * q_cop` by primes dividing `m₁`:
  obtain ⟨N₁, q_cop, hN₁0, hq0, hNq_eq, hcop_Nq, hN₁_primes, hq_primes⟩ :=
    exists_coprime_split (fun p ↦ p ∣ m₁) n (by omega)
  have hcop_mq : m₁.Coprime q_cop := by
    refine coprime_of_disjoint_primes fun p hp hpm hpq ↦ hq_primes p hp hpq hpm
  have hm₁_N₁ : m₁ ∣ N₁ := hcop_mq.dvd_of_dvd_mul_right (hNq_eq.symm ▸ hm₁_dvd)
  have hq_dvd : q_cop ∣ n := hNq_eq ▸ dvd_mul_left q_cop N₁
  -- Largest `𝒯`-supernormal subgroup `Q₁ ≤ zmodSubgroup n q_cop`:
  let Q₁_sub := ⨆ (H : {H : Subgroup C_n // H ≤ zmodSubgroup n q_cop ∧ 𝒯.IsSupernormal H}), H.val
  have hQ₁_sup : 𝒯.IsSupernormal Q₁_sub :=
    isSupernormal_iSup_of_commGroup fun H ↦ H.property.2
  have hQ₁_le_q : Q₁_sub ≤ zmodSubgroup n q_cop := iSup_le fun H ↦ H.property.1
  obtain ⟨hq₁_n, hQ₁_eq⟩ := eq_zmodSubgroup_card Q₁_sub
  set q₁ := Nat.card Q₁_sub
  have hq₁_q : q₁ ∣ q_cop := by
    have h := Subgroup.card_dvd_of_le hQ₁_le_q
    rwa [card_zmodSubgroup hq_dvd] at h
  have hQ₁_z_sup : 𝒯.IsSupernormal (zmodSubgroup n q₁) := hQ₁_eq ▸ hQ₁_sup
  have hQ₁_max : ∀ H : Subgroup C_n, 𝒯.IsSupernormal H → H ≤ zmodSubgroup n q_cop →
      H ≤ zmodSubgroup n q₁ := fun H hHs hHle ↦
    hQ₁_eq ▸ le_iSup (fun (S₀ : {H : Subgroup C_n // H ≤ zmodSubgroup n q_cop ∧ 𝒯.IsSupernormal H})
      ↦ S₀.val) ⟨H, hHle, hHs⟩
  obtain ⟨hpart_Mstar, hMstar_ne_top_fn⟩ :=
    superclasses_in_coprime_sup hm₁4 hcomp_m₁ hm₁_dvd hq_dvd hq₁_q hcop_mq hM₁_z_sup hQ₁_z_sup
      hmin_z hS_z_mem
  let M_star := zmodSubgroup n (m₁ * q₁)
  have hMstar_top : M_star ≠ ⊤ := hMstar_ne_top_fn hnot_prod hM₁_z_top
  obtain ⟨_, hsup_Mstar, _⟩ :=
    inf_and_sup_zmodSubgroup_coprime hm₁_dvd hq₁_n (hcop_mq.coprime_dvd_right hq₁_q)
  have hsup_Mstar' : zmodSubgroup n m₁ ⊔ zmodSubgroup n q₁ = M_star := hsup_Mstar
  have hMstar_sup : 𝒯.IsSupernormal M_star :=
    hsup_Mstar' ▸ isSupernormal_sup_of_commGroup hM₁_z_sup hQ₁_z_sup
  -- Since `¬ 𝒯.IsNontrivialDeltaProduct`, some `K ∈ 𝒯.superclasses` outside `M_star` fails `rad`:
  have hex_viol : ∃ K ∈ 𝒯.superclasses, ¬ K ⊆ (M_star : Set C_n) ∧
      ¬ zmodSubgroup n m₁ ≤ radSubgroup K := by
    by_contra hall_rad
    push Not at hall_rad
    exact hnot_delta (isNontrivialDeltaProduct_of_forall_le_radSubgroup hMstar_sup hMstar_top
      (by rw [← hsup_Mstar']; exact le_sup_left) (hM₁_eq ▸ hM₁_bot) hall_rad)
  obtain ⟨K_init, hK_init, hK_init_notM, hK_init_notRad⟩ := hex_viol
  let d_sh := N₁ / m₁
  have hd_sh_mul : d_sh * m₁ * q_cop = n := by
    dsimp only [d_sh]; rw [Nat.div_mul_cancel hm₁_N₁, hNq_eq]
  -- Induct on `E ∣ d_sh` to rule out `K ⊆ zmodSubgroup n (E * m₁ * q_cop)` failing `(M_star, rad)`:
  suffices hno_E : ∀ E : ℕ, 0 < E → E ∣ d_sh →
      ∀ K₀ ∈ 𝒯.superclasses, K₀ ⊆ (zmodSubgroup n (E * m₁ * q_cop) : Set C_n) →
        ¬ K₀ ⊆ (M_star : Set C_n) → ¬ zmodSubgroup n m₁ ≤ radSubgroup K₀ → False by
    refine hno_E d_sh (Nat.div_pos (Nat.le_of_dvd hN₁0 hm₁_N₁) (by omega)) (dvd_refl d_sh)
      K_init hK_init ?_ hK_init_notM hK_init_notRad
    rw [hd_sh_mul]
    intro z _
    rw [SetLike.mem_coe, mem_zmodSubgroup_iff]
    have hc : Nat.card C_n = n := by rw [Nat.card_eq_fintype_card]; simp [C_n, ZMod.card]
    simpa [hc] using (pow_card_eq_one' (x := z))
  intro E
  induction E using Nat.strong_induction_on with
  | _ E ihE =>
    intro hE0 hE_dsh K₀ hK₀ hK₀_sub hK₀_notM hK₀_notRad
    rcases eq_or_ne E 1 with rfl | hE1
    · rw [one_mul] at hK₀_sub
      exact hK₀_notRad (forall_le_rad_on_H₁ hm₁4 hcomp_m₁ hm₁_dvd hq_dvd hq₁_q hcop_mq
        hM₁_z_sup hQ₁_z_sup hQ₁_max hmin_z hS_z_mem hK₀ hK₀_sub hK₀_notM)
    · let p := E.minFac
      have hp : p.Prime := Nat.minFac_prime hE1
      have hp_E : p ∣ E := Nat.minFac_dvd E
      have hp_m₁ : p ∣ m₁ := hN₁_primes p hp
        (dvd_trans hp_E (dvd_trans hE_dsh (Nat.div_dvd_of_dvd hm₁_N₁)))
      have hp_n : p ∣ n := dvd_trans hp_m₁ hm₁_dvd
      let P := zmodSubgroup n p
      have hPM₁ : P ≤ zmodSubgroup n m₁ := fun w hw ↦ by
        dsimp only [P] at hw
        obtain ⟨t, ht_eq⟩ := hp_m₁
        rw [mem_zmodSubgroup_iff, ht_eq, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hw, one_pow]
      have hP_ne_bot : P ≠ ⊥ := fun hb ↦ hp.ne_one <| by
        have hc := congrArg (fun H : Subgroup C_n ↦ Nat.card H) hb
        rwa [card_zmodSubgroup hp_n, Subgroup.card_bot] at hc
      have hP_not_rad : ¬ P ≤ radSubgroup K₀ := fun hPrad ↦ hK₀_notRad <| by
        have hinf_eq := hmin_z (radSubgroup K₀ ⊓ zmodSubgroup n m₁)
          (isSupernormal_inf (isSupernormal_radSubgroup (isSuperclassUnion_of_mem_superclasses hK₀))
            hM₁_z_sup)
          (fun hb ↦ hP_ne_bot (le_bot_iff.mp (hb ▸ le_inf hPrad hPM₁)))
          inf_le_right
        exact (le_inf_iff.mp hinf_eq.ge).1
      let F := pPowFlat p K₀
      have hF_sup : IsSuperclassUnion 𝒯 F :=
        isSuperclassUnion_pPowFlat hp (isSuperclassUnion_of_mem_superclasses hK₀)
      have hF_sub : F ⊆ (zmodSubgroup n ((E / p) * m₁ * q_cop) : Set C_n) := by
        intro w hw
        obtain ⟨z, hzK, rfl⟩ := pPowFlat_subset_pow p K₀ hw
        dsimp only
        rw [SetLike.mem_coe, mem_zmodSubgroup_iff, ← pow_mul,
          show p * (E / p * m₁ * q_cop) = (p * (E / p)) * m₁ * q_cop by ring,
          Nat.mul_div_cancel' hp_E]
        exact (mem_zmodSubgroup_iff _ _ _).mp (hK₀_sub hzK)
      -- Show `Disjoint F M_star`:
      have hK₀_disj_Mstar : Disjoint K₀ (M_star : Set C_n) :=
        (SupercharacterTheory.subset_or_disjoint_of_isSupernormal hMstar_sup hK₀).resolve_left
          hK₀_notM
      have hF_disj : Disjoint F (M_star : Set C_n) := by
        rw [Set.disjoint_left]
        intro w hwF hwM
        let K₁ := zmodSuperclassOf 𝒯 w
        have hK₁_mem : K₁ ∈ 𝒯.superclasses := zmodSuperclassOf_mem 𝒯 w
        have hwK₁ : w ∈ K₁ := self_mem_zmodSuperclassOf 𝒯 w
        have hK₁_F : K₁ ⊆ F := hF_sup.subset_of_inter_nonempty hK₁_mem ⟨w, hwK₁, hwF⟩
        have hK₁_M : K₁ ⊆ (M_star : Set C_n) :=
          (SupercharacterTheory.subset_or_disjoint_of_isSupernormal
            hMstar_sup hK₁_mem).resolve_right
            (Set.not_disjoint_iff.mpr ⟨w, hwK₁, hwM⟩)
        have hp_cop_q₁ : p.Coprime q₁ :=
          (hcop_mq.coprime_dvd_left hp_m₁).coprime_dvd_right hq₁_q
        rcases hpart_Mstar K₁ hK₁_mem hK₁_M with hK₁Q | ⟨L, _, hLQ, hK₁SL⟩
        · obtain ⟨z, hzK, rfl⟩ := pPowFlat_subset_pow p K₀ hwF
          obtain ⟨q₀, hq₀Q, hq₀p⟩ :=
            coprime_pth_root_in_zmodSubgroup hq₁_n hp_cop_q₁ (hK₁Q hwK₁)
          dsimp only at hq₀p
          have hdiffP : z * q₀⁻¹ ∈ P := by
            dsimp only [P]
            rw [mem_zmodSubgroup_iff, mul_pow, inv_pow, hq₀p, mul_inv_cancel]
          have hzM : z ∈ M_star := by
            have h1 : z = (z * q₀⁻¹) * q₀ := by group
            rw [h1, ← hsup_Mstar']
            exact Subgroup.mul_mem _
              ((le_sup_left (a := zmodSubgroup n m₁)) (hPM₁ hdiffP))
              ((le_sup_right (b := zmodSubgroup n q₁)) hq₀Q)
          exact Set.disjoint_left.mp hK₀_disj_Mstar hzK hzM
        · rw [hK₁SL] at hwK₁
          rcases hwK₁ with ⟨_, _, y₁, hy₁L, -⟩
          obtain ⟨q₀, hq₀Q, hq₀p⟩ :=
            coprime_pth_root_in_zmodSubgroup hq₁_n hp_cop_q₁ (hLQ hy₁L)
          let w_m := zmodLayerGen n m₁
          have hwm_ord : orderOf w_m = m₁ :=
            mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hm₁_dvd)
          have hk_mul : (m₁ / p) * p = m₁ := Nat.div_mul_cancel hp_m₁
          have hk2 : 2 ≤ m₁ / p := by
            have hk0 : 0 < m₁ / p := Nat.pos_of_mul_pos_right (by omega : 0 < (m₁ / p) * p)
            by_contra hlt; have hk1 : m₁ / p = 1 := by omega
            rw [hk1, one_mul] at hk_mul
            exact hcomp_m₁ (hk_mul ▸ hp)
          have hwmp_S : w_m ^ p ∈ (zmodSubgroup n m₁ : Set C_n) \ {1} :=
            ⟨by rw [SetLike.mem_coe, mem_zmodSubgroup_iff, ← pow_mul, mul_comm, pow_mul,
                  orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hwm_ord), one_pow],
             fun h1 ↦ by
               have hd := hwm_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1
               have hle := Nat.le_of_dvd hp.pos hd
               nlinarith [hp.two_le, hk2, hk_mul]⟩
          have hprod_F : (w_m * q₀) ^ p ∈ F := by
            apply hK₁_F; rw [hK₁SL]
            exact ⟨w_m ^ p, hwmp_S, y₁, hy₁L, by rw [mul_pow, hq₀p]⟩
          obtain ⟨z', hz'K, hz'p⟩ := pPowFlat_subset_pow p K₀ hprod_F
          dsimp only at hz'p
          have hdiffP : z' * (w_m * q₀)⁻¹ ∈ P := by
            dsimp only [P]
            rw [mem_zmodSubgroup_iff, mul_pow, inv_pow, hz'p, mul_inv_cancel]
          have hz'M : z' ∈ M_star := by
            have h1 : z' = (z' * (w_m * q₀)⁻¹) * w_m * q₀ := by group
            rw [h1, ← hsup_Mstar']
            refine Subgroup.mul_mem _
              ((le_sup_left (a := zmodSubgroup n m₁)) (Subgroup.mul_mem _ (hPM₁ hdiffP) ?_))
              ((le_sup_right (b := zmodSubgroup n q₁)) hq₀Q)
            rw [mem_zmodSubgroup_iff]
            exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hwm_ord)
          exact Set.disjoint_left.mp hK₀_disj_Mstar hz'K hz'M
      -- By minimality of `E`, every superclass `K₁ ⊆ F` has `M₁ ≤ radSubgroup K₁`, so `M₁ ≤ rad F`:
      have hM₁_rad_F : zmodSubgroup n m₁ ≤ radSubgroup F := by
        intro m hm
        rw [mem_radSubgroup_iff]
        intro w hwF
        let K₁ := zmodSuperclassOf 𝒯 w
        have hK₁_mem : K₁ ∈ 𝒯.superclasses := zmodSuperclassOf_mem 𝒯 w
        have hwK₁ : w ∈ K₁ := self_mem_zmodSuperclassOf 𝒯 w
        have hK₁_F : K₁ ⊆ F := hF_sup.subset_of_inter_nonempty hK₁_mem ⟨w, hwK₁, hwF⟩
        have hK₁_notM : ¬ K₁ ⊆ (M_star : Set C_n) := fun hsub ↦
          Set.disjoint_left.mp hF_disj hwF (hsub hwK₁)
        have hK₁_rad : zmodSubgroup n m₁ ≤ radSubgroup K₁ := by
          by_contra hnot
          exact ihE (E / p) (Nat.div_lt_self hE0 hp.one_lt)
            (Nat.div_pos (Nat.le_of_dvd hE0 hp_E) hp.pos)
            (dvd_trans (Nat.div_dvd_of_dvd hp_E) hE_dsh) K₁ hK₁_mem (hK₁_F.trans hF_sub)
            hK₁_notM hnot
        exact hK₁_F (mem_radSubgroup_iff.mp (hK₁_rad hm) w hwK₁)
      -- Apply `not_rad_pPowFlat_transport` on `n = p ^ a * R`:
      obtain ⟨a, R, ha1, hR0, hpR, hn_fac⟩ := exists_prime_pow_mul_pure (by omega) hp hp_n
      obtain ⟨v₁, m₁', hv₁1, _, hpm₁', hm₁_fac⟩ := exists_prime_pow_mul_pure (by omega) hp hp_m₁
      have hcop_aR : (p ^ a).Coprime R := (hp.coprime_iff_not_dvd.mpr hpR).pow_left a
      have hv₁_a : v₁ ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (((hp.coprime_iff_not_dvd.mpr hpR).pow_left v₁).dvd_of_dvd_mul_right
          (hn_fac ▸ dvd_trans ⟨m₁', hm₁_fac⟩ hm₁_dvd))
      have hm₁'_R : m₁' ∣ R :=
        ((hp.coprime_iff_not_dvd.mpr hpm₁').pow_left a).symm.dvd_of_dvd_mul_left
          (hn_fac ▸ dvd_trans ⟨p ^ v₁, by rw [hm₁_fac, mul_comm]⟩ hm₁_dvd)
      have hk2 : 2 ≤ m₁ / p := by
        have hk_mul : (m₁ / p) * p = m₁ := Nat.div_mul_cancel hp_m₁
        have hk0 : 0 < m₁ / p := Nat.pos_of_mul_pos_right (by omega : 0 < (m₁ / p) * p)
        by_contra hlt; have hk1 : m₁ / p = 1 := by omega
        rw [hk1, one_mul] at hk_mul; exact hcomp_m₁ (hk_mul ▸ hp)
      have hnot_sub_pvR : ¬ K₀ ⊆ (zmodSubgroup n (p ^ v₁ * R) : Set C_n) := fun hsub_pvR ↦ by
        -- Show `zmodSubgroup n (E * m₁ * q_cop) ⊓ zmodSubgroup n (p ^ v₁ * R)` lands in `E / p`:
        refine ihE (E / p) (Nat.div_lt_self hE0 hp.one_lt)
          (Nat.div_pos (Nat.le_of_dvd hE0 hp_E) hp.pos)
          (dvd_trans (Nat.div_dvd_of_dvd hp_E) hE_dsh) K₀ hK₀ (fun z hzK ↦ ?_) hK₀_notM hK₀_notRad
        have hz1 := hK₀_sub hzK
        have hz2 := hsub_pvR hzK
        rw [SetLike.mem_coe, mem_zmodSubgroup_iff] at hz1 hz2 ⊢
        have ho1 : orderOf z ∣ E * m₁ * q_cop := orderOf_dvd_iff_pow_eq_one.mpr hz1
        have ho2 : orderOf z ∣ p ^ v₁ * R := orderOf_dvd_iff_pow_eq_one.mpr hz2
        -- Prime powers dividing `gcd (E * m₁ * q_cop) (p ^ v₁ * R)` divide `(E / p) * m₁ * q_cop`:
        obtain ⟨b, E', hb1, _, _, hE_fac⟩ := exists_prime_pow_mul_pure hE0 hp hp_E
        have hEmq_eq : E * m₁ * q_cop = p ^ (b + v₁) * (E' * m₁' * q_cop) := by
          rw [hE_fac, hm₁_fac, pow_add]; ring
        have hEp_eq : (E / p) * m₁ * q_cop = p ^ (b - 1 + v₁) * (E' * m₁' * q_cop) := by
          have hEp : E / p = p ^ (b - 1) * E' := by
            conv_lhs => rw [hE_fac, show b = (b - 1) + 1 by omega, pow_succ', mul_assoc]
            exact Nat.mul_div_cancel_left _ hp.pos
          rw [hEp, hm₁_fac, pow_add]; ring
        have hdvd_gcd : Nat.gcd (E * m₁ * q_cop) (p ^ v₁ * R) ∣ (E / p) * m₁ * q_cop := by
          rw [hEmq_eq, hEp_eq]
          have hg1 : Nat.gcd (p ^ (b + v₁) * (E' * m₁' * q_cop)) (p ^ v₁ * R) ∣
              p ^ v₁ * (E' * m₁' * q_cop) := by
            have hcop_pb_R : (p ^ b).Coprime R := (hp.coprime_iff_not_dvd.mpr hpR).pow_left b
            have hrw : p ^ (b + v₁) * (E' * m₁' * q_cop) =
                p ^ v₁ * (p ^ b * (E' * m₁' * q_cop)) := by rw [pow_add]; ring
            rw [hrw, Nat.gcd_mul_left]
            have hd_cop : (Nat.gcd (p ^ b * (E' * m₁' * q_cop)) R).Coprime (p ^ b) :=
              hcop_pb_R.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
            exact Nat.mul_dvd_mul_left (p ^ v₁)
              (hd_cop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _))
          exact dvd_trans hg1 (Nat.mul_dvd_mul_right
            (pow_dvd_pow p (by omega : v₁ ≤ b - 1 + v₁)) _)
        exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (Nat.dvd_gcd ho1 ho2) hdvd_gcd)
      exact not_rad_pPowFlat_transport hp ha1 hR0 hn_fac.symm hcop_aR hm₁4 hv₁1 hv₁_a hm₁'_R
        hpm₁' hm₁_fac.symm hk2 hM₁_z_sup hS_z_mem hK₀ hP_not_rad hnot_sub_pvR hM₁_rad_F

/-- **Maximal proper supernormal subgroups have prime index**: dually, if `4 ≤ n` is composite and
`𝒯` is a non-maximal supercharacter theory of `Multiplicative (ZMod n)` that is neither a nontrivial
direct-product theory nor a nontrivial `Δ`-product, then every maximal proper `𝒯`-supernormal
subgroup `M` has prime index `M.index`. -/
theorem prime_index_of_maximal_isSupernormal {n : ℕ} [NeZero n]
    [Nontrivial (Multiplicative (ZMod n))] (hn4 : 4 ≤ n) (hcomp_n : ¬ n.Prime)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (h𝒯 : 𝒯 ≠ SupercharacterTheory.maximal (Multiplicative (ZMod n)))
    (hnot_prod : ¬ 𝒯.IsNontrivialDirectProduct)
    (hnot_delta : ¬ 𝒯.IsNontrivialDeltaProduct)
    {M : Subgroup (Multiplicative (ZMod n))} (hM : 𝒯.IsSupernormal M) (hM_top : M ≠ ⊤)
    (hmax : ∀ H : Subgroup (Multiplicative (ZMod n)),
      𝒯.IsSupernormal H → H ≠ ⊤ → M ≤ H → H = M) :
    M.index.Prime := by
  let C_n := Multiplicative (ZMod n)
  have hdual_max : dualTheory 𝒯 ≠ SupercharacterTheory.maximal C_n := fun heq ↦ h𝒯 <| by
    have h1 := congrArg dualTheory heq
    rwa [dualTheory_dualTheory, dualTheory_maximal] at h1
  have hdual_prod : ¬ (dualTheory 𝒯).IsNontrivialDirectProduct :=
    mt isNontrivialDirectProduct_dualTheory_iff.mp hnot_prod
  have hdual_delta : ¬ (dualTheory 𝒯).IsNontrivialDeltaProduct :=
    mt isNontrivialDeltaProduct_dualTheory_iff.mp hnot_delta
  let M_perp := zmodAnnihilator M
  have hMperp_sup : (dualTheory 𝒯).IsSupernormal M_perp := by
    rw [isSupernormal_dualTheory_iff, zmodAnnihilator_zmodAnnihilator]; exact hM
  have hMperp_bot : M_perp ≠ ⊥ := fun hb ↦ hM_top <| by
    have h1 := congrArg zmodAnnihilator hb
    rwa [zmodAnnihilator_zmodAnnihilator, zmodAnnihilator_bot] at h1
  have hMperp_min : ∀ H : Subgroup C_n,
      (dualTheory 𝒯).IsSupernormal H → H ≠ ⊥ → H ≤ M_perp → H = M_perp := by
    intro H hHs hHb hHle
    have hHperp_sup : 𝒯.IsSupernormal (zmodAnnihilator H) :=
      isSupernormal_dualTheory_iff.mp hHs
    have hHperp_top : zmodAnnihilator H ≠ ⊤ := fun ht ↦ hHb <| by
      have h1 := congrArg zmodAnnihilator ht
      rwa [zmodAnnihilator_zmodAnnihilator, zmodAnnihilator_top] at h1
    have hM_le_Hperp : M ≤ zmodAnnihilator H := by
      rw [← zmodAnnihilator_zmodAnnihilator M]
      exact zmodAnnihilator_le_iff.mpr hHle
    have hEq := hmax (zmodAnnihilator H) hHperp_sup hHperp_top hM_le_Hperp
    have hEq2 := congrArg zmodAnnihilator hEq
    rwa [zmodAnnihilator_zmodAnnihilator] at hEq2
  have hprime := prime_card_of_minimal_isSupernormal hn4 hcomp_n hdual_max hdual_prod hdual_delta
    hMperp_sup hMperp_bot hMperp_min
  have hidx : M.index = Nat.card M_perp := by
    have hmul := Subgroup.card_mul_index M
    have hC : Nat.card C_n = n := by rw [Nat.card_eq_fintype_card]; simp [C_n, ZMod.card]
    rw [hC] at hmul
    have hdiv : n / Nat.card M = M.index := by
      nth_rw 1 [← hmul]
      exact Nat.mul_div_cancel_left _ Nat.card_pos
    rw [card_zmodAnnihilator M, hdiv]
  rwa [hidx]

end PaperLib.RepresentationTheory.Rep.Supercharacter


