module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.Sanders

/-!
# Conjugation-Invariant Sanders Chains and Finite Intersection Density

Under standard Lean axioms, finite-intersection pigeonhole density lower bound
(`Group.ncard_iInter_mul_inv_ge`) and
uniform conjugation-invariant Sanders chains (`Group.exists_sandersChain`) inside `A ^ 4`.
-/

@[expose] public section

open Set Finset
open scoped Pointwise BigOperators

namespace Group

/-! ### Finite Intersection Density Bound and Conjugation-Invariant Sanders Chains -/

section SandersChain

/-- Pigeonhole density lower bound for finite intersections of `B_j * B_j⁻¹`: if `r ≥ 1` finite
subsets `B j ⊆ E` satisfy `c * |A| ≤ |B j|` and `|E⁻¹ * E| ≤ M * |A|`, then
`(c ^ r / M ^ (r - 1)) * |A| ≤ |⋂ j, B j * (B j)⁻¹|`. -/
theorem ncard_iInter_mul_inv_ge {G : Type*} [Group G] {r : ℕ} (hr : 1 ≤ r)
    {A E : Set G} {B : Fin r → Set G} {c M : ℝ}
    (hAfin : A.Finite) (hAne : A.Nonempty) (hEfin : E.Finite)
    (hBE : ∀ j, B j ⊆ E) (hc : 0 < c) (hM : 0 < M)
    (hBcard : ∀ j, c * (A.ncard : ℝ) ≤ ((B j).ncard : ℝ))
    (hEcard : ((E⁻¹ * E).ncard : ℝ) ≤ M * (A.ncard : ℝ)) :
    (c ^ r / M ^ (r - 1)) * (A.ncard : ℝ) ≤ ((⋂ j : Fin r, B j * (B j)⁻¹).ncard : ℝ) := by
  classical
  let FE : Finset G := hEfin.toFinset
  have hFE : (FE : Set G) = E := hEfin.coe_toFinset
  let FB : Fin r → Finset G := fun j ↦ (hEfin.subset (hBE j)).toFinset
  have hFB : ∀ j, (FB j : Set G) = B j := fun j ↦ (hEfin.subset (hBE j)).coe_toFinset
  let FE2 : Finset G := FE⁻¹ * FE
  have hFE2 : (FE2 : Set G) = E⁻¹ * E := by simp [FE2, hFE]
  let i0 : Fin r := ⟨0, by omega⟩
  let dom : Finset (∀ j : Fin r, FB j) := Finset.univ
  let cod : Finset (Fin (r - 1) → FE2) := Finset.univ
  let shift : Fin (r - 1) → Fin r := fun k ↦ ⟨k.val + 1, by omega⟩
  let Φ : (∀ j : Fin r, FB j) → (Fin (r - 1) → FE2) := fun b k ↦
    ⟨(b i0).val⁻¹ * (b (shift k)).val, by
      have h1 : (b i0).val⁻¹ ∈ FE⁻¹ := Finset.mem_inv.mpr ⟨(b i0).val, by
        rw [← Finset.mem_coe, hFE]; exact hBE i0 (hFB i0 ▸ (b i0).property), rfl⟩
      have h2 : (b (shift k)).val ∈ FE := by
        rw [← Finset.mem_coe, hFE]; exact hBE (shift k) (hFB (shift k) ▸ (b (shift k)).property)
      exact Finset.mul_mem_mul h1 h2⟩
  have hApos : (0 : ℝ) < (A.ncard : ℝ) := by exact_mod_cast hAne.ncard_pos hAfin
  have hFB_ge : ∀ j, c * (A.ncard : ℝ) ≤ ((FB j).card : ℝ) := fun j ↦ by
    rw [← Set.ncard_coe_finset, hFB j]; exact hBcard j
  have hdom_ge : (c * (A.ncard : ℝ)) ^ r ≤ (dom.card : ℝ) := by
    have h1 : (dom.card : ℝ) = ∏ j : Fin r, ((FB j).card : ℝ) := by
      simp [dom, Fintype.card_pi, Fintype.card_coe]
    rw [h1]
    calc (c * (A.ncard : ℝ)) ^ r = ∏ _j : Fin r, (c * (A.ncard : ℝ)) := by simp
      _ ≤ ∏ j : Fin r, ((FB j).card : ℝ) := by
        gcongr with j
        exact hFB_ge j
  have hcod_le : (cod.card : ℝ) ≤ (M * (A.ncard : ℝ)) ^ (r - 1) := by
    have h1 : (cod.card : ℝ) = (FE2.card : ℝ) ^ (r - 1) := by
      simp [cod, Fintype.card_pi, Fintype.card_coe]
    have hFE2_le : (FE2.card : ℝ) ≤ M * (A.ncard : ℝ) := by
      rw [← Set.ncard_coe_finset, hFE2]; exact hEcard
    rw [h1]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hFE2_le (r - 1)
  have hdom_ne : dom.Nonempty := by
    have hpos : (0 : ℝ) < (dom.card : ℝ) := lt_of_lt_of_le (by positivity) hdom_ge
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hcod_ne : cod.Nonempty := by
    rcases hdom_ne with ⟨b0, _⟩
    exact ⟨Φ b0, Finset.mem_univ _⟩
  obtain ⟨y, -, hymax⟩ := cod.exists_max_image (fun y ↦ (dom.filter fun b ↦ Φ b = y).card) hcod_ne
  let Fy := dom.filter fun b ↦ Φ b = y
  have hFy_ge : (dom.card : ℝ) ≤ (cod.card : ℝ) * (Fy.card : ℝ) := by
    have hsum : ∑ z ∈ cod, (dom.filter fun b ↦ Φ b = z).card = dom.card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := Φ) (s := dom) (t := cod)
        (fun _ _ ↦ Finset.mem_univ _)).symm
    have h1 : dom.card ≤ cod.card * Fy.card := by
      calc dom.card = ∑ z ∈ cod, (dom.filter fun b ↦ Φ b = z).card := hsum.symm
        _ ≤ ∑ _z ∈ cod, Fy.card := Finset.sum_le_sum fun z hz ↦ hymax z hz
        _ = cod.card * Fy.card := by simp
    exact_mod_cast h1
  have hFy_density : (c ^ r / M ^ (r - 1)) * (A.ncard : ℝ) ≤ (Fy.card : ℝ) := by
    have h1 : (c * (A.ncard : ℝ)) ^ r ≤ (M * (A.ncard : ℝ)) ^ (r - 1) * (Fy.card : ℝ) :=
      hdom_ge.trans (hFy_ge.trans (mul_le_mul_of_nonneg_right hcod_le (Nat.cast_nonneg _)))
    have hr_split : (A.ncard : ℝ) ^ r = (A.ncard : ℝ) ^ (r - 1) * (A.ncard : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    rw [mul_pow, mul_pow, hr_split] at h1
    have hMpos : 0 < M ^ (r - 1) := pow_pos hM _
    have hApos' : 0 < (A.ncard : ℝ) ^ (r - 1) := pow_pos hApos _
    have h2 : c ^ r * (A.ncard : ℝ) ≤ M ^ (r - 1) * (Fy.card : ℝ) := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
    linarith
  have hFy_ne : Fy.Nonempty := by
    have hpos : (0 : ℝ) < (Fy.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (div_pos (pow_pos hc r) (pow_pos hM (r - 1))) hApos) hFy_density
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  rcases hFy_ne with ⟨b0, hb0⟩
  let proj : (∀ j : Fin r, FB j) → G := fun b ↦ (b i0).val * (b0 i0).val⁻¹
  have hproj_inj : Set.InjOn proj (Fy : Set _) := by
    intro b₁ hb₁ b₂ hb₂ hEq
    have h0 : (b₁ i0).val = (b₂ i0).val := mul_right_cancel hEq
    have hΦ1 := (Finset.mem_filter.mp hb₁).2
    have hΦ2 := (Finset.mem_filter.mp hb₂).2
    funext j
    apply Subtype.ext
    by_cases hj : j.val = 0
    · have hj0 : j = i0 := Fin.ext hj
      rw [hj0, h0]
    · let k : Fin (r - 1) := ⟨j.val - 1, by omega⟩
      have hjk : shift k = j := Fin.ext (by simp [shift, k]; omega)
      have hk : (b₁ i0).val⁻¹ * (b₁ (shift k)).val = (b₂ i0).val⁻¹ * (b₂ (shift k)).val :=
        congrArg (fun f ↦ (f k).val) (hΦ1.trans hΦ2.symm)
      rw [hjk, h0] at hk
      exact mul_left_cancel hk
  have hproj_sub : (Fy.image proj : Set G) ⊆ ⋂ j : Fin r, B j * (B j)⁻¹ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    rw [Set.mem_iInter]
    intro j
    have hΦb := (Finset.mem_filter.mp hb).2
    have hΦ0 := (Finset.mem_filter.mp hb0).2
    have hEq : (b i0).val * (b0 i0).val⁻¹ = (b j).val * (b0 j).val⁻¹ := by
      by_cases hj : j.val = 0
      · have hj0 : j = i0 := Fin.ext hj; rw [hj0]
      · let k : Fin (r - 1) := ⟨j.val - 1, by omega⟩
        have hjk : shift k = j := Fin.ext (by simp [shift, k]; omega)
        have hk : (b i0).val⁻¹ * (b (shift k)).val = (b0 i0).val⁻¹ * (b0 (shift k)).val :=
          congrArg (fun f ↦ (f k).val) (hΦb.trans hΦ0.symm)
        rw [hjk] at hk
        calc (b i0).val * (b0 i0).val⁻¹
            = (b i0).val * ((b i0).val⁻¹ * (b j).val * (b0 j).val⁻¹) := by
              congr 1; rw [hk]; group
          _ = (b j).val * (b0 j).val⁻¹ := by group
    change (b i0).val * (b0 i0).val⁻¹ ∈ B j * (B j)⁻¹
    rw [hEq]
    exact Set.mul_mem_mul (hFB j ▸ (b j).property) (Set.inv_mem_inv.mpr (hFB j ▸ (b0 j).property))
  have hinter_fin : (⋂ j : Fin r, B j * (B j)⁻¹).Finite :=
    ((hEfin.subset (hBE i0)).mul (hEfin.subset (hBE i0)).inv).subset (Set.iInter_subset _ i0)
  have hcard_le : Fy.card ≤ (⋂ j : Fin r, B j * (B j)⁻¹).ncard := by
    calc Fy.card = (Fy.image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
      _ = ((Fy.image proj : Set G)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (⋂ j : Fin r, B j * (B j)⁻¹).ncard := Set.ncard_le_ncard hproj_sub hinter_fin
  exact hFy_density.trans (Nat.cast_le.mpr hcard_le)

/-- One step of the conjugation-invariant Sanders chain: given `A` (`K`-approximate subgroup) and
an `L`-approximate subgroup `T` with `T ^ 4 ⊆ A ^ 4` and density `c` (`c * |A| ≤ |T|`), produce an
`L'`-approximate subgroup `T'` with `T' ^ 4 ⊆ A ^ 4`, uniform density `c'`, `(T' ^ 4) ^ 4 ⊆ T ^ 4`,
and `∀ a ∈ A, ∀ x ∈ T' ^ 4, a * x * a⁻¹ ∈ T ^ 4`. -/
private theorem exists_sandersChain_step (K L c : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hc : 0 < c) :
    ∃ (L' c' : ℝ), 1 ≤ L' ∧ 0 < c' ∧
      ∀ {G : Type*} [Group G] {A T : Set G},
        A.Finite → IsApproximateSubgroup K A →
        T.Finite → IsApproximateSubgroup L T → T ^ 4 ⊆ A ^ 4 →
        c * (A.ncard : ℝ) ≤ (T.ncard : ℝ) →
        ∃ T' : Set G, T'.Finite ∧ IsApproximateSubgroup L' T' ∧ T' ^ 4 ⊆ A ^ 4 ∧
          (T' ^ 4) ^ 4 ⊆ T ^ 4 ∧
          (∀ a ∈ A, ∀ x ∈ T' ^ 4, a * x * a⁻¹ ∈ T ^ 4) ∧
          c' * (A.ncard : ℝ) ≤ (T'.ncard : ℝ) := by
  let cW : ℝ := sandersDensity L (max 8 (4 * 16)) * c
  have hcW : 0 < cW := mul_pos (sandersDensity_pos L _) hc
  let LW : ℝ := sandersApproxConst L 16
  have hLW : 1 ≤ LW := one_le_sandersApproxConst hL 16
  let rmax : ℕ := Nat.floor (K ^ 4 / cW + 1) + 1
  have hrmax : 1 ≤ rmax := by omega
  let cV : ℝ := sandersDensity LW (max 8 (4 * 64)) * cW
  have hcV : 0 < cV := mul_pos (sandersDensity_pos LW _) hcW
  let cU : ℝ := (min 1 cV) ^ rmax / (K ^ 11) ^ rmax
  have hcU : 0 < cU :=
    div_pos (pow_pos (lt_min zero_lt_one hcV) rmax) (pow_pos (by positivity) rmax)
  let L' : ℝ := (K ^ 3 / cU) ^ 3
  have hL' : 1 ≤ L' := by
    have hK3 : (1 : ℝ) ≤ K ^ 3 := one_le_pow₀ hK
    have hcU_le : cU ≤ 1 := by
      have hnum : (min 1 cV) ^ rmax ≤ 1 :=
        pow_le_one₀ (le_min zero_le_one hcV.le) (min_le_left 1 cV)
      have hden : (1 : ℝ) ≤ (K ^ 11) ^ rmax := one_le_pow₀ (one_le_pow₀ hK)
      exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)
    exact one_le_pow₀ (by rw [one_le_div hcU]; linarith)
  refine ⟨L', cU, hL', hcU, fun {G} _ {A T} hAfin hA hTfin hT hT4A4 hTcard ↦ ?_⟩
  classical
  -- Step 1: W ⊆ T^4 with W^16 ⊆ T^4
  obtain ⟨W, hWfin, hWapprox, hWT4, hW16T4, hWcardT⟩ :=
    exists_sanders_approxSubgroup hTfin hT (m := 16) (by decide)
  have hWA4 : W ⊆ A ^ 4 := hWT4.trans hT4A4
  have hWcard : cW * (A.ncard : ℝ) ≤ (W.ncard : ℝ) := by
    calc cW * (A.ncard : ℝ) = sandersDensity L (max 8 (4 * 16)) * (c * (A.ncard : ℝ)) := by
          dsimp [cW]; ring
      _ ≤ sandersDensity L (max 8 (4 * 16)) * (T.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hTcard (sandersDensity_pos L _).le
      _ ≤ (W.ncard : ℝ) := hWcardT
  -- Step 2: Right-translate cover A ⊆ W^2 * Y with 1 ∈ Y, Y ⊆ A, |Y| ≤ rmax
  obtain ⟨Y, hYfin, h1Y, hYA, hYcard, hYcov⟩ :=
    exists_ruzsa_cover_right_one_mem hAfin hA hWfin hWapprox.one_mem hWapprox.inv_eq_self
      hWA4 hcW hWcard
  -- Step 3: V ⊆ W^4 with V^64 ⊆ W^4
  obtain ⟨V, hVfin, hVapprox, hVW4, hV64W4, hVcardW⟩ :=
    exists_sanders_approxSubgroup hWfin hWapprox (m := 64) (by decide)
  have hW4T4 : W ^ 4 ⊆ T ^ 4 :=
    (Set.pow_subset_pow_right hWapprox.one_mem (by decide : 4 ≤ 16)).trans hW16T4
  have hVA4 : V ⊆ A ^ 4 := hVW4.trans (hW4T4.trans hT4A4)
  have hVcard : cV * (A.ncard : ℝ) ≤ (V.ncard : ℝ) := by
    calc cV * (A.ncard : ℝ) = sandersDensity LW (max 8 (4 * 64)) * (cW * (A.ncard : ℝ)) := by
          dsimp [cV]; ring
      _ ≤ sandersDensity LW (max 8 (4 * 64)) * (W.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hWcard (sandersDensity_pos LW _).le
      _ ≤ (V.ncard : ℝ) := hVcardW
  -- Step 4: Enumerate Y as Fin r and form U = ⋂_{y ∈ Y} (y⁻¹ V y) * (y⁻¹ V y)⁻¹
  let FY : Finset G := hYfin.toFinset
  have hFY : (FY : Set G) = Y := hYfin.coe_toFinset
  let r : ℕ := FY.card
  have hr_pos : 1 ≤ r := by
    have hne : FY.Nonempty := ⟨1, by rwa [← Finset.mem_coe, hFY]⟩
    exact hne.card_pos
  have hr_le : r ≤ rmax := by
    have hrcard : (r : ℝ) ≤ K ^ 4 / cW + 1 := by
      change (FY.card : ℝ) ≤ K ^ 4 / cW + 1
      rw [← Set.ncard_coe_finset, hFY]; exact hYcard
    have hnn : 0 ≤ K ^ 4 / cW + 1 := by positivity
    have hfl : r ≤ Nat.floor (K ^ 4 / cW + 1) := (Nat.le_floor_iff hnn).mpr hrcard
    omega
  let eY : Fin r ≃ FY := (Fintype.equivFinOfCardEq (Fintype.card_coe FY)).symm
  let yfn : Fin r → G := fun j ↦ (eY j).val
  have hyfn_mem : ∀ j, yfn j ∈ Y := fun j ↦ hFY ▸ (eY j).property
  have hyfn_surj : ∀ y ∈ Y, ∃ j : Fin r, yfn j = y := fun y hy ↦ by
    let y' : FY := ⟨y, by rwa [← Finset.mem_coe, hFY]⟩
    exact ⟨eY.symm y', by simp [yfn, y']⟩
  let B : Fin r → Set G := fun j ↦ (fun x ↦ (yfn j)⁻¹ * x * yfn j) '' V
  have hBA6 : ∀ j, B j ⊆ A ^ 6 := fun j ↦ by
    rintro _ ⟨v, hv, rfl⟩
    have hyA : yfn j ∈ A := hYA (hyfn_mem j)
    have hyinvA : (yfn j)⁻¹ ∈ A := by rwa [← Set.mem_inv, hA.inv_eq_self]
    have hvA4 : v ∈ A ^ 4 := hVA4 hv
    have h1 : (yfn j)⁻¹ * v ∈ A ^ 5 := by
      rw [show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one]
      exact Set.mul_mem_mul hyinvA hvA4
    have h2 : ((yfn j)⁻¹ * v) * yfn j ∈ A ^ 6 := by
      rw [show (6 : ℕ) = 5 + 1 by rfl, pow_add, pow_one]
      exact Set.mul_mem_mul h1 hyA
    exact h2
  have hBcard : ∀ j, cV * (A.ncard : ℝ) ≤ ((B j).ncard : ℝ) := fun j ↦ by
    have hinj : Function.Injective (fun x : G ↦ (yfn j)⁻¹ * x * yfn j) := fun x₁ x₂ hEq ↦
      mul_left_cancel (mul_right_cancel hEq)
    rw [Set.ncard_image_of_injective V hinj]
    exact hVcard
  have hA6fin : (A ^ 6).Finite := by rw [← cayleyBall_def]; exact finite_cayleyBall hAfin 6
  have hA6_inv_mul : (A ^ 6)⁻¹ * A ^ 6 = A ^ 12 := by
    rw [← inv_pow, hA.inv_eq_self, ← pow_add]
  have hA6card : (((A ^ 6)⁻¹ * A ^ 6).ncard : ℝ) ≤ K ^ 11 * (A.ncard : ℝ) := by
    rw [hA6_inv_mul]
    simpa using hA.ncard_pow_le hAfin 12
  let U : Set G := ⋂ j : Fin r, B j * (B j)⁻¹
  have hU_card_r : (cV ^ r / (K ^ 11) ^ (r - 1)) * (A.ncard : ℝ) ≤ (U.ncard : ℝ) :=
    ncard_iInter_mul_inv_ge hr_pos hAfin ⟨1, hA.one_mem⟩ hA6fin hBA6 hcV (by positivity) hBcard
      hA6card
  have hU_density : cU * (A.ncard : ℝ) ≤ (U.ncard : ℝ) := by
    have hnum : (min 1 cV) ^ rmax ≤ cV ^ r := by
      have h1 : (min 1 cV) ^ rmax ≤ (min 1 cV) ^ r :=
        pow_le_pow_of_le_one (le_min zero_le_one hcV.le) (min_le_left 1 cV) hr_le
      have h2 : (min 1 cV) ^ r ≤ cV ^ r :=
        pow_le_pow_left₀ (le_min zero_le_one hcV.le) (min_le_right 1 cV) r
      exact h1.trans h2
    have hden : (K ^ 11) ^ (r - 1) ≤ (K ^ 11) ^ rmax :=
      pow_le_pow_right₀ (one_le_pow₀ hK) (by omega)
    have hratio : cU ≤ cV ^ r / (K ^ 11) ^ (r - 1) := by
      dsimp [cU]
      exact div_le_div₀ (pow_nonneg hcV.le r) hnum (pow_pos (by positivity) (r - 1)) hden
    exact (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)).trans hU_card_r
  -- Algebraic properties of U
  have hBj_mul_inv : ∀ j, B j * (B j)⁻¹ = (fun x ↦ (yfn j)⁻¹ * x * yfn j) '' (V ^ 2) := fun j ↦ by
    ext z; simp only [B, Set.mem_mul, Set.mem_inv, Set.mem_image, sq]
    constructor
    · rintro ⟨_, ⟨v₁, hv₁, rfl⟩, w, ⟨v₂, hv₂, hw⟩, rfl⟩
      have hw' : w = (yfn j)⁻¹ * v₂⁻¹ * yfn j := by
        have hinv := congrArg Inv.inv hw
        simpa [mul_assoc] using hinv.symm
      refine ⟨v₁ * v₂⁻¹, Set.mul_mem_mul hv₁ (hVapprox.inv_eq_self ▸ Set.inv_mem_inv.mpr hv₂), ?_⟩
      rw [hw']; group
    · rintro ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
      refine ⟨(yfn j)⁻¹ * v₁ * yfn j, ⟨v₁, hv₁, rfl⟩, (yfn j)⁻¹ * v₂ * yfn j, ?_, by group⟩
      refine ⟨v₂⁻¹, hVapprox.inv_eq_self ▸ Set.inv_mem_inv.mpr hv₂, by group⟩
  have hU_conj : ∀ y ∈ Y, ∀ u ∈ U, y * u * y⁻¹ ∈ V ^ 2 := fun y hy u hu ↦ by
    obtain ⟨j, rfl⟩ := hyfn_surj y hy
    have huj : u ∈ B j * (B j)⁻¹ := Set.mem_iInter.mp hu j
    rw [hBj_mul_inv j] at huj
    rcases huj with ⟨v, hv, rfl⟩
    simpa [mul_assoc] using hv
  have hU_sub_V2 : U ⊆ V ^ 2 := fun u hu ↦ by
    simpa using hU_conj 1 h1Y u hu
  have hV2fin : (V ^ 2).Finite := by rw [← cayleyBall_def]; exact finite_cayleyBall hVfin 2
  have hUfin : U.Finite := hV2fin.subset hU_sub_V2
  have hU1 : (1 : G) ∈ U := by
    rw [Set.mem_iInter]
    intro j
    rw [hBj_mul_inv j]
    exact ⟨1, Set.one_mem_pow hVapprox.one_mem, by group⟩
  have hUinv : U⁻¹ = U := by
    ext u
    simp only [U, Set.mem_inv, Set.mem_iInter]
    refine forall_congr' fun j ↦ ?_
    rw [hBj_mul_inv j]
    constructor <;> rintro ⟨v, hv, hEq⟩
    · have hv' : v⁻¹ ∈ V ^ 2 := by
        have hV2inv : (V ^ 2)⁻¹ = V ^ 2 := by rw [← inv_pow, hVapprox.inv_eq_self]
        rwa [← hV2inv, Set.inv_mem_inv]
      refine ⟨v⁻¹, hv', ?_⟩
      have := congrArg Inv.inv hEq
      simpa [mul_assoc] using this
    · have hv' : v⁻¹ ∈ V ^ 2 := by
        have hV2inv : (V ^ 2)⁻¹ = V ^ 2 := by rw [← inv_pow, hVapprox.inv_eq_self]
        rwa [← hV2inv, Set.inv_mem_inv]
      refine ⟨v⁻¹, hv', ?_⟩
      have := congrArg Inv.inv hEq
      simpa [mul_assoc] using this
  have hU_pow_conj : ∀ (k : ℕ), ∀ y ∈ Y, ∀ x ∈ U ^ k, y * x * y⁻¹ ∈ (V ^ 2) ^ k := fun k y hy ↦ by
    induction k with
    | zero =>
      intro x hx; rw [pow_zero, Set.mem_one] at hx; subst hx; simp
    | succ k ih =>
      intro x hx
      rw [pow_succ] at hx ⊢
      rcases Set.mem_mul.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      have h1 := ih x₁ hx₁
      have h2 := hU_conj y hy x₂ hx₂
      have hEq : y * (x₁ * x₂) * y⁻¹ = (y * x₁ * y⁻¹) * (y * x₂ * y⁻¹) := by group
      rw [hEq]
      exact Set.mul_mem_mul h1 h2
  -- Set T' = U ^ 2
  let T' : Set G := U ^ 2
  have hU3_sub : U ^ 3 ⊆ A ^ 4 := by
    calc U ^ 3 ⊆ (V ^ 2) ^ 3 := Set.pow_subset_pow_left hU_sub_V2
      _ = V ^ 6 := by rw [← pow_mul]
      _ ⊆ V ^ 64 := Set.pow_subset_pow_right hVapprox.one_mem (by decide)
      _ ⊆ W ^ 4 := hV64W4
      _ ⊆ T ^ 4 := hW4T4
      _ ⊆ A ^ 4 := hT4A4
  have hA4fin : (A ^ 4).Finite := by rw [← cayleyBall_def]; exact finite_cayleyBall hAfin 4
  have hU3_card : ((U ^ 3).ncard : ℝ) ≤ (K ^ 3 / cU) * (U.ncard : ℝ) := by
    have h1 : ((U ^ 3).ncard : ℝ) ≤ ((A ^ 4).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hU3_sub hA4fin)
    have h2 : ((A ^ 4).ncard : ℝ) ≤ K ^ 3 * (A.ncard : ℝ) := by
      simpa using hA.ncard_pow_le hAfin 4
    calc ((U ^ 3).ncard : ℝ) ≤ K ^ 3 * (A.ncard : ℝ) := h1.trans h2
      _ = (K ^ 3 / cU) * (cU * (A.ncard : ℝ)) := by field_simp [hcU.ne']
      _ ≤ (K ^ 3 / cU) * (U.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hU_density (div_nonneg (pow_nonneg (by linarith) 3) hcU.le)
  have hT'approx : IsApproximateSubgroup L' T' :=
    isApproximateSubgroup_sq_of_ncard_pow_three_le hUfin hU1 hUinv hU3_card
  have hT'fin : T'.Finite := by
    rw [show T' = cayleyBall U 2 from (cayleyBall_def U 2).symm]
    exact finite_cayleyBall hUfin 2
  have hT'16 : (T' ^ 4) ^ 4 ⊆ T ^ 4 := by
    have h32 : (T' ^ 4) ^ 4 = U ^ 32 := by simp [T', ← pow_mul]
    rw [h32]
    calc U ^ 32 ⊆ (V ^ 2) ^ 32 := Set.pow_subset_pow_left hU_sub_V2
      _ = V ^ 64 := by rw [← pow_mul]
      _ ⊆ W ^ 4 := hV64W4
      _ ⊆ T ^ 4 := hW4T4
  have hT'4A4 : T' ^ 4 ⊆ A ^ 4 :=
    ((Set.subset_pow (Set.one_mem_pow (Set.one_mem_pow hU1)) (by decide : 4 ≠ 0)).trans hT'16).trans
      hT4A4
  have hT'conj : ∀ a ∈ A, ∀ x ∈ T' ^ 4, a * x * a⁻¹ ∈ T ^ 4 := by
    intro a ha x hx
    rcases Set.mem_mul.mp (hYcov ha) with ⟨w, hw, y, hy, rfl⟩
    have hxU8 : x ∈ U ^ 8 := by simpa [T', ← pow_mul] using hx
    have hyx : y * x * y⁻¹ ∈ W ^ 4 := by
      have h1 : y * x * y⁻¹ ∈ V ^ 16 := by
        simpa [← pow_mul] using hU_pow_conj 8 y hy x hxU8
      exact ((Set.pow_subset_pow_right hVapprox.one_mem (by decide : 16 ≤ 64)).trans hV64W4) h1
    have hwinv : w⁻¹ ∈ W ^ 2 := by
      have hW2inv : (W ^ 2)⁻¹ = W ^ 2 := by rw [← inv_pow, hWapprox.inv_eq_self]
      rwa [← hW2inv, Set.inv_mem_inv]
    have hEq : (w * y) * x * (w * y)⁻¹ = (w * (y * x * y⁻¹)) * w⁻¹ := by group
    rw [hEq]
    have h6 : w * (y * x * y⁻¹) ∈ W ^ 6 := by
      rw [show (6 : ℕ) = 2 + 4 by rfl, pow_add]
      exact Set.mul_mem_mul hw hyx
    have h8 : (w * (y * x * y⁻¹)) * w⁻¹ ∈ W ^ 8 := by
      rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add]
      exact Set.mul_mem_mul h6 hwinv
    exact ((Set.pow_subset_pow_right hWapprox.one_mem (by decide : 8 ≤ 16)).trans hW16T4) h8
  have hT'card : cU * (A.ncard : ℝ) ≤ (T'.ncard : ℝ) :=
    hU_density.trans (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.subset_pow hU1 (by decide)) hT'fin))
  exact ⟨T', hT'fin, hT'approx, hT'4A4, hT'16, hT'conj, hT'card⟩

/-- Uniform conjugation-invariant Sanders chain: for every `K ≥ 1`, there exist uniform covering
bounds `M : ℕ → ℝ` (depending only on `K`) such that every finite `K`-approximate subgroup `A`
admits a descending chain `S : ℕ → Set G` inside `A ^ 4` with `S 0 = A ^ 4`, `S (i + 1) ^ 4 ⊆ S i`,
`a * S (i + 1) * a⁻¹ ⊆ S i` for all `a ∈ A`, and `A ⊆ X_i * S i` for some `X_i ⊆ A` with
`|X_i| ≤ M i`. -/
theorem exists_sandersChain {K : ℝ} (hK : 1 ≤ K) :
    ∃ M : ℕ → ℝ, (∀ i, 1 ≤ M i) ∧
      ∀ {G : Type*} [Group G] {A : Set G}, A.Finite → IsApproximateSubgroup K A →
        ∃ S : ℕ → Set G,
          S 0 = A ^ 4 ∧
          (∀ i, (S i).Finite ∧ (1 : G) ∈ S i ∧ (S i)⁻¹ = S i ∧ S i ⊆ A ^ 4) ∧
          (∀ i, S (i + 1) ^ 4 ⊆ S i) ∧
          (∀ i, ∀ a ∈ A, ∀ x ∈ S (i + 1), a * x * a⁻¹ ∈ S i) ∧
          (∀ i, ∃ X : Set G, X.Finite ∧ X ⊆ A ∧ (X.ncard : ℝ) ≤ M i ∧ A ⊆ X * S i) := by
  -- Define sequences (L_i, c_i) by recursion using Classical.choose on exists_sandersChain_step
  let stepRec : ℕ → { p : ℝ × ℝ // 1 ≤ p.1 ∧ 0 < p.2 } :=
    Nat.rec ⟨(K, 1), hK, zero_lt_one⟩ fun _ prev ↦
      let h := exists_sandersChain_step K prev.val.1 prev.val.2 hK prev.property.1 prev.property.2
      ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
        (Classical.choose_spec (Classical.choose_spec h)).1,
        (Classical.choose_spec (Classical.choose_spec h)).2.1⟩
  let M : ℕ → ℝ := fun i ↦ max 1 (K ^ 4 / (stepRec i).val.2)
  refine ⟨M, fun i ↦ le_max_left 1 _, fun {G} _ {A} hAfin hA ↦ ?_⟩
  -- Build T : ℕ → { T : Set G // ... } recursively
  let PropT : ℕ → Set G → Prop := fun i T ↦
    T.Finite ∧ IsApproximateSubgroup (stepRec i).val.1 T ∧ T ^ 4 ⊆ A ^ 4 ∧
      (stepRec i).val.2 * (A.ncard : ℝ) ≤ (T.ncard : ℝ)
  have hT0 : PropT 0 A := ⟨hAfin, hA, Subset.rfl, by simp [stepRec]⟩
  have hStep : ∀ i T, PropT i T →
      ∃ T', PropT (i + 1) T' ∧ (T' ^ 4) ^ 4 ⊆ T ^ 4 ∧
        (∀ a ∈ A, ∀ x ∈ T' ^ 4, a * x * a⁻¹ ∈ T ^ 4) := fun i T hT ↦ by
    let prev := stepRec i
    let h := exists_sandersChain_step K prev.val.1 prev.val.2 hK prev.property.1 prev.property.2
    have hmain := (Classical.choose_spec (Classical.choose_spec h)).2.2 hAfin hA hT.1 hT.2.1
      hT.2.2.1 hT.2.2.2
    rcases hmain with ⟨T', h1, h2, h3, h4, h5, h6⟩
    exact ⟨T', ⟨h1, h2, h3, h6⟩, h4, h5⟩
  -- Use Nat.rec directly on dependent subtype { T : Set G // PropT i T }
  let Tdep : (i : ℕ) → { T : Set G // PropT i T } :=
    Nat.rec ⟨A, hT0⟩ fun i prev ↦
      ⟨Classical.choose (hStep i prev.val prev.property),
        (Classical.choose_spec (hStep i prev.val prev.property)).1⟩
  let S : ℕ → Set G := fun i ↦ (Tdep i).val ^ 4
  have hS0 : S 0 = A ^ 4 := rfl
  have hSprops : ∀ i, (S i).Finite ∧ (1 : G) ∈ S i ∧ (S i)⁻¹ = S i ∧ S i ⊆ A ^ 4 := fun i ↦ by
    have hTi := (Tdep i).property
    have hSfin : (S i).Finite := by
      rw [show S i = cayleyBall (Tdep i).val 4 from (cayleyBall_def _ 4).symm]
      exact finite_cayleyBall hTi.1 4
    refine ⟨hSfin, Set.one_mem_pow hTi.2.1.one_mem, ?_, hTi.2.2.1⟩
    simp [S, ← inv_pow, hTi.2.1.inv_eq_self]
  have hSstep : ∀ i, S (i + 1) ^ 4 ⊆ S i := fun i ↦
    (Classical.choose_spec (hStep i (Tdep i).val (Tdep i).property)).2.1
  have hSconj : ∀ i, ∀ a ∈ A, ∀ x ∈ S (i + 1), a * x * a⁻¹ ∈ S i := fun i ↦
    (Classical.choose_spec (hStep i (Tdep i).val (Tdep i).property)).2.2
  have hScov : ∀ i, ∃ X : Set G, X.Finite ∧ X ⊆ A ∧ (X.ncard : ℝ) ≤ M i ∧ A ⊆ X * S i := by
    intro i
    have hTi := (Tdep i).property
    have hTiA4 : (Tdep i).val ⊆ A ^ 4 :=
      (Set.subset_pow hTi.2.1.one_mem (by decide : 4 ≠ 0)).trans hTi.2.2.1
    obtain ⟨X, hXfin, hXA, hXcard, hcov⟩ := exists_ruzsa_cover_left hAfin hA hTi.1 hTi.2.1.one_mem
      hTi.2.1.inv_eq_self hTiA4 (stepRec i).property.2 hTi.2.2.2
    refine ⟨X, hXfin, hXA, hXcard.trans (le_max_right 1 _), ?_⟩
    exact hcov.trans (Set.mul_subset_mul_left
      (Set.pow_subset_pow_right hTi.2.1.one_mem (by decide : 2 ≤ 4)))
  exact ⟨S, hS0, hSprops, hSstep, hSconj, hScov⟩

end SandersChain

end Group

