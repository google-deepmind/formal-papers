module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzClassification

/-!
# Hyperbolic Margulis Lemma and Parabolic Thin Regions

This module establishes the discrete torsion-free dichotomy, the hyperbolic Margulis lemma in all
dimensions, and precise invariance of Margulis parabolic thin regions for discrete torsion-free
subgroups `Γ ≤ O⁺(WithLp 2 (E × ℝ))` (with `[FiniteDimensional ℝ E]`):

1. **Discrete torsion-free subgroups** (`IsTorsionFree`):
   - Equivalence with fixed-point-free action on `hyperboloid (WithLp 2 (E × ℝ))`
     (`IsTorsionFree.smul_hyperboloid_ne`).
   - Parabolic/loxodromic dichotomy on `Γ \ {1}` and invariance under positive powers
     (`IsTorsionFree.isParabolic_pow_iff`, `IsTorsionFree.isLoxodromic_pow_iff`).
   - Absence of axis-reversing elements (`IsTorsionFree.not_swap_sphere_pair`,
     `IsTorsionFree.fix_both_of_preserve_pair`).
2. **Hyperbolic Margulis Lemma**:
   - Zassenhaus commutator contraction in operator norm on `ℝ × V`
     (`zassenhaus_commutator_norm_le`).
   - Compactness pigeonhole on `lorentzBaseStabilizer` and explicit Cartan boost bound
     (`norm_lorentzBoost_toCLM_sub_one_le`).
   - Universal constant `margulisConstant E > 0` and **`margulis_lemma`**.
3. **Parabolic Thin Regions**:
   - `parabolicSubgroup`, `IsParabolicFixedPoint`, `parabolicThin`, `isOpen_parabolicThin`,
     `parabolicThin_precisely_invariant`, `disjoint_parabolicThin`,
     `disjoint_parabolicThin_loxodromic`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise

namespace TauCeti

/-! ### 1. Discrete Torsion-Free Subgroups -/

section TorsionFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A subgroup `Γ ≤ O⁺(V)` is **torsion-free** if no nontrivial element has finite order. -/
def IsTorsionFree (Γ : Subgroup (OrthochronousLorentz V)) : Prop :=
  ∀ γ ∈ Γ, γ ≠ 1 → ∀ m : ℕ, 0 < m → γ ^ m ≠ 1

theorem IsTorsionFree.pow_ne_one {Γ : Subgroup (OrthochronousLorentz V)}
    (hΓ : IsTorsionFree Γ) {γ : OrthochronousLorentz V} (hγ : γ ∈ Γ) (hne : γ ≠ 1)
    {m : ℕ} (hm : 0 < m) : γ ^ m ≠ 1 := hΓ γ hγ hne m hm

/-- Conjugating a subgroup `Γ ≤ O⁺(V)` by `h : O⁺(V)`. -/
def conjSubgroup (h : OrthochronousLorentz V) (Γ : Subgroup (OrthochronousLorentz V)) :
    Subgroup (OrthochronousLorentz V) :=
  Γ.map (MulAut.conj h).toMonoidHom

theorem mem_conjSubgroup_iff {h : OrthochronousLorentz V}
    {Γ : Subgroup (OrthochronousLorentz V)} {g : OrthochronousLorentz V} :
    g ∈ conjSubgroup h Γ ↔ h⁻¹ * g * h ∈ Γ := by
  simp only [conjSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨?_, fun hg ↦ ⟨h⁻¹ * g * h, hg, by group⟩⟩
  rintro ⟨γ, hγ, rfl⟩
  have heq : h⁻¹ * (h * γ * h⁻¹) * h = γ := by group
  rwa [heq]

theorem isTorsionFree_conj (h : OrthochronousLorentz V)
    {Γ : Subgroup (OrthochronousLorentz V)} (hΓ : IsTorsionFree Γ) :
    IsTorsionFree (conjSubgroup h Γ) := by
  intro g hg hne m hm hpow
  rw [mem_conjSubgroup_iff] at hg
  have hne' : h⁻¹ * g * h ≠ 1 := fun h1 ↦ hne (by
    have h2 := congrArg (fun u ↦ h * u * h⁻¹) h1
    simpa [mul_assoc] using h2)
  refine hΓ _ hg hne' m hm ?_
  rw [show h⁻¹ * g * h = h⁻¹ * g * (h⁻¹)⁻¹ by simp, conj_pow, hpow]; group

theorem discreteTopology_conj [FiniteDimensional ℝ V] (h : OrthochronousLorentz V)
    (Γ : Subgroup (OrthochronousLorentz V)) [DiscreteTopology Γ] :
    DiscreteTopology (conjSubgroup h Γ) := by
  let e : Γ ≃ₜ conjSubgroup h Γ :=
    { toFun := fun x ↦ ⟨h * x.val * h⁻¹, mem_conjSubgroup_iff.mpr (by
        have heq : h⁻¹ * (h * x.val * h⁻¹) * h = x.val := by group
        rw [heq]; exact x.property)⟩
      invFun := fun y ↦ ⟨h⁻¹ * y.val * h, mem_conjSubgroup_iff.mp y.property⟩
      left_inv := fun x ↦ Subtype.ext (by group)
      right_inv := fun y ↦ Subtype.ext (by group)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _ }
  exact e.symm.isEmbedding.discreteTopology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a discrete torsion-free subgroup `Γ ≤ O⁺(WithLp 2 (E × ℝ))`, every nontrivial element acts
freely on `hyperboloid (WithLp 2 (E × ℝ))`. -/
theorem IsTorsionFree.smul_hyperboloid_ne
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hγ : γ ∈ Γ) (hne : γ ≠ 1) (x : hyperboloid (WithLp 2 (E × ℝ))) : γ • x ≠ x := by
  intro hfix
  let o := cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))
  let s : OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
    (upperHalfSpaceIwasawaSection (hyperboloidToUpperHalfSpace x)).val
  have hs : s • o = x := by
    rw [upperHalfSpaceIwasawaSection_smul_base, cayley_hyperboloidToUpperHalfSpace]
  have hk_mem : s⁻¹ * γ * s ∈ lorentzBaseStabilizer (WithLp 2 (E × ℝ)) := by
    rw [mem_lorentzBaseStabilizer_iff]
    have h1 : (s⁻¹ * γ * s) • o = o := by rw [mul_smul, mul_smul, hs, hfix, ← hs, inv_smul_smul]
    have h2 := congrArg Subtype.val h1
    simpa only [OrthochronousLorentz.coe_smul_hyperboloid, o, cayleyToHyperboloid_basePoint]
      using h2
  let K : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
    (fun k ↦ s * k * s⁻¹) '' (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)
  have hK_comp : IsCompact K := isCompact_lorentzBaseStabilizer.image
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hfin : (K ∩ (Γ : Set _)).Finite := finite_inter_of_isCompact_discrete Γ hK_comp
  have hsub : Set.range (fun n : ℕ ↦ γ ^ n) ⊆ K ∩ (Γ : Set _) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨(s⁻¹ * γ * s) ^ n, (lorentzBaseStabilizer _).pow_mem hk_mem n, ?_⟩, Γ.pow_mem hγ n⟩
    dsimp only
    rw [show s⁻¹ * γ * s = s⁻¹ * γ * (s⁻¹)⁻¹ by simp, conj_pow]; group
  have hnot_inj : ¬ Function.Injective (fun n : ℕ ↦ γ ^ n) := fun hinj ↦
    Set.infinite_range_of_injective hinj (hfin.subset hsub)
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨m₁, m₂, heq, hne_m⟩ := hnot_inj
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this m₂ m₁ heq.symm hne_m.symm (lt_of_le_of_ne (not_lt.mp hlt) hne_m.symm)
  refine hΓ γ hγ hne (m₂ - m₁) (Nat.sub_pos_of_lt hlt) ?_
  have h1 : γ ^ m₁ * γ ^ (m₂ - m₁) = γ ^ m₁ * 1 := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, heq]
  exact mul_left_cancel h1

theorem IsTorsionFree.isParabolic_or_isLoxodromic
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hγ : γ ∈ Γ) (hne : γ ≠ 1) : IsParabolic γ ∨ IsLoxodromic γ :=
  isParabolic_or_isLoxodromic_of_forall_smul_ne (hΓ.smul_hyperboloid_ne hγ hne)

theorem IsTorsionFree.isParabolic_pow_iff
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hγ : γ ∈ Γ) (hne : γ ≠ 1) {m : ℕ} (hm : 0 < m) :
    IsParabolic (γ ^ m) ↔ IsParabolic γ := by
  have hpow_ne : γ ^ m ≠ 1 := hΓ γ hγ hne m hm
  have hpow_mem : γ ^ m ∈ Γ := Γ.pow_mem hγ m
  have hlox_pow : IsLoxodromic γ → IsLoxodromic (γ ^ m) := fun hl ↦ by
    obtain ⟨h, A, hconj⟩ := hl.exists_conj_similarity
    have hconj_pow : h * γ ^ m * h⁻¹ =
        lorentzSimilarity (Real.exp ((m : ℝ) * translationLength γ))
          (Real.exp_pos _) (A ^ m) 0 := by
      rw [← conj_pow, hconj, lorentzSimilarity_pow]
      congr 1; rw [← Real.exp_natCast_mul]
    exact isLoxodromic_iff_exists_conj_similarity.mpr
      ⟨h, (m : ℝ) * translationLength γ, A ^ m, mul_pos (Nat.cast_pos.mpr hm) hl.2, hconj_pow⟩
  have hpara_pow : IsParabolic γ → IsParabolic (γ ^ m) := fun hp ↦ by
    obtain ⟨h, A, b, _, _, hconj⟩ := hp.exists_conj_similarity
    have hsim_pow : ∀ k : ℕ, ∃ bk : E,
        h * γ ^ k * h⁻¹ = lorentzSimilarity 1 one_pos (A ^ k) bk := fun k ↦ by
      induction k with
      | zero =>
          refine ⟨0, ?_⟩
          rw [pow_zero, pow_zero, mul_one, mul_inv_cancel]
          exact lorentzSimilarity_one.symm
      | succ j ih =>
          obtain ⟨bj, hbj⟩ := ih
          refine ⟨A bj + b, ?_⟩
          calc h * γ ^ (j + 1) * h⁻¹ = (h * γ * h⁻¹) * (h * γ ^ j * h⁻¹) := by
                rw [pow_succ']; group
            _ = lorentzSimilarity 1 one_pos A b * lorentzSimilarity 1 one_pos (A ^ j) bj := by
                rw [hconj, hbj]
            _ = lorentzSimilarity 1 one_pos (A ^ (j + 1)) (A bj + b) := by
                rw [lorentzSimilarity_mul]
                simp only [one_mul, one_smul, pow_succ']
                rfl
    obtain ⟨bm, hbm⟩ := hsim_pow m
    refine ⟨hΓ.smul_hyperboloid_ne hpow_mem hpow_ne, ?_⟩
    rw [← translationLength_conj h (γ ^ m), hbm, translationLength_lorentzSimilarity,
      Real.log_one, abs_zero]
  refine ⟨fun hp_m ↦ ?_, hpara_pow⟩
  rcases hΓ.isParabolic_or_isLoxodromic hγ hne with hp | hl
  · exact hp
  · exact (hp_m.not_isLoxodromic (hlox_pow hl)).elim

theorem IsTorsionFree.isLoxodromic_pow_iff
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hγ : γ ∈ Γ) (hne : γ ≠ 1) {m : ℕ} (hm : 0 < m) :
    IsLoxodromic (γ ^ m) ↔ IsLoxodromic γ := by
  have hpow_ne : γ ^ m ≠ 1 := hΓ γ hγ hne m hm
  have hpow_mem : γ ^ m ∈ Γ := Γ.pow_mem hγ m
  refine ⟨fun hl_m ↦ ?_, fun hl ↦ ?_⟩
  · rcases hΓ.isParabolic_or_isLoxodromic hγ hne with hp | hl
    · exact (((hΓ.isParabolic_pow_iff hγ hne hm).mpr hp).not_isLoxodromic hl_m).elim
    · exact hl
  · rcases hΓ.isParabolic_or_isLoxodromic hpow_mem hpow_ne with hp_m | hl_m
    · exact (((hΓ.isParabolic_pow_iff hγ hne hm).mp hp_m).not_isLoxodromic hl).elim
    · exact hl_m

/-- No element of a discrete torsion-free subgroup `Γ ≤ O⁺(WithLp 2 (E × ℝ))` can swap two distinct
points on `Metric.sphere 0 1`. -/
theorem IsTorsionFree.not_swap_sphere_pair
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hγ : γ ∈ Γ)
    {ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1} (hne : ξ₁ ≠ ξ₂) :
    ¬ (γ • ξ₁ = ξ₂ ∧ γ • ξ₂ = ξ₁) := by
  rintro ⟨h12, h21⟩
  have hγ_ne : γ ≠ 1 := fun h1 ↦ hne (by simpa [h1] using h12)
  obtain ⟨g₀, hg₀_1, hg₀_2⟩ :=
    OrthochronousLorentz.exists_smul_pair_eq_sphereZero_sphereInfinity hne
  let γ' := g₀ * γ * g₀⁻¹
  have hγ'_0 : γ' • (sphereZero (E := E)) = sphereInfinity := by
    rw [← hg₀_1]; simp [γ', mul_smul, h12, hg₀_2]
  have hγ'_inf : γ' • (sphereInfinity (E := E)) = sphereZero := by
    rw [← hg₀_2]; simp [γ', mul_smul, h21, hg₀_1]
  have hfix_inf : (lorentzUnitInversion * γ') • (sphereInfinity (E := E)) = sphereInfinity := by
    rw [mul_smul, hγ'_inf, lorentzUnitInversion_smul_sphereZero]
  have hfix_0 : (lorentzUnitInversion * γ') • (sphereZero (E := E)) = sphereZero := by
    rw [mul_smul, hγ'_0, lorentzUnitInversion_smul_sphereInfinity]
  obtain ⟨c, hc, A, b, hsim⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hfix_inf
  have hb0 : b = 0 := by
    rw [hsim, lorentzSimilarity_smul_sphereZero, ← stereoToSphere_zero] at hfix_0
    exact stereoToSphere_injective hfix_0
  subst hb0
  have hγ'_eq : γ' = lorentzUnitInversion * lorentzSimilarity c hc A 0 := by
    have h1 := congrArg (lorentzUnitInversion * ·) hsim
    simpa only [← mul_assoc, lorentzUnitInversion_mul_self, one_mul] using h1
  let o := cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))
  let s : ℝ := -(Real.log c / 2)
  let q := lorentzBoost (E := E) s • o
  have hsim_decomp : lorentzSimilarity c hc A 0 =
      lorentzBoost (Real.log c) * lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId A) := by
    rw [lorentzBoost_eq_similarity, ← lorentzSimilarity_one_zero, lorentzSimilarity_mul]
    simp only [Real.exp_log hc, mul_one, LinearIsometryEquiv.trans_refl,
      LinearIsometryEquiv.coe_refl, id_eq, smul_zero, add_zero]
  have hq_fix : γ' • q = q := by
    apply Subtype.ext
    have hq_val : (q : ℝ × WithLp 2 (E × ℝ)) = (Real.cosh s, WithLp.toLp 2 (0, Real.sinh s)) := by
      rw [OrthochronousLorentz.coe_smul_hyperboloid,
        show (o : ℝ × WithLp 2 (E × ℝ)) = (1, 0) from cayleyToHyperboloid_basePoint,
        lorentzBoost_apply_base]
    have hrot_fix : lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId A) • q = q := by
      apply Subtype.ext
      rw [OrthochronousLorentz.coe_smul_hyperboloid, hq_val, lorentzOfLinearIsometryEquiv_apply]
      refine Prod.ext rfl ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
      · change A 0 = 0; exact map_zero A
      · rfl
    have hboost_q : lorentzBoost (E := E) (Real.log c) • q =
        lorentzBoost (E := E) (Real.log c / 2) • o := by
      rw [← mul_smul, ← lorentzBoost_add]
      congr 2; simp only [s]; ring
    rw [hγ'_eq, hsim_decomp, mul_smul, mul_smul, hrot_fix, hboost_q,
      OrthochronousLorentz.coe_smul_hyperboloid, OrthochronousLorentz.coe_smul_hyperboloid,
      show (o : ℝ × WithLp 2 (E × ℝ)) = (1, 0) from cayleyToHyperboloid_basePoint,
      lorentzBoost_apply_base (E := E), lorentzUnitInversion_apply, hq_val]
    refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext rfl ?_))
    · simp only [s, Real.cosh_neg]
    · simp only [WithLp.toLp_snd, s, Real.sinh_neg]
  refine hΓ.smul_hyperboloid_ne hγ hγ_ne (g₀⁻¹ • q) ?_
  calc γ • (g₀⁻¹ • q) = g₀⁻¹ • (γ' • q) := by simp [γ', mul_smul]
    _ = g₀⁻¹ • q := by rw [hq_fix]

/-- Any element of a discrete torsion-free subgroup preserving a pair `{ξ₁, ξ₂}` of distinct
boundary points must fix both points individually. -/
theorem IsTorsionFree.fix_both_of_preserve_pair
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hγ : γ ∈ Γ)
    {ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1} (hne : ξ₁ ≠ ξ₂)
    (h1 : γ • ξ₁ = ξ₁ ∨ γ • ξ₁ = ξ₂) (h2 : γ • ξ₂ = ξ₁ ∨ γ • ξ₂ = ξ₂) :
    γ • ξ₁ = ξ₁ ∧ γ • ξ₂ = ξ₂ := by
  rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
  · exact (hne (MulAction.injective γ (h11.trans h21.symm))).elim
  · exact ⟨h11, h22⟩
  · exact (hΓ.not_swap_sphere_pair hγ hne ⟨h12, h21⟩).elim
  · exact (hne (MulAction.injective γ (h12.trans h22.symm))).elim

end TorsionFree

/-! ### 2. Hyperbolic Margulis Lemma -/

section MargulisLemma

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem lorentzBaseStabilizer_norm_apply {k : OrthochronousLorentz V}
    (hk : k ∈ lorentzBaseStabilizer V) (v : ℝ × V) : ‖k v‖ = ‖v‖ := by
  let R : V ≃ₗᵢ[ℝ] V := lorentzBaseStabilizerMulEquiv ⟨k, hk⟩
  have hk_eq : k = lorentzOfLinearIsometryEquiv R := by
    have h1 := lorentzBaseStabilizerMulEquiv.symm_apply_apply ⟨k, hk⟩
    exact (congrArg Subtype.val h1).symm
  rw [hk_eq, lorentzOfLinearIsometryEquiv_apply, Prod.norm_def, Prod.norm_def, R.norm_map]

theorem lorentzBaseStabilizer_opNorm_le_one {k : OrthochronousLorentz V}
    (hk : k ∈ lorentzBaseStabilizer V) : ‖k.toCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, OrthochronousLorentz.toCLM_apply]
    exact (lorentzBaseStabilizer_norm_apply hk v).le

theorem lorentzBaseStabilizer_opNorm_comp_left {k : OrthochronousLorentz V}
    (hk : k ∈ lorentzBaseStabilizer V) (T : (ℝ × V) →L[ℝ] (ℝ × V)) :
    ‖k.toCLM.comp T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
    change ‖k (T v)‖ ≤ ‖T‖ * ‖v‖
    rw [lorentzBaseStabilizer_norm_apply hk]
    exact T.le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h1 := (k.toCLM.comp T).le_opNorm v
    change ‖k (T v)‖ ≤ ‖k.toCLM.comp T‖ * ‖v‖ at h1
    rwa [lorentzBaseStabilizer_norm_apply hk] at h1

theorem lorentzBaseStabilizer_opNorm_comp_right {k : OrthochronousLorentz V}
    (hk : k ∈ lorentzBaseStabilizer V) (T : (ℝ × V) →L[ℝ] (ℝ × V)) :
    ‖T.comp k.toCLM‖ = ‖T‖ := by
  have hk_inv : k⁻¹ ∈ lorentzBaseStabilizer V := (lorentzBaseStabilizer V).inv_mem hk
  refine le_antisymm ?_ ?_
  · calc ‖T.comp k.toCLM‖ ≤ ‖T‖ * ‖k.toCLM‖ := ContinuousLinearMap.opNorm_comp_le T k.toCLM
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (lorentzBaseStabilizer_opNorm_le_one hk)
            (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  · have hcomp : (T.comp k.toCLM).comp k⁻¹.toCLM = T :=
      ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.comp_apply, OrthochronousLorentz.toCLM_apply,
          ← OrthochronousLorentz.mul_apply, mul_inv_cancel, OrthochronousLorentz.one_apply]
    calc ‖T‖ = ‖(T.comp k.toCLM).comp k⁻¹.toCLM‖ := by rw [hcomp]
      _ ≤ ‖T.comp k.toCLM‖ * ‖k⁻¹.toCLM‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖T.comp k.toCLM‖ * 1 :=
          mul_le_mul_of_nonneg_left (lorentzBaseStabilizer_opNorm_le_one hk_inv) (norm_nonneg _)
      _ = ‖T.comp k.toCLM‖ := mul_one _

private lemma orthochronousLorentz_toCLM_one :
    (1 : OrthochronousLorentz V).toCLM = ContinuousLinearMap.id ℝ (ℝ × V) := rfl

private lemma orthochronousLorentz_toCLM_mul (a b : OrthochronousLorentz V) :
    (a * b).toCLM = a.toCLM.comp b.toCLM := rfl

private lemma opNorm_id_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ‖ContinuousLinearMap.id ℝ X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [one_mul]; rfl

private lemma opNorm_inv_le_of_sub_one_le {a : OrthochronousLorentz V}
    (ha : ‖a.toCLM - ContinuousLinearMap.id ℝ (ℝ × V)‖ ≤ 1 / 16) :
    ‖a⁻¹.toCLM‖ ≤ 16 / 15 := by
  have h1 : a⁻¹.toCLM = ContinuousLinearMap.id ℝ (ℝ × V) -
      (a.toCLM - ContinuousLinearMap.id ℝ (ℝ × V)).comp a⁻¹.toCLM :=
    ContinuousLinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
        OrthochronousLorentz.toCLM_apply]
      have ha_inv : a (a⁻¹ v) = v := by
        rw [← OrthochronousLorentz.mul_apply, mul_inv_cancel, OrthochronousLorentz.one_apply]
      rw [ha_inv]; abel
  have hle : ‖a⁻¹.toCLM‖ ≤ 1 + (1 / 16) * ‖a⁻¹.toCLM‖ := by
    calc ‖a⁻¹.toCLM‖
        = ‖ContinuousLinearMap.id ℝ (ℝ × V) -
            (a.toCLM - ContinuousLinearMap.id ℝ (ℝ × V)).comp a⁻¹.toCLM‖ := by rw [← h1]
      _ ≤ ‖ContinuousLinearMap.id ℝ (ℝ × V)‖ +
            ‖(a.toCLM - ContinuousLinearMap.id ℝ (ℝ × V)).comp a⁻¹.toCLM‖ := norm_sub_le _ _
      _ ≤ 1 + ‖a.toCLM - ContinuousLinearMap.id ℝ (ℝ × V)‖ * ‖a⁻¹.toCLM‖ :=
          add_le_add opNorm_id_le_one (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 + (1 / 16) * ‖a⁻¹.toCLM‖ := by gcongr
  linarith

/-- **Zassenhaus commutator contraction** on `O⁺(V)`: if `‖a - 1‖ ≤ 1/16` and `‖b - 1‖ ≤ 1/16`,
then `‖[a, b] - 1‖ ≤ (1/4) * ‖a - 1‖`. -/
theorem zassenhaus_commutator_norm_le {a b : OrthochronousLorentz V}
    (ha : ‖a.toCLM - ContinuousLinearMap.id ℝ (ℝ × V)‖ ≤ 1 / 16)
    (hb : ‖b.toCLM - ContinuousLinearMap.id ℝ (ℝ × V)‖ ≤ 1 / 16) :
    ‖(a * b * a⁻¹ * b⁻¹).toCLM - ContinuousLinearMap.id ℝ (ℝ × V)‖ ≤
      (1 / 4) * ‖a.toCLM - ContinuousLinearMap.id ℝ (ℝ × V)‖ := by
  let I : (ℝ × V) →L[ℝ] (ℝ × V) := ContinuousLinearMap.id ℝ (ℝ × V)
  let A := a.toCLM - I
  let B := b.toCLM - I
  have hid : (a * b * a⁻¹ * b⁻¹).toCLM - I =
      ((A.comp B) - (B.comp A)).comp (a⁻¹.toCLM.comp b⁻¹.toCLM) :=
    ContinuousLinearMap.ext fun v ↦ by
      have ha_v : a (a⁻¹ (b⁻¹ v)) = b⁻¹ v := by
        rw [← OrthochronousLorentz.mul_apply, mul_inv_cancel, OrthochronousLorentz.one_apply]
      have hb_v : b (b⁻¹ v) = v := by
        rw [← OrthochronousLorentz.mul_apply, mul_inv_cancel, OrthochronousLorentz.one_apply]
      simp only [A, B, I, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        OrthochronousLorentz.toCLM_apply, OrthochronousLorentz.mul_apply, map_sub, ha_v, hb_v]
      abel
  have hinv_a : ‖a⁻¹.toCLM‖ ≤ 16 / 15 := opNorm_inv_le_of_sub_one_le ha
  have hinv_b : ‖b⁻¹.toCLM‖ ≤ 16 / 15 := opNorm_inv_le_of_sub_one_le hb
  have hAB : ‖A.comp B - B.comp A‖ ≤ 2 * ‖A‖ * ‖B‖ := by
    calc ‖A.comp B - B.comp A‖ ≤ ‖A.comp B‖ + ‖B.comp A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ = 2 * ‖A‖ * ‖B‖ := by ring
  calc ‖(a * b * a⁻¹ * b⁻¹).toCLM - I‖
      = ‖((A.comp B) - (B.comp A)).comp (a⁻¹.toCLM.comp b⁻¹.toCLM)‖ := by rw [hid]
    _ ≤ ‖A.comp B - B.comp A‖ * ‖a⁻¹.toCLM.comp b⁻¹.toCLM‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2 * ‖A‖ * ‖B‖) * (‖a⁻¹.toCLM‖ * ‖b⁻¹.toCLM‖) :=
        mul_le_mul hAB (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
    _ ≤ (2 * ‖A‖ * (1 / 16)) * ((16 / 15) * (16 / 15)) := by gcongr
    _ ≤ (1 / 4) * ‖A‖ := by nlinarith [norm_nonneg A]

/-- Compactness pigeonhole on `lorentzBaseStabilizer V`: there is a uniform positive bound `M`
such that every `k ∈ K` has `1 ≤ m ≤ M` with `‖k ^ m - 1‖ < 1 / 32`. -/
theorem exists_baseStabilizer_pigeonhole_bound [FiniteDimensional ℝ V] :
    ∃ M : ℕ, 0 < M ∧ ∀ k ∈ lorentzBaseStabilizer V,
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧
        ‖(k ^ m).toCLM - ContinuousLinearMap.id ℝ (ℝ × V)‖ < 1 / 32 := by
  have hcomp : IsCompact (OrthochronousLorentz.toCLM ''
      (lorentzBaseStabilizer V : Set (OrthochronousLorentz V))) :=
    isCompact_lorentzBaseStabilizer.image OrthochronousLorentz.isInducing_toCLM.continuous
  obtain ⟨F, hF_cov⟩ := hcomp.elim_finite_subcover
    (fun T : (ℝ × V) →L[ℝ] (ℝ × V) ↦ Metric.ball T (1 / 64))
    (fun _ ↦ Metric.isOpen_ball)
    (fun T _ ↦ Set.mem_iUnion.mpr ⟨T, Metric.mem_ball_self (by norm_num)⟩)
  have hF_ne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hmem : (1 : OrthochronousLorentz V).toCLM ∈
        OrthochronousLorentz.toCLM '' (lorentzBaseStabilizer V : Set _) :=
      ⟨1, (lorentzBaseStabilizer V).one_mem, rfl⟩
    have := hF_cov hmem
    simp [hempty] at this
  refine ⟨F.card, Finset.card_pos.mpr hF_ne, fun k hk ↦ ?_⟩
  have hmap : ∀ i : Fin (F.card + 1), ∃ c ∈ F, (k ^ (i : ℕ)).toCLM ∈ Metric.ball c (1 / 64) := by
    intro i
    have hmem : (k ^ (i : ℕ)).toCLM ∈
        OrthochronousLorentz.toCLM '' (lorentzBaseStabilizer V : Set _) :=
      ⟨k ^ (i : ℕ), (lorentzBaseStabilizer V).pow_mem hk _, rfl⟩
    simpa only [Set.mem_iUnion, exists_prop] using hF_cov hmem
  choose f hf_mem hf_ball using hmap
  let f' : Fin (F.card + 1) → F := fun i ↦ ⟨f i, hf_mem i⟩
  have hcard : Fintype.card F < Fintype.card (Fin (F.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f' hcard
  have hdist : ‖(k ^ (i : ℕ)).toCLM - (k ^ (j : ℕ)).toCLM‖ < 1 / 32 := by
    have hi : dist (k ^ (i : ℕ)).toCLM (f i) < 1 / 64 := Metric.mem_ball.mp (hf_ball i)
    have hj : dist (k ^ (j : ℕ)).toCLM (f j) < 1 / 64 := Metric.mem_ball.mp (hf_ball j)
    have hfi : f i = f j := congrArg Subtype.val hfeq
    rw [← dist_eq_norm]
    calc dist (k ^ (i : ℕ)).toCLM (k ^ (j : ℕ)).toCLM
        ≤ dist (k ^ (i : ℕ)).toCLM (f i) + dist (f j) (k ^ (j : ℕ)).toCLM := by
          rw [← hfi]; exact dist_triangle _ _ _
      _ = dist (k ^ (i : ℕ)).toCLM (f i) + dist (k ^ (j : ℕ)).toCLM (f j) := by
          rw [dist_comm (f j)]
      _ < 1 / 64 + 1 / 64 := add_lt_add hi hj
      _ = 1 / 32 := by norm_num
  have hcase : ∀ a b : ℕ, a < b → b ≤ F.card →
      ‖(k ^ a).toCLM - (k ^ b).toCLM‖ < 1 / 32 →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ F.card ∧
        ‖(k ^ m).toCLM - ContinuousLinearMap.id ℝ (ℝ × V)‖ < 1 / 32 := by
    intro a b hab hb hlt
    refine ⟨b - a, Nat.sub_pos_of_lt hab, le_trans (Nat.sub_le b a) hb, ?_⟩
    have hcomp_eq : ((k ^ b).toCLM - (k ^ a).toCLM).comp ((k ^ a)⁻¹).toCLM =
        (k ^ (b - a)).toCLM - ContinuousLinearMap.id ℝ (ℝ × V) :=
      ContinuousLinearMap.ext fun v ↦ by
        have hpow : k ^ b * (k ^ a)⁻¹ = k ^ (b - a) := by
          calc k ^ b * (k ^ a)⁻¹ = k ^ (b - a + a) * (k ^ a)⁻¹ := by
                rw [Nat.sub_add_cancel hab.le]
            _ = k ^ (b - a) := by rw [pow_add, mul_inv_cancel_right]
        simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
          OrthochronousLorentz.toCLM_apply]
        rw [← OrthochronousLorentz.mul_apply, ← OrthochronousLorentz.mul_apply, hpow,
          mul_inv_cancel, OrthochronousLorentz.one_apply]
    rw [← hcomp_eq,
      lorentzBaseStabilizer_opNorm_comp_right
        ((lorentzBaseStabilizer V).inv_mem ((lorentzBaseStabilizer V).pow_mem hk a)),
      norm_sub_rev]
    exact hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hcase i j hlt (Nat.lt_succ_iff.mp j.isLt) hdist
  · exact hcase j i hgt (Nat.lt_succ_iff.mp i.isLt) (by rwa [norm_sub_rev])

section FiniteDimMargulis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Explicit operator-norm bound `‖lorentzBoost ℓ - 1‖ ≤ exp ℓ - 1` for `0 ≤ ℓ`. -/
theorem norm_lorentzBoost_toCLM_sub_one_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ‖(lorentzBoost (E := E) ℓ).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤
      Real.exp ℓ - 1 := by
  have hsinh_nn : 0 ≤ Real.sinh ℓ := Real.sinh_nonneg_iff.mpr hℓ
  have hcosh_ge : 1 ≤ Real.cosh ℓ := Real.one_le_cosh ℓ
  have hexp : Real.cosh ℓ - 1 + Real.sinh ℓ = Real.exp ℓ - 1 := by
    linarith [Real.cosh_add_sinh ℓ]
  rw [← hexp]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
  have ht_le : |v.1| ≤ ‖v‖ := by
    rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_left _ _
  have hz_le : |v.2.snd| ≤ ‖v‖ := by
    have h1 : |v.2.snd| ≤ ‖v.2‖ := by
      rw [← Real.norm_eq_abs, WithLp.prod_norm_eq_of_L2]
      have hsq : ‖v.2.snd‖ ^ 2 ≤ ‖v.2.fst‖ ^ 2 + ‖v.2.snd‖ ^ 2 := by
        nlinarith [norm_nonneg v.2.fst]
      calc ‖v.2.snd‖ = Real.sqrt (‖v.2.snd‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖v.2.fst‖ ^ 2 + ‖v.2.snd‖ ^ 2) := Real.sqrt_le_sqrt hsq
    exact h1.trans (by rw [Prod.norm_def]; exact le_max_right _ _)
  have hdiff : ((lorentzBoost (E := E) ℓ).toCLM -
      ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))) v =
      ((Real.cosh ℓ - 1) * v.1 + Real.sinh ℓ * v.2.snd,
        WithLp.toLp 2 (0, Real.sinh ℓ * v.1 + (Real.cosh ℓ - 1) * v.2.snd)) := by
    change lorentzBoost ℓ v - v = _
    rw [lorentzBoost_eq_similarity, lorentzSimilarity_apply_eq]
    have hch : Real.cosh ℓ = (Real.exp ℓ + (Real.exp ℓ)⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hsh : Real.sinh ℓ = (Real.exp ℓ - (Real.exp ℓ)⁻¹) / 2 := by
      rw [Real.sinh_eq, Real.exp_neg]
    refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
    · simp only [Prod.fst_sub, inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero,
        add_zero, hch, hsh]
      ring
    · simp only [Prod.snd_sub, WithLp.ofLp_sub, Prod.fst_sub, LinearIsometryEquiv.coe_refl, id_eq,
        smul_zero, add_zero]
      change v.2.fst - v.2.fst = 0
      exact sub_self _
    · simp only [Prod.snd_sub, WithLp.ofLp_sub, Prod.snd_sub, inner_zero_right, mul_zero,
        norm_zero, zero_pow two_ne_zero, add_zero, hch, hsh]
      change _ - v.2.snd = _
      ring
  rw [hdiff, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [Real.norm_eq_abs]
    calc |(Real.cosh ℓ - 1) * v.1 + Real.sinh ℓ * v.2.snd|
        ≤ |(Real.cosh ℓ - 1) * v.1| + |Real.sinh ℓ * v.2.snd| := abs_add_le _ _
      _ = (Real.cosh ℓ - 1) * |v.1| + Real.sinh ℓ * |v.2.snd| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.cosh ℓ - 1),
            abs_of_nonneg hsinh_nn]
      _ ≤ (Real.cosh ℓ - 1) * ‖v‖ + Real.sinh ℓ * ‖v‖ := by gcongr
      _ = (Real.cosh ℓ - 1 + Real.sinh ℓ) * ‖v‖ := by ring
  · rw [WithLp.prod_norm_eq_of_L2]
    simp only [WithLp.toLp_fst, norm_zero, zero_pow two_ne_zero, zero_add, WithLp.toLp_snd,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
    calc |Real.sinh ℓ * v.1 + (Real.cosh ℓ - 1) * v.2.snd|
        ≤ |Real.sinh ℓ * v.1| + |(Real.cosh ℓ - 1) * v.2.snd| := abs_add_le _ _
      _ = Real.sinh ℓ * |v.1| + (Real.cosh ℓ - 1) * |v.2.snd| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hsinh_nn,
            abs_of_nonneg (by linarith : 0 ≤ Real.cosh ℓ - 1)]
      _ ≤ Real.sinh ℓ * ‖v‖ + (Real.cosh ℓ - 1) * ‖v‖ := by gcongr
      _ = (Real.cosh ℓ - 1 + Real.sinh ℓ) * ‖v‖ := by ring

omit [FiniteDimensional ℝ E] in
private lemma opNorm_pow_sub_pow_le {g k : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hk : k ∈ lorentzBaseStabilizer (WithLp 2 (E × ℝ))) {η : ℝ} (hη : 0 ≤ η)
    (hdiff : ‖g.toCLM - k.toCLM‖ ≤ η) (m : ℕ) :
    ‖(g ^ m).toCLM - (k ^ m).toCLM‖ ≤ (m : ℝ) * (1 + η) ^ m * η := by
  have hg_norm : ‖g.toCLM‖ ≤ 1 + η := by
    calc ‖g.toCLM‖ = ‖(g.toCLM - k.toCLM) + k.toCLM‖ := by rw [sub_add_cancel]
      _ ≤ ‖g.toCLM - k.toCLM‖ + ‖k.toCLM‖ := norm_add_le _ _
      _ ≤ η + 1 := add_le_add hdiff (lorentzBaseStabilizer_opNorm_le_one hk)
      _ = 1 + η := add_comm _ _
  induction m with
  | zero => simp
  | succ r ih =>
      have hdecomp : (g ^ (r + 1)).toCLM - (k ^ (r + 1)).toCLM =
          g.toCLM.comp ((g ^ r).toCLM - (k ^ r).toCLM) +
            (g.toCLM - k.toCLM).comp (k ^ r).toCLM :=
        ContinuousLinearMap.ext fun v ↦ by
          simp only [pow_succ', orthochronousLorentz_toCLM_mul, sub_apply, add_apply,
            ContinuousLinearMap.comp_apply, map_sub]
          abel
      have hk_r : k ^ r ∈ lorentzBaseStabilizer (WithLp 2 (E × ℝ)) :=
        (lorentzBaseStabilizer _).pow_mem hk r
      have h1 : ‖g.toCLM.comp ((g ^ r).toCLM - (k ^ r).toCLM)‖ ≤
          (1 + η) * ((r : ℝ) * (1 + η) ^ r * η) := by
        calc ‖g.toCLM.comp ((g ^ r).toCLM - (k ^ r).toCLM)‖
            ≤ ‖g.toCLM‖ * ‖(g ^ r).toCLM - (k ^ r).toCLM‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (1 + η) * ((r : ℝ) * (1 + η) ^ r * η) :=
              mul_le_mul hg_norm ih (norm_nonneg _) (by linarith)
      have h2 : ‖(g.toCLM - k.toCLM).comp (k ^ r).toCLM‖ ≤ η := by
        rw [lorentzBaseStabilizer_opNorm_comp_right hk_r]; exact hdiff
      have hpow_ge : (1 : ℝ) ≤ (1 + η) ^ (r + 1) := one_le_pow₀ (by linarith)
      have hmul_eq : (1 + η) * ((r : ℝ) * (1 + η) ^ r * η) =
          (r : ℝ) * (1 + η) ^ (r + 1) * η := by rw [pow_succ']; ring
      calc ‖(g ^ (r + 1)).toCLM - (k ^ (r + 1)).toCLM‖
          ≤ ‖g.toCLM.comp ((g ^ r).toCLM - (k ^ r).toCLM)‖ +
              ‖(g.toCLM - k.toCLM).comp (k ^ r).toCLM‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ ≤ (1 + η) * ((r : ℝ) * (1 + η) ^ r * η) + η := add_le_add h1 h2
        _ ≤ (r : ℝ) * (1 + η) ^ (r + 1) * η + (1 + η) ^ (r + 1) * η := by
            rw [hmul_eq]; nlinarith [hpow_ge, hη]
        _ = ((r + 1 : ℕ) : ℝ) * (1 + η) ^ (r + 1) * η := by push_cast; ring

variable (E) in
/-- Universal hyperbolic Margulis constant `ε(E) > 0` depending only on `E`. -/
def margulisConstant : ℝ :=
  let M := Classical.choose (exists_baseStabilizer_pigeonhole_bound (V := WithLp 2 (E × ℝ)))
  Real.log (1 + ((64 : ℝ) * (M : ℝ) * (2 : ℝ) ^ M)⁻¹)

theorem margulisConstant_pos : 0 < margulisConstant E := by
  unfold margulisConstant
  set M := Classical.choose (exists_baseStabilizer_pigeonhole_bound (V := WithLp 2 (E × ℝ)))
  have hM : 0 < M :=
    (Classical.choose_spec (exists_baseStabilizer_pigeonhole_bound (V := WithLp 2 (E × ℝ)))).1
  have hη_pos : (0 : ℝ) < ((64 : ℝ) * (M : ℝ) * (2 : ℝ) ^ M)⁻¹ := by positivity
  exact Real.log_pos (by linarith)

/-- Any `g ∈ O⁺(WithLp 2 (E × ℝ))` moving the basepoint `o` by less than `margulisConstant E` has
a bounded positive power `g ^ m` with `‖(g ^ m).toCLM - 1‖ < 1 / 16`. -/
theorem exists_pow_toCLM_sub_one_lt_of_dist_lt {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hd : Hyperboloid.hyperboloidDist (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
      (g • cayleyToHyperboloid upperHalfSpaceBasePoint) < margulisConstant E) :
    ∃ m : ℕ, 1 ≤ m ∧
      ‖(g ^ m).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ < 1 / 16 := by
  set M := Classical.choose (exists_baseStabilizer_pigeonhole_bound (V := WithLp 2 (E × ℝ)))
  have hspec :=
    Classical.choose_spec (exists_baseStabilizer_pigeonhole_bound (V := WithLp 2 (E × ℝ)))
  have hM_pos : 0 < M := hspec.1
  let η : ℝ := ((64 : ℝ) * (M : ℝ) * (2 : ℝ) ^ M)⁻¹
  have hη_pos : 0 < η := by positivity
  have hη_le_one : η ≤ 1 := by
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM_pos
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    exact inv_le_one_of_one_le₀ (by nlinarith)
  obtain ⟨k₁, k₂, ℓ, hℓ_nn, hℓ_eq, hcart⟩ := exists_cartan_decomp g
  have hℓ_lt : ℓ < Real.log (1 + η) := by rwa [hℓ_eq]
  have hboost : ‖(lorentzBoost (E := E) ℓ).toCLM -
      ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤ η := by
    have hexp : Real.exp ℓ < 1 + η := by
      have := Real.exp_lt_exp.mpr hℓ_lt
      rwa [Real.exp_log (by linarith)] at this
    exact (norm_lorentzBoost_toCLM_sub_one_le hℓ_nn).trans (by linarith)
  let k : OrthochronousLorentz (WithLp 2 (E × ℝ)) := k₁.val * k₂.val
  have hk_mem : k ∈ lorentzBaseStabilizer (WithLp 2 (E × ℝ)) :=
    (lorentzBaseStabilizer _).mul_mem k₁.property k₂.property
  have hgk : ‖g.toCLM - k.toCLM‖ ≤ η := by
    have hfac : g.toCLM - k.toCLM =
        k₁.val.toCLM.comp (((lorentzBoost (E := E) ℓ).toCLM -
          ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))).comp k₂.val.toCLM) :=
      ContinuousLinearMap.ext fun v ↦ by
        rw [hcart]
        simp only [k, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          OrthochronousLorentz.toCLM_apply, OrthochronousLorentz.mul_apply, map_sub]
    rw [hfac, lorentzBaseStabilizer_opNorm_comp_left k₁.property,
      lorentzBaseStabilizer_opNorm_comp_right k₂.property]
    exact hboost
  obtain ⟨m, hm1, hmM, hkm⟩ := hspec.2 k hk_mem
  refine ⟨m, hm1, ?_⟩
  have hgm : ‖(g ^ m).toCLM - (k ^ m).toCLM‖ ≤ 1 / 64 := by
    have h1 := opNorm_pow_sub_pow_le hk_mem hη_pos.le hgk m
    have h2 : (m : ℝ) ≤ M := Nat.cast_le.mpr hmM
    have h3 : (1 + η) ^ m ≤ (2 : ℝ) ^ M := by
      calc (1 + η) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hmM
    have h4 : (m : ℝ) * (1 + η) ^ m * η ≤ (M : ℝ) * (2 : ℝ) ^ M * η := by gcongr
    have h5 : (M : ℝ) * (2 : ℝ) ^ M * η = 1 / 64 := by
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have h20 : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero M two_ne_zero
      simp only [η]; field_simp [hM0, h20]
    linarith
  calc ‖(g ^ m).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖
      = ‖((g ^ m).toCLM - (k ^ m).toCLM) +
          ((k ^ m).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ)))‖ := by
        congr 1; abel
    _ ≤ ‖(g ^ m).toCLM - (k ^ m).toCLM‖ +
          ‖(k ^ m).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ := norm_add_le _ _
    _ < 1 / 64 + 1 / 32 := add_lt_add_of_le_of_lt hgm hkm
    _ < 1 / 16 := by norm_num

private lemma margulis_lemma_at_base
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {α β : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hα : α ∈ Γ) (hα_ne : α ≠ 1) (hβ : β ∈ Γ) (hβ_ne : β ≠ 1)
    (hdα : Hyperboloid.hyperboloidDist (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
      (α • cayleyToHyperboloid upperHalfSpaceBasePoint) < margulisConstant E)
    (hdβ : Hyperboloid.hyperboloidDist (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
      (β • cayleyToHyperboloid upperHalfSpaceBasePoint) < margulisConstant E) :
    (IsParabolic α ∧ IsParabolic β ∧
      ∃ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1, α • ξ = ξ ∧ β • ξ = ξ) ∨
    (IsLoxodromic α ∧ IsLoxodromic β ∧
      ∃ ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
        ξ₁ ≠ ξ₂ ∧ α • ξ₁ = ξ₁ ∧ α • ξ₂ = ξ₂ ∧ β • ξ₁ = ξ₁ ∧ β • ξ₂ = ξ₂) := by
  obtain ⟨m, hm, ham⟩ := exists_pow_toCLM_sub_one_lt_of_dist_lt hdα
  obtain ⟨l, hl, hbl⟩ := exists_pow_toCLM_sub_one_lt_of_dist_lt hdβ
  let a := α ^ m
  let b := β ^ l
  have ha_mem : a ∈ Γ := Γ.pow_mem hα m
  have hb_mem : b ∈ Γ := Γ.pow_mem hβ l
  have ha_ne : a ≠ 1 := hΓ α hα hα_ne m hm
  have hb_ne : b ≠ 1 := hΓ β hβ hβ_ne l hl
  let c : ℕ → OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
    Nat.rec a (fun _ prev ↦ prev * b * prev⁻¹ * b⁻¹)
  have hc_mem : ∀ k : ℕ, c k ∈ Γ := fun k ↦ by
    induction k with
    | zero => exact ha_mem
    | succ j ih =>
        exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem ih hb_mem) (Γ.inv_mem ih)) (Γ.inv_mem hb_mem)
  have hc_norm : ∀ k : ℕ,
      ‖(c k).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤
        (1 / 4 : ℝ) ^ k * (1 / 16) := fun k ↦ by
    induction k with
    | zero => simpa [c] using ham.le
    | succ j ih =>
        have hpow1 : (1 / 4 : ℝ) ^ j ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have hle16 :
            ‖(c j).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤ 1 / 16 :=
          ih.trans (by nlinarith)
        calc ‖(c (j + 1)).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖
            ≤ (1 / 4) * ‖(c j).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ :=
              zassenhaus_commutator_norm_le hle16 hbl.le
          _ ≤ (1 / 4) * ((1 / 4 : ℝ) ^ j * (1 / 16)) := by gcongr
          _ = (1 / 4 : ℝ) ^ (j + 1) * (1 / 16) := by rw [pow_succ']; ring
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    rw [(OrthochronousLorentz.isInducing_toCLM (V := WithLp 2 (E × ℝ))).tendsto_nhds_iff,
      orthochronousLorentz_toCLM_one, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) hc_norm ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).mul (tendsto_const_nhds (x := (1 / 16 : ℝ)))
  have hex_one : ∃ k : ℕ, c k = 1 := by
    have hopen : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete _
    obtain ⟨U, hU_open, hU_inter⟩ := isOpen_induced_iff.mp hopen
    have h1U : (1 : OrthochronousLorentz (WithLp 2 (E × ℝ))) ∈ U := by
      have : (1 : Γ) ∈ Subtype.val ⁻¹' U := by rw [hU_inter]; rfl
      exact this
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hc_tend.eventually (hU_open.mem_nhds h1U))
    refine ⟨N, ?_⟩
    have hsub : (⟨c N, hc_mem N⟩ : Γ) ∈ ({(1 : Γ)} : Set Γ) := by
      rw [← hU_inter]; exact hN N le_rfl
    exact congrArg Subtype.val hsub
  let k₀ : ℕ := sInf {k : ℕ | c k = 1}
  have hk₀_eq : c k₀ = 1 := Nat.sInf_mem (s := {k : ℕ | c k = 1}) hex_one
  have hk₀_pos : 0 < k₀ := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ha_ne ?_
    simpa [c, h0] using hk₀_eq
  have hcomm_last : c (k₀ - 1) * b = b * c (k₀ - 1) := by
    have h1 : c (k₀ - 1) * b * (c (k₀ - 1))⁻¹ * b⁻¹ = 1 := by
      have heq : k₀ - 1 + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
      rw [← heq] at hk₀_eq; exact hk₀_eq
    calc c (k₀ - 1) * b = (c (k₀ - 1) * b * (c (k₀ - 1))⁻¹ * b⁻¹) * (b * c (k₀ - 1)) := by group
      _ = b * c (k₀ - 1) := by rw [h1, one_mul]
  rcases hΓ.isParabolic_or_isLoxodromic hb_mem hb_ne with hb_para | hb_lox
  · left
    obtain ⟨ξ, hξ, _⟩ := hb_para.existsUnique_fixed_sphere
    have hdown : ∀ r : ℕ, r ≤ k₀ - 1 → c (k₀ - 1 - r) • ξ = ξ := by
      intro r
      induction r with
      | zero =>
          intro _
          simpa using hb_para.fixed_sphere_eq_of_commute hcomm_last hξ
      | succ d ih =>
          intro hr
          have hd_le : d ≤ k₀ - 1 := Nat.le_of_succ_le hr
          let j := k₀ - 1 - (d + 1)
          have hj_succ : j + 1 = k₀ - 1 - d := by omega
          have hcj1 : c (j + 1) • ξ = ξ := by rw [hj_succ]; exact ih hd_le
          have hconj_eq : c j * b * (c j)⁻¹ = c (j + 1) * b := by
            change c j * b * (c j)⁻¹ = (c j * b * (c j)⁻¹ * b⁻¹) * b; group
          have hbp : IsParabolic (c j * b * (c j)⁻¹) := (isParabolic_conj (c j) b).mpr hb_para
          obtain ⟨ξ₀, _, huniq⟩ := hbp.existsUnique_fixed_sphere
          have hfix1 : (c j * b * (c j)⁻¹) • ξ = ξ := by
            rw [hconj_eq, mul_smul, hξ, hcj1]
          have hfix2 : (c j * b * (c j)⁻¹) • (c j • ξ) = c j • ξ := by
            simp [mul_smul, hξ]
          exact (huniq (c j • ξ) hfix2).trans (huniq ξ hfix1).symm
    have ha_fix : a • ξ = ξ := by simpa [c] using hdown (k₀ - 1) le_rfl
    have ha_para : IsParabolic a := by
      rcases hΓ.isParabolic_or_isLoxodromic ha_mem ha_ne with hp | hl
      · exact hp
      · exact (not_exists_common_fixed_sphere_of_isParabolic_isLoxodromic Γ hb_mem ha_mem
          hb_para hl ⟨ξ, hξ, ha_fix⟩).elim
    have hα_para : IsParabolic α := (hΓ.isParabolic_pow_iff hα hα_ne hm).mp ha_para
    have hβ_para : IsParabolic β := (hΓ.isParabolic_pow_iff hβ hβ_ne hl).mp hb_para
    have hα_fix : α • ξ = ξ :=
      ha_para.fixed_sphere_eq_of_commute (Commute.self_pow α m) ha_fix
    have hβ_fix : β • ξ = ξ :=
      hb_para.fixed_sphere_eq_of_commute (Commute.self_pow β l) hξ
    exact ⟨hα_para, hβ_para, ξ, hα_fix, hβ_fix⟩
  · right
    obtain ⟨ξ₁, ξ₂, hne12, hb1, hb2, hb_only⟩ := hb_lox.exists_two_fixed_sphere
    have hdown : ∀ r : ℕ, r ≤ k₀ - 1 →
        c (k₀ - 1 - r) • ξ₁ = ξ₁ ∧ c (k₀ - 1 - r) • ξ₂ = ξ₂ := by
      intro r
      induction r with
      | zero =>
          intro _
          simp only [Nat.sub_zero]
          refine hΓ.fix_both_of_preserve_pair (hc_mem (k₀ - 1)) hne12 ?_ ?_
          · exact hb_only _ (by rw [← mul_smul, ← hcomm_last, mul_smul, hb1])
          · exact hb_only _ (by rw [← mul_smul, ← hcomm_last, mul_smul, hb2])
      | succ d ih =>
          intro hr
          have hd_le : d ≤ k₀ - 1 := Nat.le_of_succ_le hr
          let j := k₀ - 1 - (d + 1)
          have hj_succ : j + 1 = k₀ - 1 - d := by omega
          obtain ⟨hcj1, hcj2⟩ := hj_succ ▸ ih hd_le
          have hconj_eq : c j * b * (c j)⁻¹ = c (j + 1) * b := by
            change c j * b * (c j)⁻¹ = (c j * b * (c j)⁻¹ * b⁻¹) * b; group
          have hbl' : IsLoxodromic (c j * b * (c j)⁻¹) := (isLoxodromic_conj (c j) b).mpr hb_lox
          obtain ⟨η₁, η₂, _, _, _, hη_only⟩ := hbl'.exists_two_fixed_sphere
          have hfix1 : (c j * b * (c j)⁻¹) • ξ₁ = ξ₁ := by rw [hconj_eq, mul_smul, hb1, hcj1]
          have hfix2 : (c j * b * (c j)⁻¹) • ξ₂ = ξ₂ := by rw [hconj_eq, mul_smul, hb2, hcj2]
          have honly12 : ∀ ζ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
              (c j * b * (c j)⁻¹) • ζ = ζ → ζ = ξ₁ ∨ ζ = ξ₂ := fun ζ hζ ↦ by
            rcases hη_only ξ₁ hfix1 with h1 | h1 <;> rcases hη_only ξ₂ hfix2 with h2 | h2
            · exact (hne12 (h1.trans h2.symm)).elim
            · rcases hη_only ζ hζ with h3 | h3
              · exact Or.inl (h3.trans h1.symm)
              · exact Or.inr (h3.trans h2.symm)
            · rcases hη_only ζ hζ with h3 | h3
              · exact Or.inr (h3.trans h2.symm)
              · exact Or.inl (h3.trans h1.symm)
            · exact (hne12 (h1.trans h2.symm)).elim
          refine hΓ.fix_both_of_preserve_pair (hc_mem j) hne12 ?_ ?_
          · exact honly12 _ (by simp [mul_smul, hb1])
          · exact honly12 _ (by simp [mul_smul, hb2])
    obtain ⟨ha1, ha2⟩ : a • ξ₁ = ξ₁ ∧ a • ξ₂ = ξ₂ := by simpa [c] using hdown (k₀ - 1) le_rfl
    have ha_lox : IsLoxodromic a := by
      rcases hΓ.isParabolic_or_isLoxodromic ha_mem ha_ne with hp | hl
      · obtain ⟨ξ₀, _, huniq⟩ := hp.existsUnique_fixed_sphere
        exact (hne12 ((huniq ξ₁ ha1).trans (huniq ξ₂ ha2).symm)).elim
      · exact hl
    have hα_lox : IsLoxodromic α := (hΓ.isLoxodromic_pow_iff hα hα_ne hm).mp ha_lox
    have hβ_lox : IsLoxodromic β := (hΓ.isLoxodromic_pow_iff hβ hβ_ne hl).mp hb_lox
    have hα_pair : α • ξ₁ = ξ₁ ∧ α • ξ₂ = ξ₂ := by
      obtain ⟨η₁, η₂, _, _, _, hη_only⟩ := ha_lox.exists_two_fixed_sphere
      have ha_only : ∀ ζ, a • ζ = ζ → ζ = ξ₁ ∨ ζ = ξ₂ := fun ζ hζ ↦ by
        rcases hη_only ξ₁ ha1 with h1 | h1 <;> rcases hη_only ξ₂ ha2 with h2 | h2
        · exact (hne12 (h1.trans h2.symm)).elim
        · rcases hη_only ζ hζ with h3 | h3
          · exact Or.inl (h3.trans h1.symm)
          · exact Or.inr (h3.trans h2.symm)
        · rcases hη_only ζ hζ with h3 | h3
          · exact Or.inr (h3.trans h2.symm)
          · exact Or.inl (h3.trans h1.symm)
        · exact (hne12 (h1.trans h2.symm)).elim
      have hcomm_α : α * a = a * α := Commute.self_pow α m
      exact hΓ.fix_both_of_preserve_pair hα hne12
        (ha_only _ (by rw [← mul_smul, ← hcomm_α, mul_smul, ha1]))
        (ha_only _ (by rw [← mul_smul, ← hcomm_α, mul_smul, ha2]))
    have hβ_pair : β • ξ₁ = ξ₁ ∧ β • ξ₂ = ξ₂ := by
      have hcomm_β : β * b = b * β := Commute.self_pow β l
      exact hΓ.fix_both_of_preserve_pair hβ hne12
        (hb_only _ (by rw [← mul_smul, ← hcomm_β, mul_smul, hb1]))
        (hb_only _ (by rw [← mul_smul, ← hcomm_β, mul_smul, hb2]))
    exact ⟨hα_lox, hβ_lox, ξ₁, ξ₂, hne12, hα_pair.1, hα_pair.2, hβ_pair.1, hβ_pair.2⟩

/-- **Hyperbolic Margulis Lemma**: for every discrete torsion-free subgroup `Γ ≤ O⁺(n, 1)` and
every `x ∈ ℍⁿ`, any two nontrivial elements `α, β ∈ Γ` with `d(x, α • x), d(x, β • x) < ε(E)`
either are both parabolic sharing a unique boundary fixed point, or are both loxodromic sharing
the exact same pair of distinct boundary fixed points. -/
theorem margulis_lemma
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) (x : hyperboloid (WithLp 2 (E × ℝ)))
    {α β : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hα : α ∈ Γ) (hα_ne : α ≠ 1) (hβ : β ∈ Γ) (hβ_ne : β ≠ 1)
    (hdα : Hyperboloid.hyperboloidDist x (α • x) < margulisConstant E)
    (hdβ : Hyperboloid.hyperboloidDist x (β • x) < margulisConstant E) :
    (IsParabolic α ∧ IsParabolic β ∧
      ∃ ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1, α • ξ = ξ ∧ β • ξ = ξ) ∨
    (IsLoxodromic α ∧ IsLoxodromic β ∧
      ∃ ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
        ξ₁ ≠ ξ₂ ∧ α • ξ₁ = ξ₁ ∧ α • ξ₂ = ξ₂ ∧ β • ξ₁ = ξ₁ ∧ β • ξ₂ = ξ₂) := by
  let o := cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))
  let s : OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
    (upperHalfSpaceIwasawaSection (hyperboloidToUpperHalfSpace x)).val
  have hs : s • o = x := by
    rw [upperHalfSpaceIwasawaSection_smul_base, cayley_hyperboloidToUpperHalfSpace]
  let _ : DiscreteTopology (conjSubgroup s⁻¹ Γ) := discreteTopology_conj s⁻¹ Γ
  have hΓ' : IsTorsionFree (conjSubgroup s⁻¹ Γ) := isTorsionFree_conj s⁻¹ hΓ
  let α' := s⁻¹ * α * s
  let β' := s⁻¹ * β * s
  have hα' : α' ∈ conjSubgroup s⁻¹ Γ :=
    mem_conjSubgroup_iff.mpr (by simpa [α', mul_assoc] using hα)
  have hβ' : β' ∈ conjSubgroup s⁻¹ Γ :=
    mem_conjSubgroup_iff.mpr (by simpa [β', mul_assoc] using hβ)
  have hα'_ne : α' ≠ 1 := fun h1 ↦ hα_ne (by
    have := congrArg (fun u ↦ s * u * s⁻¹) h1; simpa [α', mul_assoc] using this)
  have hβ'_ne : β' ≠ 1 := fun h1 ↦ hβ_ne (by
    have := congrArg (fun u ↦ s * u * s⁻¹) h1; simpa [β', mul_assoc] using this)
  have hdα' : Hyperboloid.hyperboloidDist o (α' • o) < margulisConstant E := by
    rw [← OrthochronousLorentz.hyperboloidDist_smul s o (α' • o)]
    simpa only [α', mul_smul, smul_inv_smul, hs] using hdα
  have hdβ' : Hyperboloid.hyperboloidDist o (β' • o) < margulisConstant E := by
    rw [← OrthochronousLorentz.hyperboloidDist_smul s o (β' • o)]
    simpa only [β', mul_smul, smul_inv_smul, hs] using hdβ
  rcases margulis_lemma_at_base hΓ' hα' hα'_ne hβ' hβ'_ne hdα' hdβ' with
    ⟨hpα', hpβ', ξ', hα'ξ, hβ'ξ⟩ | ⟨hlα', hlβ', ξ₁', ξ₂', hne', hα'1, hα'2, hβ'1, hβ'2⟩
  · left
    have hpα : IsParabolic α := (isParabolic_conj s⁻¹ α).mp (by simpa [α'] using hpα')
    have hpβ : IsParabolic β := (isParabolic_conj s⁻¹ β).mp (by simpa [β'] using hpβ')
    refine ⟨hpα, hpβ, s • ξ', ?_, ?_⟩
    · calc α • (s • ξ') = s • (α' • ξ') := by simp [α', mul_smul]
        _ = s • ξ' := by rw [hα'ξ]
    · calc β • (s • ξ') = s • (β' • ξ') := by simp [β', mul_smul]
        _ = s • ξ' := by rw [hβ'ξ]
  · right
    have hlα : IsLoxodromic α := (isLoxodromic_conj s⁻¹ α).mp (by simpa [α'] using hlα')
    have hlβ : IsLoxodromic β := (isLoxodromic_conj s⁻¹ β).mp (by simpa [β'] using hlβ')
    refine ⟨hlα, hlβ, s • ξ₁', s • ξ₂', fun heq ↦ hne' (MulAction.injective s heq), ?_, ?_, ?_, ?_⟩
    · calc α • (s • ξ₁') = s • (α' • ξ₁') := by simp [α', mul_smul]
        _ = s • ξ₁' := by rw [hα'1]
    · calc α • (s • ξ₂') = s • (α' • ξ₂') := by simp [α', mul_smul]
        _ = s • ξ₂' := by rw [hα'2]
    · calc β • (s • ξ₁') = s • (β' • ξ₁') := by simp [β', mul_smul]
        _ = s • ξ₁' := by rw [hβ'1]
    · calc β • (s • ξ₂') = s • (β' • ξ₂') := by simp [β', mul_smul]
        _ = s • ξ₂' := by rw [hβ'2]

end FiniteDimMargulis

end MargulisLemma

/-! ### 3. Parabolic Subgroups and Precise Invariance of Parabolic Thin Regions -/

section ParabolicThin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stabilizer `P_ξ = {γ ∈ Γ | γ • ξ = ξ}` of a boundary point `ξ ∈ S^{n-1}` in `Γ`. -/
def parabolicSubgroup (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))))
    (ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :
    Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))) where
  carrier := {γ ∈ Γ | γ • ξ = ξ}
  one_mem' := ⟨Γ.one_mem, one_smul _ ξ⟩
  mul_mem' := fun ⟨ha, haξ⟩ ⟨hb, hbξ⟩ ↦ ⟨Γ.mul_mem ha hb, by rw [mul_smul, hbξ, haξ]⟩
  inv_mem' := fun ⟨ha, haξ⟩ ↦ ⟨Γ.inv_mem ha, by rw [← haξ, inv_smul_smul, haξ]⟩

@[simp] theorem mem_parabolicSubgroup_iff
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
    {ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))} :
    γ ∈ parabolicSubgroup Γ ξ ↔ γ ∈ Γ ∧ γ • ξ = ξ := Iff.rfl

theorem parabolicSubgroup_le (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))))
    (ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : parabolicSubgroup Γ ξ ≤ Γ :=
  fun _ h ↦ h.1

/-- `ξ ∈ S^{n-1}` is a **parabolic fixed point** of `Γ` if some parabolic `γ ∈ Γ` fixes `ξ`. -/
def IsParabolicFixedPoint (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))))
    (ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : Prop :=
  ∃ γ ∈ Γ, IsParabolic γ ∧ γ • ξ = ξ

/-- The `ε`-parabolic thin region at a boundary point `ξ`:
`{x ∈ ℍⁿ | ∃ γ ∈ P_ξ \ {1}, d(x, γ • x) < ε}`. -/
def parabolicThin (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))) (ε : ℝ)
    (ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : Set (hyperboloid (WithLp 2 (E × ℝ))) :=
  {x | ∃ γ ∈ parabolicSubgroup Γ ξ, γ ≠ 1 ∧ Hyperboloid.hyperboloidDist x (γ • x) < ε}

theorem isOpen_parabolicThin (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))) (ε : ℝ)
    (ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : IsOpen (parabolicThin Γ ε ξ) := by
  have heq : parabolicThin Γ ε ξ =
      ⋃ (γ : OrthochronousLorentz (WithLp 2 (E × ℝ)))
        (_ : γ ∈ parabolicSubgroup Γ ξ ∧ γ ≠ 1),
        {x : hyperboloid (WithLp 2 (E × ℝ)) | Hyperboloid.hyperboloidDist x (γ • x) < ε} := by
    ext x; simp [parabolicThin, and_assoc]
  rw [heq]
  refine isOpen_iUnion fun γ ↦ isOpen_iUnion fun _ ↦ ?_
  by_cases hε : ε ≤ 0
  · have : {x : hyperboloid (WithLp 2 (E × ℝ)) |
        Hyperboloid.hyperboloidDist x (γ • x) < ε} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        change Hyperboloid.hyperboloidDist x (γ • x) < ε at hx
        linarith [Hyperboloid.hyperboloidDist_nonneg x (γ • x), hx]
    rw [this]; exact isOpen_empty
  · push Not at hε
    have hcont : Continuous (fun x : hyperboloid (WithLp 2 (E × ℝ)) ↦
        -lorentzForm (x : ℝ × WithLp 2 (E × ℝ)) (γ (x : ℝ × WithLp 2 (E × ℝ)))) := by
      have hfun : (fun x : hyperboloid (WithLp 2 (E × ℝ)) ↦
          -lorentzForm (x : ℝ × WithLp 2 (E × ℝ)) (γ (x : ℝ × WithLp 2 (E × ℝ)))) =
          fun x : hyperboloid (WithLp 2 (E × ℝ)) ↦
            -(⟪(x : ℝ × WithLp 2 (E × ℝ)).2, (γ (x : ℝ × WithLp 2 (E × ℝ))).2⟫_ℝ -
              (x : ℝ × WithLp 2 (E × ℝ)).1 * (γ (x : ℝ × WithLp 2 (E × ℝ))).1) :=
        funext fun x ↦ congrArg Neg.neg (lorentzForm_apply _ _)
      rw [hfun]
      exact (((continuous_snd.comp continuous_subtypeVal).inner
        (continuous_snd.comp (γ.toEquiv.continuous.comp continuous_subtypeVal))).sub
        ((continuous_fst.comp continuous_subtypeVal).mul
          (continuous_fst.comp (γ.toEquiv.continuous.comp continuous_subtypeVal)))).neg
    have hset : {x : hyperboloid (WithLp 2 (E × ℝ)) | Hyperboloid.hyperboloidDist x (γ • x) < ε} =
        {x : hyperboloid (WithLp 2 (E × ℝ)) |
          -lorentzForm (x : ℝ × WithLp 2 (E × ℝ)) (γ (x : ℝ × WithLp 2 (E × ℝ))) <
            Real.cosh ε} := by
      ext x
      change Hyperboloid.hyperboloidDist x (γ • x) < ε ↔
        -lorentzForm (x : ℝ × WithLp 2 (E × ℝ)) (γ (x : ℝ × WithLp 2 (E × ℝ))) < Real.cosh ε
      rw [← OrthochronousLorentz.coe_smul_hyperboloid, ← Hyperboloid.cosh_hyperboloidDist,
        Real.cosh_lt_cosh, abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _),
        abs_of_pos hε]
    rw [hset]
    exact isOpen_lt hcont continuous_const

variable [FiniteDimensional ℝ E]

theorem IsParabolicFixedPoint.isParabolic_of_mem_parabolicSubgroup
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hξ : IsParabolicFixedPoint Γ ξ) {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hγ : γ ∈ parabolicSubgroup Γ ξ) (hne : γ ≠ 1) : IsParabolic γ := by
  obtain ⟨p, hpΓ, hp, hpξ⟩ := hξ
  rcases hΓ.isParabolic_or_isLoxodromic hγ.1 hne with h | hl
  · exact h
  · exact (not_exists_common_fixed_sphere_of_isParabolic_isLoxodromic Γ hpΓ hγ.1 hp hl
      ⟨ξ, hpξ, hγ.2⟩).elim

/-- **Precise invariance of parabolic thin regions** at the Margulis constant `margulisConstant E`.
-/
theorem parabolicThin_precisely_invariant
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hξ : IsParabolicFixedPoint Γ ξ) {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hγ : γ ∈ Γ)
    (hne : ((γ • ·) '' parabolicThin Γ (margulisConstant E) ξ ∩
      parabolicThin Γ (margulisConstant E) ξ).Nonempty) :
    γ ∈ parabolicSubgroup Γ ξ := by
  obtain ⟨y, ⟨x, ⟨α, hαP, hα_ne, hdα⟩, rfl⟩, ⟨β, hβP, hβ_ne, hdβ⟩⟩ := hne
  let β' := γ⁻¹ * β * γ
  have hβ'_mem : β' ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hβP.1) hγ
  have hβ'_ne : β' ≠ 1 := fun h1 ↦ hβ_ne (by
    have := congrArg (fun u ↦ γ * u * γ⁻¹) h1; simpa [β', mul_assoc] using this)
  have hdβ' : Hyperboloid.hyperboloidDist x (β' • x) < margulisConstant E := by
    rw [← OrthochronousLorentz.hyperboloidDist_smul γ x (β' • x)]
    simpa only [β', mul_smul, smul_inv_smul] using hdβ
  have hα_para : IsParabolic α := hξ.isParabolic_of_mem_parabolicSubgroup hΓ hαP hα_ne
  rcases margulis_lemma hΓ x hαP.1 hα_ne hβ'_mem hβ'_ne hdα hdβ' with
    ⟨_, hβ'_para, ζ, hαζ, hβ'ζ⟩ | ⟨hα_lox, _, _⟩
  · obtain ⟨ξ₀, _, hα_uniq⟩ := hα_para.existsUnique_fixed_sphere
    have hζ_eq : ζ = ξ := (hα_uniq ζ hαζ).trans (hα_uniq ξ hαP.2).symm
    obtain ⟨η₀, _, hβ'_uniq⟩ := hβ'_para.existsUnique_fixed_sphere
    have hβ'_fix : β' • (γ⁻¹ • ξ) = γ⁻¹ • ξ := by
      simp [β', mul_smul, hβP.2]
    have hγinv : γ⁻¹ • ξ = ξ :=
      (hβ'_uniq (γ⁻¹ • ξ) hβ'_fix).trans ((hβ'_uniq ζ hβ'ζ).symm.trans hζ_eq)
    exact ⟨hγ, by
      calc γ • ξ = γ • (γ⁻¹ • ξ) := by rw [hγinv]
        _ = ξ := smul_inv_smul γ ξ⟩
  · exact (hα_para.not_isLoxodromic hα_lox).elim

/-- Distinct parabolic fixed points have disjoint Margulis parabolic thin regions. -/
theorem disjoint_parabolicThin
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hξ₁ : IsParabolicFixedPoint Γ ξ₁) (hξ₂ : IsParabolicFixedPoint Γ ξ₂) (hne : ξ₁ ≠ ξ₂) :
    Disjoint (parabolicThin Γ (margulisConstant E) ξ₁)
      (parabolicThin Γ (margulisConstant E) ξ₂) := by
  rw [Set.disjoint_left]
  intro x ⟨α, hαP, hα_ne, hdα⟩ ⟨β, hβP, hβ_ne, hdβ⟩
  have hα_para : IsParabolic α := hξ₁.isParabolic_of_mem_parabolicSubgroup hΓ hαP hα_ne
  have hβ_para : IsParabolic β := hξ₂.isParabolic_of_mem_parabolicSubgroup hΓ hβP hβ_ne
  rcases margulis_lemma hΓ x hαP.1 hα_ne hβP.1 hβ_ne hdα hdβ with
    ⟨_, _, ζ, hαζ, hβζ⟩ | ⟨hα_lox, _, _⟩
  · obtain ⟨_, _, hα_uniq⟩ := hα_para.existsUnique_fixed_sphere
    obtain ⟨_, _, hβ_uniq⟩ := hβ_para.existsUnique_fixed_sphere
    exact hne (((hα_uniq ξ₁ hαP.2).trans (hα_uniq ζ hαζ).symm).trans
      ((hβ_uniq ζ hβζ).trans (hβ_uniq ξ₂ hβP.2).symm))
  · exact (hα_para.not_isLoxodromic hα_lox).elim

/-- Any Margulis parabolic thin region is disjoint from the `ε`-short region of any loxodromic
element of `Γ`. -/
theorem disjoint_parabolicThin_loxodromic
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hξ : IsParabolicFixedPoint Γ ξ) {η : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hη : η ∈ Γ) (hη_lox : IsLoxodromic η) :
    Disjoint (parabolicThin Γ (margulisConstant E) ξ)
      {x : hyperboloid (WithLp 2 (E × ℝ)) |
        Hyperboloid.hyperboloidDist x (η • x) < margulisConstant E} := by
  rw [Set.disjoint_left]
  intro x ⟨α, hαP, hα_ne, hdα⟩ hdη
  have hα_para : IsParabolic α := hξ.isParabolic_of_mem_parabolicSubgroup hΓ hαP hα_ne
  rcases margulis_lemma hΓ x hαP.1 hα_ne hη hη_lox.ne_one hdα hdη with
    ⟨_, hη_para, _⟩ | ⟨hα_lox, _, _⟩
  · exact hη_para.not_isLoxodromic hη_lox
  · exact hα_para.not_isLoxodromic hα_lox

end ParabolicThin

end TauCeti
end
