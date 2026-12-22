/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.IntegralLattice.SublatticeProjection

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.OrzechProperty

/-!
# Korkine–Zolotarev Projection Bases

Coordinate-free Korkine–Zolotarev complementary basis theorem for a saturated sublattice
`Λ₁ ≤ Λ₀` of a discrete Euclidean `ℤ`-lattice `Λ₀ ≤ E`, proved unconditionally under standard
Lean axioms.

## Main results

* `PaperLib.ZLattice.exists_korkineZolotarev_basis`: if every intermediate discrete sublattice
  `Λ₁ ≤ K ≤ Λ₀` satisfies
  `A ^ (finrank ℤ Λ₀ - finrank ℤ K) * sublatticeCovolume Λ₀ ≤ sublatticeCovolume K`,
  then there exists a complementary family `v : Fin r' → Λ₀` (`r' = finrank ℤ Λ₀ - finrank ℤ Λ₁`)
  spanning `Λ₀` over `Λ₁` whose orthogonal projections onto `(span ℝ Λ₁)ᗮ` have norm
  `≤ r' / A`, and such that every intermediate span `N = Λ₁ ⊔ span {v i : i ∈ I}` is saturated in
  `Λ₀`, has rank `finrank ℤ Λ₁ + I.card`, and satisfies
  `sublatticeCovolume N ≤ sublatticeCovolume Λ₁ * (r' / A) ^ I.card`.
-/

public section

open BigOperators MeasureTheory Metric Set
open scoped Matrix

namespace PaperLib.ZLattice

open _root_.ZLattice

section KorkineZolotarevBasis

private lemma isTorsionFree_quot_of_sat {E : Type*} [NormedAddCommGroup E]
    {Λ₁ Λ₀ : Submodule ℤ E} (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated) :
    Module.IsTorsionFree ℤ (Λ₀ ⧸ Λ₁.comap Λ₀.subtype) :=
  (Submodule.isSaturated_iff_isTorsionFree_quotient).mp hsat

private lemma sub_mem_of_mkQ_eq {E : Type*} [AddCommGroup E] {Λ₁ Λ₀ : Submodule ℤ E}
    {Λ₁' : Submodule ℤ Λ₀} (hΛ : Λ₁' = Λ₁.comap Λ₀.subtype)
    {x y : Λ₀} (h : Submodule.mkQ Λ₁' y = Submodule.mkQ Λ₁' x) :
    (x - y).val ∈ Λ₁ := by
  subst hΛ
  change x - y ∈ Λ₁.comap Λ₀.subtype
  rw [← Submodule.Quotient.mk_eq_zero]
  change Submodule.mkQ (Λ₁.comap Λ₀.subtype) (x - y) = 0
  rw [map_sub, h, sub_self]

private theorem finrank_quot_of_sat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ₁ Λ₀ : Submodule ℤ E} [DiscreteTopology Λ₀]
    (hle : Λ₁ ≤ Λ₀) (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated) :
    let Λ₁' : Submodule ℤ Λ₀ := Λ₁.comap Λ₀.subtype
    Module.finrank ℤ Λ₁ + Module.finrank ℤ (Λ₀ ⧸ Λ₁') = Module.finrank ℤ Λ₀ := by
  intro Λ₁'
  have htf : Module.IsTorsionFree ℤ (Λ₀ ⧸ Λ₁') :=
    (Submodule.isSaturated_iff_isTorsionFree_quotient).mp hsat
  have : Module.Free ℤ (Λ₀ ⧸ Λ₁') := Module.free_of_finite_type_torsion_free'
  have hadd := Submodule.finrank_quotient_add_finrank Λ₁'
  have hΛ₁'_rk : Module.finrank ℤ Λ₁' = Module.finrank ℤ Λ₁ := by
    let e : Λ₁' ≃ₗ[ℤ] Λ₁ :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, hle x.property⟩, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  omega

private theorem norm_sub_coeff_eq_dist_sup_span
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Λ₁ : Submodule ℤ E) {v₀ w : E} {u b₀ : H} (hb₀_ne : b₀ ≠ 0)
    (hu_n : ‖u‖ = ‖w - (Submodule.span ℝ (Λ₁ : Set E)).starProjection w‖)
    (hb_n : ‖b₀‖ = ‖v₀ - (Submodule.span ℝ (Λ₁ : Set E)).starProjection v₀‖)
    (hub_i : inner ℝ u b₀ =
      inner ℝ (w - (Submodule.span ℝ (Λ₁ : Set E)).starProjection w)
        (v₀ - (Submodule.span ℝ (Λ₁ : Set E)).starProjection v₀)) :
    ‖u - (inner ℝ u b₀ / ‖b₀‖ ^ 2) • b₀‖ =
      ‖w - (Submodule.span ℝ ((Λ₁ ⊔ Submodule.span ℤ {v₀} : Submodule ℤ E) :
        Set E)).starProjection w‖ := by
  classical
  let Λ₁' : Submodule ℤ E := Λ₁ ⊔ Submodule.span ℤ {v₀}
  let W₁ : Submodule ℝ E := Submodule.span ℝ (Λ₁ : Set E)
  let W₁' : Submodule ℝ E := Submodule.span ℝ (Λ₁' : Set E)
  set c := inner ℝ u b₀ / ‖b₀‖ ^ 2
  set p0 : E := v₀ - W₁.starProjection v₀
  have hW₁_le' : W₁ ≤ W₁' := Submodule.span_mono (le_sup_left : Λ₁ ≤ Λ₁')
  have hp0_mem : p0 ∈ W₁' :=
    W₁'.sub_mem (Submodule.subset_span (Submodule.mem_sup_right (Submodule.subset_span rfl)))
      (hW₁_le' (Submodule.starProjection_apply_mem W₁ v₀))
  have hmem_W₁' : W₁.starProjection w + c • p0 ∈ W₁' :=
    W₁'.add_mem (hW₁_le' (Submodule.starProjection_apply_mem W₁ w)) (W₁'.smul_mem c hp0_mem)
  have hnorm_eq : ‖u - c • b₀‖ = ‖w - (W₁.starProjection w + c • p0)‖ := by
    have hsq1 : ‖u - c • b₀‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * c * inner ℝ u b₀ + c ^ 2 * ‖b₀‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hsq2 : ‖w - (W₁.starProjection w + c • p0)‖ ^ 2 =
        ‖w - W₁.starProjection w‖ ^ 2 -
          2 * c * inner ℝ (w - W₁.starProjection w) p0 + c ^ 2 * ‖p0‖ ^ 2 := by
      have hsub : w - (W₁.starProjection w + c • p0) = (w - W₁.starProjection w) - c • p0 := by
        abel
      rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hsq_eq : ‖u - c • b₀‖ ^ 2 = ‖w - (W₁.starProjection w + c • p0)‖ ^ 2 := by
      rw [hsq1, hsq2, hu_n, hb_n, hub_i]
    nlinarith [norm_nonneg (u - c • b₀), norm_nonneg (w - (W₁.starProjection w + c • p0))]
  have horth' : w - (W₁.starProjection w + c • p0) ∈ W₁'ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hy_sup : y ∈ W₁ ⊔ Submodule.span ℝ {p0} := by
      refine Submodule.span_induction (fun z hz ↦ ?_) (Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
        (fun a _ _ h1 ↦ Submodule.smul_mem _ _ h1) hy
      rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_span_singleton.mp hb with ⟨k, rfl⟩
      have hv0_eq : v₀ = W₁.starProjection v₀ + p0 := by dsimp only [p0]; abel
      rw [← Int.cast_smul_eq_zsmul ℝ, hv0_eq, smul_add, ← add_assoc]
      have h1 : a + (k : ℝ) • W₁.starProjection v₀ ∈ W₁ :=
        W₁.add_mem (Submodule.subset_span ha)
          (W₁.smul_mem _ (Submodule.starProjection_apply_mem W₁ v₀))
      exact Submodule.add_mem _ (Submodule.mem_sup_left h1)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    rcases Submodule.mem_sup.mp hy_sup with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy₂ with ⟨t, rfl⟩
    rw [inner_add_left, real_inner_smul_left]
    have hsub : w - (W₁.starProjection w + c • p0) = (w - W₁.starProjection w) - c • p0 := by abel
    have h1 : inner ℝ y₁ (w - (W₁.starProjection w + c • p0)) = 0 := by
      rw [hsub, inner_sub_right, inner_smul_right,
        (Submodule.mem_orthogonal W₁ _).mp (Submodule.sub_starProjection_mem_orthogonal w) y₁ hy₁,
        (Submodule.mem_orthogonal W₁ _).mp (Submodule.sub_starProjection_mem_orthogonal v₀) y₁ hy₁]
      ring
    have h2 : inner ℝ p0 (w - (W₁.starProjection w + c • p0)) = 0 := by
      rw [hsub, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (w - W₁.starProjection w) p0, ← hub_i, ← hb_n]
      dsimp only [c]
      have hb0_sq : ‖b₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb₀_ne)
      field_simp [hb0_sq]; ring
    rw [h1, h2, mul_zero, add_zero]
  have hproj_eq : W₁'.starProjection w = W₁.starProjection w + c • p0 :=
    Submodule.eq_starProjection_of_mem_orthogonal hmem_W₁' horth'
  rw [hnorm_eq, ← hproj_eq]

private theorem exists_kz_basis_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ₀ : Submodule ℤ E) [DiscreteTopology Λ₀] {A : ℝ} (hA : 0 < A) :
    ∀ (m : ℕ) (Λ₁ : Submodule ℤ E) [DiscreteTopology Λ₁],
      Λ₁ ≤ Λ₀ → (Λ₁.comap Λ₀.subtype).IsSaturated →
      (∀ (K : Submodule ℤ E) [DiscreteTopology K], Λ₁ ≤ K → K ≤ Λ₀ →
        A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K) * sublatticeCovolume Λ₀ ≤
          sublatticeCovolume K) →
      Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁ = m →
      ∃ v : Fin m → Λ₀,
        Λ₀ = Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : Fin m ↦ (v i : E)) ∧
        (∀ i : Fin m,
          ‖(v i : E) - (Submodule.span ℝ (Λ₁ : Set E)).starProjection (v i : E)‖ ≤
            (m : ℝ) / A) := by
  classical
  intro m
  induction m with
  | zero =>
    intro Λ₁ _ hle hsat _ hrk0
    have hle_rk : Module.finrank ℤ Λ₁ ≤ Module.finrank ℤ Λ₀ := by
      have hsub := finrank_quot_of_sat hle hsat
      omega
    have hrk_eq : Module.finrank ℤ Λ₁ = Module.finrank ℤ Λ₀ := by omega
    have hEq : Λ₁ = Λ₀ := eq_of_le_of_finrank_eq_of_isSaturated hle hrk_eq hsat
    exact ⟨Fin.elim0, by rw [hEq]; simp, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro Λ₁ _ hle hsat hopt hrk
    have hr'_pos : 0 < Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁ := by omega
    obtain ⟨projΛ₀, bPerp, hker, hnorm_p, hinner_p, hrange, hcov_p⟩ :=
      exists_orth_proj_lattice hle hsat hr'_pos
    let r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
    let Lperp : Submodule ℤ (EuclideanSpace ℝ (Fin r')) := Submodule.span ℤ (Set.range bPerp)
    have hfin_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin r')) := by
      rw [finrank_euclideanSpace_fin]; exact hr'_pos
    obtain ⟨b₀, hb₀_mem, hb₀_ne, hb₀_prim, hb₀_norm⟩ :=
      exists_primitive_short_vector hfin_pos Lperp
    have hcov_le : _root_.ZLattice.covolume Lperp volume ≤ (1 / A) ^ (m + 1) := by
      rw [hcov_p]
      have hopt1 := hopt Λ₁ le_rfl hle
      rw [hrk] at hopt1
      have hpos1 := sublatticeCovolume_pos Λ₁
      have hAp : 0 < A ^ (m + 1) := pow_pos hA (m + 1)
      rw [one_div_pow, div_le_div_iff₀ hpos1 hAp, one_mul, mul_comm]
      exact hopt1
    have hb₀_bound : ‖b₀‖ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) / A := by
      have hrk_real : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin r')) : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) := by
        rw [finrank_euclideanSpace_fin]; exact_mod_cast hrk
      have hcov_rpow :
          (_root_.ZLattice.covolume Lperp volume) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤ 1 / A := by
        calc (_root_.ZLattice.covolume Lperp volume) ^ (1 / ((m + 1 : ℕ) : ℝ))
            ≤ ((1 / A) ^ (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (_root_.ZLattice.covolume_pos Lperp volume).le hcov_le
                (by positivity)
          _ = 1 / A := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (one_div_nonneg.mpr hA.le),
                mul_one_div_cancel (by positivity), Real.rpow_one]
      have hstep : ‖b₀‖ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (_root_.ZLattice.covolume Lperp volume) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
        rwa [hrk_real] at hb₀_norm
      have h1 : ‖b₀‖ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * (1 / A) :=
        hstep.trans (mul_le_mul_of_nonneg_left hcov_rpow (Real.sqrt_nonneg _))
      rwa [mul_one_div] at h1
    change b₀ ∈ Submodule.span ℤ (Set.range bPerp) at hb₀_mem
    rw [← hrange] at hb₀_mem
    rcases LinearMap.mem_range.mp hb₀_mem with ⟨v₀, hv₀⟩
    let Λ₁' : Submodule ℤ E := Λ₁ ⊔ Submodule.span ℤ {(v₀ : E)}
    have hΛ₁_le' : Λ₁ ≤ Λ₁' := le_sup_left
    have hΛ₁'_le : Λ₁' ≤ Λ₀ :=
        sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr v₀.property)
    have : DiscreteTopology Λ₁' :=
      DiscreteTopology.of_continuous_injective
        (continuous_inclusion hΛ₁'_le) (Set.inclusion_injective hΛ₁'_le)
    have hsat' : (Λ₁'.comap Λ₀.subtype).IsSaturated := by
      rw [Submodule.isSaturated_iff_forall_ne_zero]
      intro c hc ⟨x, hx⟩ hcx
      change c • x ∈ Λ₁' at hcx
      rcases Submodule.mem_sup.mp hcx with ⟨a, ha, y, hy, hay⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨k, rfl⟩
      have hpx : c • projΛ₀ ⟨x, hx⟩ = k • b₀ := by
        have h1 : projΛ₀ (c • ⟨x, hx⟩) = projΛ₀ (⟨a, hle ha⟩ + k • v₀) := by
          congr 1; apply Subtype.ext; exact hay.symm
        rw [map_zsmul, map_add, (hker ⟨a, hle ha⟩).mpr ha, zero_add, map_zsmul, hv₀] at h1
        exact h1
      have hcdvd : c ∣ k := by
        set d : ℕ := Int.gcd c k
        have hd_pos : 0 < d := Int.gcd_pos_of_ne_zero_left k hc
        have hdc : (d : ℤ) ∣ c := Int.gcd_dvd_left c k
        have hdk : (d : ℤ) ∣ k := Int.gcd_dvd_right c k
        let c' : ℤ := c / (d : ℤ)
        let k' : ℤ := k / (d : ℤ)
        have hc_eq : c = (d : ℤ) * c' := (Int.mul_ediv_cancel' hdc).symm
        have hk_eq : k = (d : ℤ) * k' := (Int.mul_ediv_cancel' hdk).symm
        have hcop : IsCoprime c' k' := by
          have hg1 : Int.gcd c' k' = 1 := by
            have := Int.gcd_mul_left (d : ℤ) c' k'
            rw [← hc_eq, ← hk_eq, Int.natAbs_natCast] at this
            have : d * 1 = d * Int.gcd c' k' := by simpa [d] using this
            exact (Nat.eq_of_mul_eq_mul_left hd_pos this).symm
          exact Int.isCoprime_iff_gcd_eq_one.mpr hg1
        rcases hcop with ⟨u, w, huw⟩
        have hred : c' • projΛ₀ ⟨x, hx⟩ = k' • b₀ := by
          have h1 : ((d : ℤ) : ℝ) • (c' • projΛ₀ ⟨x, hx⟩) = ((d : ℤ) : ℝ) • (k' • b₀) := by
            rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, smul_smul, smul_smul,
              ← hc_eq, ← hk_eq]
            exact hpx
          exact smul_right_injective _ (by exact_mod_cast hd_pos.ne' : ((d : ℤ) : ℝ) ≠ 0) h1
        let z : EuclideanSpace ℝ (Fin r') := u • b₀ + w • projΛ₀ ⟨x, hx⟩
        have hz_mem : z ∈ Lperp :=
          Lperp.add_mem
            (Lperp.smul_mem u
              (show b₀ ∈ Submodule.span ℤ (Set.range bPerp) from
                hrange ▸ LinearMap.mem_range.mpr ⟨v₀, hv₀⟩))
            (Lperp.smul_mem w
              (show projΛ₀ ⟨x, hx⟩ ∈ Submodule.span ℤ (Set.range bPerp) from
                hrange ▸ LinearMap.mem_range_self _ _))
        have hcz : c' • z = b₀ := by
          dsimp only [z]
          rw [smul_add, smul_smul, smul_smul, mul_comm c' w, mul_smul w c', hred, smul_smul,
            ← add_smul, mul_comm c' u, huw, one_smul]
        have hc'_unit : IsUnit c' := hb₀_prim z hz_mem c' hcz
        rcases hc'_unit.dvd (a := k') with ⟨q, hq⟩
        exact ⟨q, by rw [hk_eq, hc_eq, hq]; ring⟩
      rcases hcdvd with ⟨q, rfl⟩
      have hsub : c • (x - q • v₀.val) ∈ Λ₁ := by
        have h1 : c • (x - q • v₀.val) = a := by
          have : c • x = a + (c * q) • v₀.val := hay.symm
          rw [smul_sub, this, smul_smul]; abel
        rwa [h1]
      have hdiff : x - q • v₀.val ∈ Λ₁ :=
        ((Submodule.isSaturated_iff_forall_ne_zero).mp hsat) hc
          (show c • (⟨x - q • v₀.val, Λ₀.sub_mem hx (Λ₀.smul_mem q v₀.property)⟩ : Λ₀) ∈
            Λ₁.comap Λ₀.subtype from hsub)
      have hx_eq : x = (x - q • v₀.val) + q • v₀.val := by abel
      change x ∈ Λ₁'
      rw [hx_eq]
      exact Submodule.add_mem_sup hdiff (Submodule.mem_span_singleton.mpr ⟨q, rfl⟩)
    have hrk' : Module.finrank ℤ Λ₁' = Module.finrank ℤ Λ₁ + 1 := by
      have hv₀_not : (v₀ : E) ∉ Λ₁ := fun hm ↦ hb₀_ne (hv₀ ▸ (hker v₀).mpr hm)
      let b₁ := Module.Free.chooseBasis ℤ Λ₁
      let f₁' : Module.Free.ChooseBasisIndex ℤ Λ₁ ⊕ Fin 1 → Λ₁' :=
        Sum.elim (fun i ↦ ⟨(b₁ i).val, hΛ₁_le' (b₁ i).property⟩)
          (fun _ ↦ ⟨v₀.val, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩)
      have hf₁'_li : LinearIndependent ℤ f₁' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hval := congrArg (Subtype.val : Λ₁' → E) hc
        rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hval
        simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
          f₁', Sum.elim_inl, Sum.elim_inr] at hval
        have hcv : c (Sum.inr 0) • (v₀ : E) ∈ Λ₁ := by
          have heq : c (Sum.inr 0) • (v₀ : E) = -∑ i, c (Sum.inl i) • (b₁ i : E) :=
            eq_neg_of_add_eq_zero_right hval
          rw [heq]
          exact Λ₁.neg_mem (Λ₁.sum_mem fun i _ ↦ Λ₁.smul_mem _ (b₁ i).property)
        have hc2 : c (Sum.inr 0) = 0 := by
          by_contra hne
          exact hv₀_not (((Submodule.isSaturated_iff_forall_ne_zero).mp hsat) hne
            (show c (Sum.inr 0) • v₀ ∈ Λ₁.comap Λ₀.subtype from hcv))
        rw [hc2, zero_smul, add_zero] at hval
        have hval1 : ∑ i, c (Sum.inl i) • b₁ i = 0 := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
          exact hval
        have hc1 : ∀ i, c (Sum.inl i) = 0 :=
          Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hval1
        intro s
        cases s with
        | inl i => exact hc1 i
        | inr j => fin_cases j; exact hc2
      have hf₁'_span : Submodule.span ℤ (Set.range f₁') = ⊤ := by
        rw [eq_top_iff]
        intro x _
        rcases Submodule.mem_sup.mp x.property with ⟨a, ha, y, hy, hab⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨k, rfl⟩
        have hEq : x = ∑ i, b₁.repr ⟨a, ha⟩ i • f₁' (Sum.inl i) + k • f₁' (Sum.inr 0) := by
          apply Subtype.ext
          have hsr := congrArg (Subtype.val : Λ₁ → E) (b₁.sum_repr ⟨a, ha⟩)
          simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, f₁',
            Sum.elim_inl, Sum.elim_inr] at hsr ⊢
          rw [hsr, hab]
        rw [hEq]
        exact Submodule.add_mem _
          (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr 0, rfl⟩))
      let b₁' := Module.Basis.mk hf₁'_li (le_of_eq hf₁'_span.symm)
      rw [Module.finrank_eq_card_basis b₁', Fintype.card_sum, Fintype.card_fin,
        ← Module.finrank_eq_card_basis b₁]
    have hrk_diff : Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁' = m := by omega
    have hopt' : ∀ (K : Submodule ℤ E) [DiscreteTopology K], Λ₁' ≤ K → K ≤ Λ₀ →
        A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K) * sublatticeCovolume Λ₀ ≤
          sublatticeCovolume K :=
      fun K _ hK1 hK0 ↦ hopt K (hΛ₁_le'.trans hK1) hK0
    obtain ⟨v_tail, hspan_tail, hnorm_tail⟩ := ih Λ₁' hΛ₁'_le hsat' hopt' hrk_diff
    let coeff : Fin m → ℝ := fun i ↦ inner ℝ (projΛ₀ (v_tail i)) b₀ / ‖b₀‖ ^ 2
    let qint : Fin m → ℤ := fun i ↦ round (coeff i)
    let v_red : Fin m → Λ₀ := fun i ↦ v_tail i - qint i • v₀
    let v : Fin (m + 1) → Λ₀ := Fin.cons v₀ v_red
    refine ⟨v, ?_, ?_⟩
    · have hEq_sp : Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : Fin (m + 1) ↦ (v i : E)) =
          Λ₁' ⊔ Submodule.span ℤ (Set.range fun i : Fin m ↦ (v_tail i : E)) := by
        refine le_antisymm ?_ ?_
        · refine sup_le (hΛ₁_le'.trans le_sup_left) (Submodule.span_le.mpr ?_)
          rintro _ ⟨i, rfl⟩
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))
          · change (v_tail j).val - qint j • v₀.val ∈ _
            exact Submodule.sub_mem _
              (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
              (Submodule.mem_sup_left (Submodule.mem_sup_right
                (Submodule.mem_span_singleton.mpr ⟨qint j, rfl⟩)))
        · refine sup_le (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
              (Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩))))
            (Submodule.span_le.mpr ?_)
          rintro _ ⟨j, rfl⟩
          have heq : (v_tail j : E) = (v_red j : E) + qint j • v₀.val := by simp [v_red]
          change (v_tail j : E) ∈ _
          rw [heq]
          exact Submodule.add_mem _
            (Submodule.mem_sup_right (Submodule.subset_span ⟨j.succ, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩)))
      rw [hEq_sp, ← hspan_tail]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [v, Fin.cons_zero]
        rw [← hnorm_p v₀, hv₀]
        have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          calc Real.sqrt ((m + 1 : ℕ) : ℝ)
              ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = ((m + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
        exact hb₀_bound.trans (div_le_div_of_nonneg_right hsqrt_le hA.le)
      · simp only [v, Fin.cons_succ]
        rw [← hnorm_p (v_red j)]
        let u := projΛ₀ (v_tail j)
        let r_coeff : ℝ := coeff j - (qint j : ℝ)
        have hr_abs : |r_coeff| ≤ 1 / 2 := abs_sub_round (coeff j)
        have hdecomp : projΛ₀ (v_red j) = (u - coeff j • b₀) + r_coeff • b₀ := by
          dsimp only [v_red, u, r_coeff]
          rw [map_sub, map_zsmul, hv₀, ← Int.cast_smul_eq_zsmul ℝ, sub_smul]
          abel
        have horth : inner ℝ (u - coeff j • b₀) b₀ = 0 := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          dsimp only [coeff]
          have hb0_sq : ‖b₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb₀_ne)
          field_simp [hb0_sq]; ring
        have hpyth : ‖projΛ₀ (v_red j)‖ ^ 2 =
            ‖u - coeff j • b₀‖ ^ 2 + r_coeff ^ 2 * ‖b₀‖ ^ 2 := by
          rw [hdecomp, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hperp_le : ‖u - coeff j • b₀‖ ≤ (m : ℝ) / A := by
          have heq := norm_sub_coeff_eq_dist_sup_span Λ₁ (v₀ := v₀.val)
            (w := (v_tail j).val) hb₀_ne (hnorm_p (v_tail j))
            (by rw [← hv₀]; exact hnorm_p v₀)
            (by rw [← hv₀]; exact hinner_p (v_tail j) v₀)
          rw [show coeff j = inner ℝ u b₀ / ‖b₀‖ ^ 2 from rfl, heq]
          exact hnorm_tail j
        have hsq_bound : ‖projΛ₀ (v_red j)‖ ^ 2 ≤ (((m + 1 : ℕ) : ℝ) / A) ^ 2 := by
          have hr_sq : r_coeff ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hr_abs]
          have hb_sq : ‖b₀‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) / A ^ 2 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg b₀) hb₀_bound 2
            rwa [div_pow, Real.sq_sqrt (by positivity)] at h1
          have hp_sq : ‖u - coeff j • b₀‖ ^ 2 ≤ (m : ℝ) ^ 2 / A ^ 2 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hperp_le 2
            rwa [div_pow] at h1
          rw [hpyth, div_pow]
          have hterm2 : r_coeff ^ 2 * ‖b₀‖ ^ 2 ≤ (1 / 4) * (((m + 1 : ℕ) : ℝ) / A ^ 2) :=
            mul_le_mul hr_sq hb_sq (sq_nonneg _) (by norm_num)
          have hA2 : 0 < A ^ 2 := pow_pos hA 2
          calc ‖u - coeff j • b₀‖ ^ 2 + r_coeff ^ 2 * ‖b₀‖ ^ 2
              ≤ (m : ℝ) ^ 2 / A ^ 2 + (1 / 4) * (((m + 1 : ℕ) : ℝ) / A ^ 2) :=
                add_le_add hp_sq hterm2
            _ = ((m : ℝ) ^ 2 + ((m : ℝ) + 1) / 4) / A ^ 2 := by push_cast; ring
            _ ≤ (((m + 1 : ℕ) : ℝ) ^ 2) / A ^ 2 := by
                  apply div_le_div_of_nonneg_right _ hA2.le
                  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        nlinarith [norm_nonneg (projΛ₀ (v_red j)), div_nonneg (Nat.cast_nonneg (m + 1)) hA.le]

/-- **Korkine–Zolotarev projection basis**: given a discrete `ℤ`-lattice `Λ₀ ≤ E`, a saturated
sublattice `Λ₁ ≤ Λ₀` with `r' = finrank ℤ Λ₀ - finrank ℤ Λ₁`, and `A > 0` such that every
intermediate discrete sublattice `Λ₁ ≤ K ≤ Λ₀` satisfies
`A ^ (finrank ℤ Λ₀ - finrank ℤ K) * sublatticeCovolume Λ₀ ≤ sublatticeCovolume K`,
there exists a complementary family `v : Fin r' → Λ₀` spanning `Λ₀` over `Λ₁` with orthogonal
projection norms `≤ r' / A` onto `(span ℝ Λ₁)ᗮ`, such that every intermediate span
`N = Λ₁ ⊔ span {v i : i ∈ I}` is saturated in `Λ₀`, has rank `finrank ℤ Λ₁ + I.card`, and
satisfies `sublatticeCovolume N ≤ sublatticeCovolume Λ₁ * (r' / A) ^ I.card`. -/
theorem exists_korkineZolotarev_basis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ₀ Λ₁ : Submodule ℤ E} [DiscreteTopology Λ₁] [DiscreteTopology Λ₀]
    (hle : Λ₁ ≤ Λ₀) (hsat : (Λ₁.comap Λ₀.subtype).IsSaturated)
    {A : ℝ} (hA : 0 < A)
    (hopt : ∀ (K : Submodule ℤ E) [DiscreteTopology K], Λ₁ ≤ K → K ≤ Λ₀ →
      A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K) * sublatticeCovolume Λ₀ ≤
        sublatticeCovolume K) :
    let r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
    ∃ v : Fin r' → Λ₀,
      Λ₀ = Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : Fin r' ↦ (v i : E)) ∧
      (∀ i : Fin r',
        ‖(v i : E) - (Submodule.span ℝ (Λ₁ : Set E)).starProjection (v i : E)‖ ≤
          (r' : ℝ) / A) ∧
      (∀ I : Finset (Fin r'),
        let N : Submodule ℤ E :=
          Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : I ↦ (v i.val : E))
        Λ₁ ≤ N ∧ N ≤ Λ₀ ∧
        (N.comap Λ₀.subtype).IsSaturated ∧
        Module.finrank ℤ N = Module.finrank ℤ Λ₁ + I.card ∧
        ∀ [DiscreteTopology N],
          sublatticeCovolume N ≤ sublatticeCovolume Λ₁ * ((r' : ℝ) / A) ^ I.card) := by
  classical
  set r' := Module.finrank ℤ Λ₀ - Module.finrank ℤ Λ₁
  obtain ⟨v, hspan, hnorm⟩ := exists_kz_basis_aux Λ₀ hA r' Λ₁ hle hsat hopt rfl
  refine ⟨v, hspan, hnorm, fun I ↦ ?_⟩
  let N : Submodule ℤ E := Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : I ↦ (v i.val : E))
  have hΛ₁N : Λ₁ ≤ N := le_sup_left
  have hNΛ₀ : N ≤ Λ₀ := sup_le hle (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (v i.val).property)
  let Λ₁' : Submodule ℤ Λ₀ := Λ₁.comap Λ₀.subtype
  have htf : Module.IsTorsionFree ℤ (Λ₀ ⧸ Λ₁') := isTorsionFree_quot_of_sat hsat
  have : Module.Free ℤ (Λ₀ ⧸ Λ₁') := Module.free_of_finite_type_torsion_free'
  have hrkQ : Module.finrank ℤ (Λ₀ ⧸ Λ₁') = r' := by
    have h2 : Module.finrank ℤ Λ₁ + Module.finrank ℤ (Λ₀ ⧸ Λ₁') = Module.finrank ℤ Λ₀ :=
      finrank_quot_of_sat hle hsat
    omega
  have hspanQ : Submodule.span ℤ (Set.range fun i : Fin r' ↦ Submodule.mkQ Λ₁' (v i)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    rcases Submodule.Quotient.mk_surjective Λ₁' q with ⟨x, rfl⟩
    have hx : x.val ∈ Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : Fin r' ↦ (v i : E)) := by
      rw [← hspan]; exact x.property
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
    have hsp_le : Submodule.span ℤ (Set.range fun i : Fin r' ↦ (v i : E)) ≤ Λ₀ :=
      Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (v i).property
    have hmk : Submodule.mkQ Λ₁' x = Submodule.mkQ Λ₁' ⟨b, hsp_le hb⟩ := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change (x.val - b) ∈ Λ₁
      have : x.val - b = a := sub_eq_of_eq_add hab.symm
      rwa [this]
    change Submodule.mkQ Λ₁' x ∈ _
    rw [hmk]
    refine Submodule.span_induction
      (p := fun z hz ↦ Submodule.mkQ Λ₁' ⟨z, hsp_le hz⟩ ∈
        Submodule.span ℤ (Set.range fun i : Fin r' ↦ Submodule.mkQ Λ₁' (v i)))
      (fun _ ⟨i, hi⟩ ↦ Submodule.subset_span ⟨i, by subst hi; rfl⟩)
      (by change Submodule.mkQ Λ₁' 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _)
      (fun z₁ z₂ hz₁ hz₂ ih₁ ih₂ ↦ by
        have hadd : (⟨z₁ + z₂, hsp_le (Submodule.add_mem _ hz₁ hz₂)⟩ : Λ₀) =
            ⟨z₁, hsp_le hz₁⟩ + ⟨z₂, hsp_le hz₂⟩ := rfl
        rw [hadd, map_add]; exact Submodule.add_mem _ ih₁ ih₂)
      (fun c z hz ih ↦ by
        have hsm : (⟨c • z, hsp_le (Submodule.smul_mem _ c hz)⟩ : Λ₀) = c • ⟨z, hsp_le hz⟩ := rfl
        rw [hsm, map_zsmul]; exact Submodule.smul_mem _ _ ih) hb
  have hliQ : LinearIndependent ℤ (fun i : Fin r' ↦ Submodule.mkQ Λ₁' (v i)) := by
    let bQ := (Module.Free.chooseBasis ℤ (Λ₀ ⧸ Λ₁')).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ (Λ₀ ⧸ Λ₁')), hrkQ]))
    let φ : (Fin r' → ℤ) →ₗ[ℤ] (Λ₀ ⧸ Λ₁') :=
      Fintype.linearCombination ℤ (fun i : Fin r' ↦ Submodule.mkQ Λ₁' (v i))
    have hsurj : Function.Surjective φ := by
      intro q
      have hq : q ∈ Submodule.span ℤ (Set.range fun i : Fin r' ↦ Submodule.mkQ Λ₁' (v i)) := by
        rw [hspanQ]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hq
      rcases hq with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    let ψ : (Fin r' → ℤ) →ₗ[ℤ] (Fin r' → ℤ) :=
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r')).toLinearMap.comp
        (bQ.repr.toLinearMap.comp φ)
    have hψ_surj : Function.Surjective ψ :=
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r')).surjective.comp
        (bQ.repr.surjective.comp hsurj)
    have hψ_inj : Function.Injective ψ :=
      OrzechProperty.injective_of_surjective_endomorphism ψ hψ_surj
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hψ0 : ψ c = 0 := by
      dsimp only [ψ]
      change (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r')) (bQ.repr (φ c)) = 0
      have hφ0 : φ c = 0 := hc
      rw [hφ0, map_zero, map_zero]
    exact congrFun (hψ_inj (hψ0.trans (map_zero ψ).symm))
  let bQ_v : Module.Basis (Fin r') ℤ (Λ₀ ⧸ Λ₁') :=
    Module.Basis.mk hliQ (le_of_eq hspanQ.symm)
  have hmemN_iff : ∀ x : Λ₀,
      x.val ∈ N ↔ ∀ i : Fin r', i ∉ I → bQ_v.repr (Submodule.mkQ Λ₁' x) i = 0 := by
    intro x
    constructor
    · intro hx i hi
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
      have hrepr_a : bQ_v.repr (Submodule.mkQ Λ₁' ⟨a, hle ha⟩) = 0 := by
        have hz : Submodule.mkQ Λ₁' ⟨a, hle ha⟩ = 0 := (Submodule.Quotient.mk_eq_zero Λ₁').mpr ha
        rw [hz, map_zero]
      have hspI_le : Submodule.span ℤ (Set.range fun j : I ↦ (v j.val : E)) ≤ Λ₀ :=
        Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ (v j.val).property
      have hxb : x = ⟨a, hle ha⟩ + ⟨b, hspI_le hb⟩ := Subtype.ext hab.symm
      rw [hxb, map_add, map_add, hrepr_a, zero_add]
      refine Submodule.span_induction
        (p := fun z hz ↦ bQ_v.repr (Submodule.mkQ Λ₁' ⟨z, hspI_le hz⟩) i = 0)
        (fun _ ⟨j, hj⟩ ↦ by
          have hvj : Submodule.mkQ Λ₁' (⟨(v j.val : E), hspI_le (Submodule.subset_span ⟨j, rfl⟩)⟩ :
              Λ₀) = bQ_v j.val := by simp [bQ_v]
          have hne : j.val ≠ i := fun h ↦ hi (h ▸ j.property)
          have hcoe_j : (⟨_, hspI_le (Submodule.subset_span ⟨j, hj⟩)⟩ : Λ₀) =
              ⟨(v j.val : E), hspI_le (Submodule.subset_span ⟨j, rfl⟩)⟩ := Subtype.ext hj.symm
          rw [hcoe_j, hvj, bQ_v.repr_self, Finsupp.single_apply, ite_eq_right_iff]
          exact fun h ↦ (hne h.symm).elim)
        (by change bQ_v.repr (Submodule.mkQ Λ₁' 0) i = 0; rw [map_zero, map_zero]; rfl)
        (fun z₁ z₂ hz₁ hz₂ ih₁ ih₂ ↦ by
          have hadd : (⟨z₁ + z₂, hspI_le (Submodule.add_mem _ hz₁ hz₂)⟩ : Λ₀) =
              ⟨z₁, hspI_le hz₁⟩ + ⟨z₂, hspI_le hz₂⟩ := rfl
          rw [hadd, map_add, map_add, add_apply, ih₁, ih₂, add_zero])
        (fun c z hz ih ↦ by
          have hsm : (⟨c • z, hspI_le (Submodule.smul_mem _ c hz)⟩ : Λ₀) =
              c • ⟨z, hspI_le hz⟩ := rfl
          rw [hsm, map_zsmul, map_zsmul, smul_apply, ih, smul_zero]) hb
    · intro h0
      let y : Λ₀ := ∑ i : I, bQ_v.repr (Submodule.mkQ Λ₁' x) i.val • v i.val
      have hyN : y.val ∈ N := by
        dsimp only [y]
        rw [Submodule.coe_sum]
        refine Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ ↦ ?_)
        rw [SetLike.val_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hdiff : (x - y).val ∈ Λ₁ := sub_mem_of_mkQ_eq rfl (by
        dsimp only [y]
        rw [map_sum]
        have hterm : ∀ i : I, Submodule.mkQ Λ₁' (bQ_v.repr (Submodule.mkQ Λ₁' x) i.val • v i.val) =
            bQ_v.repr (Submodule.mkQ Λ₁' x) i.val • bQ_v i.val := fun i ↦ by
          rw [map_zsmul]; simp [bQ_v]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
        have hsum : ∑ i : I, bQ_v.repr (Submodule.mkQ Λ₁' x) i.val • bQ_v i.val =
            ∑ i : Fin r', bQ_v.repr (Submodule.mkQ Λ₁' x) i • bQ_v i := by
          rw [Finset.sum_coe_sort I (fun i ↦ bQ_v.repr (Submodule.mkQ Λ₁' x) i • bQ_v i)]
          refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
          rw [h0 i hi, zero_smul]
        rw [hsum]
        exact bQ_v.sum_repr (Submodule.mkQ Λ₁' x))
      have hx_eq : x.val = (x - y).val + y.val := by simp
      rw [hx_eq]
      exact N.add_mem (hΛ₁N hdiff) hyN
  have hsatN : (N.comap Λ₀.subtype).IsSaturated := by
    rw [Submodule.isSaturated_iff_forall_ne_zero]
    intro c hc ⟨x, hx⟩ hcx
    change c • x ∈ N at hcx
    exact (hmemN_iff ⟨x, hx⟩).mpr fun i hi ↦ by
      have h1 := (hmemN_iff (c • ⟨x, hx⟩)).mp hcx i hi
      rw [map_zsmul, map_zsmul, smul_apply, zsmul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc
  let b₁ := Module.Free.chooseBasis ℤ Λ₁
  let fN : Module.Free.ChooseBasisIndex ℤ Λ₁ ⊕ I → N :=
    Sum.elim (fun a ↦ ⟨(b₁ a).val, hΛ₁N (b₁ a).property⟩)
      (fun i ↦ ⟨(v i.val).val, Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)⟩)
  have hfN_li : LinearIndependent ℤ fN := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ a, c (Sum.inl a) • (⟨(b₁ a).val, hle (b₁ a).property⟩ : Λ₀) +
        ∑ i : I, c (Sum.inr i) • v i.val = 0 := by
      apply Subtype.ext
      have h := congrArg (Subtype.val : N → E) hc
      rw [Fintype.sum_sum_type] at h
      simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
        fN, Sum.elim_inl, Sum.elim_inr] at h ⊢
      exact h
    have hQ := congrArg (Submodule.mkQ Λ₁') hval
    rw [map_add, map_zero, map_sum, map_sum] at hQ
    have h1 : ∑ a, Submodule.mkQ Λ₁' (c (Sum.inl a) • (⟨(b₁ a).val, hle
        (b₁ a).property⟩ : Λ₀)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have hz : Submodule.mkQ Λ₁' (⟨(b₁ a).val, hle (b₁ a).property⟩ : Λ₀) = 0 :=
          (Submodule.Quotient.mk_eq_zero Λ₁').mpr (b₁ a).property
        rw [map_zsmul, hz, smul_zero]
    rw [h1, zero_add] at hQ
    have hli_I : LinearIndependent ℤ (fun i : I ↦ Submodule.mkQ Λ₁' (v i.val)) :=
      hliQ.comp Subtype.val Subtype.val_injective
    have hc2 : ∀ i : I, c (Sum.inr i) = 0 :=
      Fintype.linearIndependent_iff.mp hli_I _ (by simpa [map_zsmul] using hQ)
    have h2 : ∑ i : I, c (Sum.inr i) • v i.val = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hc2 i, zero_smul]
    rw [h2, add_zero] at hval
    have hval1 : ∑ a, c (Sum.inl a) • b₁ a = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
        congrArg (Subtype.val : Λ₀ → E) hval
    have hc1 : ∀ a, c (Sum.inl a) = 0 :=
      Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hval1
    intro s
    cases s with
    | inl a => exact hc1 a
    | inr i => exact hc2 i
  have hfN_span : Submodule.span ℤ (Set.range fN) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rcases Submodule.mem_sup.mp x.property with ⟨a, ha, b, hb, hab⟩
    have ha_mem : (⟨a, hΛ₁N ha⟩ : N) ∈ Submodule.span ℤ (Set.range fN) := by
      have hEq : (⟨a, hΛ₁N ha⟩ : N) = ∑ t, b₁.repr ⟨a, ha⟩ t • fN (Sum.inl t) := by
        apply Subtype.ext
        have hsr := congrArg (Subtype.val : Λ₁ → E) (b₁.sum_repr ⟨a, ha⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul, fN, Sum.elim_inl] at hsr ⊢
        exact hsr.symm
      rw [hEq]
      exact Submodule.sum_mem _ fun t _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl t, rfl⟩)
    have hb_mem : (⟨b, Submodule.mem_sup_right hb⟩ : N) ∈ Submodule.span ℤ (Set.range fN) := by
      refine Submodule.span_induction
        (p := fun z hz ↦ (⟨z, Submodule.mem_sup_right hz⟩ : N) ∈
          Submodule.span ℤ (Set.range fN))
        (fun _ ⟨i, hi⟩ ↦ Submodule.subset_span ⟨Sum.inr i, Subtype.ext hi⟩)
        (Submodule.zero_mem _) (fun _ _ _ _ ih₁ ih₂ ↦ Submodule.add_mem _ ih₁ ih₂)
        (fun c _ _ ih ↦ Submodule.smul_mem _ _ ih) hb
    have hx_eq : x = ⟨a, hΛ₁N ha⟩ + ⟨b, Submodule.mem_sup_right hb⟩ := Subtype.ext hab.symm
    rw [hx_eq]
    exact Submodule.add_mem _ ha_mem hb_mem
  let bN : Module.Basis (Module.Free.ChooseBasisIndex ℤ Λ₁ ⊕ I) ℤ N :=
    Module.Basis.mk hfN_li (le_of_eq hfN_span.symm)
  have hrkN : Module.finrank ℤ N = Module.finrank ℤ Λ₁ + I.card := by
    rw [Module.finrank_eq_card_basis bN, Fintype.card_sum, Fintype.card_coe,
      ← Module.finrank_eq_card_basis b₁]
  refine ⟨hΛ₁N, hNΛ₀, hsatN, hrkN, fun [DiscreteTopology N] ↦ ?_⟩
  let W₁ := Submodule.span ℝ (Λ₁ : Set E)
  have hW₁_eq : Submodule.span ℝ (Set.range fun a ↦ (b₁ a : E)) = W₁ := by
    refine le_antisymm (Submodule.span_mono (Set.range_subset_iff.mpr fun a ↦ (b₁ a).property))
      (Submodule.span_le.mpr fun y hy ↦ ?_)
    have hsr := congrArg (Subtype.val : Λ₁ → E) (b₁.sum_repr ⟨y, hy⟩).symm
    simp only [Submodule.coe_sum, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] at hsr
    rw [hsr]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hgramN_eq : (fun s ↦ (bN s : E)) =
      Sum.elim (fun a ↦ (b₁ a : E)) (fun i : I ↦ (v i.val : E)) := by
    ext s; cases s <;> simp [bN, fN]
  have hli_elim : LinearIndependent ℝ
      (Sum.elim (fun a ↦ (b₁ a : E)) (fun i : I ↦ (v i.val : E))) := by
    rw [← hgramN_eq]
    exact linearIndependent_basis_coe N bN
  have hfac := det_gram_sumElim_eq_mul
    (fun a ↦ (b₁ a : E)) (fun i : I ↦ (v i.val : E)) hli_elim
  dsimp only at hfac
  rw [hW₁_eq] at hfac
  have hsqN := sublatticeCovolume_sq_eq_det_gram N bN
  have hsq1 := sublatticeCovolume_sq_eq_det_gram Λ₁ b₁
  rw [hgramN_eq] at hsqN
  let zI : I → E := fun i ↦ (v i.val : E) - W₁.starProjection (v i.val : E)
  have hcov_sq : sublatticeCovolume N ^ 2 = sublatticeCovolume Λ₁ ^ 2 * (Matrix.gram ℝ zI).det := by
    rw [hsqN, hsq1, hfac]
  have hhad : (Matrix.gram ℝ zI).det ≤ ∏ i : I, ‖zI i‖ ^ 2 := det_gram_le_prod_norm_sq zI
  have hprod_le : ∏ i : I, ‖zI i‖ ^ 2 ≤ (((r' : ℝ) / A) ^ I.card) ^ 2 := by
    calc ∏ i : I, ‖zI i‖ ^ 2
        ≤ ∏ _i : I, ((r' : ℝ) / A) ^ 2 := by
            gcongr with i
            exact hnorm i.val
      _ = (((r' : ℝ) / A) ^ 2) ^ I.card := by simp
      _ = (((r' : ℝ) / A) ^ I.card) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have hsq_le : sublatticeCovolume N ^ 2 ≤
      (sublatticeCovolume Λ₁ * ((r' : ℝ) / A) ^ I.card) ^ 2 := by
    rw [mul_pow, hcov_sq]
    exact mul_le_mul_of_nonneg_left (hhad.trans hprod_le) (sq_nonneg _)
  have hposN := sublatticeCovolume_pos N
  have hpos1 := sublatticeCovolume_pos Λ₁
  have hrhs_nn : 0 ≤ sublatticeCovolume Λ₁ * ((r' : ℝ) / A) ^ I.card := by positivity
  nlinarith

end KorkineZolotarevBasis

end PaperLib.ZLattice
