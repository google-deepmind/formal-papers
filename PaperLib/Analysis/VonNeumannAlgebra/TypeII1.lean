/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
public import PaperLib.Analysis.OperatorAlgebraClassification.DyadicTower
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import PaperLib.Analysis.VonNeumannAlgebra.TypeWitnesses

/-!
# General Type $\mathrm{II}_1$ Von Neumann Algebras, Halving, and Dyadic Towers

This module develops the general (non-factor, non-separable) projection-halving and dyadic-tower
theory of concrete Type $\mathrm{II}_1$ von Neumann algebras `M : VonNeumannAlgebra H`, building on
the canonical predicate `VonNeumannAlgebra.IsTypeII1` from
`PaperLib.Analysis.VonNeumannAlgebra.TypeClasses` and the factor-to-Type-$\mathrm{II}_1$ bridge
`VonNeumannAlgebra.isTypeII1_of_isTypeII1Factor` from
`PaperLib.Analysis.VonNeumannAlgebra.TypeWitnesses`:
1. **Structural properties and permanence**: convenience accessors (`IsTypeII1.one_ne_zero`,
   `IsTypeII1.isProjectionFinite`), corner permanence (`IsTypeII1.cornerVonNeumannAlgebra`), and
   rejection of finite-dimensional algebras (`not_isTypeII1_of_finiteDimensional`).
2. **General projection halving (`exists_orth_equiv_add_eq_of_no_abelian`)**: every projection in
   a concrete von Neumann algebra without nonzero abelian projections splits into two orthogonal
   Murray–von Neumann equivalent halves.
3. **Compatible dyadic matrix-unit towers (`exists_dyadic_matrixUnits_of_isTypeII1`)**: every
   concrete Type $\mathrm{II}_1$ von Neumann algebra admits an arbitrarily deep compatible dyadic
   matrix-unit system.

## Main declarations

* `VonNeumannAlgebra.IsTypeII1.one_ne_zero`,
  `VonNeumannAlgebra.IsTypeII1.isProjectionFinite`,
  `VonNeumannAlgebra.not_isTypeII1_of_finiteDimensional`,
  `VonNeumannAlgebra.IsTypeII1.cornerVonNeumannAlgebra`.
* `VonNeumannAlgebra.exists_orth_equiv_add_eq_of_no_abelian`: general Type II projection halving.
* `VonNeumannAlgebra.exists_dyadic_matrixUnits_of_isTypeII1`: compatible dyadic matrix-unit tower.

## References

* Michiya Mori, *On the shape of correlation matrices for unitaries*, arXiv:2308.03345 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix
open Filter TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section TypeII1Def

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Extract `1 ≠ 0` from `M.IsTypeII1`. -/
lemma IsTypeII1.one_ne_zero {M : VonNeumannAlgebra H} (hM : M.IsTypeII1) : (1 : M) ≠ 0 := by
  have := hM.nontrivial
  exact _root_.one_ne_zero

/-- Extract `StarProjection.IsProjectionFinite M` from `M.IsTypeII1`. -/
lemma IsTypeII1.isProjectionFinite {M : VonNeumannAlgebra H} (hM : M.IsTypeII1) :
    StarProjection.IsProjectionFinite M :=
  (PaperLib.Analysis.VonNeumannAlgebra.isFinite_def M).mp hM.isFinite

/-- No finite-dimensional concrete von Neumann algebra is of Type $\mathrm{II}_1$. -/
theorem not_isTypeII1_of_finiteDimensional (M : VonNeumannAlgebra H)
    [FiniteDimensional ℂ M] : ¬ M.IsTypeII1 := by
  intro hM
  obtain ⟨n, e, hmin, _, hsum⟩ :=
    exists_sum_minimalProj_of_finiteDimensional (one_mem M) (IsStarProjection.one _)
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    apply hM.one_ne_zero
    exact Subtype.ext (by simpa using hsum.symm)
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : M := ⟨e i0, (hmin i0).1⟩
  have he0_ab : StarProjection.IsAbelianProjection e0 := by
    have hsc := (isMinimalProj_iff_corner_eq_scalars.mp (hmin i0)).2.2.2
    refine ⟨⟨Subtype.ext (hmin i0).2.1.isIdempotentElem.eq,
      Subtype.ext (hmin i0).2.1.isSelfAdjoint.star_eq⟩, fun x y ↦ ?_⟩
    obtain ⟨cx, hcx⟩ := hsc x.val x.property
    obtain ⟨cy, hcy⟩ := hsc y.val y.property
    apply Subtype.ext
    change (e i0 * x.val * e i0) * (e i0 * y.val * e i0) =
        (e i0 * y.val * e i0) * (e i0 * x.val * e i0)
    rw [hcx, hcy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_smul, mul_comm cx cy]
  have he0_zero := hM.eq_zero_of_isAbelianProjection he0_ab
  exact (hmin i0).2.2.1 (congrArg Subtype.val he0_zero)

/-- Every nonzero corner `p M p` of a Type $\mathrm{II}_1$ von Neumann algebra `M` is of
Type $\mathrm{II}_1$. -/
theorem IsTypeII1.cornerVonNeumannAlgebra {M : VonNeumannAlgebra H} (hM : M.IsTypeII1)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    (VonNeumannAlgebra.cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp)).IsTypeII1 :=
  isTypeII1_cornerVonNeumannAlgebra hM hp hp0

end TypeII1Def

section NoAbelianHalving

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_orth_partialIsometry_of_not_isAbelian
    {M : VonNeumannAlgebra H} {r : M} (hr : IsStarProjection r)
    (hnot : ¬ StarProjection.IsAbelianProjection r) :
    ∃ v : M, IsStarPartialIsometry v ∧ v ≠ 0 ∧
      StarProjection.ProjLe (star v * v) r ∧ StarProjection.ProjLe (v * star v) r ∧
      (star v * v) * (v * star v) = 0 := by
  rw [StarProjection.isAbelianProjection_iff] at hnot
  push Not at hnot
  obtain ⟨x, y, hxy⟩ := hnot hr
  let hr' := isStarProjection_coe hr
  let Mr := cornerVonNeumannAlgebra M r.property hr'
  let ι := cornerEmbed M r.property hr'
  have hι_inj := cornerEmbed_injective M r.property hr'
  have hι_mul (a b : Mr) : ι (a * b) = ι a * ι b := Subtype.ext (liftCornerOp_mul r.val a.val b.val)
  have hι_star (a : Mr) : ι (star a) = star (ι a) := Subtype.ext (liftCornerOp_star r.val a.val)
  let xc : Mr := ⟨compressOp r.val x.val, compressOp_mem_cornerVonNeumannAlgebra r.property hr'
      x.property⟩
  let yc : Mr := ⟨compressOp r.val y.val, compressOp_mem_cornerVonNeumannAlgebra r.property hr'
      y.property⟩
  have hι_xc : ι xc = r * x * r := Subtype.ext (liftCornerOp_compressOp hr' x.val)
  have hι_yc : ι yc = r * y * r := Subtype.ext (liftCornerOp_compressOp hr' y.val)
  have hnot_comm_c : xc.val ∉ Mr.commutant := fun hmem ↦ hxy <| by
    have hcomm : xc * yc = yc * xc :=
        Subtype.ext (mem_commutant_iff.mp hmem yc.val yc.property).symm
    have h1 := congrArg ι hcomm
    rwa [hι_mul, hι_mul, hι_xc, hι_yc] at h1
  have hne_proj : ∃ q₀ : Mr, IsStarProjection q₀ ∧ ¬ Commute xc.val q₀.val := by
    by_contra hall; push Not at hall
    exact hnot_comm_c (commute_of_forall_starProjection hall)
  obtain ⟨q₀, hq₀, hnot_comm⟩ := hne_proj
  let q₁ : M := ι q₀
  have hq₁ : IsStarProjection q₁ :=
    ⟨by change ι q₀ * ι q₀ = ι q₀; rw [← hι_mul, hq₀.isIdempotentElem.eq],
     by change star (ι q₀) = ι q₀; rw [← hι_star, hq₀.isSelfAdjoint.star_eq]⟩
  have hq₁_le : StarProjection.ProjLe q₁ r := Subtype.ext (mul_liftCornerOp_eq hr' q₀.val).2
  let q₂ : M := r - q₁
  have hq₂ : IsStarProjection q₂ := hq₁_le.isStarProjection_sub hq₁ hr
  have hq₂_le : StarProjection.ProjLe q₂ r := by
    rw [StarProjection.projLe_iff]; dsimp [q₂]; rw [sub_mul, hr.isIdempotentElem.eq, hq₁_le.mul_eq]
  have hq₁q₂ : q₁ * q₂ = 0 := hq₁_le.mul_sub hq₁
  have hq₂q₁ : q₂ * q₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hq₁ hq₂ hq₁q₂
  let w : M := ι xc
  have hwr : r * w * r = w := by
    change r * ι xc * r = ι xc
    rw [hι_xc]
    calc r * (r * x * r) * r = (r * r) * x * (r * r) := by simp only [mul_assoc]
      _ = r * x * r := by rw [hr.isIdempotentElem.eq]
  have hnot_wq₁ : w * q₁ ≠ q₁ * w := fun h ↦ hnot_comm <| by
    have h1 : ι (xc * q₀) = ι (q₀ * xc) := by
      rw [hι_mul, hι_mul]
      exact h
    exact congrArg Subtype.val (hι_inj h1)
  have hcross_ne : q₁ * w * q₂ ≠ 0 ∨ q₂ * w * q₁ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hdecomp : w = q₁ * w * q₁ + q₂ * w * q₂ := by
      calc w = r * w * r := hwr.symm
        _ = (q₁ + q₂) * w * (q₁ + q₂) := by simp [q₂]
        _ = q₁ * w * q₁ + q₁ * w * q₂ + (q₂ * w * q₁ + q₂ * w * q₂) := by
            simp only [add_mul, mul_add]; abel
        _ = q₁ * w * q₁ + q₂ * w * q₂ := by rw [hboth.1, hboth.2, add_zero, zero_add]
    have h1 : w * q₁ = q₁ * w * q₁ := by
      conv_lhs => rw [hdecomp]
      calc (q₁ * w * q₁ + q₂ * w * q₂) * q₁
          = q₁ * w * (q₁ * q₁) + q₂ * w * (q₂ * q₁) := by simp only [add_mul, mul_assoc]
        _ = q₁ * w * q₁ := by rw [hq₁.isIdempotentElem.eq, hq₂q₁, mul_zero, add_zero]
    have h2 : q₁ * w = q₁ * w * q₁ := by
      conv_lhs => rw [hdecomp]
      calc q₁ * (q₁ * w * q₁ + q₂ * w * q₂)
          = (q₁ * q₁) * w * q₁ + (q₁ * q₂) * w * q₂ := by simp only [mul_add, mul_assoc]
        _ = q₁ * w * q₁ := by rw [hq₁.isIdempotentElem.eq, hq₁q₂, zero_mul, zero_mul, add_zero]
    exact hnot_wq₁ (h1.trans h2.symm)
  obtain ⟨a₁, a₂, ha₁, ha₂, ha₁_le, ha₂_le, ha₁₂, ha_ne⟩ :
      ∃ a₁ a₂ : M, IsStarProjection a₁ ∧ IsStarProjection a₂ ∧
        StarProjection.ProjLe a₁ r ∧ StarProjection.ProjLe a₂ r ∧ a₁ * a₂ = 0 ∧
        a₁ * w * a₂ ≠ 0 := by
    rcases hcross_ne with h12 | h21
    · exact ⟨q₁, q₂, hq₁, hq₂, hq₁_le, hq₂_le, hq₁q₂, h12⟩
    · exact ⟨q₂, q₁, hq₂, hq₁, hq₂_le, hq₁_le, hq₂q₁, h21⟩
  obtain ⟨z, hz, hsub1, hsub2⟩ := generalized_projection_comparison M ha₁ ha₂
  have h1z : StarProjection.IsCentralStarProjection (1 - z) :=
    ⟨hz.isStarProjection.one_sub, fun a ↦ by rw [sub_mul, mul_sub, one_mul, mul_one, hz.mul_comm]⟩
  have ha_split : a₁ * w * a₂ = (z * a₁) * w * (z * a₂) + ((1 - z) * a₁) * w * ((1 - z) * a₂) := by
    have h1 : (z * a₁) * w * (z * a₂) = z * (a₁ * w * a₂) := by
      calc (z * a₁) * w * (z * a₂) = z * (a₁ * w * z) * a₂ := by simp only [mul_assoc]
        _ = z * (z * (a₁ * w)) * a₂ := by rw [hz.mul_comm (a₁ * w)]
        _ = z * (a₁ * w * a₂) := by simp only [← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
    have h2 : ((1 - z) * a₁) * w * ((1 - z) * a₂) = (1 - z) * (a₁ * w * a₂) := by
      calc ((1 - z) * a₁) * w * ((1 - z) * a₂) = (1 - z) * (a₁ * w * (1 - z)) * a₂ := by
            simp only [mul_assoc]
        _ = (1 - z) * ((1 - z) * (a₁ * w)) * a₂ := by rw [h1z.mul_comm (a₁ * w)]
        _ = (1 - z) * (a₁ * w * a₂) := by
            simp only [← mul_assoc, h1z.isStarProjection.isIdempotentElem.eq]
    rw [h1, h2, ← add_mul, add_sub_cancel, one_mul]
  by_cases hza₁ : z * a₁ ≠ 0
  · obtain ⟨b₂, hb₂, hb₂_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub1
    have hza₁_proj := hz.isStarProjection_mul ha₁
    have hza₂_proj := hz.isStarProjection_mul ha₂
    let v := heq.normalizedWitness
    have hv_src : star v * v = z * a₁ := heq.star_normalizedWitness_mul_self hza₁_proj hb₂
    have hv_rng : v * star v = b₂ := heq.normalizedWitness_mul_star_self hza₁_proj hb₂
    have hza₁_le : StarProjection.ProjLe (z * a₁) a₁ := by
      rw [StarProjection.projLe_iff, mul_assoc, ha₁.isIdempotentElem.eq]
    have hza₂_le : StarProjection.ProjLe (z * a₂) a₂ := by
      rw [StarProjection.projLe_iff, mul_assoc, ha₂.isIdempotentElem.eq]
    have hza₁₂ : (z * a₁) * b₂ = 0 := by
      calc (z * a₁) * b₂ = (z * a₁) * ((z * a₂) * b₂) := by
            rw [hb₂_le.mul_eq_right hb₂ hza₂_proj]
        _ = z * ((a₁ * z) * a₂) * b₂ := by simp only [mul_assoc]
        _ = z * ((z * a₁) * a₂) * b₂ := by rw [hz.mul_comm a₁]
        _ = z * (z * (a₁ * a₂)) * b₂ := by rw [mul_assoc z a₁ a₂]
        _ = 0 := by rw [ha₁₂, mul_zero, mul_zero, zero_mul]
    refine ⟨v, heq.isPartialIsometry_normalizedWitness hza₁_proj hb₂,
      fun hv0 ↦ hza₁ (by rw [← hv_src, hv0, mul_zero]),
      hv_src ▸ hza₁_le.trans ha₁_le, hv_rng ▸ hb₂_le.trans (hza₂_le.trans ha₂_le), ?_⟩
    rw [hv_src, hv_rng, hza₁₂]
  · push Not at hza₁
    have h1za₂ : (1 - z) * a₂ ≠ 0 := fun h0 ↦ ha_ne <| by
      rw [ha_split, hza₁, zero_mul, zero_mul, zero_add, h0, mul_zero]
    obtain ⟨b₁, hb₁, hb₁_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub2
    have h1za₁_proj := h1z.isStarProjection_mul ha₁
    have h1za₂_proj := h1z.isStarProjection_mul ha₂
    let v := heq.normalizedWitness
    have hv_src : star v * v = (1 - z) * a₂ := heq.star_normalizedWitness_mul_self h1za₂_proj hb₁
    have hv_rng : v * star v = b₁ := heq.normalizedWitness_mul_star_self h1za₂_proj hb₁
    have h1za₁_le : StarProjection.ProjLe ((1 - z) * a₁) a₁ := by
      rw [StarProjection.projLe_iff, mul_assoc, ha₁.isIdempotentElem.eq]
    have h1za₂_le : StarProjection.ProjLe ((1 - z) * a₂) a₂ := by
      rw [StarProjection.projLe_iff, mul_assoc, ha₂.isIdempotentElem.eq]
    have ha₂₁ : a₂ * a₁ = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection ha₁ ha₂ ha₁₂
    have h1za₂₁ : ((1 - z) * a₂) * b₁ = 0 := by
      calc ((1 - z) * a₂) * b₁ = ((1 - z) * a₂) * (((1 - z) * a₁) * b₁) := by
            rw [hb₁_le.mul_eq_right hb₁ h1za₁_proj]
        _ = (1 - z) * ((a₂ * (1 - z)) * a₁) * b₁ := by simp only [mul_assoc]
        _ = (1 - z) * (((1 - z) * a₂) * a₁) * b₁ := by rw [h1z.mul_comm a₂]
        _ = (1 - z) * ((1 - z) * (a₂ * a₁)) * b₁ := by rw [mul_assoc (1 - z) a₂ a₁]
        _ = 0 := by rw [ha₂₁, mul_zero, mul_zero, zero_mul]
    refine ⟨v, heq.isPartialIsometry_normalizedWitness h1za₂_proj hb₁,
      fun hv0 ↦ h1za₂ (by rw [← hv_src, hv0, mul_zero]),
      hv_src ▸ h1za₂_le.trans ha₂_le, hv_rng ▸ hb₁_le.trans (h1za₁_le.trans ha₁_le), ?_⟩
    rw [hv_src, hv_rng, h1za₂₁]

/-- **General Type II projection halving:** in any concrete von Neumann algebra `M` with no
nonzero abelian projections, every $*$-projection `p : M` splits as `p = q₁ + q₂` with
`q₁ * q₂ = 0` and `q₁ ~_M q₂`. -/
theorem exists_orth_equiv_add_eq_of_no_abelian {M : VonNeumannAlgebra H}
    (hno : ∀ p : M, StarProjection.IsAbelianProjection p → p = 0)
    {p : M} (hp : IsStarProjection p) :
    ∃ q₁ q₂ : M, IsStarProjection q₁ ∧ IsStarProjection q₂ ∧
      q₁ * q₂ = 0 ∧ q₁ + q₂ = p ∧ StarProjection.MurrayVonNeumannEquiv q₁ q₂ := by
  classical
  let P : Set (Set M) := {S | (∀ v ∈ S, IsStarPartialIsometry v ∧
      StarProjection.ProjLe (star v * v) p ∧ StarProjection.ProjLe (v * star v) p ∧
      (star v * v) * (v * star v) = 0) ∧
    S.Pairwise fun v w ↦
      (star v * v + v * star v) * (star w * w + w * star w) = 0}
  obtain ⟨S, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v hvT,
      fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hv) hw hne) (fun h ↦ (hc hT₁).2 hv (h hw) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hSP := hSmax.prop
  have hS_orth : S.Pairwise fun v w ↦
      (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0 := fun v hv w hw hvw ↦ by
    have h0 := hSP.2 hv hw hvw
    have hv1 := (hSP.1 v hv).1.isStarProjection_star_mul_self
    have hv2 := (hSP.1 v hv).1.isStarProjection_mul_star_self
    have hw1 := (hSP.1 w hw).1.isStarProjection_star_mul_self
    have hw2 := (hSP.1 w hw).1.isStarProjection_mul_star_self
    have h1 : (star v * v) * (star w * w + w * star w) = 0 := by
      calc (star v * v) * (star w * w + w * star w)
          = (star v * v) * ((star v * v + v * star v) * (star w * w + w * star w)) := by
            conv_rhs =>
              rw [add_mul, mul_add, ← mul_assoc (star v * v) (star v * v),
                ← mul_assoc (star v * v) (v * star v), hv1.isIdempotentElem.eq,
                (hSP.1 v hv).2.2.2, zero_mul, add_zero]
        _ = 0 := by rw [h0, mul_zero]
    have h2 : (v * star v) * (star w * w + w * star w) = 0 := by
      calc (v * star v) * (star w * w + w * star w)
          = (v * star v) * ((star v * v + v * star v) * (star w * w + w * star w)) := by
            conv_rhs =>
              rw [add_mul, mul_add, ← mul_assoc (v * star v) (star v * v),
                ← mul_assoc (v * star v) (v * star v), hv2.isIdempotentElem.eq,
                (StarProjection.mul_eq_zero_iff_of_isStarProjection hv1 hv2).mp (hSP.1 v hv).2.2.2,
                zero_mul, zero_add]
        _ = 0 := by rw [h0, mul_zero]
    have h1' : (star v * v) * (star w * w) = 0 := by
      have hsub := congrArg (· * (star w * w)) h1
      rw [zero_mul, mul_assoc, add_mul, hw1.isIdempotentElem.eq,
        (StarProjection.mul_eq_zero_iff_of_isStarProjection hw1 hw2).mp (hSP.1 w hw).2.2.2,
        add_zero] at hsub
      exact hsub
    have h2' : (v * star v) * (w * star w) = 0 := by
      have hsub := congrArg (· * (w * star w)) h2
      rw [zero_mul, mul_assoc, add_mul, hw2.isIdempotentElem.eq, (hSP.1 w hw).2.2.2,
        zero_add] at hsub
      exact hsub
    exact ⟨h1', h2'⟩
  obtain ⟨W, _, _, _, _, _, _, hsrc, hrng⟩ :=
    exists_sotSumPartialIsometry (fun v hv ↦ (hSP.1 v hv).1) hS_orth
  let q₁ := star W * W
  let q₂ := W * star W
  have hq₁ : IsStarProjection q₁ := by
    change IsStarProjection (star W * W)
    rw [hsrc]; exact isStarProjection_projSupFamily _
  have hq₂ : IsStarProjection q₂ := by
    change IsStarProjection (W * star W)
    rw [hrng]; exact isStarProjection_projSupFamily _
  have hq₁q₂ : q₁ * q₂ = 0 := by
    change (star W * W) * (W * star W) = 0
    rw [hsrc]
    refine projSupFamily_mul_eq_zero (fun v ↦
        (hSP.1 v.val v.property).1.isStarProjection_star_mul_self)
      hq₂ (fun v ↦ ?_)
    rw [hrng]
    refine (StarProjection.mul_eq_zero_iff_of_isStarProjection (isStarProjection_projSupFamily _)
      (hSP.1 v.val v.property).1.isStarProjection_star_mul_self).mp ?_
    refine projSupFamily_mul_eq_zero (fun w ↦
        (hSP.1 w.val w.property).1.isStarProjection_mul_star_self)
      (hSP.1 v.val v.property).1.isStarProjection_star_mul_self fun w ↦ ?_
    by_cases hwv : w = v
    · subst hwv
      exact (StarProjection.mul_eq_zero_iff_of_isStarProjection
        (hSP.1 w.val w.property).1.isStarProjection_star_mul_self
        (hSP.1 w.val w.property).1.isStarProjection_mul_star_self).mp (hSP.1 w.val w.property).2.2.2
    · have h0 := hSP.2 w.property v.property (Subtype.coe_ne_coe.mpr hwv)
      have hw1 := (hSP.1 w.val w.property).1.isStarProjection_star_mul_self
      have hw2 := (hSP.1 w.val w.property).1.isStarProjection_mul_star_self
      have hv1 := (hSP.1 v.val v.property).1.isStarProjection_star_mul_self
      have hv2 := (hSP.1 v.val v.property).1.isStarProjection_mul_star_self
      have h1 : (w.val * star w.val) * (star v.val * v.val + v.val * star v.val) = 0 := by
        calc (w.val * star w.val) * (star v.val * v.val + v.val * star v.val)
            = (w.val * star w.val) * ((star w.val * w.val + w.val * star w.val) *
                (star v.val * v.val + v.val * star v.val)) := by
              conv_rhs =>
                rw [add_mul, mul_add, ← mul_assoc (w.val * star w.val) (star w.val * w.val),
                  ← mul_assoc (w.val * star w.val) (w.val * star w.val), hw2.isIdempotentElem.eq,
                  (StarProjection.mul_eq_zero_iff_of_isStarProjection hw1 hw2).mp
                    (hSP.1 w.val w.property).2.2.2, zero_mul, zero_add]
          _ = 0 := by rw [h0, mul_zero]
      have h2 := congrArg (· * (star v.val * v.val)) h1
      rwa [zero_mul, mul_assoc, add_mul, hv1.isIdempotentElem.eq,
        (StarProjection.mul_eq_zero_iff_of_isStarProjection hv1 hv2).mp
          (hSP.1 v.val v.property).2.2.2, add_zero] at h2
  have hq₁_le : StarProjection.ProjLe q₁ p := by
    change StarProjection.ProjLe (star W * W) p
    rw [hsrc]
    exact projSupFamily_projLe (fun v : S ↦
        (hSP.1 v.val v.property).1.isStarProjection_star_mul_self) hp
      (fun v ↦ (hSP.1 v.val v.property).2.1)
  have hq₂_le : StarProjection.ProjLe q₂ p := by
    change StarProjection.ProjLe (W * star W) p
    rw [hrng]
    exact projSupFamily_projLe (fun v : S ↦
        (hSP.1 v.val v.property).1.isStarProjection_mul_star_self) hp
      (fun v ↦ (hSP.1 v.val v.property).2.2.1)
  have hq₁₂_proj : IsStarProjection (q₁ + q₂) := hq₁.add hq₂ hq₁q₂
  have hq₁₂_le : StarProjection.ProjLe (q₁ + q₂) p := by
    rw [StarProjection.projLe_iff, add_mul, hq₁_le.mul_eq, hq₂_le.mul_eq]
  have hsum_eq : q₁ + q₂ = p := by
    by_contra hne
    let r := p - (q₁ + q₂)
    have hr0 : r ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    have hr := hq₁₂_le.isStarProjection_sub hq₁₂_proj hp
    have hnot_ab : ¬ StarProjection.IsAbelianProjection r := fun hab ↦ hr0 (hno r hab)
    obtain ⟨v, hv_pi, hv0, hv_src, hv_rng, hv_orth⟩ :=
      exists_orth_partialIsometry_of_not_isAbelian hr hnot_ab
    have hr_le_p : StarProjection.ProjLe r p := by
      rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hq₁₂_le.mul_eq]
    have hv_orth_S : ∀ w ∈ S,
        (star v * v + v * star v) * (star w * w + w * star w) = 0 ∧
        (star w * w + w * star w) * (star v * v + v * star v) = 0 := fun w hw ↦ by
      have hle1 : StarProjection.ProjLe (star w * w) q₁ := by
        change StarProjection.ProjLe (star w * w) (star W * W)
        rw [hsrc]
        exact projLe_projSupFamily (fun x : S ↦ star x.val * x.val)
          (fun x ↦ (hSP.1 x.val x.property).1.isStarProjection_star_mul_self) ⟨w, hw⟩
      have hle2 : StarProjection.ProjLe (w * star w) q₂ := by
        change StarProjection.ProjLe (w * star w) (W * star W)
        rw [hrng]
        exact projLe_projSupFamily (fun x : S ↦ x.val * star x.val)
          (fun x ↦ (hSP.1 x.val x.property).1.isStarProjection_mul_star_self) ⟨w, hw⟩
      have hw_le : StarProjection.ProjLe (star w * w + w * star w) (q₁ + q₂) := by
        rw [StarProjection.projLe_iff, add_mul, mul_add, mul_add, hle1.mul_eq, hle2.mul_eq]
        have h1 : (star w * w) * q₂ = 0 := by
          rw [← hle1.mul_eq, mul_assoc, hq₁q₂, mul_zero]
        have h2 : (w * star w) * q₁ = 0 := by
          rw [← hle2.mul_eq, mul_assoc,
            (StarProjection.mul_eq_zero_iff_of_isStarProjection hq₁ hq₂).mp hq₁q₂, mul_zero]
        rw [h1, h2, add_zero, zero_add]
      have hrv_le : StarProjection.ProjLe (star v * v + v * star v) r := by
        rw [StarProjection.projLe_iff, add_mul, hv_src.mul_eq, hv_rng.mul_eq]
      have hrq0 : r * (q₁ + q₂) = 0 := by
        rw [sub_mul, (hq₁₂_le.commute hq₁₂_proj hp).eq.symm, hq₁₂_le.mul_eq,
          hq₁₂_proj.isIdempotentElem.eq, sub_self]
      have hvw0 : (star v * v + v * star v) * (star w * w + w * star w) = 0 := by
        have hw_sa : IsSelfAdjoint (star w * w + w * star w) :=
          (hSP.1 w hw).1.isStarProjection_star_mul_self.isSelfAdjoint.add
            (hSP.1 w hw).1.isStarProjection_mul_star_self.isSelfAdjoint
        have hw_right : (q₁ + q₂) * (star w * w + w * star w) = star w * w + w * star w := by
          have h := congrArg star hw_le.mul_eq
          rwa [star_mul, hw_sa.star_eq, hq₁₂_proj.isSelfAdjoint.star_eq] at h
        calc (star v * v + v * star v) * (star w * w + w * star w)
            = ((star v * v + v * star v) * r) * ((q₁ + q₂) * (star w * w + w * star w)) := by
              rw [hrv_le.mul_eq, hw_right]
          _ = (star v * v + v * star v) * (r * (q₁ + q₂)) * (star w * w + w * star w) := by
              simp only [mul_assoc]
          _ = 0 := by rw [hrq0, mul_zero, zero_mul]
      have hwv0 : (star w * w + w * star w) * (star v * v + v * star v) = 0 := by
        have h := congrArg star hvw0
        rw [star_mul, star_zero,
          (hv_pi.isStarProjection_star_mul_self.isSelfAdjoint.add
            hv_pi.isStarProjection_mul_star_self.isSelfAdjoint).star_eq,
          ((hSP.1 w hw).1.isStarProjection_star_mul_self.isSelfAdjoint.add
            (hSP.1 w hw).1.isStarProjection_mul_star_self.isSelfAdjoint).star_eq] at h
        exact h
      exact ⟨hvw0, hwv0⟩
    have hv_not : v ∉ S := fun hmem ↦ by
      have h0 := (hv_orth_S v hmem).1
      have hsq : (star v * v + v * star v) * (star v * v + v * star v) =
          star v * v + v * star v := by
        have hv1 := hv_pi.isStarProjection_star_mul_self
        have hv2 := hv_pi.isStarProjection_mul_star_self
        rw [add_mul, mul_add, mul_add, hv1.isIdempotentElem.eq, hv2.isIdempotentElem.eq, hv_orth,
          (StarProjection.mul_eq_zero_iff_of_isStarProjection hv1 hv2).mp hv_orth,
          add_zero, zero_add]
      rw [hsq] at h0
      have hsrc0 : star v * v = 0 := le_antisymm
        (by rw [← h0]; exact le_add_of_nonneg_right (mul_star_self_nonneg v))
        (star_mul_self_nonneg v)
      exact hv0 (star_mul_self_eq_zero.mp hsrc0)
    have hins : insert v S ∈ P := ⟨by
      rintro w (rfl | hw)
      · exact ⟨hv_pi, hv_src.trans hr_le_p, hv_rng.trans hr_le_p, hv_orth⟩
      · exact hSP.1 w hw, by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact (hv_orth_S b hb).1
      · exact (hv_orth_S a ha).2
      · exact hSP.2 ha hb hab⟩
    exact hv_not (hSmax.mem_of_prop_insert hins)
  exact ⟨q₁, q₂, hq₁, hq₂, hq₁q₂, hsum_eq, ⟨W, rfl, rfl⟩⟩

end NoAbelianHalving

section DyadicTowerInTypeII1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private structure DyadicMatrixStep (M : VonNeumannAlgebra H) (k : ℕ) where
  E : Fin (2 ^ k) → Fin (2 ^ k) → M
  hstar : ∀ i j, star (E i j) = E j i
  hmul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0
  hsum : ∑ i, E i i = 1

private noncomputable def dyadicMatrixStepSucc {M : VonNeumannAlgebra H}
    (hM : M.IsTypeII1) {k : ℕ} (st : DyadicMatrixStep M k) :
    {st' : DyadicMatrixStep M (k + 1) //
      coarsenMatrixUnitsLe (Nat.le_succ k) st'.E = st.E} := by
  classical
  let z0 : Fin (2 ^ k) := ⟨0, by positivity⟩
  have he0 : IsStarProjection (st.E z0 z0) :=
    ⟨by change st.E z0 z0 * st.E z0 z0 = st.E z0 z0; simpa using st.hmul z0 z0 z0 z0,
      st.hstar z0 z0⟩
  let hex := exists_orth_equiv_add_eq_of_no_abelian
    (fun _ hp ↦ hM.eq_zero_of_isAbelianProjection hp) he0
  let q₀ := hex.choose
  let q₁ := hex.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec
  let hq₀ : IsStarProjection q₀ := hspec.1
  let hq₁ : IsStarProjection q₁ := hspec.2.1
  let hq₀₁ : q₀ * q₁ = 0 := hspec.2.2.1
  let hqsum : q₀ + q₁ = st.E z0 z0 := hspec.2.2.2.1
  let heq : StarProjection.MurrayVonNeumannEquiv q₀ q₁ := hspec.2.2.2.2
  let w := heq.normalizedWitness
  have hw_star : star w * w = q₀ := heq.star_normalizedWitness_mul_self hq₀ hq₁
  have hw_mul : w * star w = q₁ := heq.normalizedWitness_mul_star_self hq₀ hq₁
  let u : Fin 2 → Fin 2 → M := fun a b ↦
    if a = 0 then (if b = 0 then q₀ else star w) else (if b = 0 then w else q₁)
  have hu_star : ∀ a b : Fin 2, star (u a b) = u b a := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [u, hq₀.isSelfAdjoint.star_eq, hq₁.isSelfAdjoint.star_eq]
  have hu_mul : ∀ a b c d : Fin 2, u a b * u c d = if b = c then u a d else 0 := fun a b c d ↦ by
    have hq₁₀ : q₁ * q₀ = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hq₀ hq₁ hq₀₁
    have hwL : q₁ * w = w := heq.left_mul_normalizedWitness hq₁
    have hwR : w * q₀ = w := heq.normalizedWitness_mul_right hq₀
    have hswL : q₀ * star w = star w := by
      simpa [star_mul, hq₀.isSelfAdjoint.star_eq] using congrArg star hwR
    have hswR : star w * q₁ = star w := by
      simpa [star_mul, hq₁.isSelfAdjoint.star_eq] using congrArg star hwL
    have hq₀w : q₀ * w = 0 := by rw [← hwL, ← mul_assoc, hq₀₁, zero_mul]
    have hwq₁ : w * q₁ = 0 := by rw [← hwR, mul_assoc, hq₀₁, mul_zero]
    have hswq₀ : star w * q₀ = 0 := by rw [← hswR, mul_assoc, hq₁₀, mul_zero]
    have hq₁sw : q₁ * star w = 0 := by rw [← hswL, ← mul_assoc, hq₁₀, zero_mul]
    have hww : w * w = 0 := by
      calc w * w = (w * q₀) * (q₁ * w) := by rw [hwR, hwL]
        _ = w * (q₀ * q₁) * w := by simp only [mul_assoc]
        _ = 0 := by rw [hq₀₁, mul_zero, zero_mul]
    have hswsw : star w * star w = 0 := by
      calc star w * star w = (star w * q₁) * (q₀ * star w) := by rw [hswR, hswL]
        _ = star w * (q₁ * q₀) * star w := by simp only [mul_assoc]
        _ = 0 := by rw [hq₁₀, mul_zero, zero_mul]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [u, hq₀.isIdempotentElem.eq, hq₁.isIdempotentElem.eq, hq₀₁, hq₁₀, hw_star, hw_mul,
        hwL, hwR, hswL, hswR, hq₀w, hwq₁, hswq₀, hq₁sw, hww, hswsw]
  have hu_sum : u 0 0 + u 1 1 = st.E z0 z0 := by simpa [u] using hqsum
  have hu_absorb : ∀ a b : Fin 2, st.E z0 z0 * u a b = u a b ∧ u a b * st.E z0 z0 = u a b := by
    intro a b
    have hq₀_le : StarProjection.ProjLe q₀ (st.E z0 z0) := by
      rw [StarProjection.projLe_iff, ← hqsum, mul_add, hq₀.isIdempotentElem.eq, hq₀₁, add_zero]
    have hq₁_le : StarProjection.ProjLe q₁ (st.E z0 z0) := by
      rw [StarProjection.projLe_iff, ← hqsum, mul_add,
        StarProjection.mul_eq_zero_symm_of_isStarProjection hq₀ hq₁ hq₀₁,
        hq₁.isIdempotentElem.eq, zero_add]
    have hwL' : st.E z0 z0 * w = w := by
      calc st.E z0 z0 * w = st.E z0 z0 * (q₁ * w) := by rw [heq.left_mul_normalizedWitness hq₁]
        _ = (st.E z0 z0 * q₁) * w := (mul_assoc _ _ _).symm
        _ = q₁ * w := by rw [hq₁_le.mul_eq_right hq₁ he0]
        _ = w := heq.left_mul_normalizedWitness hq₁
    have hwR' : w * st.E z0 z0 = w := by
      calc w * st.E z0 z0 = (w * q₀) * st.E z0 z0 := by rw [heq.normalizedWitness_mul_right hq₀]
        _ = w * (q₀ * st.E z0 z0) := mul_assoc _ _ _
        _ = w * q₀ := by rw [hq₀_le.mul_eq]
        _ = w := heq.normalizedWitness_mul_right hq₀
    have hswL' : st.E z0 z0 * star w = star w := by
      simpa [star_mul, he0.isSelfAdjoint.star_eq] using congrArg star hwR'
    have hswR' : star w * st.E z0 z0 = star w := by
      simpa [star_mul, he0.isSelfAdjoint.star_eq] using congrArg star hwL'
    fin_cases a <;> fin_cases b
    · simpa [u] using ⟨hq₀_le.mul_eq_right hq₀ he0, hq₀_le.mul_eq⟩
    · simpa [u] using ⟨hswL', hswR'⟩
    · simpa [u] using ⟨hwL', hwR'⟩
    · simpa [u] using ⟨hq₁_le.mul_eq_right hq₁ he0, hq₁_le.mul_eq⟩
  let e : Fin (2 ^ k) × Fin (2 ^ 1) ≃ Fin (2 ^ (k + 1)) := dyadicEquiv k 1
  let E' : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → M := fun i' j' ↦
    let pi := e.symm i'
    let pj := e.symm j'
    st.E pi.1 z0 * u pi.2 pj.2 * st.E z0 pj.1
  have hE'_star : ∀ i' j', star (E' i' j') = E' j' i' := fun i' j' ↦ by
    dsimp only [E']
    rw [star_mul, star_mul, st.hstar, st.hstar, hu_star, mul_assoc]
  have hE'_mul : ∀ i' j' p' q', E' i' j' * E' p' q' = if j' = p' then E' i' q' else 0 := by
    intro i' j' p' q'
    dsimp only [E']
    let pi := e.symm i'; let pj := e.symm j'; let pp := e.symm p'; let pq := e.symm q'
    change (st.E pi.1 z0 * u pi.2 pj.2 * st.E z0 pj.1) *
        (st.E pp.1 z0 * u pp.2 pq.2 * st.E z0 pq.1) = _
    have hmid : st.E z0 pj.1 * st.E pp.1 z0 = if pj.1 = pp.1 then st.E z0 z0 else 0 := by
      rw [st.hmul z0 pj.1 pp.1 z0]
    have hcalc : (st.E pi.1 z0 * u pi.2 pj.2 * st.E z0 pj.1) *
        (st.E pp.1 z0 * u pp.2 pq.2 * st.E z0 pq.1) =
        st.E pi.1 z0 * (u pi.2 pj.2 * (st.E z0 pj.1 * st.E pp.1 z0)) *
          u pp.2 pq.2 * st.E z0 pq.1 := by
      simp only [mul_assoc]
    rw [hcalc, hmid]
    by_cases hj1 : pj.1 = pp.1
    · simp only [hj1, ↓reduceIte, (hu_absorb pi.2 pj.2).2]
      rw [mul_assoc (st.E pi.1 z0) (u pi.2 pj.2), hu_mul pi.2 pj.2 pp.2 pq.2]
      by_cases hj2 : pj.2 = pp.2
      · have hjp : j' = p' := e.symm.injective (Prod.ext hj1 hj2)
        simp [hjp, hj2, pi, pq]
      · have hjp : j' ≠ p' := fun h ↦ hj2 (congrArg Prod.snd (congrArg e.symm h))
        simp [hjp, hj2]
    · have hjp : j' ≠ p' := fun h ↦ hj1 (congrArg Prod.fst (congrArg e.symm h))
      simp [hjp, hj1]
  have hE'_sum : ∑ i' : Fin (2 ^ (k + 1)), E' i' i' = 1 := by
    rw [← Equiv.sum_comp e]
    simp only [E', Equiv.symm_apply_apply, Fintype.sum_prod_type]
    calc ∑ i : Fin (2 ^ k), ∑ a : Fin 2, st.E i z0 * u a a * st.E z0 i
        = ∑ i : Fin (2 ^ k), st.E i z0 * (u 0 0 + u 1 1) * st.E z0 i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two, mul_add, add_mul]
      _ = ∑ i : Fin (2 ^ k), st.E i z0 * st.E z0 z0 * st.E z0 i := by simp_rw [hu_sum]
      _ = ∑ i : Fin (2 ^ k), st.E i i := Finset.sum_congr rfl fun i _ ↦ by
          rw [st.hmul i z0 z0 z0]; simp [st.hmul i z0 z0 i]
      _ = 1 := st.hsum
  have hcoarsen : coarsenMatrixUnitsLe (Nat.le_succ k) E' = st.E := by
    funext i j
    change (∑ t : Fin (2 ^ (k + 1 - k)),
      E' (finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
          (dyadicEquiv k (k + 1 - k) (i, t)))
        (finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
          (dyadicEquiv k (k + 1 - k) (j, t)))) = st.E i j
    dsimp only [E']
    have hsub : k + 1 - k = 1 := Nat.add_sub_cancel_left k 1
    let e1 : Fin 2 ≃ Fin (2 ^ (k + 1 - k)) := finCongr (by simp [hsub])
    rw [← Equiv.sum_comp e1]
    have hterm : ∀ t : Fin 2,
        (st.E (e.symm (finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
          (dyadicEquiv k (k + 1 - k) (i, e1 t)))).1 z0 *
          u (e.symm (finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
            (dyadicEquiv k (k + 1 - k) (i, e1 t)))).2
            (e.symm (finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
              (dyadicEquiv k (k + 1 - k) (j, e1 t)))).2 *
          st.E z0 (e.symm (finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
            (dyadicEquiv k (k + 1 - k) (j, e1 t)))).1) =
          st.E i z0 * u t t * st.E z0 j := fun t ↦ by
      have hid (x : Fin (2 ^ k)) :
          e.symm (finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
            (dyadicEquiv k (k + 1 - k) (x, e1 t))) = (x, Fin.cast (pow_one 2).symm t) := by
        apply e.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [finCongr_apply, Fin.val_cast, dyadicEquiv_val, e, e1, hsub, pow_one]
      rw [hid i, hid j]
      rfl
    simp_rw [hterm, Fin.sum_univ_two, ← add_mul, ← mul_add, hu_sum, st.hmul i z0 z0 z0]
    simp [st.hmul i z0 z0 j]
  exact ⟨⟨E', hE'_star, hE'_mul, hE'_sum⟩, hcoarsen⟩

/-- Every concrete Type $\mathrm{II}_1$ von Neumann algebra `M` contains a compatible dyadic
matrix-unit tower `E k : Fin (2 ^ k) → Fin (2 ^ k) → M`. -/
theorem exists_dyadic_matrixUnits_of_isTypeII1 {M : VonNeumannAlgebra H} (hM : M.IsTypeII1) :
    ∃ E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M,
      (∀ k i j, star (E k i j) = E k j i) ∧
      (∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0) ∧
      (∀ k, ∑ i : Fin (2 ^ k), E k i i = 1) ∧
      (∀ k X, matrixUnitsMap (E (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E k) X) := by
  let st0 : DyadicMatrixStep M 0 :=
    { E := fun _ _ ↦ 1
      hstar := fun _ _ ↦ star_one M
      hmul := fun _ j p _ ↦ by
        have hjp : j = p := Fin.ext (by have := j.isLt; have := p.isLt; omega)
        simp [hjp]
      hsum := by simp }
  let seq : ∀ k : ℕ, DyadicMatrixStep M k :=
    Nat.rec st0 fun _ st ↦ (dyadicMatrixStepSucc hM st).val
  refine ⟨fun k ↦ (seq k).E, fun k ↦ (seq k).hstar, fun k ↦ (seq k).hmul, fun k ↦ (seq k).hsum,
    fun k X ↦ ?_⟩
  rw [matrixUnitsMap_matrixDoubling]
  have hcoarsen : coarsenMatrixUnitsLe (Nat.le_succ k) (seq (k + 1)).E = (seq k).E :=
    (dyadicMatrixStepSucc hM (seq k)).property
  rw [hcoarsen]

end DyadicTowerInTypeII1

end VonNeumannAlgebra
