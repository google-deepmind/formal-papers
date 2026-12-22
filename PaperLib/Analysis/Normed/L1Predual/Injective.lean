module

public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.L1Predual.FourBall

import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Order.Zorn

/-!
# Binary Intersection Property and 1-Injectivity of Duals of $L_1(\mu)$

This module proves that the dual of any real Banach space $L_1(\mu)$ has the binary intersection
property (via the Riesz--Kantorovich Dedekind completeness construction on the positive cone of
$L_1(\mu)$) and that every real Banach space with the binary intersection property is
1-injective across arbitrary domain universes `v` (via Zorn's lemma).

As a consequence, every real $L_1$-predual `X` admits norm-preserving extensions of bounded linear
operators into its bidual `X**`.

## Source correspondence

* — `PaperLib.Analysis.Normed.L1Predual`.
* —
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_hasDoubleDualOperatorExtension`.

## References

* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  Theorem 6.1, DOI: `10.1090/memo/0048`.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer (1974), Chapter 4, DOI: `10.1007/978-3-642-65762-7`.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Metric Set Filter
open scoped BigOperators ENNReal Finset Topology

universe u v w

namespace PaperLib.Analysis.Normed.L1Predual

section Definitions

/-- A pseudometric space `X` has the *almost 4-ball intersection property* if whenever four closed
balls of strictly positive radii intersect pairwise, expanding every radius by any `ε > 0` yields
a nonempty four-fold intersection. -/
@[expose] def HasAlmostFourBallIntersectionProperty (X : Type u) [PseudoMetricSpace X] : Prop :=
  ∀ (x : Fin 4 → X) (r : Fin 4 → ℝ),
    (∀ i : Fin 4, 0 < r i) →
    (∀ i j : Fin 4, i ≠ j → (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty) →
    ∀ ε : ℝ, 0 < ε → (⋂ i : Fin 4, closedBall (x i) (r i + ε)).Nonempty

/-- The exact 4-ball intersection property immediately implies the almost 4-ball intersection
property. -/
theorem hasFourBallIntersectionProperty_hasAlmostFourBallIntersectionProperty
    {X : Type u} [PseudoMetricSpace X] (hX : HasFourBallIntersectionProperty X) :
    HasAlmostFourBallIntersectionProperty X := by
  intro x r _ hpair ε hε
  obtain ⟨z, hz⟩ := hX x r hpair
  refine ⟨z, mem_iInter.mpr fun i ↦ ?_⟩
  have hzi : dist z (x i) ≤ r i := mem_closedBall.mp (mem_iInter.mp hz i)
  exact mem_closedBall.mpr (by linarith)

end Definitions

section BinaryIntersectionAndDualL1

/-- A metric space `W` has the *binary intersection property* at index universe `w` if every
nonempty family of closed balls indexed by `ι : Type w` whose centers satisfy the pairwise
triangle-radius inequality has nonempty total intersection. -/
private def HasBinaryIntersectionProperty (W : Type u) [PseudoMetricSpace W] : Prop :=
  ∀ (ι : Type w) [Nonempty ι] (x : ι → W) (r : ι → ℝ),
    (∀ i : ι, 0 ≤ r i) →
    (∀ i j : ι, dist (x i) (x j) ≤ r i + r j) →
    (⋂ i : ι, closedBall (x i) (r i)).Nonempty

private lemma l1_integral_eq_norm_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 1 μ) (hg : 0 ≤ g) : L1.integral g = ‖g‖ := by
  have hg_ae : 0 ≤ᵐ[μ] g := (Lp.coeFn_nonneg g).mpr hg
  have hpos : Lp.posPart g = g := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [Lp.coeFn_posPart g, hg_ae] with a ha hga
    rw [ha]
    exact max_eq_left hga
  have hneg : Lp.negPart g = 0 := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [Lp.coeFn_negPart_eq_max g, hg_ae, Lp.coeFn_zero ℝ 1 μ] with a ha hga h0
    rw [ha, h0, Pi.zero_apply]
    exact max_eq_right (neg_nonpos.mpr hga)
  rw [L1.integral_eq_norm_posPart_sub, hpos, hneg, norm_zero, sub_zero]

private lemma lp_posPart_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 1 μ) : 0 ≤ Lp.posPart f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_posPart f] with a ha
  rw [Pi.zero_apply, ha]
  exact le_max_right _ _

private lemma lp_negPart_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 1 μ) : 0 ≤ Lp.negPart f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_negPart_eq_max f] with a ha
  rw [Pi.zero_apply, ha]
  exact le_max_right _ _

private lemma lp_smul_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ} {f : Lp ℝ 1 μ} (hc : 0 ≤ c) (hf : 0 ≤ f) : 0 ≤ c • f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_smul c f, (Lp.coeFn_nonneg f).mpr hf] with a hsm hfa
  rw [Pi.zero_apply, hsm, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc (by simpa only [Pi.zero_apply] using hfa)

private lemma lp_posPart_sub_negPart {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 1 μ) : Lp.posPart f - Lp.negPart f = f := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [Lp.coeFn_sub (Lp.posPart f) (Lp.negPart f), Lp.coeFn_posPart f,
    Lp.coeFn_negPart_eq_max f] with a hsub hpos hneg
  rw [hsub, Pi.sub_apply, hpos, hneg]
  exact max_zero_sub_eq_self (f a)

private lemma lp_norm_eq_posPart_add_negPart {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 1 μ) : ‖f‖ = ‖Lp.posPart f‖ + ‖Lp.negPart f‖ := by
  have hsum : ‖Lp.posPart f + Lp.negPart f‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_add (Lp.posPart f) (Lp.negPart f), Lp.coeFn_posPart f,
      Lp.coeFn_negPart_eq_max f] with a hadd hpos hneg
    rw [hadd, Pi.add_apply, hpos, hneg, Real.norm_eq_abs, Real.norm_eq_abs]
    have habs : max (f a) 0 + max (-f a) 0 = |f a| := by
      rcases le_total (f a) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    rw [habs, abs_abs]
  rw [← hsum, ← l1_integral_eq_norm_of_nonneg (Lp.posPart f + Lp.negPart f)
    (add_nonneg (lp_posPart_nonneg f) (lp_negPart_nonneg f)), L1.integral_add,
    l1_integral_eq_norm_of_nonneg _ (lp_posPart_nonneg f),
    l1_integral_eq_norm_of_nonneg _ (lp_negPart_nonneg f)]

private lemma lp_one_riesz_decomp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ g₁ g₂ : Lp ℝ 1 μ} (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (heq : g₁ + g₂ = f₁ + f₂) :
    ∃ h₁₁ h₁₂ h₂₁ h₂₂ : Lp ℝ 1 μ,
      0 ≤ h₁₁ ∧ 0 ≤ h₁₂ ∧ 0 ≤ h₂₁ ∧ 0 ≤ h₂₂ ∧
      h₁₁ + h₁₂ = g₁ ∧ h₂₁ + h₂₂ = g₂ ∧ h₁₁ + h₂₁ = f₁ ∧ h₁₂ + h₂₂ = f₂ := by
  let h₁₂ : Lp ℝ 1 μ := Lp.posPart (g₁ - f₁)
  let h₁₁ : Lp ℝ 1 μ := g₁ - h₁₂
  let h₂₁ : Lp ℝ 1 μ := f₁ - h₁₁
  let h₂₂ : Lp ℝ 1 μ := g₂ - h₂₁
  have hh₁₂ : 0 ≤ h₁₂ := lp_posPart_nonneg _
  have h1 : h₁₁ + h₁₂ = g₁ := sub_add_cancel g₁ h₁₂
  have h2 : h₂₁ + h₂₂ = g₂ := add_sub_cancel h₂₁ g₂
  have h3 : h₁₁ + h₂₁ = f₁ := add_sub_cancel h₁₁ f₁
  have h4 : h₁₂ + h₂₂ = f₂ := by
    have : (h₁₁ + h₂₁) + (h₁₂ + h₂₂) = f₁ + f₂ := by
      calc (h₁₁ + h₂₁) + (h₁₂ + h₂₂)
        _ = (h₁₁ + h₁₂) + (h₂₁ + h₂₂) := by abel
        _ = g₁ + g₂ := by rw [h1, h2]
        _ = f₁ + f₂ := heq
    rw [h3] at this
    exact add_left_cancel this
  have hsum_ae : (g₁ : α → ℝ) + (g₂ : α → ℝ) =ᵐ[μ] (f₁ : α → ℝ) + (f₂ : α → ℝ) := by
    have hL := Lp.coeFn_add g₁ g₂
    have hR := Lp.coeFn_add f₁ f₂
    filter_upwards [hL, hR] with a haL haR
    have : ((g₁ + g₂ : Lp ℝ 1 μ) : α → ℝ) a = ((f₁ + f₂ : Lp ℝ 1 μ) : α → ℝ) a := by rw [heq]
    simpa only [Pi.add_apply] using (haL.symm.trans (this.trans haR))
  have hh₁₁ : 0 ≤ h₁₁ := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_sub g₁ h₁₂, Lp.coeFn_posPart (g₁ - f₁), Lp.coeFn_sub g₁ f₁,
      (Lp.coeFn_nonneg g₁).mpr hg₁, (Lp.coeFn_nonneg f₁).mpr hf₁] with a hs hp hgf hga hfa
    simp only [Pi.zero_apply] at hga hfa
    rw [Pi.zero_apply, hs, Pi.sub_apply, hp, hgf, Pi.sub_apply]
    rcases le_total (g₁ a) (f₁ a) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero]; exact hga
    · rw [max_eq_left (sub_nonneg.mpr h)]; linarith
  have hh₂₁ : 0 ≤ h₂₁ := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_sub f₁ h₁₁, Lp.coeFn_sub g₁ h₁₂, Lp.coeFn_posPart (g₁ - f₁),
      Lp.coeFn_sub g₁ f₁] with a hs1 hs2 hp hgf
    rw [Pi.zero_apply, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hp, hgf, Pi.sub_apply]
    rcases le_total (g₁ a) (f₁ a) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]; linarith
    · rw [max_eq_left (sub_nonneg.mpr h)]; linarith
  have hh₂₂ : 0 ≤ h₂₂ := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_sub g₂ h₂₁, Lp.coeFn_sub f₁ h₁₁, Lp.coeFn_sub g₁ h₁₂,
      Lp.coeFn_posPart (g₁ - f₁), Lp.coeFn_sub g₁ f₁, (Lp.coeFn_nonneg g₂).mpr hg₂,
      (Lp.coeFn_nonneg f₂).mpr hf₂, hsum_ae] with a hs0 hs1 hs2 hp hgf hg2a hf2a heqa
    simp only [Pi.zero_apply] at hg2a hf2a
    rw [Pi.zero_apply, hs0, Pi.sub_apply, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hp, hgf,
      Pi.sub_apply]
    simp only [Pi.add_apply] at heqa
    rcases le_total (g₁ a) (f₁ a) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]; linarith
    · rw [max_eq_left (sub_nonneg.mpr h)]; linarith
  exact ⟨h₁₁, h₁₂, h₂₁, h₂₂, hh₁₁, hh₁₂, hh₂₁, hh₂₂, h1, h2, h3, h4⟩

private lemma lp_one_riesz_decomp_fin {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ (n : ℕ) {f₁ f₂ : Lp ℝ 1 μ} {g : Fin n → Lp ℝ 1 μ},
      0 ≤ f₁ → 0 ≤ f₂ → (∀ k, 0 ≤ g k) → ∑ k, g k = f₁ + f₂ →
      ∃ g₁ g₂ : Fin n → Lp ℝ 1 μ,
        (∀ k, 0 ≤ g₁ k) ∧ (∀ k, 0 ≤ g₂ k) ∧
        (∀ k, g₁ k + g₂ k = g k) ∧
        ∑ k, g₁ k = f₁ ∧ ∑ k, g₂ k = f₂
  | 0, f₁, f₂, g, hf₁, hf₂, _, heq => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
      have h10 : f₁ = 0 := le_antisymm (by
        have h := add_le_add_right hf₂ f₁
        rw [add_zero, ← heq] at h
        exact h) hf₁
      have h20 : f₂ = 0 := by rw [h10, zero_add] at heq; exact heq.symm
      exact ⟨Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
        by simp [h10], by simp [h20]⟩
  | n + 1, f₁, f₂, g, hf₁, hf₂, hg, heq => by
      rw [Fin.sum_univ_succ] at heq
      have htail_nn : 0 ≤ ∑ k : Fin n, g k.succ := Finset.sum_nonneg fun k _ ↦ hg k.succ
      obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂, hh₁₁, hh₁₂, hh₂₁, hh₂₂, h1, h2, h3, h4⟩ :=
        lp_one_riesz_decomp_two hf₁ hf₂ (hg 0) htail_nn heq
      obtain ⟨t₁, t₂, ht₁, ht₂, htsum, htf₁, htf₂⟩ :=
        lp_one_riesz_decomp_fin n hh₂₁ hh₂₂ (fun k ↦ hg k.succ) h2.symm
      refine ⟨Fin.cons h₁₁ t₁, Fin.cons h₁₂ t₂, ?_, ?_, ?_, ?_, ?_⟩
      · intro k; refine Fin.cases hh₁₁ ht₁ k
      · intro k; refine Fin.cases hh₁₂ ht₂ k
      · intro k; refine Fin.cases h1 htsum k
      · rw [Fin.sum_univ_succ]; simp [htf₁, h3]
      · rw [Fin.sum_univ_succ]; simp [htf₂, h4]

private lemma strongDual_Lp_one_hasBinaryIntersectionProperty
    {α : Type u} [MeasurableSpace α] (μ : Measure α) :
    HasBinaryIntersectionProperty.{u, w} (StrongDual ℝ (Lp ℝ 1 μ)) := by
  intro ι hne x r hr hdist
  let L := Lp ℝ 1 μ
  let one : StrongDual ℝ L := L1.integralCLM (α := α) (E := ℝ) (μ := μ)
  have hone_nn : ∀ f : L, 0 ≤ f → one f = ‖f‖ := fun f hf ↦ by
    change L1.integralCLM f = ‖f‖
    rw [← L1.integral_eq]
    exact l1_integral_eq_norm_of_nonneg f hf
  let lo (i : ι) : StrongDual ℝ L := x i - r i • one
  let hi (i : ι) : StrongDual ℝ L := x i + r i • one
  have hlo_le_hi : ∀ (i j : ι) (f : L), 0 ≤ f → lo i f ≤ hi j f := by
    intro i j f hf
    have h1 : (x i - x j) f ≤ ‖x i - x j‖ * ‖f‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (x i - x j).le_opNorm f)
    have h2 : ‖x i - x j‖ ≤ r i + r j := by simpa only [dist_eq_norm] using hdist i j
    have h3 : (x i - x j) f ≤ (r i + r j) * one f := by
      rw [hone_nn f hf]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg f))
    simp only [lo, hi, FunLike.coe_sub, FunLike.coe_add,
      FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at h3 ⊢
    linarith
  let decompSet (f : L) : Set ℝ :=
    { t : ℝ | ∃ (n : ℕ) (idx : Fin n → ι) (g : Fin n → L),
        (∀ k, 0 ≤ g k) ∧ ∑ k, g k = f ∧ t = ∑ k, lo (idx k) (g k) }
  have hdecomp_ne : ∀ f : L, 0 ≤ f → (decompSet f).Nonempty := by
    intro f hf
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨lo i₀ f, 1, fun _ ↦ i₀, fun _ ↦ f, fun _ ↦ hf, by simp, by simp⟩
  have hdecomp_bdd : ∀ (j : ι) (f : L), ∀ t ∈ decompSet f, t ≤ hi j f := by
    rintro j f t ⟨n, idx, g, hgnn, hgs, rfl⟩
    calc ∑ k, lo (idx k) (g k)
      _ ≤ ∑ k, hi j (g k) := Finset.sum_le_sum fun k _ ↦ hlo_le_hi (idx k) j (g k) (hgnn k)
      _ = hi j (∑ k, g k) := (map_sum (hi j) g Finset.univ).symm
      _ = hi j f := by rw [hgs]
  let Φ₀ (f : L) : ℝ := sSup (decompSet f)
  have hlo_le_Φ₀ : ∀ (i : ι) (f : L), 0 ≤ f → lo i f ≤ Φ₀ f := by
    intro i f hf
    let j₀ : ι := Classical.arbitrary ι
    refine le_csSup ⟨hi j₀ f, hdecomp_bdd j₀ f⟩ ?_
    exact ⟨1, fun _ ↦ i, fun _ ↦ f, fun _ ↦ hf, by simp, by simp⟩
  have hΦ₀_le_hi : ∀ (j : ι) (f : L), 0 ≤ f → Φ₀ f ≤ hi j f := by
    intro j f hf
    exact csSup_le (hdecomp_ne f hf) (hdecomp_bdd j f)
  have hΦ₀_add : ∀ {f₁ f₂ : L}, 0 ≤ f₁ → 0 ≤ f₂ → Φ₀ (f₁ + f₂) = Φ₀ f₁ + Φ₀ f₂ := by
    intro f₁ f₂ hf₁ hf₂
    let j₀ : ι := Classical.arbitrary ι
    refine le_antisymm ?_ ?_
    · refine csSup_le (hdecomp_ne (f₁ + f₂) (add_nonneg hf₁ hf₂)) ?_
      rintro t ⟨n, idx, g, hgnn, hgs, rfl⟩
      obtain ⟨g₁, g₂, hg₁, hg₂, hsum, hf₁s, hf₂s⟩ :=
        lp_one_riesz_decomp_fin n hf₁ hf₂ hgnn hgs
      have h1 : ∑ k, lo (idx k) (g₁ k) ≤ Φ₀ f₁ :=
        le_csSup ⟨hi j₀ f₁, hdecomp_bdd j₀ f₁⟩ ⟨n, idx, g₁, hg₁, hf₁s, rfl⟩
      have h2 : ∑ k, lo (idx k) (g₂ k) ≤ Φ₀ f₂ :=
        le_csSup ⟨hi j₀ f₂, hdecomp_bdd j₀ f₂⟩ ⟨n, idx, g₂, hg₂, hf₂s, rfl⟩
      have hsplit : ∑ k, lo (idx k) (g k) =
          ∑ k, lo (idx k) (g₁ k) + ∑ k, lo (idx k) (g₂ k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hsum k, map_add]
      linarith
    · have hle : ∀ t₁ ∈ decompSet f₁, ∀ t₂ ∈ decompSet f₂, t₁ + t₂ ≤ Φ₀ (f₁ + f₂) := by
        rintro t₁ ⟨n₁, idx₁, g₁, hg₁, hs₁, rfl⟩ t₂ ⟨n₂, idx₂, g₂, hg₂, hs₂, rfl⟩
        refine le_csSup ⟨hi j₀ (f₁ + f₂), hdecomp_bdd j₀ (f₁ + f₂)⟩ ?_
        refine ⟨n₁ + n₂, Fin.addCases idx₁ idx₂, Fin.addCases g₁ g₂, ?_, ?_, ?_⟩
        · intro k
          refine Fin.addCases (fun a ↦ by simpa using hg₁ a) (fun b ↦ by simpa using hg₂ b) k
        · rw [Fin.sum_univ_add]
          simp [hs₁, hs₂]
        · rw [Fin.sum_univ_add]
          simp
      have h1 : ∀ t₁ ∈ decompSet f₁, t₁ ≤ Φ₀ (f₁ + f₂) - Φ₀ f₂ := by
        intro t₁ ht₁
        have h2 : Φ₀ f₂ ≤ Φ₀ (f₁ + f₂) - t₁ :=
          csSup_le (hdecomp_ne f₂ hf₂) fun t₂ ht₂ ↦ by linarith [hle t₁ ht₁ t₂ ht₂]
        linarith
      have h3 : Φ₀ f₁ ≤ Φ₀ (f₁ + f₂) - Φ₀ f₂ := csSup_le (hdecomp_ne f₁ hf₁) h1
      linarith
  have hΦ₀_zero : Φ₀ 0 = 0 := by
    let i₀ : ι := Classical.arbitrary ι
    have h1 := hlo_le_Φ₀ i₀ 0 le_rfl
    have h2 := hΦ₀_le_hi i₀ 0 le_rfl
    simp only [map_zero] at h1 h2
    linarith
  have hΦ₀_smul : ∀ {c : ℝ} {f : L}, 0 ≤ c → 0 ≤ f → Φ₀ (c • f) = c * Φ₀ f := by
    intro c f hc hf
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp [hΦ₀_zero]
    let j₀ : ι := Classical.arbitrary ι
    refine le_antisymm ?_ ?_
    · refine csSup_le (hdecomp_ne (c • f) (lp_smul_nonneg hc hf)) ?_
      rintro t ⟨n, idx, g, hgnn, hgs, rfl⟩
      have hmem : (∑ k, lo (idx k) (c⁻¹ • g k)) ∈ decompSet f := by
        refine ⟨n, idx, fun k ↦ c⁻¹ • g k,
          fun k ↦ lp_smul_nonneg (inv_nonneg.mpr hc) (hgnn k), ?_, rfl⟩
        rw [← Finset.smul_sum, hgs, inv_smul_smul₀ hcpos.ne']
      have hle := le_csSup ⟨hi j₀ f, hdecomp_bdd j₀ f⟩ hmem
      have hmul : ∑ k, lo (idx k) (g k) = c * ∑ k, lo (idx k) (c⁻¹ • g k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
      rw [hmul]
      exact mul_le_mul_of_nonneg_left hle hc
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le (hdecomp_ne f hf) ?_
      rintro t ⟨n, idx, g, hgnn, hgs, rfl⟩
      have hmem : (∑ k, lo (idx k) (c • g k)) ∈ decompSet (c • f) := by
        refine ⟨n, idx, fun k ↦ c • g k, fun k ↦ lp_smul_nonneg hc (hgnn k), ?_, rfl⟩
        rw [← Finset.smul_sum, hgs]
      have hle := le_csSup ⟨hi j₀ (c • f), hdecomp_bdd j₀ (c • f)⟩ hmem
      have hmul : ∑ k, lo (idx k) (c • g k) = c * ∑ k, lo (idx k) (g k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hmul] at hle
      exact (le_div_iff₀' hcpos).mpr hle
  let Φfun (f : L) : ℝ := Φ₀ (Lp.posPart f) - Φ₀ (Lp.negPart f)
  have hΦ_eq_sub : ∀ {a b : L}, 0 ≤ a → 0 ≤ b → Φfun (a - b) = Φ₀ a - Φ₀ b := by
    intro a b ha hb
    have hsplit : a + Lp.negPart (a - b) = b + Lp.posPart (a - b) := by
      have h := lp_posPart_sub_negPart (a - b)
      calc a + Lp.negPart (a - b)
        _ = (a - b) + b + Lp.negPart (a - b) := by abel
        _ = (Lp.posPart (a - b) - Lp.negPart (a - b)) + b + Lp.negPart (a - b) := by rw [h]
        _ = b + Lp.posPart (a - b) := by abel
    have h1 := hΦ₀_add ha (lp_negPart_nonneg (a - b))
    have h2 := hΦ₀_add hb (lp_posPart_nonneg (a - b))
    rw [hsplit] at h1
    dsimp only [Φfun]
    linarith
  have hΦ_nonneg : ∀ {f : L}, 0 ≤ f → Φfun f = Φ₀ f := by
    intro f hf
    simpa only [sub_zero, hΦ₀_zero] using hΦ_eq_sub hf le_rfl
  let Φlin : L →ₗ[ℝ] ℝ :=
    { toFun := Φfun
      map_add' := fun f₁ f₂ ↦ by
        have hf₁ := lp_posPart_sub_negPart f₁
        have hf₂ := lp_posPart_sub_negPart f₂
        have hsum : f₁ + f₂ =
            (Lp.posPart f₁ + Lp.posPart f₂) - (Lp.negPart f₁ + Lp.negPart f₂) := by
          conv_lhs => rw [← hf₁, ← hf₂]
          abel
        rw [hsum, hΦ_eq_sub (add_nonneg (lp_posPart_nonneg f₁) (lp_posPart_nonneg f₂))
          (add_nonneg (lp_negPart_nonneg f₁) (lp_negPart_nonneg f₂)),
          hΦ₀_add (lp_posPart_nonneg f₁) (lp_posPart_nonneg f₂),
          hΦ₀_add (lp_negPart_nonneg f₁) (lp_negPart_nonneg f₂)]
        dsimp only [Φfun]; ring
      map_smul' := fun c f ↦ by
        rcases le_total 0 c with hc | hc
        · have hcf : c • f = (c • Lp.posPart f) - (c • Lp.negPart f) := by
            rw [← smul_sub, lp_posPart_sub_negPart]
          rw [hcf, hΦ_eq_sub (lp_smul_nonneg hc (lp_posPart_nonneg f))
            (lp_smul_nonneg hc (lp_negPart_nonneg f)),
            hΦ₀_smul hc (lp_posPart_nonneg f), hΦ₀_smul hc (lp_negPart_nonneg f)]
          simp only [RingHom.id_apply, smul_eq_mul, Φfun]; ring
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          have hcf : c • f = ((-c) • Lp.negPart f) - ((-c) • Lp.posPart f) := by
            rw [← smul_sub, neg_smul, ← smul_neg, neg_sub, lp_posPart_sub_negPart]
          rw [hcf, hΦ_eq_sub (lp_smul_nonneg hnc (lp_negPart_nonneg f))
            (lp_smul_nonneg hnc (lp_posPart_nonneg f)),
            hΦ₀_smul hnc (lp_negPart_nonneg f), hΦ₀_smul hnc (lp_posPart_nonneg f)]
          simp only [RingHom.id_apply, smul_eq_mul, Φfun]; ring }
  have hΦ_diff_bound : ∀ (j : ι) (f : L), |Φlin f - x j f| ≤ r j * ‖f‖ := by
    intro j f
    have hnn : ∀ g : L, 0 ≤ g → |Φlin g - x j g| ≤ r j * ‖g‖ := by
      intro g hg
      have h1 : lo j g ≤ Φlin g := by
        change lo j g ≤ Φfun g
        rw [hΦ_nonneg hg]
        exact hlo_le_Φ₀ j g hg
      have h2 : Φlin g ≤ hi j g := by
        change Φfun g ≤ hi j g
        rw [hΦ_nonneg hg]
        exact hΦ₀_le_hi j g hg
      simp only [lo, hi, FunLike.coe_sub, FunLike.coe_add,
        FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hone_nn g hg] at h1 h2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hsplit : Φlin f - x j f =
        (Φlin (Lp.posPart f) - x j (Lp.posPart f)) -
        (Φlin (Lp.negPart f) - x j (Lp.negPart f)) := by
      have hf := lp_posPart_sub_negPart f
      conv_lhs => rw [← hf]
      rw [map_sub, map_sub]
      ring
    rw [hsplit, lp_norm_eq_posPart_add_negPart f, mul_add]
    exact (abs_sub _ _).trans (add_le_add (hnn _ (lp_posPart_nonneg f))
      (hnn _ (lp_negPart_nonneg f)))
  let j₀ : ι := Classical.arbitrary ι
  let Φ : StrongDual ℝ L := Φlin.mkContinuous (‖x j₀‖ + r j₀) fun f ↦ by
    have h1 := hΦ_diff_bound j₀ f
    have h2 : |x j₀ f| ≤ ‖x j₀‖ * ‖f‖ := by
      simpa only [Real.norm_eq_abs] using (x j₀).le_opNorm f
    have h3 : |Φlin f| ≤ |Φlin f - x j₀ f| + |x j₀ f| := by
      simpa only [sub_add_cancel] using abs_add_le (Φlin f - x j₀ f) (x j₀ f)
    rw [Real.norm_eq_abs]
    linarith
  refine ⟨Φ, mem_iInter.mpr fun j ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (hr j) fun f ↦ ?_
  have happly : (Φ - x j) f = Φlin f - x j f := by
    simp only [FunLike.coe_sub, Pi.sub_apply, Φ, LinearMap.mkContinuous_apply]
  rw [happly, Real.norm_eq_abs]
  exact hΦ_diff_bound j f

private structure PartialExt {Z : Type v} {W : Type u}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : Y →ₗᵢ[ℝ] Z) (T : Y →L[ℝ] W) where
  M : Submodule ℝ Z
  S : M →L[ℝ] W
  hM : LinearMap.range ι.toLinearMap ≤ M
  hext : ∀ y : Y, S ⟨ι y, hM ⟨y, rfl⟩⟩ = T y
  hnorm : ‖S‖ ≤ ‖T‖

private theorem exists_norm_eq_extension_of_hasBinaryIntersectionProperty
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hW : HasBinaryIntersectionProperty.{u, v} W)
    {Y Z : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ι : Y →ₗᵢ[ℝ] Z) (T : Y →L[ℝ] W) :
    ∃ T_hat : Z →L[ℝ] W, T_hat.comp ι.toContinuousLinearMap = T ∧ ‖T_hat‖ = ‖T‖ := by
  let P := PartialExt ι T
  let leP (a b : P) : Prop :=
    ∃ h : a.M ≤ b.M, ∀ x : a.M, b.S ⟨x.val, h x.property⟩ = a.S x
  have hrefl : ∀ a : P, leP a a := fun a ↦ ⟨le_rfl, fun _ ↦ rfl⟩
  have htrans : ∀ a b c : P, leP a b → leP b c → leP a c := by
    rintro a b c ⟨hab, h1⟩ ⟨hbc, h2⟩
    exact ⟨hab.trans hbc, fun x ↦ (h2 ⟨x.val, hab x.property⟩).trans (h1 x)⟩
  let _ : Preorder P :=
    { le := leP
      le_refl := hrefl
      le_trans := htrans }
  let baseM : Submodule ℝ Z := LinearMap.range ι.toLinearMap
  let eY : Y ≃ₗᵢ[ℝ] baseM := ι.equivRange
  let baseS : baseM →L[ℝ] W := T.comp eY.symm.toLinearIsometry.toContinuousLinearMap
  have hbase_norm : ‖baseS‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun w ↦ ?_
    change ‖T (eY.symm w)‖ ≤ ‖T‖ * ‖w‖
    simpa only [eY.symm.norm_map] using T.le_opNorm (eY.symm w)
  let p₀ : P :=
    { M := baseM
      S := baseS
      hM := le_rfl
      hext := fun y ↦ by
        change T (eY.symm (eY y)) = T y
        rw [eY.symm_apply_apply]
      hnorm := hbase_norm }
  have hchain : ∀ c : Set P, IsChain (· ≤ ·) c → c.Nonempty → ∃ ub : P, ∀ a ∈ c, a ≤ ub := by
    intro c hc hne
    have htot : ∀ {a b : P}, a ∈ c → b ∈ c → leP a b ∨ leP b a := by
      intro a b ha hb
      by_cases hab : a = b
      · subst hab; exact Or.inl (hrefl a)
      · exact hc ha hb hab
    let U : Submodule ℝ Z :=
      { carrier := ⋃ a ∈ c, (a.M : Set Z)
        add_mem' := by
          rintro x y hx hy
          rw [mem_iUnion₂] at hx hy ⊢
          rcases hx with ⟨a, ha, hxa⟩
          rcases hy with ⟨b, hb, hyb⟩
          rcases htot ha hb with ⟨hab, _⟩ | ⟨hba, _⟩
          · exact ⟨b, hb, b.M.add_mem (hab hxa) hyb⟩
          · exact ⟨a, ha, a.M.add_mem hxa (hba hyb)⟩
        zero_mem' := by
          rcases hne with ⟨a, ha⟩
          exact mem_iUnion₂.mpr ⟨a, ha, a.M.zero_mem⟩
        smul_mem' := by
          rintro r x hx
          rw [mem_iUnion₂] at hx ⊢
          rcases hx with ⟨a, ha, hxa⟩
          exact ⟨a, ha, a.M.smul_mem r hxa⟩ }
    have hagree : ∀ (a b : P), a ∈ c → b ∈ c → ∀ (z : Z) (ha : z ∈ a.M) (hb : z ∈ b.M),
        a.S ⟨z, ha⟩ = b.S ⟨z, hb⟩ := by
      intro a b ha hb z hza hzb
      rcases htot ha hb with ⟨hab, h1⟩ | ⟨hba, h2⟩
      · exact (h1 ⟨z, hza⟩).symm
      · exact h2 ⟨z, hzb⟩
    have hex : ∀ z : U, ∃ a ∈ c, ∃ hz : z.val ∈ a.M, True := fun z ↦ by
      obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp z.property
      exact ⟨a, ha, hza, trivial⟩
    choose pick hpick_mem hpick_in _ using hex
    let Sfun (z : U) : W := (pick z).S ⟨z.val, hpick_in z⟩
    have hSfun_eq : ∀ (a : P), a ∈ c → ∀ (z : U) (hza : z.val ∈ a.M),
        Sfun z = a.S ⟨z.val, hza⟩ := by
      intro a ha z hza
      exact hagree (pick z) a (hpick_mem z) ha z.val (hpick_in z) hza
    let Slin : U →ₗ[ℝ] W :=
      { toFun := Sfun
        map_add' := fun x y ↦ by
          rcases htot (hpick_mem x) (hpick_mem y) with ⟨hxy, _⟩ | ⟨hyx, _⟩
          · have hx : x.val ∈ (pick y).M := hxy (hpick_in x)
            have hxy' : (x + y).val ∈ (pick y).M := (pick y).M.add_mem hx (hpick_in y)
            rw [hSfun_eq (pick y) (hpick_mem y) (x + y) hxy',
              hSfun_eq (pick y) (hpick_mem y) x hx,
              hSfun_eq (pick y) (hpick_mem y) y (hpick_in y)]
            exact map_add (pick y).S ⟨x.val, hx⟩ ⟨y.val, hpick_in y⟩
          · have hy : y.val ∈ (pick x).M := hyx (hpick_in y)
            have hxy' : (x + y).val ∈ (pick x).M := (pick x).M.add_mem (hpick_in x) hy
            rw [hSfun_eq (pick x) (hpick_mem x) (x + y) hxy',
              hSfun_eq (pick x) (hpick_mem x) x (hpick_in x),
              hSfun_eq (pick x) (hpick_mem x) y hy]
            exact map_add (pick x).S ⟨x.val, hpick_in x⟩ ⟨y.val, hy⟩
        map_smul' := fun r x ↦ by
          have hrx : (r • x).val ∈ (pick x).M := (pick x).M.smul_mem r (hpick_in x)
          rw [hSfun_eq (pick x) (hpick_mem x) (r • x) hrx,
            hSfun_eq (pick x) (hpick_mem x) x (hpick_in x)]
          exact map_smul (pick x).S r ⟨x.val, hpick_in x⟩ }
    let Sclm : U →L[ℝ] W := Slin.mkContinuous ‖T‖ fun z ↦ by
      change ‖(pick z).S ⟨z.val, hpick_in z⟩‖ ≤ ‖T‖ * ‖z‖
      exact ((pick z).S.le_opNorm ⟨z.val, hpick_in z⟩).trans
        (mul_le_mul_of_nonneg_right (pick z).hnorm (norm_nonneg z))
    rcases hne with ⟨a₀, ha₀⟩
    have hM_le : LinearMap.range ι.toLinearMap ≤ U := fun z hz ↦
      mem_iUnion₂.mpr ⟨a₀, ha₀, a₀.hM hz⟩
    refine ⟨{ M := U
              S := Sclm
              hM := hM_le
              hext := fun y ↦ by
                change Sfun ⟨ι y, hM_le ⟨y, rfl⟩⟩ = T y
                rw [hSfun_eq a₀ ha₀ _ (a₀.hM ⟨y, rfl⟩)]
                exact a₀.hext y
              hnorm := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z ↦
                ((pick z).S.le_opNorm ⟨z.val, hpick_in z⟩).trans
                  (mul_le_mul_of_nonneg_right (pick z).hnorm (norm_nonneg z)) }, ?_⟩
    intro a ha
    refine ⟨fun z hz ↦ mem_iUnion₂.mpr ⟨a, ha, hz⟩, fun x ↦ ?_⟩
    exact hSfun_eq a ha ⟨x.val, mem_iUnion₂.mpr ⟨a, ha, x.property⟩⟩ x.property
  obtain ⟨m, -, hm_max⟩ := zorn_le_nonempty_Ici₀ p₀
    (fun c _ hc y hy ↦ hchain c hc ⟨y, hy⟩) p₀ le_rfl
  have hm_top : m.M = ⊤ := by
    by_contra hne
    have hnot : ∃ z₀ : Z, z₀ ∉ m.M := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun z _ ↦ hall z)
    obtain ⟨z₀, hz₀⟩ := hnot
    have hneM : Nonempty m.M := ⟨0⟩
    have hball_pair : ∀ u₁ u₂ : m.M,
        dist (m.S u₁) (m.S u₂) ≤ ‖T‖ * ‖z₀ - u₁.val‖ + ‖T‖ * ‖z₀ - u₂.val‖ := by
      intro u₁ u₂
      rw [dist_eq_norm, ← map_sub]
      calc ‖m.S (u₁ - u₂)‖
        _ ≤ ‖m.S‖ * ‖u₁ - u₂‖ := m.S.le_opNorm _
        _ ≤ ‖T‖ * ‖u₁.val - u₂.val‖ := mul_le_mul_of_nonneg_right m.hnorm (norm_nonneg _)
        _ ≤ ‖T‖ * (‖z₀ - u₁.val‖ + ‖z₀ - u₂.val‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg T)
          have htri : u₁.val - u₂.val = (z₀ - u₂.val) - (z₀ - u₁.val) := by abel
          rw [htri]
          exact (norm_sub_le _ _).trans (by linarith)
        _ = ‖T‖ * ‖z₀ - u₁.val‖ + ‖T‖ * ‖z₀ - u₂.val‖ := mul_add _ _ _
    obtain ⟨w, hw⟩ := hW m.M (fun u ↦ m.S u) (fun u ↦ ‖T‖ * ‖z₀ - u.val‖)
      (fun u ↦ mul_nonneg (norm_nonneg T) (norm_nonneg _)) hball_pair
    let M' : Submodule ℝ Z := m.M ⊔ Submodule.span ℝ {z₀}
    have hdecomp : ∀ x : M', ∃! p : m.M × ℝ, (p.1 : Z) + p.2 • z₀ = x.val := by
      intro x
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp x.property
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
      refine ⟨(⟨u, hu⟩, t), huv, ?_⟩
      rintro ⟨⟨u', hu'⟩, t'⟩ h'
      have hdiff : (t' - t) • z₀ = u - u' := by
        have : (u' - u) + (t' - t) • z₀ = 0 := by
          calc (u' - u) + (t' - t) • z₀
            _ = (u' + t' • z₀) - (u + t • z₀) := by module
            _ = x.val - x.val := by rw [h', huv]
            _ = 0 := sub_self _
        calc (t' - t) • z₀
          _ = -((u' - u)) := eq_neg_of_add_eq_zero_right this
          _ = u - u' := by abel
      have ht : t' = t := by
        by_contra hne_t
        have hne0 : t' - t ≠ 0 := sub_ne_zero.mpr hne_t
        have hz_mem : z₀ ∈ m.M := by
          have : (t' - t)⁻¹ • ((t' - t) • z₀) ∈ m.M := by
            rw [hdiff]
            exact m.M.smul_mem _ (m.M.sub_mem hu hu')
          rwa [inv_smul_smul₀ hne0] at this
        exact hz₀ hz_mem
      subst ht
      have hu_eq : u' = u := by
        have := sub_eq_zero.mp (by simpa using hdiff.symm)
        exact this.symm
      subst hu_eq
      rfl
    choose pair hpair_eq hpair_uniq using hdecomp
    let S'fun (x : M') : W := m.S (pair x).1 + (pair x).2 • w
    have hpair_mk : ∀ (u : m.M) (t : ℝ) (hx : u.val + t • z₀ ∈ M'),
        pair ⟨u.val + t • z₀, hx⟩ = (u, t) := fun u t hx ↦
      (hpair_uniq ⟨u.val + t • z₀, hx⟩ (u, t) rfl).symm
    let S'lin : M' →ₗ[ℝ] W :=
      { toFun := S'fun
        map_add' := fun x y ↦ by
          have hxy : ((pair x).1 + (pair y).1 : m.M).val +
              ((pair x).2 + (pair y).2) • z₀ = (x + y).val := by
            change ((pair x).1 : Z) + ((pair y).1 : Z) +
              ((pair x).2 + (pair y).2) • z₀ = x.val + y.val
            rw [add_smul, ← hpair_eq x, ← hpair_eq y]; abel
          have hp := (hpair_uniq (x + y)
            ((pair x).1 + (pair y).1, (pair x).2 + (pair y).2) hxy).symm
          dsimp only [S'fun]
          rw [hp, map_add, add_smul]
          abel
        map_smul' := fun r x ↦ by
          have hrx : (r • (pair x).1 : m.M).val + (r * (pair x).2) • z₀ = (r • x).val := by
            change r • ((pair x).1 : Z) + (r * (pair x).2) • z₀ = r • x.val
            rw [mul_smul, ← smul_add, hpair_eq x]
          have hp := (hpair_uniq (r • x) (r • (pair x).1, r * (pair x).2) hrx).symm
          simp only [S'fun, RingHom.id_apply, hp, map_smul, smul_add, mul_smul] }
    have hS'bound : ∀ x : M', ‖S'lin x‖ ≤ ‖T‖ * ‖x‖ := by
      intro x
      set u := (pair x).1
      set t := (pair x).2
      have hx : x.val = u.val + t • z₀ := (hpair_eq x).symm
      change ‖m.S u + t • w‖ ≤ ‖T‖ * ‖x.val‖
      rw [hx]
      by_cases ht : t = 0
      · rw [ht]
        simp only [zero_smul, add_zero]
        exact (m.S.le_opNorm u).trans (mul_le_mul_of_nonneg_right m.hnorm (norm_nonneg u))
      · let v : m.M := (-t⁻¹) • u
        have h1 : m.S u + t • w = t • (w - m.S v) := by
          dsimp only [v]
          rw [map_smul, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ ht, neg_smul,
            one_smul, sub_neg_eq_add, add_comm]
        have h2 : u.val + t • z₀ = t • (z₀ - v.val) := by
          change u.val + t • z₀ = t • (z₀ - (-t⁻¹) • u.val)
          rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ ht, neg_smul, one_smul,
            sub_neg_eq_add, add_comm]
        have hball : ‖w - m.S v‖ ≤ ‖T‖ * ‖z₀ - v.val‖ := by
          simpa only [mem_closedBall, dist_eq_norm] using mem_iInter.mp hw v
        rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs]
        calc |t| * ‖w - m.S v‖
          _ ≤ |t| * (‖T‖ * ‖z₀ - v.val‖) := mul_le_mul_of_nonneg_left hball (abs_nonneg t)
          _ = ‖T‖ * (|t| * ‖z₀ - v.val‖) := by ring
    let S' : M' →L[ℝ] W := S'lin.mkContinuous ‖T‖ hS'bound
    have hle_M : m.M ≤ M' := le_sup_left
    let m' : P :=
      { M := M'
        S := S'
        hM := m.hM.trans hle_M
        hext := fun y ↦ by
          have hp := hpair_mk ⟨ι y, m.hM ⟨y, rfl⟩⟩ 0 (by simpa using hle_M (m.hM ⟨y, rfl⟩))
          change S'fun ⟨ι y, _⟩ = T y
          dsimp only [S'fun]
          have h1 : (⟨ι y, (m.hM.trans hle_M) ⟨y, rfl⟩⟩ : M') =
              ⟨(⟨ι y, m.hM ⟨y, rfl⟩⟩ : m.M).val + (0 : ℝ) • z₀,
                by simpa using hle_M (m.hM ⟨y, rfl⟩)⟩ := by
            ext; simp
          rw [h1, hp]
          simp [m.hext y]
        hnorm := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) hS'bound }
    have hmm' : m ≤ m' := by
      refine ⟨hle_M, fun u ↦ ?_⟩
      change S'fun ⟨u.val, hle_M u.property⟩ = m.S u
      dsimp only [S'fun]
      have h1 : (⟨u.val, hle_M u.property⟩ : M') =
          ⟨u.val + (0 : ℝ) • z₀, by simpa using hle_M u.property⟩ := by ext; simp
      rw [h1, hpair_mk u 0 _]
      simp
    obtain ⟨hback, _⟩ := hm_max hmm'
    exact hz₀ (hback (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton z₀))))
  let toM : Z →L[ℝ] m.M :=
    (ContinuousLinearMap.id ℝ Z).codRestrict m.M (fun z ↦ by rw [hm_top]; exact Submodule.mem_top)
  let T_hat : Z →L[ℝ] W := m.S.comp toM
  refine ⟨T_hat, ?_, ?_⟩
  · ext y
    exact m.hext y
  · refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z ↦ ?_
      exact (m.S.le_opNorm (toM z)).trans (mul_le_mul_of_nonneg_right m.hnorm (norm_nonneg z))
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T_hat) fun y ↦ ?_
      have heq : T_hat (ι y) = T y := m.hext y
      rw [← heq]
      simpa only [ι.norm_map] using T_hat.le_opNorm (ι y)

/-- Every real $L_1$-predual `X` admits norm-preserving extensions of bounded linear operators
into its bidual `StrongDual ℝ (StrongDual ℝ X)` across arbitrary domain universes `v`. -/
theorem isL1Predual_hasDoubleDualOperatorExtension {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : IsL1Predual X) :
    HasDoubleDualOperatorExtension.{u, v} X := by
  rcases hX with ⟨α, mα, μ, ⟨e⟩⟩
  let _ : MeasurableSpace α := mα
  let pre : StrongDual ℝ (Lp ℝ 1 μ) ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    { toFun := fun φ ↦ φ.comp e.toLinearIsometry.toContinuousLinearMap
      invFun := fun ψ ↦ ψ.comp e.symm.toLinearIsometry.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext f; simp
      map_smul' := fun _ _ ↦ by ext f; simp
      left_inv := fun φ ↦ by ext g; simp
      right_inv := fun ψ ↦ by ext f; simp
      norm_map' := fun φ ↦ by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f ↦ ?_
          change ‖φ (e f)‖ ≤ ‖φ‖ * ‖f‖
          simpa only [e.norm_map] using φ.le_opNorm (e f)
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
          change ‖φ g‖ ≤ ‖φ.comp e.toLinearIsometry.toContinuousLinearMap‖ * ‖g‖
          have hg := (φ.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm g)
          change ‖φ (e (e.symm g))‖ ≤
            ‖φ.comp e.toLinearIsometry.toContinuousLinearMap‖ * ‖e.symm g‖ at hg
          simpa only [e.apply_symm_apply, e.symm.norm_map] using hg }
  have hbip : HasBinaryIntersectionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) := by
    intro ι hne x r hr hdist
    obtain ⟨z, hz⟩ := strongDual_Lp_one_hasBinaryIntersectionProperty μ ι
      (fun i ↦ pre.symm (x i)) r hr fun i j ↦ by
        simpa only [pre.symm.isometry.dist_eq] using hdist i j
    refine ⟨pre z, mem_iInter.mpr fun i ↦ ?_⟩
    have hzi : dist z (pre.symm (x i)) ≤ r i := mem_closedBall.mp (mem_iInter.mp hz i)
    rw [mem_closedBall, ← pre.apply_symm_apply (x i), pre.isometry.dist_eq]
    exact hzi
  intro Y Z _ _ _ _ _ _ ι T
  exact exists_norm_eq_extension_of_hasBinaryIntersectionProperty hbip ι T

end BinaryIntersectionAndDualL1

end PaperLib.Analysis.Normed.L1Predual
