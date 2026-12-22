/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.KoszulComplex
public import PaperLib.Analysis.Spectral.TaylorSpectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Taylor's Projection Property and Koszul Block Operations

Permutation invariance, Koszul block shear and zero-extension identities, and J. L. Taylor's
projection property for the Taylor joint spectrum of commuting bounded operator tuples on complex
inner product and Hilbert spaces, proved under standard Lean axioms.

## Main results

* `PaperLib.ContinuousLinearMap.taylorSpectrum_comp_equiv`: coordinate-permutation invariance of
  `σ(T)`.
* `PaperLib.ContinuousLinearMap.koszulDiff_exact_snoc_add_sum_mul`: block shear invariance
  `B ↦ B + ∑ j, Q j * A j`.
* `PaperLib.ContinuousLinearMap.koszulDiff_exact_snoc_zero_iff`: exactness of `δ_{(A, 0)}` iff
  `δ_A`.
* `PaperLib.ContinuousLinearMap.taylorSpectrum_proj_snoc`: **Taylor's Projection Property**
  `Fin.init '' taylorSpectrum (Fin.snoc T S) = taylorSpectrum T`.
* `PaperLib.ContinuousLinearMap.spectrum_eq_last_proj_taylorSpectrum`: last-coordinate projection
  recovers `spectrum ℂ S`.

## References

* J. L. Taylor, *A joint spectrum for several commuting operators*, J. Funct. Anal. **6** (1970),
  172–191. DOI: `10.1016/0022-1236(70)90055-8`.
* F.-H. Vasilescu, *Analytic Functional Calculus and Spectral Decompositions*, D. Reidel,
  Dordrecht, 1982. ISBN: `978-90-277-1376-6`.
* V. Müller, *Spectral Theory of Linear Operators and Spectral Systems in Banach Algebras*,
  2nd ed., Birkhäuser, Basel, 2007. ISBN: `978-3-7643-8264-3`.
* Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira, *Sum of self-commutators of commuting
  operators*, arXiv:2609.19287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology ContinuousLinearMap
open scoped InnerProductSpace Real

namespace PaperLib.ContinuousLinearMap

section PermHelpers

private noncomputable def piLpCLM {ι κ : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : κ → PiLp 2 (fun _ : ι ↦ H) →L[ℂ] H) :
    PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : κ ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi f

private lemma exact_iff_of_clm_equiv {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {D₁ D₂ : E →L[ℂ] E} (Φ Ψ : E →L[ℂ] E)
    (hΦΨ : ∀ x, Φ (Ψ x) = x) (hΨΦ : ∀ x, Ψ (Φ x) = x)
    (hcomm : ∀ x, Φ (D₁ x) = D₂ (Φ x)) : Exact D₁ D₁ ↔ Exact D₂ D₂ := by
  have hcomm' : ∀ y, Ψ (D₂ y) = D₁ (Ψ y) := fun y ↦ by
    calc Ψ (D₂ y) = Ψ (D₂ (Φ (Ψ y))) := by rw [hΦΨ]
      _ = Ψ (Φ (D₁ (Ψ y))) := by rw [← hcomm]
      _ = D₁ (Ψ y) := hΨΦ _
  refine ⟨fun h1 y ↦ ⟨fun hy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩,
    fun h2 x ↦ ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := (h1 _).mp (by rw [← hcomm', hy, map_zero])
    exact ⟨Φ x, by rw [← hcomm, hx, hΦΨ]⟩
  · subst hz; rw [← hΦΨ (D₂ (D₂ z)), hcomm', hcomm', (h1 (D₁ (Ψ z))).mpr ⟨Ψ z, rfl⟩, map_zero]
  · obtain ⟨y, hy⟩ := (h2 _).mp (by rw [← hcomm, hx, map_zero])
    exact ⟨Ψ y, by rw [← hcomm', hy, hΨΦ]⟩
  · subst hz; rw [← hΨΦ (D₁ (D₁ z)), hcomm, hcomm, (h2 (D₂ (Φ z))).mpr ⟨Φ z, rfl⟩, map_zero]

private def invCount {d : ℕ} (e : Fin d ≃ Fin d) (U : Finset (Fin d)) : ℕ :=
  ((U ×ˢ U).filter (fun p ↦ p.1 < p.2 ∧ e p.2 < e p.1)).card

private def permSign {d : ℕ} (e : Fin d ≃ Fin d) (U : Finset (Fin d)) : ℝ :=
  (-1 : ℝ) ^ invCount e U

private lemma permSign_mul_self {d : ℕ} (e : Fin d ≃ Fin d) (U : Finset (Fin d)) :
    (permSign e U : ℂ) * (permSign e U : ℂ) = 1 := by
  exact_mod_cast (show permSign e U * permSign e U = 1 by rw [permSign, ← mul_pow]; norm_num)

private lemma invCount_insert {d : ℕ} (e : Fin d ≃ Fin d) {S : Finset (Fin d)} {k : Fin d}
    (hk : k ∉ S) :
    invCount e (insert k S) = invCount e S +
      (S.filter (fun a ↦ a < k ∧ e k < e a)).card +
      (S.filter (fun b ↦ k < b ∧ e b < e k)).card := by
  let P := fun p : Fin d × Fin d ↦ p.1 < p.2 ∧ e p.2 < e p.1
  let A := (S ×ˢ S).filter P
  let B := (S.filter (fun a ↦ a < k ∧ e k < e a)).image (fun a ↦ (a, k))
  let C := (S.filter (fun b ↦ k < b ∧ e b < e k)).image (fun b ↦ (k, b))
  have hU : ((insert k S) ×ˢ (insert k S)).filter P = A ∪ (B ∪ C) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, A, B, C, P]
    constructor
    · rintro ⟨⟨rfl | haS, rfl | hbS⟩, hlt, hel⟩
      · exact absurd hlt (lt_irrefl _)
      · exact Or.inr (Or.inr ⟨b, ⟨hbS, hlt, hel⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨a, ⟨haS, hlt, hel⟩, rfl⟩)
      · exact Or.inl ⟨⟨haS, hbS⟩, hlt, hel⟩
    · rintro (⟨⟨haS, hbS⟩, hlt, hel⟩ | ⟨a', ⟨ha', hlt, hel⟩, heq⟩ | ⟨b', ⟨hb', hlt, hel⟩, heq⟩)
      · exact ⟨⟨Or.inr haS, Or.inr hbS⟩, hlt, hel⟩
      · cases heq; exact ⟨⟨Or.inr ha', Or.inl rfl⟩, hlt, hel⟩
      · cases heq; exact ⟨⟨Or.inl rfl, Or.inr hb'⟩, hlt, hel⟩
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun ⟨_, _⟩ hB hC ↦ by
    simp only [Finset.mem_image, Finset.mem_filter, B, C] at hB hC
    rcases hB with ⟨a', ⟨ha', _⟩, h1⟩; rcases hC with ⟨b', _, h2⟩
    exact hk ((Prod.mk.inj (h1.trans h2.symm)).1 ▸ ha')
  have hABC : Disjoint A (B ∪ C) := Finset.disjoint_left.mpr fun ⟨_, _⟩ hA hBC' ↦ by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image,
      A, B, C] at hA hBC'
    rcases hBC' with ⟨a', _, h1⟩ | ⟨b', _, h2⟩
    · exact hk ((Prod.mk.inj h1).2 ▸ hA.1.2)
    · exact hk ((Prod.mk.inj h2).1 ▸ hA.1.1)
  change (((insert k S) ×ˢ (insert k S)).filter P).card = A.card + _ + _
  rw [hU, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hBC,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, add_assoc]

private lemma permSign_mul_koszulSign {d : ℕ} (e : Fin d ≃ Fin d) {U : Finset (Fin d)} {k : Fin d}
    (hk : k ∈ U) :
    permSign e U * koszulSign k (U.erase k) =
      koszulSign (e k) ((U.erase k).map e.toEmbedding) * permSign e (U.erase k) := by
  let S := U.erase k
  have hkS : k ∉ S := Finset.notMem_erase k U
  let c₀ := (S.filter (fun a ↦ a < k ∧ e a < e k)).card
  let c₁ := (S.filter (fun a ↦ a < k ∧ e k < e a)).card
  let c₂ := (S.filter (fun b ↦ k < b ∧ e b < e k)).card
  have ha₁ : (S.filter (· < k)).card = c₀ + c₁ := by
    have hdisj : Disjoint (S.filter (fun a ↦ a < k ∧ e a < e k))
        (S.filter (fun a ↦ a < k ∧ e k < e a)) := Finset.disjoint_left.mpr fun a h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨haS, hak⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨ha, h, _⟩ ↦ ⟨ha, h⟩) fun ⟨ha, h, _⟩ ↦ ⟨ha, h⟩⟩
    have hne : e a ≠ e k := fun heq ↦ hkS ((e.injective heq) ▸ haS)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨haS, hak, hlt⟩
    · exact Or.inr ⟨haS, hak, hgt⟩
  have ha₂ : ((S.map e.toEmbedding).filter (· < e k)).card = c₀ + c₂ := by
    rw [Finset.filter_map, Finset.card_map]
    have hdisj : Disjoint (S.filter (fun a ↦ a < k ∧ e a < e k))
        (S.filter (fun b ↦ k < b ∧ e b < e k)) := Finset.disjoint_left.mpr fun a h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨haS, heak⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨ha, _, h⟩ ↦ ⟨ha, h⟩) fun ⟨ha, _, h⟩ ↦ ⟨ha, h⟩⟩
    have hne : a ≠ k := fun heq ↦ hkS (heq ▸ haS)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨haS, hlt, heak⟩
    · exact Or.inr ⟨haS, hgt, heak⟩
  have hinv : invCount e U = invCount e S + c₁ + c₂ :=
    (Finset.insert_erase hk).symm ▸ invCount_insert e hkS
  rw [permSign, permSign, koszulSign_def, koszulSign_def, ← pow_add, ← pow_add]
  change (-1 : ℝ) ^ (invCount e U + (S.filter (· < k)).card) =
    (-1 : ℝ) ^ (((S.map e.toEmbedding).filter (· < e k)).card + invCount e S)
  rw [show invCount e U + (S.filter (· < k)).card =
      ((S.map e.toEmbedding).filter (· < e k)).card + invCount e S + 2 * c₁ by
    rw [hinv, ha₁, ha₂]; omega, pow_add, pow_mul]
  norm_num

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def koszulPermCLM {d : ℕ} (e : Fin d ≃ Fin d) :
    KoszulSpace d H →L[ℂ] KoszulSpace d H :=
  piLpCLM fun V ↦ (permSign e (V.map e.symm.toEmbedding) : ℂ) •
    PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) (V.map e.symm.toEmbedding)

private noncomputable def koszulPermInvCLM {d : ℕ} (e : Fin d ≃ Fin d) :
    KoszulSpace d H →L[ℂ] KoszulSpace d H :=
  piLpCLM fun U ↦ (permSign e U : ℂ) •
    PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) (U.map e.toEmbedding)

private lemma koszulPermCLM_comp_inv {d : ℕ} (e : Fin d ≃ Fin d) (ψ : KoszulSpace d H) :
    koszulPermCLM e (koszulPermInvCLM e ψ) = ψ := by
  ext V
  have hmap : (V.map e.symm.toEmbedding).map e.toEmbedding = V := by ext x; simp
  change (permSign e (V.map e.symm.toEmbedding) : ℂ) •
    ((permSign e (V.map e.symm.toEmbedding) : ℂ) • ψ.ofLp _) = ψ.ofLp V
  rw [hmap, smul_smul, permSign_mul_self, one_smul]

private lemma koszulPermInvCLM_comp {d : ℕ} (e : Fin d ≃ Fin d) (ψ : KoszulSpace d H) :
    koszulPermInvCLM e (koszulPermCLM e ψ) = ψ := by
  ext U
  have hmap : (U.map e.toEmbedding).map e.symm.toEmbedding = U := by ext x; simp
  change (permSign e U : ℂ) • ((permSign e _ : ℂ) • ψ.ofLp _) = ψ.ofLp U
  rw [hmap, smul_smul, permSign_mul_self, one_smul]

private lemma koszulPermCLM_intertwine {d : ℕ} (e : Fin d ≃ Fin d) (A : Fin d → H →L[ℂ] H)
    (ψ : KoszulSpace d H) :
    koszulPermCLM e (koszulDiff (A ∘ e) ψ) = koszulDiff A (koszulPermCLM e ψ) := by
  ext V
  let U := V.map e.symm.toEmbedding
  have hVU : V = U.map e.toEmbedding := by ext x; simp [U]
  change (permSign e U : ℂ) • koszulDiff (A ∘ e) ψ U = koszulDiff A (koszulPermCLM e ψ) V
  rw [koszulDiff_apply, koszulDiff_apply, Finset.smul_sum]
  conv_rhs => rw [hVU, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have herase_map : ((U.map e.toEmbedding).erase (e k)).map e.symm.toEmbedding = U.erase k := by
    ext x; simp only [Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, ⟨hyne, ⟨z, hzU, rfl⟩⟩, rfl⟩
      rw [e.symm_apply_apply]; exact ⟨fun hzk ↦ hyne (congr_arg e hzk), hzU⟩
    · rintro ⟨hxk, hxU⟩
      exact ⟨e x, ⟨fun h ↦ hxk (e.injective h), ⟨x, hxU, rfl⟩⟩, e.symm_apply_apply x⟩
  have herase : (U.map e.toEmbedding).erase (e k) = (U.erase k).map e.toEmbedding := by
    rw [← herase_map]; ext x; simp
  have hsign : (permSign e U : ℂ) * (koszulSign k (U.erase k) : ℂ) =
      (koszulSign (e k) ((U.erase k).map e.toEmbedding) : ℂ) * (permSign e (U.erase k) : ℂ) := by
    exact_mod_cast permSign_mul_koszulSign e hk
  change (permSign e U : ℂ) • ((koszulSign k (U.erase k) : ℂ) • A (e k) (ψ.ofLp (U.erase k))) =
    (koszulSign (e k) ((U.map e.toEmbedding).erase (e k)) : ℂ) •
      A (e k) ((permSign e _ : ℂ) • ψ.ofLp _)
  simp only [Equiv.coe_toEmbedding]
  rw [herase_map, herase, map_smul, smul_smul, smul_smul, hsign]

end PermHelpers

/-- Permutation invariance of the Taylor joint spectrum under coordinate reindexing. -/
theorem taylorSpectrum_comp_equiv {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Fin d → H →L[ℂ] H) (e : Fin d ≃ Fin d) :
    taylorSpectrum (T ∘ e) = (fun μ : Fin d → ℂ ↦ μ ∘ e) '' taylorSpectrum T := by
  ext ν
  simp only [mem_taylorSpectrum_iff, Set.mem_image]
  have hEq : Exact (koszulDiff (fun j ↦ (T ∘ e) j - ν j • 1))
        (koszulDiff (fun j ↦ (T ∘ e) j - ν j • 1)) ↔
      Exact (koszulDiff (fun i ↦ T i - (ν ∘ e.symm) i • 1))
        (koszulDiff (fun i ↦ T i - (ν ∘ e.symm) i • 1)) := by
    rw [show (fun j : Fin d ↦ (T ∘ e) j - ν j • (1 : H →L[ℂ] H)) =
        (fun i : Fin d ↦ T i - (ν ∘ e.symm) i • (1 : H →L[ℂ] H)) ∘ e by
      ext j x; simp [Function.comp_apply]]
    exact exact_iff_of_clm_equiv (koszulPermCLM e) (koszulPermInvCLM e)
      (koszulPermCLM_comp_inv e) (koszulPermInvCLM_comp e) (koszulPermCLM_intertwine e _)
  refine ⟨fun hν ↦ ⟨ν ∘ e.symm, fun hex ↦ hν (hEq.mpr hex), by ext j; simp⟩,
    fun ⟨μ, hμ, hEqμ⟩ hex ↦ ?_⟩
  subst hEqμ
  rw [show (μ ∘ e) ∘ e.symm = μ by ext i; simp] at hEq
  exact hμ (hEq.mp hex)

/-! ### Block Decomposition for `Fin.snoc` -/

section BlockHelpers

private def liftFinset {d : ℕ} (U : Finset (Fin d)) : Finset (Fin (d + 1)) :=
  U.map ⟨Fin.castSucc, Fin.castSucc_injective d⟩

private def dropFinset {d : ℕ} (V : Finset (Fin (d + 1))) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d ↦ Fin.castSucc j ∈ V

private lemma last_notMem_liftFinset {d : ℕ} (U : Finset (Fin d)) : Fin.last d ∉ liftFinset U := by
  simp only [liftFinset, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  exact fun j _ ↦ Fin.castSucc_ne_last j

private lemma koszulSign_castSucc_liftFinset {d : ℕ} (j : Fin d) (U : Finset (Fin d)) :
    koszulSign (Fin.castSucc j) (liftFinset U) = koszulSign j U := by
  rw [koszulSign_def, koszulSign_def, liftFinset, Finset.filter_map, Finset.card_map]; rfl

private lemma koszulSign_castSucc_insert_last {d : ℕ} (j : Fin d) (U : Finset (Fin d)) :
    koszulSign (Fin.castSucc j) (insert (Fin.last d) (liftFinset U)) = koszulSign j U := by
  have hfilt : (insert (Fin.last d) (liftFinset U)).filter (· < Fin.castSucc j) =
      (liftFinset U).filter (· < Fin.castSucc j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left (by rintro rfl; exact not_lt_of_ge (Fin.le_last _) hlt),
      hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩
  rw [koszulSign_def, hfilt, ← koszulSign_def, koszulSign_castSucc_liftFinset]

private lemma koszulSign_last_liftFinset {d : ℕ} (U : Finset (Fin d)) :
    koszulSign (Fin.last d) (liftFinset U) = (-1 : ℝ) ^ U.card := by
  have hfilt : (liftFinset U).filter (· < Fin.last d) = liftFinset U := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx; rw [liftFinset, Finset.mem_map] at hx
    rcases hx with ⟨j, _, rfl⟩; exact Fin.castSucc_lt_last j
  rw [koszulSign_def, hfilt, liftFinset, Finset.card_map]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def koszulSnocProj0 {d : ℕ} : KoszulSpace (d + 1) H →L[ℂ] KoszulSpace d H :=
  piLpCLM fun U ↦ PiLp.proj 2 (fun _ : Finset (Fin (d + 1)) ↦ H) (liftFinset U)

private noncomputable def koszulSnocProj1 {d : ℕ} : KoszulSpace (d + 1) H →L[ℂ] KoszulSpace d H :=
  piLpCLM fun U ↦ PiLp.proj 2 (fun _ : Finset (Fin (d + 1)) ↦ H)
    (insert (Fin.last d) (liftFinset U))

private noncomputable def koszulSnocInl {d : ℕ} : KoszulSpace d H →L[ℂ] KoszulSpace (d + 1) H :=
  piLpCLM fun V ↦ if Fin.last d ∉ V then
    PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) (dropFinset V) else 0

private noncomputable def koszulSnocInr {d : ℕ} : KoszulSpace d H →L[ℂ] KoszulSpace (d + 1) H :=
  piLpCLM fun V ↦ if Fin.last d ∈ V then
    PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) (dropFinset V) else 0

private noncomputable def koszulParity {d : ℕ} : KoszulSpace d H →L[ℂ] KoszulSpace d H :=
  piLpCLM fun U ↦ ((-1 : ℂ) ^ U.card) • PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) U

private noncomputable def koszulDiag {d : ℕ} (B : H →L[ℂ] H) :
    KoszulSpace d H →L[ℂ] KoszulSpace d H :=
  piLpCLM fun U ↦ B ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) U

@[simp] private lemma koszulSnocProj0_apply {d : ℕ} (ψ : KoszulSpace (d + 1) H)
    (U : Finset (Fin d)) : (koszulSnocProj0 ψ).ofLp U = ψ.ofLp (liftFinset U) := rfl

@[simp] private lemma koszulSnocProj1_apply {d : ℕ} (ψ : KoszulSpace (d + 1) H)
    (U : Finset (Fin d)) :
    (koszulSnocProj1 ψ).ofLp U = ψ.ofLp (insert (Fin.last d) (liftFinset U)) := rfl

@[simp] private lemma koszulSnocInl_apply {d : ℕ} (φ : KoszulSpace d H)
    (V : Finset (Fin (d + 1))) :
    (koszulSnocInl φ).ofLp V = if Fin.last d ∉ V then φ.ofLp (dropFinset V) else 0 := by
  simp only [koszulSnocInl, piLpCLM, coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, pi_apply]; split_ifs <;> rfl

@[simp] private lemma koszulSnocInr_apply {d : ℕ} (φ : KoszulSpace d H)
    (V : Finset (Fin (d + 1))) :
    (koszulSnocInr φ).ofLp V = if Fin.last d ∈ V then φ.ofLp (dropFinset V) else 0 := by
  simp only [koszulSnocInr, piLpCLM, coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, pi_apply]; split_ifs <;> rfl

@[simp] private lemma koszulParity_apply {d : ℕ} (φ : KoszulSpace d H) (U : Finset (Fin d)) :
    (koszulParity φ).ofLp U = ((-1 : ℂ) ^ U.card) • φ.ofLp U := rfl

@[simp] private lemma koszulDiag_apply {d : ℕ} (B : H →L[ℂ] H) (φ : KoszulSpace d H)
    (U : Finset (Fin d)) : (koszulDiag B φ).ofLp U = B (φ.ofLp U) := rfl

@[simp] private lemma koszulSnocProj0_inl {d : ℕ} (φ : KoszulSpace d H) :
    koszulSnocProj0 (koszulSnocInl φ) = φ := by
  ext U; simp only [koszulSnocProj0_apply, koszulSnocInl_apply, last_notMem_liftFinset,
    not_false_eq_true, ↓reduceIte]
  rw [show dropFinset (liftFinset U) = U by ext j; simp [dropFinset, liftFinset]]

@[simp] private lemma koszulSnocProj0_inr {d : ℕ} (φ : KoszulSpace d H) :
    koszulSnocProj0 (koszulSnocInr φ) = 0 := by ext U; simp [last_notMem_liftFinset]

@[simp] private lemma koszulSnocProj1_inl {d : ℕ} (φ : KoszulSpace d H) :
    koszulSnocProj1 (koszulSnocInl φ) = 0 := by ext U; simp

@[simp] private lemma koszulSnocProj1_inr {d : ℕ} (φ : KoszulSpace d H) :
    koszulSnocProj1 (koszulSnocInr φ) = φ := by
  ext U; simp only [koszulSnocProj1_apply, koszulSnocInr_apply, Finset.mem_insert_self, ↓reduceIte]
  rw [show dropFinset (insert (Fin.last d) (liftFinset U)) = U by
    ext j; simp [dropFinset, liftFinset]]

private lemma koszulSnoc_ext {d : ℕ} {ψ₁ ψ₂ : KoszulSpace (d + 1) H}
    (h0 : koszulSnocProj0 ψ₁ = koszulSnocProj0 ψ₂)
    (h1 : koszulSnocProj1 ψ₁ = koszulSnocProj1 ψ₂) : ψ₁ = ψ₂ := by
  ext V
  by_cases hV : Fin.last d ∈ V
  · have hV' : insert (Fin.last d) (liftFinset (dropFinset V)) = V := by
      ext x; refine Fin.lastCases (by simp [hV])
        (fun j ↦ by simp [liftFinset, dropFinset, Fin.castSucc_ne_last j]) x
    simpa [hV'] using congr_fun (congr_arg WithLp.ofLp h1) (dropFinset V)
  · have hV' : liftFinset (dropFinset V) = V := by
      ext x; refine Fin.lastCases (by simp [last_notMem_liftFinset, hV])
        (fun j ↦ by simp [liftFinset, dropFinset]) x
    simpa [hV'] using congr_fun (congr_arg WithLp.ofLp h0) (dropFinset V)

private lemma koszulDiag_one {d : ℕ} : koszulDiag (d := d) (1 : H →L[ℂ] H) = 1 := by ext φ U; simp

private lemma koszulDiag_sub {d : ℕ} (A B : H →L[ℂ] H) :
    koszulDiag (d := d) (A - B) = koszulDiag A - koszulDiag B := by ext φ U; simp

private lemma koszulDiag_mul {d : ℕ} (A B : H →L[ℂ] H) :
    koszulDiag (d := d) (A * B) = koszulDiag A * koszulDiag B := by
      ext φ U; simp [mul_apply_eq_comp]

private lemma norm_koszulDiag_le {d : ℕ} (B : H →L[ℂ] H) : ‖koszulDiag (d := d) B‖ ≤ ‖B‖ := by
  refine opNorm_le_bound _ (norm_nonneg B) fun φ ↦ ?_
  have hsq : ‖koszulDiag B φ‖ ^ 2 ≤ (‖B‖ * ‖φ‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun U _ ↦ ?_
    rw [koszulDiag_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by simpa [sq] using hsq)

private lemma koszulDiff_koszulDiag_comm {d : ℕ} {A : Fin d → H →L[ℂ] H} {B : H →L[ℂ] H}
    (hAB : ∀ j, Commute (A j) B) (φ : KoszulSpace d H) :
    koszulDiag B (koszulDiff A φ) = koszulDiff A (koszulDiag B φ) := by
  ext U; change B (koszulDiff A φ U) = koszulDiff A (koszulDiag B φ) U
  rw [koszulDiff_apply, koszulDiff_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul]; exact congr_arg _ (DFunLike.congr_fun (hAB j).symm.eq _)

private lemma koszulParity_koszulDiff {d : ℕ} (A : Fin d → H →L[ℂ] H) (φ : KoszulSpace d H) :
    koszulParity (koszulDiff A φ) = -koszulDiff A (koszulParity φ) := by
  ext U
  change ((-1 : ℂ) ^ U.card) • koszulDiff A φ U = -(koszulDiff A (koszulParity φ) U)
  rw [koszulDiff_apply, koszulDiff_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  change ((-1 : ℂ) ^ U.card) • ((koszulSign j (U.erase j) : ℂ) • A j (φ.ofLp (U.erase j))) =
    -((koszulSign j (U.erase j) : ℂ) •
      A j (((-1 : ℂ) ^ (U.erase j).card) • φ.ofLp (U.erase j)))
  rw [map_smul, smul_smul, smul_smul, (Finset.card_erase_add_one hj).symm, pow_succ, ← neg_smul]
  congr 1; ring

private lemma koszulSnocProj0_koszulDiff_snoc {d : ℕ} (A : Fin d → H →L[ℂ] H) (B : H →L[ℂ] H)
    (ψ : KoszulSpace (d + 1) H) :
    koszulSnocProj0 (koszulDiff (Fin.snoc A B) ψ) = koszulDiff A (koszulSnocProj0 ψ) := by
  ext U; let AB : Fin (d + 1) → H →L[ℂ] H := Fin.snoc A B
  change koszulDiff AB ψ (liftFinset U) = koszulDiff A (koszulSnocProj0 ψ) U
  rw [koszulDiff_apply, koszulDiff_apply, liftFinset, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have her : (liftFinset U).erase (Fin.castSucc j) = liftFinset (U.erase j) := by
    ext x; refine Fin.lastCases (by simp [last_notMem_liftFinset])
      (fun i ↦ by simp [liftFinset, Finset.mem_erase, Fin.castSucc_inj]) x
  change (koszulSign (Fin.castSucc j) ((liftFinset U).erase (Fin.castSucc j)) : ℂ) •
      AB (Fin.castSucc j) (ψ.ofLp ((liftFinset U).erase (Fin.castSucc j))) =
    (koszulSign j (U.erase j) : ℂ) • A j (ψ.ofLp (liftFinset (U.erase j)))
  rw [her, koszulSign_castSucc_liftFinset]; simp [AB]

private lemma koszulSnocProj1_koszulDiff_snoc {d : ℕ} (A : Fin d → H →L[ℂ] H) (B : H →L[ℂ] H)
    (ψ : KoszulSpace (d + 1) H) :
    koszulSnocProj1 (koszulDiff (Fin.snoc A B) ψ) =
      koszulDiag B (koszulParity (koszulSnocProj0 ψ)) + koszulDiff A (koszulSnocProj1 ψ) := by
  ext U; let AB : Fin (d + 1) → H →L[ℂ] H := Fin.snoc A B
  change koszulDiff AB ψ (insert (Fin.last d) (liftFinset U)) =
    B (((-1 : ℂ) ^ U.card) • ψ.ofLp (liftFinset U)) + koszulDiff A (koszulSnocProj1 ψ) U
  rw [koszulDiff_apply, Finset.sum_insert (last_notMem_liftFinset U),
    show AB (Fin.last d) = B by simp [AB], Finset.erase_insert (last_notMem_liftFinset U),
    koszulSign_last_liftFinset, map_smul, koszulDiff_apply]
  congr 1
  · push_cast; rfl
  · rw [liftFinset, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have her : (insert (Fin.last d) (liftFinset U)).erase (Fin.castSucc j) =
        insert (Fin.last d) (liftFinset (U.erase j)) := by
      ext x; refine Fin.lastCases (by simp [(Fin.castSucc_ne_last j).symm])
        (fun i ↦ by simp [liftFinset, Finset.mem_erase, Fin.castSucc_ne_last i, Fin.castSucc_inj]) x
    change (koszulSign (Fin.castSucc j)
          ((insert (Fin.last d) (liftFinset U)).erase (Fin.castSucc j)) : ℂ) •
        AB (Fin.castSucc j)
          (ψ.ofLp ((insert (Fin.last d) (liftFinset U)).erase (Fin.castSucc j))) =
      (koszulSign j (U.erase j) : ℂ) •
        A j (ψ.ofLp (insert (Fin.last d) (liftFinset (U.erase j))))
    rw [her, koszulSign_castSucc_insert_last]; simp [AB]

private lemma koszulSign_insert_lt {d : ℕ} {j k : Fin d} (hjk : j < k)
    {S : Finset (Fin d)} (hj : j ∉ S) : koszulSign k (insert j S) = -koszulSign k S := by
  have h : (insert j S).filter (· < k) = insert j (S.filter (· < k)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hlt⟩ ↦ hx.elim Or.inl fun hxS ↦ Or.inr ⟨hxS, hlt⟩,
      fun hx ↦ hx.elim (fun hxj ↦ ⟨Or.inl hxj, hxj ▸ hjk⟩) fun ⟨hxS, hlt⟩ ↦ ⟨Or.inr hxS, hlt⟩⟩
  rw [koszulSign_def, koszulSign_def, h, Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
  ring

private lemma koszulSign_insert_gt {d : ℕ} {j k : Fin d} (hkj : k < j) (S : Finset (Fin d)) :
    koszulSign k (insert j S) = koszulSign k S := by
  have h : (insert j S).filter (· < k) = S.filter (· < k) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left (by rintro rfl; exact lt_asymm hkj hlt), hlt⟩,
      fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩
  simp [koszulSign_def, h]

private lemma koszulTerm_coTerm_anticomm_ne {d : ℕ} {j k : Fin d} (hjk : j ≠ k)
    (A Q : H →L[ℂ] H) (hAQ : Commute A Q) :
    koszulTerm j A * koszulCoTerm k Q + koszulCoTerm k Q * koszulTerm j A = 0 := by
  ext ψ U
  simp only [add_apply, mul_apply_eq_comp, zero_apply, WithLp.ofLp_add, Pi.add_apply,
    PiLp.zero_apply]
  change (koszulTerm j A (koszulCoTerm k Q ψ)).ofLp U +
      (koszulCoTerm k Q (koszulTerm j A ψ)).ofLp U = 0
  rw [koszulTerm_apply j A (koszulCoTerm k Q ψ) U, koszulCoTerm_apply k Q (koszulTerm j A ψ) U]
  by_cases hj : j ∈ U
  · by_cases hk : k ∈ U
    · simp [hj, hk, koszulCoTerm_apply, hjk.symm]
    · have hk1 : k ∉ U.erase j := by simp [Finset.mem_erase, hk]
      have hj2 : j ∈ insert k U := Finset.mem_insert_of_mem hj
      have herase : (insert k U).erase j = insert k (U.erase j) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hxj, hxkU⟩ ↦ hxkU.elim Or.inl fun hxU ↦ Or.inr ⟨hxj, hxU⟩,
          fun hx ↦ hx.elim (fun hxk ↦ ⟨hxk ▸ hjk.symm, Or.inl hxk⟩)
            fun ⟨hxj, hxU⟩ ↦ ⟨hxj, Or.inr hxU⟩⟩
      simp only [hj, ↓reduceIte, hk, not_false_eq_true, koszulCoTerm_apply, hk1,
        koszulTerm_apply, hj2, herase, map_smul, smul_smul]
      rw [show Q (A (ψ.ofLp (insert k (U.erase j)))) = A (Q (ψ.ofLp (insert k (U.erase j)))) from
        DFunLike.congr_fun hAQ.symm.eq _, ← add_smul]
      let S := U.erase j
      have hsignR : koszulSign j U * koszulSign k S +
          koszulSign k U * koszulSign j (insert k U) = 0 := by
        rw [show U = insert j S from (Finset.insert_erase hj).symm, Finset.insert_comm k j S,
          koszulSign_insert_self, koszulSign_insert_self]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [koszulSign_insert_lt hlt (Finset.notMem_erase j U), koszulSign_insert_gt hlt]; ring
        · rw [koszulSign_insert_gt hgt, koszulSign_insert_lt hgt hk1]; ring
      have hsignC : (koszulSign j U : ℂ) * (koszulSign k (U.erase j) : ℂ) +
          (koszulSign k U : ℂ) * (koszulSign j (insert k U) : ℂ) = 0 := by exact_mod_cast hsignR
      rw [hsignC, zero_smul]
  · by_cases hk : k ∈ U
    · simp [hj, hk]
    · simp [hj, hk, koszulTerm_apply, show j ∉ insert k U by simp [Finset.mem_insert, hjk, hj]]

private lemma koszulTerm_coTerm_anticomm_same {d : ℕ} (j : Fin d)
    (A Q : H →L[ℂ] H) (hAQ : Commute A Q) :
    koszulTerm j A * koszulCoTerm j Q + koszulCoTerm j Q * koszulTerm j A =
      koszulDiag (Q * A) := by
  ext ψ U
  simp only [add_apply, mul_apply_eq_comp, WithLp.ofLp_add, Pi.add_apply, koszulDiag_apply]
  change (koszulTerm j A (koszulCoTerm j Q ψ)).ofLp U +
      (koszulCoTerm j Q (koszulTerm j A ψ)).ofLp U = Q (A (ψ.ofLp U))
  rw [koszulTerm_apply j A (koszulCoTerm j Q ψ) U, koszulCoTerm_apply j Q (koszulTerm j A ψ) U]
  have hsq : (koszulSign j U : ℂ) * (koszulSign j U : ℂ) = 1 := by
    exact_mod_cast koszulSign_mul_self j U
  by_cases hj : j ∈ U
  · simp only [hj, ↓reduceIte, not_true_eq_false, add_zero, koszulCoTerm_apply,
      Finset.notMem_erase, not_false_eq_true, Finset.insert_erase hj, map_smul, smul_smul,
      koszulSign_erase_self, hsq, one_smul]
    exact DFunLike.congr_fun hAQ.eq (ψ.ofLp U)
  · simp only [hj, ↓reduceIte, not_false_eq_true, zero_add, koszulTerm_apply,
      Finset.mem_insert_self, Finset.erase_insert hj, map_smul, smul_smul,
      koszulSign_insert_self, hsq, one_smul]

private lemma koszulDiff_coSum_anticomm {d : ℕ} {A Q : Fin d → H →L[ℂ] H}
    (hAQ : ∀ j k, Commute (A j) (Q k)) :
    koszulDiff A * (∑ k : Fin d, koszulCoTerm k (Q k)) +
      (∑ k : Fin d, koszulCoTerm k (Q k)) * koszulDiff A =
      koszulDiag (∑ j : Fin d, Q j * A j) := by
  have hdiff : koszulDiff A = ∑ j : Fin d, koszulTerm j (A j) := by
    ext ψ U; rw [koszulDiff_def]
    simp only [koszulTerm_def, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hsum : koszulDiag (d := d) (∑ j : Fin d, Q j * A j) = ∑ j, koszulDiag (Q j * A j) := by
    ext φ U; simp [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [hdiff, Finset.sum_mul, Finset.sum_mul, hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j ↦ koszulCoTerm k (Q k) * koszulTerm j (A j)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
  · exact koszulTerm_coTerm_anticomm_same j (A j) (Q j) (hAQ j j)
  · exact fun k _ hkj ↦ koszulTerm_coTerm_anticomm_ne hkj.symm (A j) (Q k) (hAQ j k)
  · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem

end BlockHelpers

/-- Invariance of Koszul exactness under commuting linear-combination block shears on the final
coordinate `B ↦ B + ∑ j, Q j * A j`. -/
theorem koszulDiff_exact_snoc_add_sum_mul {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A Q : Fin d → H →L[ℂ] H} {B : H →L[ℂ] H}
    (hAQ : ∀ j k, Commute (A j) (Q k)) :
    Exact (koszulDiff (Fin.snoc A (B + ∑ j : Fin d, Q j * A j)))
          (koszulDiff (Fin.snoc A (B + ∑ j : Fin d, Q j * A j))) ↔
      Exact (koszulDiff (Fin.snoc A B)) (koszulDiff (Fin.snoc A B)) := by
  let H_Q : KoszulSpace d H →L[ℂ] KoszulSpace d H := ∑ j : Fin d, koszulCoTerm j (Q j)
  let shear : KoszulSpace (d + 1) H →L[ℂ] KoszulSpace (d + 1) H :=
    koszulSnocInr ∘L H_Q ∘L koszulParity ∘L koszulSnocProj0
  let U : KoszulSpace (d + 1) H →L[ℂ] KoszulSpace (d + 1) H := 1 - shear
  let Uinv : KoszulSpace (d + 1) H →L[ℂ] KoszulSpace (d + 1) H := 1 + shear
  have hshear_sq : ∀ ψ, shear (shear ψ) = 0 := fun ψ ↦ by simp [shear]
  have hanticomm := koszulDiff_coSum_anticomm hAQ
  have hdiag_add : koszulDiag (d := d) (B + ∑ j, Q j * A j) =
      koszulDiag B + koszulDiag (∑ j, Q j * A j) := by ext φ U; simp
  have hcomm : ∀ ψ, U (koszulDiff (Fin.snoc A B) ψ) =
      koszulDiff (Fin.snoc A (B + ∑ j : Fin d, Q j * A j)) (U ψ) := fun ψ ↦ by
    refine koszulSnoc_ext
      (by simp [U, shear, koszulSnocProj0_koszulDiff_snoc, koszulSnocProj0_inr]) ?_
    simp only [U, shear, sub_apply, one_apply_eq_self, map_sub, map_add, coe_comp,
      Function.comp_apply, koszulSnocProj1_koszulDiff_snoc, koszulSnocProj1_inr,
      koszulSnocProj0_inr, map_zero, koszulSnocProj0_koszulDiff_snoc,
      koszulParity_koszulDiff, map_neg, sub_neg_eq_add, hdiag_add, add_apply]
    have hact := DFunLike.congr_fun hanticomm (koszulParity (koszulSnocProj0 ψ))
    simp only [add_apply, mul_apply_eq_comp] at hact
    rw [← hact]; abel
  exact (exact_iff_of_clm_equiv U Uinv
    (fun ψ ↦ by simp [U, Uinv, sub_apply, add_apply, map_add, hshear_sq])
    (fun ψ ↦ by simp [U, Uinv, sub_apply, add_apply, map_sub, hshear_sq]) hcomm).symm

/-- Exactness of the Koszul differential extended by zero in the last coordinate is equivalent to
exactness of the original Koszul differential. -/
theorem koszulDiff_exact_snoc_zero_iff {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : Fin d → H →L[ℂ] H) :
    Exact (koszulDiff (Fin.snoc A 0)) (koszulDiff (Fin.snoc A 0)) ↔
      Exact (koszulDiff A) (koszulDiff A) := by
  have h0 : ∀ ψ, koszulSnocProj0 (koszulDiff (Fin.snoc A 0) ψ) =
      koszulDiff A (koszulSnocProj0 ψ) := koszulSnocProj0_koszulDiff_snoc A 0
  have h1 : ∀ ψ, koszulSnocProj1 (koszulDiff (Fin.snoc A 0) ψ) =
      koszulDiff A (koszulSnocProj1 ψ) := fun ψ ↦ by
    rw [koszulSnocProj1_koszulDiff_snoc, show koszulDiag (d := d) (0 : H →L[ℂ] H) = 0 by
      ext φ U; simp, zero_apply, zero_add]
  have hinl : ∀ φ, koszulDiff (Fin.snoc A 0) (koszulSnocInl φ) =
      koszulSnocInl (koszulDiff A φ) := fun φ ↦ koszulSnoc_ext (by simp [h0]) (by simp [h1])
  refine ⟨fun hex φ ↦ ⟨fun hφ ↦ ?_, fun ⟨ξ, hξ⟩ ↦ ?_⟩,
    fun hex ψ ↦ ⟨fun hψ ↦ ?_, fun ⟨η, hη⟩ ↦ ?_⟩⟩
  · obtain ⟨η, hη⟩ := (hex _).mp (by rw [hinl, hφ, map_zero])
    exact ⟨koszulSnocProj0 η, by simpa [h0] using congr_arg koszulSnocProj0 hη⟩
  · subst hξ
    simpa [h0, hinl] using congr_arg koszulSnocProj0 ((hex _).mpr ⟨koszulSnocInl ξ, rfl⟩)
  · obtain ⟨α, hα⟩ := (hex (koszulSnocProj0 ψ)).mp (by rw [← h0, hψ, map_zero])
    obtain ⟨β, hβ⟩ := (hex (koszulSnocProj1 ψ)).mp (by rw [← h1, hψ, map_zero])
    exact ⟨koszulSnocInl α + koszulSnocInr β, koszulSnoc_ext (by simp [h0, hα]) (by simp [h1, hβ])⟩
  · subst hη
    exact koszulSnoc_ext (by rw [map_zero, h0, h0]; exact (hex _).mpr ⟨koszulSnocProj0 η, rfl⟩)
      (by rw [map_zero, h1, h1]; exact (hex _).mpr ⟨koszulSnocProj1 η, rfl⟩)

/-! ### Resolvent Circle Integral and Taylor's Projection Property -/

section ProjectionHelpers

private lemma ring_inverse_sub_smul_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E) {z : ℂ} (hz : ‖B‖ < ‖z‖) :
    IsUnit (B - z • (1 : E →L[ℂ] E)) ∧
      Ring.inverse (B - z • (1 : E →L[ℂ] E)) = (-z)⁻¹ • Ring.inverse (1 - z⁻¹ • B) := by
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg B) hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hunit : IsUnit (1 - z⁻¹ • B) := isUnit_one_sub_of_norm_lt_one <| by
    rw [norm_smul, norm_inv]; exact (inv_mul_lt_one₀ hz_pos).mpr hz
  have hfact : B - z • (1 : E →L[ℂ] E) = (-z) • (1 - z⁻¹ • B) := by
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz0, neg_one_smul, neg_smul,
      sub_neg_eq_add, add_comm, sub_eq_add_neg]
  let u : (E →L[ℂ] E)ˣ := ⟨B - z • 1, (-z)⁻¹ • Ring.inverse (1 - z⁻¹ • B),
    by rw [hfact, smul_mul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hz0), one_smul,
        Ring.mul_inverse_cancel _ hunit],
    by rw [hfact, smul_mul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hz0), one_smul,
        Ring.inverse_mul_cancel _ hunit]⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩

private lemma hasSum_ring_inverse_sub_smul_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (B : E →L[ℂ] E) {z : ℂ} (hz : ‖B‖ < ‖z‖) (x : E) :
    HasSum (fun n : ℕ ↦ (-(z⁻¹ ^ (n + 1))) • (B ^ n) x)
      (Ring.inverse (B - z • (1 : E →L[ℂ] E)) x) := by
  have hlt : ‖z⁻¹ • B‖ < 1 := by
    rw [norm_smul, norm_inv]; exact (inv_mul_lt_one₀ (lt_of_le_of_lt (norm_nonneg B) hz)).mpr hz
  have hsmul := (hasSum_geom_series_inverse (z⁻¹ • B) hlt).const_smul (-z)⁻¹
  rw [← (ring_inverse_sub_smul_one B hz).2] at hsmul
  refine (hsmul.map (ContinuousLinearMap.apply ℂ E x).toLinearMap
    (ContinuousLinearMap.apply ℂ E x).continuous).congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply]
  rw [smul_pow, smul_smul, inv_neg, neg_mul, ← pow_succ', smul_apply]

private lemma circleIntegral_ring_inverse_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (B : E →L[ℂ] E) {R : ℝ} (hBR : ‖B‖ < R) (x : E) :
    (∮ z in C((0 : ℂ), R), Ring.inverse (B - z • (1 : E →L[ℂ] E)) x) =
      -(2 * Real.pi * Complex.I : ℂ) • x := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg B) hBR
  let f : ℕ → ℂ → E := fun N z ↦ ∑ n ∈ Finset.range N, (-(z⁻¹ ^ (n + 1))) • (B ^ n) x
  let q : ℝ := ‖B‖ / R
  have hq1 : q < 1 := (div_lt_one hR).mpr hBR
  have hterm_le : ∀ z ∈ sphere (0 : ℂ) R, ∀ n : ℕ,
      ‖(-(z⁻¹ ^ (n + 1))) • (B ^ n) x‖ ≤ (R⁻¹ * ‖x‖) * q ^ n := fun z hz n ↦ by
    have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
    have hBn : ‖(B ^ n) x‖ ≤ ‖B‖ ^ n * ‖x‖ := by
      cases n with
      | zero => simp
      | succ m =>
        exact ((B ^ (m + 1)).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_pow_le' B (Nat.succ_pos m)) (norm_nonneg x))
    rw [norm_smul, norm_neg, norm_pow, norm_inv, hzn]
    calc (R⁻¹) ^ (n + 1) * ‖(B ^ n) x‖ ≤ (R⁻¹) ^ (n + 1) * (‖B‖ ^ n * ‖x‖) :=
          mul_le_mul_of_nonneg_left hBn (pow_nonneg (inv_nonneg.mpr hR.le) _)
      _ = (R⁻¹ * ‖x‖) * q ^ n := by dsimp [q]; rw [pow_succ', div_eq_mul_inv, mul_pow]; ring
  have hunif : TendstoUniformlyOn f (fun z ↦ Ring.inverse (B - z • (1 : E →L[ℂ] E)) x)
      atTop (sphere (0 : ℂ) R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have htend : Tendsto (fun N : ℕ ↦ (R⁻¹ * ‖x‖) * q ^ N / (1 - q)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg B) hR.le)
        hq1).const_mul (R⁻¹ * ‖x‖)).div_const (1 - q)
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with N hN z hz
    have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm] using hz
    rw [dist_comm, dist_eq_norm]
    exact (norm_sub_le_of_geometric_bound_of_hasSum hq1 (hterm_le z hz)
      (hasSum_ring_inverse_sub_smul_apply B (hzn.symm ▸ hBR) x) N).trans_lt hN
  have hcont_term : ∀ n : ℕ,
      ContinuousOn (fun z : ℂ ↦ (-(z⁻¹ ^ (n + 1))) • (B ^ n) x) (sphere (0 : ℂ) R) := fun n ↦
    (((continuousOn_id.inv₀ fun z hz ↦ norm_ne_zero_iff.mp
      ((by simpa [mem_sphere_iff_norm] using hz : ‖z‖ = R).symm ▸ hR.ne')).pow (n + 1)).neg).smul
      continuousOn_const
  have hcont : ∀ N : ℕ, ContinuousOn (f N) (sphere (0 : ℂ) R) := fun N ↦ by
    induction N with
    | zero => simpa [f] using continuousOn_const
    | succ N ih =>
      rw [show f (N + 1) = fun z ↦ f N z + (-(z⁻¹ ^ (N + 1))) • (B ^ N) x from
        funext fun z ↦ Finset.sum_range_succ _ N]
      exact ih.add (hcont_term N)
  have hlim := hunif.tendsto_circleIntegral_of_continuousOn hR.le (Eventually.of_forall hcont)
  have hval : ∀ N : ℕ, 1 ≤ N →
      (∮ z in C((0 : ℂ), R), f N z) = -(2 * Real.pi * Complex.I : ℂ) • x := fun N hN ↦ by
    dsimp [f]
    rw [circleIntegral.integral_fun_sum fun n _ ↦ (hcont_term n).circleIntegrable hR.le,
      Finset.sum_eq_single 0]
    · simp only [pow_zero, one_apply_eq_self, zero_add, pow_one,
        circleIntegral.integral_smul_const]
      rw [show (fun z : ℂ ↦ -z⁻¹) = fun z : ℂ ↦ (-1 : ℂ) • (z - 0)⁻¹ by ext z; simp,
        circleIntegral.integral_smul, circleIntegral.integral_sub_center_inv 0 hR.ne']
      congr 1; ring
    · intro n _ hn0
      rw [circleIntegral.integral_smul_const,
        show (fun z : ℂ ↦ -(z⁻¹ ^ (n + 1))) =
          fun z : ℂ ↦ (-1 : ℂ) • ((z - (0 : ℂ)) ^ (-(n + 1 : ℤ))) by
            ext z; simp only [sub_zero, neg_smul, one_smul, neg_inj]
            rw [zpow_neg, inv_pow]; norm_cast,
        circleIntegral.integral_smul, circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 R,
        smul_zero, zero_smul]
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)) h0
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hval N hN).symm⟩))

private lemma koszulDiff_snoc_sub_smul {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : Fin d → H →L[ℂ] H) (S : H →L[ℂ] H) (z : ℂ) :
    koszulDiff (Fin.snoc A (S - z • 1)) =
      koszulDiff (Fin.snoc A S) - z • koszulTerm (Fin.last d) 1 := by
  let ASz : Fin (d + 1) → H →L[ℂ] H := Fin.snoc A (S - z • 1)
  let AS : Fin (d + 1) → H →L[ℂ] H := Fin.snoc A S
  ext ψ V
  change koszulDiff ASz ψ V = koszulDiff AS ψ V - z • (koszulTerm (Fin.last d) 1 ψ).ofLp V
  rw [koszulDiff_apply, koszulDiff_apply, koszulTerm_apply]
  by_cases hlast : Fin.last d ∈ V
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h, ← Finset.add_sum_erase _ _ hlast,
      ← Finset.add_sum_erase _ _ hlast]
    have hrest : ∑ j ∈ V.erase (Fin.last d),
        (koszulSign j (V.erase j) : ℂ) • ASz j (ψ.ofLp (V.erase j)) =
      ∑ j ∈ V.erase (Fin.last d),
        (koszulSign j (V.erase j) : ℂ) • AS j (ψ.ofLp (V.erase j)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hj).1; simp [ASz, AS]
    rw [hrest, show ASz (Fin.last d) = S - z • 1 by simp [ASz],
      show AS (Fin.last d) = S by simp [AS], sub_apply, smul_apply, one_apply_eq_self, smul_sub,
      koszulSign_erase_self, smul_comm z]; abel
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast, smul_zero, sub_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hlast (h ▸ hj)); simp [ASz, AS]

private lemma conjWirtingerDeriv_affine_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (D K : E →L[ℂ] E) {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (D - w • K) (f w)) z 1 =
      (D - z • K) (TauCeti.conjWirtingerDeriv f z 1) := by
  have hDf : DifferentiableAt ℝ (fun w : ℂ ↦ D (f w)) z :=
    (D.restrictScalars ℝ).differentiableAt.comp z hf
  have hKf : DifferentiableAt ℝ (fun w : ℂ ↦ K (f w)) z :=
    (K.restrictScalars ℝ).differentiableAt.comp z hf
  have hwKf : DifferentiableAt ℝ (fun w : ℂ ↦ w • K (f w)) z := differentiableAt_id.smul hKf
  have hcomp_lin : ∀ (L : E →L[ℂ] E),
      TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ L (f w)) z 1 =
        L (TauCeti.conjWirtingerDeriv f z 1) := fun L ↦ by
    rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
      show (fun w : ℂ ↦ L (f w)) = (L.restrictScalars ℝ) ∘ f from rfl,
      fderiv_comp z (L.restrictScalars ℝ).differentiableAt hf,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (2 : ℂ)⁻¹ • (L (fderiv ℝ f z 1) + Complex.I • L (fderiv ℝ f z (Complex.I • 1))) =
      L ((2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z (Complex.I • 1)))
    rw [L.map_smul, L.map_add, L.map_smul]
  rw [show (fun w : ℂ ↦ (D - w • K) (f w)) =
      (fun w : ℂ ↦ D (f w)) - (fun w : ℂ ↦ w • K (f w)) by ext w; simp,
    TauCeti.conjWirtingerDeriv_sub hDf hwKf, sub_apply, hcomp_lin D,
    show (fun w : ℂ ↦ w • K (f w)) = fun y : ℂ ↦ id y • K (f y) from rfl,
    TauCeti.conjWirtingerDeriv_smul_apply differentiableAt_id hKf,
    TauCeti.conjWirtingerDeriv_id, zero_apply, zero_smul, add_zero,
    hcomp_lin K, sub_apply, smul_apply]; rfl

private lemma commute_sub_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} (hAB : Commute A B) (z w : ℂ) : Commute (A - z • 1) (B - w • 1) :=
  (hAB.sub_right ((Commute.one_right A).smul_right w)).sub_left
    (((Commute.one_left B).smul_left z).sub_right
      (((Commute.one_right (1 : H →L[ℂ] H)).smul_left z).smul_right w))

private lemma commute_fin_snoc {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Fin d → H →L[ℂ] H} {B : H →L[ℂ] H}
    (hA : ∀ j k, Commute (A j) (A k)) (hB : ∀ j, Commute (A j) B) :
    ∀ j k, Commute ((Fin.snoc A B : Fin (d + 1) → H →L[ℂ] H) j)
      ((Fin.snoc A B : Fin (d + 1) → H →L[ℂ] H) k) := fun j k ↦
  Fin.lastCases
    (Fin.lastCases (by simp [Commute.refl]) (fun k' ↦ by simp [(hB k').symm]) k)
    (fun j' ↦ Fin.lastCases (by simp [hB j']) (fun k' ↦ by simp [hA j' k']) k) j

private lemma koszulDiff_homotopy_vasilescu {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k))
    (hunit : IsUnit (vasilescuOp T)) :
    koszulDiff T * ((koszulDiff T).adjoint * (Ring.inverse (vasilescuOp T)) ^ 2) +
      ((koszulDiff T).adjoint * (Ring.inverse (vasilescuOp T)) ^ 2) * koszulDiff T = 1 := by
  let δ := koszulDiff T; let α := vasilescuOp T; let R := Ring.inverse α
  have hsq : δ * δ = 0 := koszulDiff_sq_eq_zero hT
  have hαsq : α ^ 2 = δ.adjoint * δ + δ * δ.adjoint := vasilescuOp_sq hT
  have hαR : α * R = 1 := Ring.mul_inverse_cancel α hunit
  have hRα : R * α = 1 := Ring.inverse_mul_cancel α hunit
  have hα2R2 : α ^ 2 * R ^ 2 = 1 := by
    calc α ^ 2 * R ^ 2 = α * (α * R) * R := by rw [sq, sq]; noncomm_ring
      _ = 1 := by rw [hαR, mul_one, hαR]
  have hR2α2 : R ^ 2 * α ^ 2 = 1 := by
    calc R ^ 2 * α ^ 2 = R * (R * α) * α := by rw [sq, sq]; noncomm_ring
      _ = 1 := by rw [hRα, mul_one, hRα]
  have hcomm_α2 : δ * α ^ 2 = α ^ 2 * δ := by
    rw [hαsq, mul_add, add_mul, ← mul_assoc δ δ _, hsq, zero_mul, add_zero,
      mul_assoc δ.adjoint δ δ, hsq, mul_zero, zero_add, mul_assoc]
  have hcomm_R2 : δ * R ^ 2 = R ^ 2 * δ := by
    calc δ * R ^ 2 = (R ^ 2 * α ^ 2) * δ * R ^ 2 := by rw [hR2α2, one_mul]
      _ = R ^ 2 * (α ^ 2 * δ) * R ^ 2 := by noncomm_ring
      _ = R ^ 2 * (δ * α ^ 2) * R ^ 2 := by rw [hcomm_α2]
      _ = R ^ 2 * δ * (α ^ 2 * R ^ 2) := by noncomm_ring
      _ = R ^ 2 * δ := by rw [hα2R2, mul_one]
  calc δ * (δ.adjoint * R ^ 2) + (δ.adjoint * R ^ 2) * δ
      = δ * δ.adjoint * R ^ 2 + δ.adjoint * (R ^ 2 * δ) := by noncomm_ring
    _ = δ * δ.adjoint * R ^ 2 + δ.adjoint * (δ * R ^ 2) := by rw [← hcomm_R2]
    _ = (δ.adjoint * δ + δ * δ.adjoint) * R ^ 2 := by noncomm_ring
    _ = α ^ 2 * R ^ 2 := by rw [← hαsq]
    _ = 1 := hα2R2

private lemma contDiff_clm_apply_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : WithTop ℕ∞} {f : ℂ → E →L[ℂ] E} {g : ℂ → E}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun z : ℂ ↦ f z (g z)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).contDiff.restrict_scalars ℝ).comp
    (hf.prodMk hg)

private lemma koszulDiff_exact_of_forall_snoc_exact {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : Fin d → H →L[ℂ] H} {S : H →L[ℂ] H}
    (hA : ∀ j k, Commute (A j) (A k)) (hS : ∀ j, Commute (A j) S)
    (hall : ∀ z : ℂ, Exact (koszulDiff (Fin.snoc A (S - z • 1)))
      (koszulDiff (Fin.snoc A (S - z • 1)))) : Exact (koszulDiff A) (koszulDiff A) := by
  refine fun x ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun (koszulDiff_sq_eq_zero hA) y⟩
  let δ : ℂ → KoszulSpace (d + 1) H →L[ℂ] KoszulSpace (d + 1) H :=
    fun z ↦ koszulDiff (Fin.snoc A (S - z • 1))
  let α : ℂ → KoszulSpace (d + 1) H →L[ℂ] KoszulSpace (d + 1) H :=
    fun z ↦ vasilescuOp (Fin.snoc A (S - z • 1))
  let D₀ := koszulDiff (Fin.snoc A S); let K : KoszulSpace (d + 1) H →L[ℂ] _ :=
    koszulTerm (Fin.last d) 1
  have hδ_eq : ∀ z : ℂ, δ z = D₀ - z • K := koszulDiff_snoc_sub_smul A S
  have hcomm_z : ∀ z : ℂ, ∀ j k,
      Commute ((Fin.snoc A (S - z • 1) : Fin (d + 1) → H →L[ℂ] H) j)
        ((Fin.snoc A (S - z • 1) : Fin (d + 1) → H →L[ℂ] H) k) := fun z ↦
    commute_fin_snoc hA fun j ↦ (hS j).sub_right ((Commute.one_right (A j)).smul_right z)
  have hunit_α : ∀ z : ℂ, IsUnit (α z) := fun z ↦
    (koszulDiff_exact_iff_isUnit_vasilescuOp (hcomm_z z)).mp (hall z)
  have hδ_cd : ContDiff ℝ 2 δ := by
    rw [show δ = fun z : ℂ ↦ D₀ - z • K from funext hδ_eq]
    exact contDiff_const.sub (contDiff_id.smul contDiff_const)
  have hδadj_cd : ContDiff ℝ 2 (fun z : ℂ ↦ (δ z).adjoint) := by
    have hδ_adj : (fun z : ℂ ↦ (δ z).adjoint) =
        fun z ↦ D₀.adjoint - (Complex.conjCLE z) • K.adjoint :=
      funext fun z ↦ by
        rw [hδ_eq z, map_sub, ← ContinuousLinearMap.star_eq_adjoint (z • K), star_smul,
          ContinuousLinearMap.star_eq_adjoint]; rfl
    rw [hδ_adj]; exact contDiff_const.sub (Complex.conjCLE.contDiff.smul contDiff_const)
  have hα_cd : ContDiff ℝ 2 α := by
    rw [show α = fun z : ℂ ↦ δ z + (δ z).adjoint from funext fun z ↦ vasilescuOp_def _]
    exact hδ_cd.add hδadj_cd
  let h : ℂ → KoszulSpace (d + 1) H →L[ℂ] KoszulSpace (d + 1) H :=
    fun z ↦ (δ z).adjoint * (Ring.inverse (α z)) ^ 2
  have hh_cd : ContDiff ℝ 2 h := hδadj_cd.mul ((hα_cd.inverse hunit_α).pow 2)
  have hδ_h_of_ker : ∀ z : ℂ, ∀ y : KoszulSpace (d + 1) H, δ z y = 0 → δ z (h z y) = y :=
    fun z y hy ↦ by
      have hhom : δ z * h z + h z * δ z = 1 :=
        koszulDiff_homotopy_vasilescu (hcomm_z z) (hunit_α z)
      simpa [add_apply, mul_apply_eq_comp, hy] using DFunLike.congr_fun hhom y
  let x_r : KoszulSpace (d + 1) H := koszulSnocInr x
  have hδ_xr : ∀ z : ℂ, δ z x_r = 0 := fun z ↦ koszulSnoc_ext
    (by simp [δ, x_r, koszulSnocProj0_koszulDiff_snoc])
    (by simp [δ, x_r, koszulSnocProj1_koszulDiff_snoc, hx])
  let w₀ : ℂ → KoszulSpace (d + 1) H := fun z ↦ h z x_r
  have hw₀_cd : ContDiff ℝ 2 w₀ := contDiff_clm_apply_real hh_cd contDiff_const
  have hδ_w₀ : ∀ z : ℂ, δ z (w₀ z) = x_r := fun z ↦ hδ_h_of_ker z x_r (hδ_xr z)
  let g₁ : ℂ → KoszulSpace (d + 1) H := fun z ↦ TauCeti.conjWirtingerDeriv w₀ z 1
  have hg₁_cd : ContDiff ℝ 1 g₁ := contDiff_iff_contDiffAt.mpr fun z ↦
    (hw₀_cd.contDiffAt).conjWirtingerDeriv_apply (by norm_num) 1
  have hδ_g₁ : ∀ z : ℂ, δ z (g₁ z) = 0 := fun z ↦ by
    have hprod := conjWirtingerDeriv_affine_apply D₀ K (hw₀_cd.differentiable (by norm_num) z)
    rw [show (fun w : ℂ ↦ (D₀ - w • K) (w₀ w)) = fun _ ↦ x_r from
      funext fun w ↦ by rw [← hδ_eq w, hδ_w₀ w]] at hprod
    have hconst0 : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ x_r) z 1 = 0 := by
      rw [TauCeti.conjWirtingerDeriv_apply, (hasFDerivAt_const x_r z).fderiv, zero_apply,
        zero_apply, smul_zero, add_zero, smul_zero]
    rw [hconst0, ← hδ_eq z] at hprod; exact hprod.symm
  let w₁ : ℂ → KoszulSpace (d + 1) H := fun z ↦ h z (g₁ z)
  have hw₁_cd : ContDiff ℝ 1 w₁ := contDiff_clm_apply_real (hh_cd.of_le (by norm_num)) hg₁_cd
  have hδ_w₁ : ∀ z : ℂ, δ z (w₁ z) = g₁ z := fun z ↦ hδ_h_of_ker z (g₁ z) (hδ_g₁ z)
  let R : ℝ := ‖S‖ + 1
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos (norm_nonneg S) zero_lt_one
  have hSR : ‖S‖ < R := lt_add_one ‖S‖
  let χ : ContDiffBump (0 : ℂ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let F : ℂ → KoszulSpace (d + 1) H := fun z ↦ χ z • w₁ z
  have hF_cs : HasCompactSupport F := χ.hasCompactSupport.smul_right
  have hF_cd : ContDiff ℝ (1 : ℕ∞) F := (χ.contDiff (n := (1 : ℕ∞))).smul hw₁_cd
  let η : ℂ → KoszulSpace (d + 1) H := TauCeti.cauchyTransform F
  have hη_cd : ContDiff ℝ (1 : ℕ∞) η := hF_cs.contDiff_cauchyTransform hF_cd
  let w : ℂ → KoszulSpace (d + 1) H := fun z ↦ w₀ z - δ z (η z)
  have hδη_cd : ContDiff ℝ (1 : ℕ∞) (fun z : ℂ ↦ δ z (η z)) :=
    contDiff_clm_apply_real (hδ_cd.of_le (by norm_num)) hη_cd
  have hw_cd : ContDiff ℝ (1 : ℕ∞) w := (hw₀_cd.of_le (by norm_num)).sub hδη_cd
  have hδ_w : ∀ z : ℂ, δ z (w z) = x_r := fun z ↦ by
    simp only [w, map_sub, hδ_w₀ z,
      show δ z (δ z (η z)) = 0 from DFunLike.congr_fun (koszulDiff_sq_eq_zero (hcomm_z z)) (η z),
      sub_zero]
  have hw_holo : ∀ z ∈ ball (0 : ℂ) (R + 1), DifferentiableAt ℂ w z := fun z hz ↦ by
    rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      (hw_cd.differentiable (by norm_num) z)]
    have hsub : TauCeti.conjWirtingerDeriv w z 1 = TauCeti.conjWirtingerDeriv w₀ z 1 -
        TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ δ y (η y)) z 1 := by
      change TauCeti.conjWirtingerDeriv (w₀ - fun y : ℂ ↦ δ y (η y)) z 1 = _
      rw [TauCeti.conjWirtingerDeriv_sub (hw₀_cd.differentiable (by norm_num) z)
        (hδη_cd.differentiable (by norm_num) z), sub_apply]
    rw [hsub, show (fun y : ℂ ↦ δ y (η y)) = fun y : ℂ ↦ (D₀ - y • K) (η y) from
        funext fun y ↦ by rw [hδ_eq y],
      conjWirtingerDeriv_affine_apply D₀ K (hη_cd.differentiable (by norm_num) z), ← hδ_eq z,
      hF_cs.conjWirtingerDeriv_cauchyTransform hF_cd z]
    simp only [F, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_smul, hδ_w₁ z]
    exact sub_self (g₁ z)
  let u := fun z ↦ koszulSnocProj0 (w z); let v := fun z ↦ koszulSnocProj1 (w z)
  have hPu_cont : ContinuousOn (fun z : ℂ ↦ koszulParity (u z)) (closedBall (0 : ℂ) R) :=
    (koszulParity.continuous.comp (koszulSnocProj0.continuous.comp hw_cd.continuous)).continuousOn
  have hint_Pu : (∮ z in C((0 : ℂ), R), koszulParity (u z)) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR_pos.le
      Set.countable_empty hPu_cont fun z hz ↦
        koszulParity.differentiableAt.comp z (koszulSnocProj0.differentiableAt.comp z
          (hw_holo z (Metric.ball_subset_ball (by linarith) hz.1)))
  let R_S : ℂ → H →L[ℂ] H := fun z ↦ Ring.inverse (S - z • 1)
  have hRS_unit : ∀ z ∈ sphere (0 : ℂ) R, IsUnit (S - z • (1 : H →L[ℂ] H)) := fun z hz ↦
    (ring_inverse_sub_smul_one S ((by simpa [mem_sphere_iff_norm] using hz : ‖z‖ = R).symm ▸ hSR)).1
  have hdiagRS_cont : ContinuousOn (fun z ↦ koszulDiag (d := d) (R_S z)) (sphere (0 : ℂ) R) := by
    have hdiag_cont : Continuous (koszulDiag (d := d) (H := H)) :=
      Metric.continuous_iff.mpr fun B ε hε ↦ ⟨ε, hε, fun C hCB ↦ by
        rw [dist_eq_norm] at hCB ⊢; rw [← koszulDiag_sub]
        exact (norm_koszulDiag_le (C - B)).trans_lt hCB⟩
    exact hdiag_cont.comp_continuousOn fun z hz ↦ by
      have hcd : ContDiffAt ℝ 1 (fun y : ℂ ↦ S - y • (1 : H →L[ℂ] H)) z :=
        (contDiff_const.sub (contDiff_id.smul contDiff_const)).contDiffAt
      exact (hcd.inverse (hRS_unit z hz)).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (sphere (0 : ℂ) R) :=
    (koszulSnocProj1.continuous.comp hw_cd.continuous).continuousOn
  have hci_Pu : CircleIntegrable (fun z ↦ koszulParity (u z)) (0 : ℂ) R :=
    (hPu_cont.mono Metric.sphere_subset_closedBall).circleIntegrable hR_pos.le
  have hci_Rv : CircleIntegrable (fun z ↦ koszulDiag (R_S z) (v z)) (0 : ℂ) R :=
    (hdiagRS_cont.clm_apply hv_cont).circleIntegrable hR_pos.le
  have hci_δRv : CircleIntegrable (fun z ↦ koszulDiff A (koszulDiag (R_S z) (v z))) (0 : ℂ) R :=
    ((koszulDiff A).continuous.comp_continuousOn (hdiagRS_cont.clm_apply hv_cont)).circleIntegrable
      hR_pos.le
  have hpt : Set.EqOn (fun z ↦ koszulParity (u z) + koszulDiff A (koszulDiag (R_S z) (v z)))
      (fun z ↦ Ring.inverse (koszulDiag (d := d) S - z • 1) x) (sphere (0 : ℂ) R) := fun z hz ↦ by
    have hproj1 := congr_arg koszulSnocProj1 (hδ_w z)
    rw [koszulSnocProj1_koszulDiff_snoc, koszulSnocProj1_inr] at hproj1
    have hRS_mul : R_S z * (S - z • 1) = 1 := Ring.inverse_mul_cancel _ (hRS_unit z hz)
    have hmul_RS : (S - z • 1) * R_S z = 1 := Ring.mul_inverse_cancel _ (hRS_unit z hz)
    have hcomm_RS : ∀ j, Commute (A j) (R_S z) := fun j ↦ by
      have hc : Commute (A j) (S - z • 1) :=
        (hS j).sub_right ((Commute.one_right (A j)).smul_right z)
      calc A j * R_S z = R_S z * (S - z • 1) * A j * R_S z := by rw [hRS_mul, one_mul]
        _ = R_S z * (A j * (S - z • 1)) * R_S z := by rw [hc.eq]; noncomm_ring
        _ = R_S z * A j * ((S - z • 1) * R_S z) := by noncomm_ring
        _ = R_S z * A j := by rw [hmul_RS, mul_one]
    have hdiag_inv : koszulDiag (d := d) (R_S z) =
        Ring.inverse (koszulDiag (d := d) S - z • 1) := by
      have hsm : koszulDiag (d := d) (z • (1 : H →L[ℂ] H)) = z • 1 := by ext φ U; simp
      let u' : (KoszulSpace d H →L[ℂ] KoszulSpace d H)ˣ :=
        ⟨koszulDiag S - z • 1, koszulDiag (R_S z),
          by rw [← hsm, ← koszulDiag_sub, ← koszulDiag_mul, hmul_RS, koszulDiag_one],
          by rw [← hsm, ← koszulDiag_sub, ← koszulDiag_mul, hRS_mul, koszulDiag_one]⟩
      exact (Ring.inverse_unit u').symm
    have happ := congr_arg (koszulDiag (R_S z)) hproj1
    rw [map_add, ← mul_apply_eq_comp, ← koszulDiag_mul, hRS_mul, koszulDiag_one,
      one_apply_eq_self, koszulDiff_koszulDiag_comm hcomm_RS] at happ
    exact happ.trans (DFunLike.congr_fun hdiag_inv x)
  have hint_eq := circleIntegral.integral_congr hR_pos.le hpt
  rw [circleIntegral.integral_add hci_Pu hci_δRv, hint_Pu, zero_add,
    ContinuousLinearMap.circleIntegral_comp_comm (koszulDiff A) hci_Rv,
    circleIntegral_ring_inverse_sub_smul (koszulDiag S) ((norm_koszulDiag_le S).trans_lt hSR) x]
    at hint_eq
  refine ⟨-(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), R), koszulDiag (R_S z) (v z), ?_⟩
  rw [map_smul, hint_eq, smul_smul, neg_mul_neg,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

end ProjectionHelpers

/-- **Taylor's Projection Property** (J. L. Taylor, 1970, Theorem 3.2): for a commuting operator
tuple $(T_1, \dots, T_d, S)$ on a complex Hilbert space $H$, projecting the Taylor joint spectrum
onto the first $d$ coordinates recovers $\sigma(T)$. -/
theorem taylorSpectrum_proj_snoc {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Fin d → H →L[ℂ] H} {S : H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) (hS : ∀ j, Commute (T j) S) :
    Fin.init '' taylorSpectrum (Fin.snoc T S) = taylorSpectrum T := by
  ext μ
  constructor
  · rintro ⟨ν, hν, rfl⟩
    rw [mem_taylorSpectrum_iff] at hν ⊢
    intro hex; apply hν
    let A : Fin d → H →L[ℂ] H := fun j ↦ T j - Fin.init ν j • 1
    let B : H →L[ℂ] H := S - ν (Fin.last d) • 1
    let TS : Fin (d + 1) → H →L[ℂ] H := Fin.snoc T S
    have hfun : (fun j : Fin (d + 1) ↦ TS j - ν j • (1 : H →L[ℂ] H)) = Fin.snoc A B := by
      ext j x; refine Fin.lastCases (by simp [TS, B]) (fun i ↦ by simp [TS, A, Fin.init]) j
    rw [show (fun j : Fin (d + 1) ↦ (Fin.snoc T S : Fin (d + 1) → H →L[ℂ] H) j -
        ν j • (1 : H →L[ℂ] H)) = Fin.snoc A B from hfun]
    have hAB : ∀ j, Commute (A j) B := fun j ↦
      commute_sub_smul (hS j) (Fin.init ν j) (ν (Fin.last d))
    have hcomm := commute_fin_snoc
      (fun j k ↦ commute_sub_smul (hT j k) (Fin.init ν j) (Fin.init ν k)) hAB
    refine fun ψ ↦ ⟨fun hψ ↦ ?_,
      fun ⟨η, hη⟩ ↦ hη ▸ DFunLike.congr_fun (koszulDiff_sq_eq_zero hcomm) η⟩
    obtain ⟨α, hα⟩ := (hex (koszulSnocProj0 ψ)).mp
      (by rw [← koszulSnocProj0_koszulDiff_snoc A B ψ, hψ, map_zero])
    have h1 : koszulDiff A (koszulSnocProj1 ψ - koszulDiag B (koszulParity α)) = 0 := by
      have hproj1 : koszulDiag B (koszulParity (koszulSnocProj0 ψ)) +
          koszulDiff A (koszulSnocProj1 ψ) = 0 := by
        rw [← koszulSnocProj1_koszulDiff_snoc A B ψ, hψ, map_zero]
      rw [map_sub, ← koszulDiff_koszulDiag_comm hAB, ← neg_neg (koszulDiff A (koszulParity α)),
        ← koszulParity_koszulDiff A α, map_neg, sub_neg_eq_add, hα, add_comm]
      exact hproj1
    obtain ⟨β, hβ⟩ := (hex _).mp h1
    refine ⟨koszulSnocInl α + koszulSnocInr β, koszulSnoc_ext ?_ ?_⟩
    · simp only [koszulSnocProj0_koszulDiff_snoc, map_add, koszulSnocProj0_inl,
        koszulSnocProj0_inr, map_zero, add_zero]; exact hα
    · simp only [koszulSnocProj1_koszulDiff_snoc, map_add, koszulSnocProj0_inl,
        koszulSnocProj0_inr, koszulSnocProj1_inl, koszulSnocProj1_inr, map_zero, add_zero,
        zero_add]
      rw [show koszulDiff A β = koszulSnocProj1 ψ - koszulDiag B (koszulParity α) from hβ]; abel
  · intro hμ
    by_contra hnot
    have hall : ∀ z : ℂ, Exact (koszulDiff (Fin.snoc (fun j ↦ T j - μ j • 1) (S - z • 1)))
        (koszulDiff (Fin.snoc (fun j ↦ T j - μ j • 1) (S - z • 1))) := fun z ↦ by
      have hnotmem : Fin.snoc μ z ∉ taylorSpectrum (Fin.snoc T S) := fun hmem ↦
        hnot ⟨Fin.snoc μ z, hmem, by ext i; simp [Fin.init]⟩
      rw [mem_taylorSpectrum_iff, not_not] at hnotmem
      let TS : Fin (d + 1) → H →L[ℂ] H := Fin.snoc T S
      let μz : Fin (d + 1) → ℂ := Fin.snoc μ z
      have hfun : (fun j : Fin (d + 1) ↦ TS j - μz j • (1 : H →L[ℂ] H)) =
          Fin.snoc (fun j ↦ T j - μ j • 1) (S - z • 1) := by
        ext j x; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [TS, μz]
      rwa [show (fun j : Fin (d + 1) ↦ (Fin.snoc T S : Fin (d + 1) → H →L[ℂ] H) j -
          (Fin.snoc μ z : Fin (d + 1) → ℂ) j • (1 : H →L[ℂ] H)) =
          Fin.snoc (fun j ↦ T j - μ j • 1) (S - z • 1) from hfun] at hnotmem
    exact (mem_taylorSpectrum_iff.mp hμ) <| koszulDiff_exact_of_forall_snoc_exact
      (fun j k ↦ commute_sub_smul (hT j k) (μ j) (μ k))
      (fun j ↦ (hS j).sub_left ((Commute.one_left S).smul_left (μ j))) hall

/-- Projecting the Taylor joint spectrum of `(T, S)` onto the last coordinate recovers the
single-operator spectrum `spectrum ℂ S`. -/
theorem spectrum_eq_last_proj_taylorSpectrum {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Fin d → H →L[ℂ] H} {S : H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) (hS : ∀ j, Commute (T j) S) :
    (fun ν : Fin (d + 1) → ℂ ↦ ν (Fin.last d)) '' taylorSpectrum (Fin.snoc T S) =
      spectrum ℂ S := by
  induction d with
  | zero =>
    rw [taylorSpectrum_fin_one]
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    have h0 : (Fin.snoc T S : Fin 1 → H →L[ℂ] H) 0 = S :=
      Fin.snoc_last (α := fun _ ↦ H →L[ℂ] H) S T
    rw [h0]
    exact ⟨fun ⟨ν, hν, hz⟩ ↦ hz ▸ hν, fun hz ↦ ⟨fun _ ↦ z, hz, rfl⟩⟩
  | succ d ih =>
    let e : Fin (d + 2) ≃ Fin (d + 2) :=
      Equiv.swap (Fin.last (d + 1)) (Fin.castSucc (Fin.last d))
    have hsnoc : Fin.snoc T S ∘ e =
        Fin.snoc (Fin.snoc (Fin.init T) S) (T (Fin.last d)) := by
      ext k x
      refine Fin.lastCases (by simp [e, Function.comp_apply]) (fun j ↦ ?_) k
      refine Fin.lastCases (by simp [e, Function.comp_apply]) (fun i ↦ ?_) j
      have hne1 : Fin.castSucc (Fin.castSucc i) ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
      have hne2 : Fin.castSucc (Fin.castSucc i) ≠ Fin.castSucc (Fin.last d) :=
        fun h ↦ Fin.castSucc_ne_last i (Fin.castSucc_injective (d + 1) h)
      simp [e, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.init]
    have hcomm1 : ∀ j k,
        Commute ((Fin.snoc (Fin.init T) S : Fin (d + 1) → H →L[ℂ] H) j)
          ((Fin.snoc (Fin.init T) S : Fin (d + 1) → H →L[ℂ] H) k) :=
      commute_fin_snoc (fun j k ↦ hT j.castSucc k.castSucc) (fun j ↦ hS j.castSucc)
    have hcomm2 : ∀ j,
        Commute ((Fin.snoc (Fin.init T) S : Fin (d + 1) → H →L[ℂ] H) j) (T (Fin.last d)) :=
      fun j ↦ Fin.lastCases (by simp [(hS (Fin.last d)).symm])
        (fun i ↦ by simp [Fin.init, hT i.castSucc (Fin.last d)]) j
    have hproj := taylorSpectrum_proj_snoc hcomm1 hcomm2
    rw [← hsnoc, taylorSpectrum_comp_equiv] at hproj
    have hih := ih (T := Fin.init T)
      (fun j k ↦ hT j.castSucc k.castSucc) (fun j ↦ hS j.castSucc)
    rw [← hproj, Set.image_image, Set.image_image] at hih
    rwa [show (fun ν : Fin (d + 2) → ℂ ↦ Fin.init (ν ∘ e) (Fin.last d)) =
        fun ν : Fin (d + 2) → ℂ ↦ ν (Fin.last (d + 1)) by ext ν; simp [Fin.init, e]] at hih

end PaperLib.ContinuousLinearMap
