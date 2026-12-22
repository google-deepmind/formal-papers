module

public import PaperLib.LinearAlgebra.SesquilinearForm.HilbertForm

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Zorn
import PaperLib.Algebra.DivisionRing.FrobeniusReal
import PaperLib.LinearAlgebra.SesquilinearForm.SolerRieszFischer
import PaperLib.LinearAlgebra.SesquilinearForm.SolerRealCenter

/-!
# Solèr's Characterization of Classical Hilbert Spaces Among Orthomodular Spaces

Completes the proof of Solèr's theorem characterizing infinite-dimensional classical Hilbert spaces
over `ℝ`, `ℂ`, and `ℍ[ℝ]` (`StarAlgebra.RealDivKind`) among orthomodular spaces `(K, H, h)` over an
associative division `*`-ring `K` admitting an infinite sequence of nonzero pairwise orthogonal
vectors of equal self-pairing.

## Main results

* `PaperLib.OrthomodularSpace.exists_realDivKind_starRingEquiv`: Frobenius `*`-ring classification
  `k.Carrier ≃⋆+* K` for `k ∈ {ℝ, ℂ, ℍ[ℝ]}`.
* `PaperLib.OrthomodularSpace.exists_hilbertForm_iso_of_equalLength`: full Solèr Hilbert-space
  isomorphism `lp (fun _ : ι ↦ k.Carrier) 2 ≃+ H` intertwining `h` with `±φ ∘ hilbertForm k ι`.

## References

* M. P. Solèr, *Characterization of Hilbert spaces by orthomodular spaces*, Commun. Algebra **23**
  (1995), 219–243, DOI `10.1080/00927879508825218`.
* A. Prestel, *On Solèr's characterization of Hilbert spaces*, Manuscripta Math. **86** (1995),
  225–238, DOI `10.1007/BF02567991`.
* S. S. Holland, Jr., *Orthomodularity in infinite dimensions: a theorem of M. Solèr*, Bull. Amer.
  Math. Soc. **32** (1995), 205–234, DOI `10.1090/S0273-0979-1995-00593-8`.
* Bert Lindenhovius, Thomas Vetterlein, *A characterisation of orthomodular spaces by Sasaki
  maps*, arXiv:2207.09148 (2022) (source licensed under CC BY 4.0).
-/

public section

open MulOpposite Order StarAlgebra Submodule TauCeti OrthomodularSpace
open scoped ENNReal OrthomodularSpace lp

namespace PaperLib.OrthomodularSpace

universe u v

private lemma mem_closure_compl_iff {K : Type u} {H : Type v} [Ring K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} {han : IsAnisotropic h}
    {S : Set H} {x : H} :
    x ∈ (ClosedSubspace.closure h han S)ᶜ ↔ ∀ y ∈ S, h x y = 0 := by
  change x ∈ perpSubmodule h (perpSubmodule h (perpSubmodule h S : Set H) : Set H) ↔ _
  rw [perpSubmodule_perpSubmodule_perpSubmodule, mem_perpSubmodule_iff]

private lemma star_mul_self_eq_zero_iff {K : Type u} [DivisionRing K] [StarRing K] {a : K} :
    star a * a = 0 ↔ a = 0 := by rw [mul_eq_zero, star_eq_zero, or_self]

private structure OrthonormalSeq {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) where
  e : ℕ → H
  orth : Pairwise fun i j ↦ h (e i) (e j) = 0
  one : ∀ i, h (e i) (e i) = 1

private abbrev OrthonormalSeq.space {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} {hom : IsOrthomodular h} (s : OrthonormalSeq hom) :
    ClosedSubspace h hom.isAnisotropic :=
  ClosedSubspace.closure h hom.isAnisotropic (Set.range s.e)

private lemma OrthonormalSeq.mem {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} {hom : IsOrthomodular h} (s : OrthonormalSeq hom) (n : ℕ) :
    s.e n ∈ s.space :=
  ClosedSubspace.subset_closure (Set.range s.e) ⟨n, rfl⟩

private abbrev OrthonormalSeq.cone {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} {hom : IsOrthomodular h} (s : OrthonormalSeq hom) : Set K :=
  {a : K | ∃ z ∈ s.space, h z z = a}

private lemma OrthonormalSeq.charZero {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} {hom : IsOrthomodular h} (s : OrthonormalSeq hom) : CharZero K :=
  (unilateralShift_const_pairing_eq_zero hom s.e s.orth s.one).1

private lemma real_ringHom_eq_id (f : ℝ →+* ℝ) : f = RingHom.id ℝ := by
  ext x; change f x = x
  have hmono : Monotone f := fun a b hab ↦ by
    have hsub : f b - f a = f (Real.sqrt (b - a)) * f (Real.sqrt (b - a)) := by
      rw [← map_sub, ← map_mul, Real.mul_self_sqrt (sub_nonneg.mpr hab)]
    linarith [mul_self_nonneg (f (Real.sqrt (b - a)))]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt; linarith [hmono hq2.le, map_ratCast f q]
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt; linarith [hmono hq1.le, map_ratCast f q]

/-! ### Frobenius Classification and Classical Hilbert Space Isomorphism -/

section FrobeniusAndHilbert

private lemma selfAdjoint_realDivKind_eq_smul_one (k : RealDivKind) (z : k.Carrier)
    (hz : star z = z) : ∃ r : ℝ, z = r • (1 : k.Carrier) := by
  cases k with
  | real => exact ⟨z, by simp⟩
  | complex =>
    have him : z.im = 0 := by
      have h := congrArg Complex.im hz; simp only [Complex.star_def, Complex.conj_im] at h; linarith
    exact ⟨z.re, Complex.ext (by simp) (by simpa using him)⟩
  | quaternion =>
    refine ⟨z.re, ?_⟩
    have hI : z.imI = 0 := by have h := congrArg QuaternionAlgebra.imI hz; simp at h; linarith
    have hJ : z.imJ = 0 := by have h := congrArg QuaternionAlgebra.imJ hz; simp at h; linarith
    have hK : z.imK = 0 := by have h := congrArg QuaternionAlgebra.imK hz; simp at h; linarith
    ext <;> simp [hI, hJ, hK]

private lemma star_mul_self_carrier (k : RealDivKind) (a : k.Carrier) :
    star a * a = (‖a‖ ^ 2 : ℝ) • (1 : k.Carrier) := by
  cases k with
  | real => rw [star_trivial, Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_one, sq]
  | complex =>
    rw [Complex.real_smul, mul_one]; change starRingEnd ℂ a * a = ↑(‖a‖ ^ 2)
    rw [Complex.conj_mul', Complex.ofReal_pow]
  | quaternion =>
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]; ext <;> simp [sq]

private lemma eq_of_real_smul_one_eq (k : RealDivKind) {r₁ r₂ : ℝ}
    (hEq : r₁ • (1 : k.Carrier) = r₂ • (1 : k.Carrier)) : r₁ = r₂ := by
  have hn : ‖(r₁ - r₂) • (1 : k.Carrier)‖ = 0 := by rw [sub_smul, hEq, sub_self, norm_zero]
  have h1 : ‖(1 : k.Carrier)‖ = 1 := by cases k <;> simp
  rw [norm_smul, Real.norm_eq_abs, h1, mul_one, abs_eq_zero] at hn
  exact sub_eq_zero.mp hn

private lemma star_real_smul_one (k : RealDivKind) (r : ℝ) :
    star (r • (1 : k.Carrier)) = r • (1 : k.Carrier) := by cases k <;> simp

private lemma skew_dim_le_three {D : Type u} [DivisionRing D] [CharZero D] [StarRing D]
    [Algebra ℝ D] [StarModule ℝ D]
    (hsa : ∀ s : D, star s = s → ∃ r : ℝ, algebraMap ℝ D r = s)
    (htwo : ∀ a b : D, star a * a + star b * b = 0 → a = 0 ∧ b = 0)
    (V₀ : Submodule ℝ D) (hV₀ : ∀ z : D, z ∈ V₀ ↔ star z = -z)
    (b : Fin 4 → V₀) (hli : LinearIndependent ℝ b) : False := by
  have hunit : ∀ z ∈ V₀, z ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧ (c • z) * (c • z) = -1 := fun z hz hzne ↦ by
    obtain ⟨r, hr⟩ := hsa (z * z) (by rw [star_mul, (hV₀ z).mp hz, neg_mul_neg])
    have hr_neg : r < 0 := by
      by_contra hge; push Not at hge; let s := Real.sqrt r
      have hs_sa : star (algebraMap ℝ D s) = algebraMap ℝ D s := by
        rw [Algebra.algebraMap_eq_smul_one s, star_smul, star_trivial, star_one]
      have h0 : star (algebraMap ℝ D s) * algebraMap ℝ D s + star z * z = 0 := by
        rw [hs_sa, ← map_mul, Real.mul_self_sqrt hge, hr, (hV₀ z).mp hz, neg_mul, add_neg_cancel]
      exact hzne (htwo _ _ h0).2
    have hsq_pos : 0 < Real.sqrt (-r) := Real.sqrt_pos.mpr (by linarith)
    let c : ℝ := (Real.sqrt (-r))⁻¹; refine ⟨c, inv_ne_zero hsq_pos.ne', ?_⟩
    have hcr : (c * c) * r = -1 := by
      dsimp only [c]; field_simp [hsq_pos.ne']; rw [sq, Real.mul_self_sqrt (by linarith)]; ring
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← hr,
      Algebra.algebraMap_eq_smul_one r, smul_smul, hcr, neg_one_smul]
  have horth : ∀ u x : D, u ∈ V₀ → u * u = -1 → x ∈ V₀ →
      ∃ c : ℝ, x + c • u ∈ V₀ ∧ u * (x + c • u) = -((x + c • u) * u) :=
    fun u x huV hu2 hxV ↦ by
      obtain ⟨r, hr⟩ := hsa (u * x + x * u) (by
        rw [star_add, star_mul, star_mul, (hV₀ u).mp huV, (hV₀ x).mp hxV, neg_mul_neg,
          neg_mul_neg, add_comm])
      refine ⟨r / 2, V₀.add_mem hxV (V₀.smul_mem _ huV), eq_neg_of_add_eq_zero_left ?_⟩
      rw [mul_add, add_mul, add_add_add_comm, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        ← smul_add, hu2, ← neg_add, smul_neg, ← two_smul ℝ (1 : D), smul_smul,
        div_mul_cancel₀ _ two_ne_zero, ← Algebra.algebraMap_eq_smul_one, hr, add_neg_cancel]
  have hpres : ∀ v u x : D, v * u = -(u * v) → v * x = -(x * v) → ∀ c : ℝ,
      v * (x + c • u) = -((x + c • u) * v) := fun v u x hvu hvx c ↦ by
    rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hvx, hvu,
      smul_neg, neg_add]
  have hli4 : ∀ c₀ c₁ c₂ c₃ : ℝ,
      c₀ • (b 0).val + c₁ • (b 1).val + c₂ • (b 2).val + c₃ • (b 3).val = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := fun c₀ c₁ c₂ c₃ hsum ↦ by
    have hg := Fintype.linearIndependent_iff.mp hli ![c₀, c₁, c₂, c₃] <| Subtype.ext <| by
      rw [Fin.sum_univ_four]
      simp only [Submodule.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hsum
    exact ⟨hg 0, hg 1, hg 2, hg 3⟩
  have hw₀ : (b 0).val ≠ 0 := fun h0 ↦ one_ne_zero (hli4 1 0 0 0 (by simp [h0])).1
  obtain ⟨s₀, _, he₀_sq⟩ := hunit (b 0).val (b 0).property hw₀
  let e₀ : D := s₀ • (b 0).val; have he₀_V : e₀ ∈ V₀ := V₀.smul_mem s₀ (b 0).property
  obtain ⟨c₁₀, hw₁_V, ha₀₁⟩ := horth e₀ (b 1).val he₀_V he₀_sq (b 1).property
  let w₁ : D := (b 1).val + c₁₀ • e₀
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ one_ne_zero (hli4 (c₁₀ * s₀) 1 0 0 (by
    have h1 : w₁ = (c₁₀ * s₀) • (b 0).val + (1 : ℝ) • (b 1).val + (0 : ℝ) • (b 2).val +
        (0 : ℝ) • (b 3).val := by
      dsimp only [w₁, e₀]; simp only [one_smul, zero_smul, add_zero, smul_smul]; abel
    exact h1 ▸ h0)).2.1
  obtain ⟨s₁, _, he₁_sq⟩ := hunit w₁ hw₁_V hw₁_ne
  let e₁ : D := s₁ • w₁; have he₁_V : e₁ ∈ V₀ := V₀.smul_mem s₁ hw₁_V
  have he₀₁ : e₀ * e₁ = -(e₁ * e₀) := by
    change e₀ * (s₁ • w₁) = -(s₁ • w₁ * e₀)
    rw [Algebra.mul_smul_comm s₁ e₀ w₁, Algebra.smul_mul_assoc s₁ w₁ e₀, ha₀₁, smul_neg]
  obtain ⟨c₂₀, hp₂_V, hp₂_a₀⟩ := horth e₀ (b 2).val he₀_V he₀_sq (b 2).property
  obtain ⟨c₂₁, hw₂_V, ha₁₂⟩ := horth e₁ ((b 2).val + c₂₀ • e₀) he₁_V he₁_sq hp₂_V
  let w₂ : D := ((b 2).val + c₂₀ • e₀) + c₂₁ • e₁
  have ha₀₂ : e₀ * w₂ = -(w₂ * e₀) := hpres e₀ e₁ _ he₀₁ hp₂_a₀ c₂₁
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ one_ne_zero (hli4
    ((c₂₀ + c₂₁ * s₁ * c₁₀) * s₀) (c₂₁ * s₁) 1 0 (by
      have h1 : w₂ = ((c₂₀ + c₂₁ * s₁ * c₁₀) * s₀) • (b 0).val + (c₂₁ * s₁) • (b 1).val +
          (1 : ℝ) • (b 2).val + (0 : ℝ) • (b 3).val := by
        dsimp only [w₂, e₁, w₁, e₀]
        simp only [one_smul, zero_smul, add_zero, smul_add, smul_smul, add_mul, add_smul,
          mul_assoc]; abel
      exact h1 ▸ h0)).2.2.1
  obtain ⟨s₂, _, he₂_sq⟩ := hunit w₂ hw₂_V hw₂_ne
  let e₂ : D := s₂ • w₂; have he₂_V : e₂ ∈ V₀ := V₀.smul_mem s₂ hw₂_V
  have he₀₂ : e₀ * e₂ = -(e₂ * e₀) := by
    change e₀ * (s₂ • w₂) = -(s₂ • w₂ * e₀)
    rw [Algebra.mul_smul_comm s₂ e₀ w₂, Algebra.smul_mul_assoc s₂ w₂ e₀, ha₀₂, smul_neg]
  have he₁₂ : e₁ * e₂ = -(e₂ * e₁) := by
    change e₁ * (s₂ • w₂) = -(s₂ • w₂ * e₁)
    rw [Algebra.mul_smul_comm s₂ e₁ w₂, Algebra.smul_mul_assoc s₂ w₂ e₁, ha₁₂, smul_neg]
  obtain ⟨c₃₀, hq₁_V, hq₁_a₀⟩ := horth e₀ (b 3).val he₀_V he₀_sq (b 3).property
  obtain ⟨c₃₁, hq₂_V, hq₂_a₁⟩ := horth e₁ ((b 3).val + c₃₀ • e₀) he₁_V he₁_sq hq₁_V
  obtain ⟨c₃₂, _, ha₂₃⟩ := horth e₂ (((b 3).val + c₃₀ • e₀) + c₃₁ • e₁) he₂_V he₂_sq hq₂_V
  let w₃ : D := (((b 3).val + c₃₀ • e₀) + c₃₁ • e₁) + c₃₂ • e₂
  have ha₀₃ : e₀ * w₃ = -(w₃ * e₀) := hpres e₀ e₂ _ he₀₂ (hpres e₀ e₁ _ he₀₁ hq₁_a₀ c₃₁) c₃₂
  have ha₁₃ : e₁ * w₃ = -(w₃ * e₁) := hpres e₁ e₂ _ he₁₂ hq₂_a₁ c₃₂
  have hw₃_ne : w₃ ≠ 0 := fun h0 ↦ one_ne_zero (hli4
    ((c₃₀ + c₃₁ * s₁ * c₁₀ + c₃₂ * s₂ * (c₂₀ + c₂₁ * s₁ * c₁₀)) * s₀)
    (c₃₁ * s₁ + c₃₂ * s₂ * (c₂₁ * s₁)) (c₃₂ * s₂) 1 (by
      have h1 : w₃ = ((c₃₀ + c₃₁ * s₁ * c₁₀ + c₃₂ * s₂ * (c₂₀ + c₂₁ * s₁ * c₁₀)) * s₀) • (b 0).val +
          (c₃₁ * s₁ + c₃₂ * s₂ * (c₂₁ * s₁)) • (b 1).val +
          (c₃₂ * s₂) • (b 2).val + (1 : ℝ) • (b 3).val := by
        dsimp only [w₃, e₂, w₂, e₁, w₁, e₀]
        simp only [one_smul, smul_add, smul_smul, add_mul, mul_add, add_smul, mul_assoc]; abel
      exact h1 ▸ h0)).2.2.2
  let z : D := e₀ * e₁ * e₂
  have h210 : e₂ * e₁ * e₀ = -z := by
    change e₂ * e₁ * e₀ = -(e₀ * e₁ * e₂)
    have h21 : e₂ * e₁ = -(e₁ * e₂) := eq_neg_of_add_eq_zero_left (by rw [he₁₂, add_neg_cancel])
    have h20 : e₂ * e₀ = -(e₀ * e₂) := eq_neg_of_add_eq_zero_left (by rw [he₀₂, add_neg_cancel])
    have h10 : e₁ * e₀ = -(e₀ * e₁) := eq_neg_of_add_eq_zero_left (by rw [he₀₁, add_neg_cancel])
    rw [h21, neg_mul, mul_assoc, h20, mul_neg, neg_neg, ← mul_assoc, h10, neg_mul]
  have hz_sa : star z = z := by
    calc star z = star e₂ * (star e₁ * star e₀) := by
          change star (e₀ * e₁ * e₂) = _; rw [star_mul, star_mul]
      _ = -(e₂ * e₁ * e₀) := by
          rw [(hV₀ _).mp he₂_V, (hV₀ _).mp he₁_V, (hV₀ _).mp he₀_V, neg_mul_neg, neg_mul, mul_assoc]
      _ = z := by rw [h210, neg_neg]
  obtain ⟨r, hr⟩ := hsa z hz_sa
  have hcomm : z * w₃ = w₃ * z := by rw [← hr]; exact Algebra.commutes r w₃
  have hanticomm : z * w₃ = -(w₃ * z) := by
    change (e₀ * e₁ * e₂) * w₃ = -(w₃ * (e₀ * e₁ * e₂))
    rw [mul_assoc (e₀ * e₁), ha₂₃, mul_neg, ← mul_assoc (e₀ * e₁), mul_assoc e₀, ha₁₃, mul_neg,
      neg_mul, neg_neg, ← mul_assoc e₀, ha₀₃, neg_mul, neg_mul, mul_assoc w₃ e₀ e₁,
      mul_assoc w₃ (e₀ * e₁) e₂]
  have h2z : (2 : D) * (w₃ * z) = 0 := by
    rw [two_mul]
    conv_lhs => lhs; rw [← hcomm, hanticomm]
    exact neg_add_cancel (w₃ * z)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h2z).resolve_left two_ne_zero) with hw0 | hz0
  · exact hw₃_ne hw0
  · have hz_inv : z * (-z) = -1 := by
      rw [← h210]
      change ((e₀ * e₁) * e₂) * ((e₂ * e₁) * e₀) = -1
      rw [← mul_assoc ((e₀ * e₁) * e₂) (e₂ * e₁) e₀, ← mul_assoc ((e₀ * e₁) * e₂) e₂ e₁,
        mul_assoc (e₀ * e₁) e₂ e₂, he₂_sq, mul_neg, mul_one, neg_mul, neg_mul,
        mul_assoc e₀ e₁ e₁, he₁_sq, mul_neg, mul_one, neg_mul, neg_neg, he₀_sq]
    rw [hz0, zero_mul] at hz_inv; exact one_ne_zero (neg_eq_zero.mp hz_inv.symm)

private def Rescaled (K : Type u) : Type u := K

private lemma frobenius_and_central_scale {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) (u : ℕ → H)
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise fun i j ↦ h (u i) (u j) = 0)
    (hu_eq : ∀ i, h (u i) (u i) = h (u 0) (u 0)) :
    ∃ (k : RealDivKind) (φ : k.Carrier ≃⋆+* K) (r₀ : ℝ),
      r₀ ≠ 0 ∧ h (u 0) (u 0) = φ (r₀ • 1) ∧ ∀ a : K, h (u 0) (u 0) * a = a * h (u 0) (u 0) := by
  let γ₀ : K := h (u 0) (u 0)
  have hγ₀_ne : γ₀ ≠ 0 := fun h0 ↦ hu_ne 0 (hom.isAnisotropic (u 0) h0)
  have hγ₀_sa : star γ₀ = γ₀ := h.star_apply (u 0) (u 0)
  let s₁ (a : K) : K := γ₀⁻¹ * star a * γ₀
  have hs₁_inv : Function.Involutive s₁ := fun a ↦ by
    dsimp only [s₁]; rw [star_mul, star_mul, star_star, star_inv₀, hγ₀_sa]
    rw [← mul_assoc γ₀⁻¹ γ₀ (a * γ₀⁻¹), inv_mul_cancel₀ hγ₀_ne, one_mul, mul_assoc,
      inv_mul_cancel₀ hγ₀_ne, mul_one]
  have hs₁_mul : ∀ a b : K, s₁ (a * b) = s₁ b * s₁ a := fun a b ↦ by
    dsimp only [s₁]; rw [star_mul]
    calc γ₀⁻¹ * (star b * star a) * γ₀
        = (γ₀⁻¹ * star b) * (γ₀ * γ₀⁻¹) * star a * γ₀ := by
          rw [mul_inv_cancel₀ hγ₀_ne, mul_one, mul_assoc γ₀⁻¹ (star b) (star a)]
      _ = (γ₀⁻¹ * star b * γ₀) * (γ₀⁻¹ * star a * γ₀) := by
          rw [← mul_assoc (γ₀⁻¹ * star b) γ₀ γ₀⁻¹, mul_assoc (γ₀⁻¹ * star b * γ₀) γ₀⁻¹ (star a),
            mul_assoc (γ₀⁻¹ * star b * γ₀) (γ₀⁻¹ * star a) γ₀]
  have hs₁_add : ∀ a b : K, s₁ (a + b) = s₁ a + s₁ b := fun a b ↦ by
    dsimp only [s₁]; rw [star_add, mul_add, add_mul]
  let _ : DivisionRing (Rescaled K) := inferInstanceAs (DivisionRing K)
  let _ : Module (Rescaled K)ᵐᵒᵖ H := inferInstanceAs (Module Kᵐᵒᵖ H)
  let _ : StarRing (Rescaled K) :=
    { star := s₁, star_involutive := hs₁_inv, star_mul := hs₁_mul, star_add := hs₁_add }
  let h₁ : StarHermitianForm (Rescaled K) H := {
    toFun := fun x y ↦ (γ₀⁻¹ * h x y : K)
    map_add_right' := fun x y₁ y₂ ↦ by
      change (γ₀⁻¹ * h x (y₁ + y₂) : K) = γ₀⁻¹ * h x y₁ + γ₀⁻¹ * h x y₂; rw [h.add_right, mul_add]
    map_op_smul_right' := fun x y a ↦ by
      let aK : K := a
      change γ₀⁻¹ * h x (op aK • y) = (γ₀⁻¹ * h x y) * aK; rw [h.op_smul_right, mul_assoc]
    star_apply' := fun x y ↦ by
      change s₁ (γ₀⁻¹ * h x y) = γ₀⁻¹ * h y x; dsimp only [s₁]
      rw [star_mul, h.star_apply, star_inv₀, hγ₀_sa]
      calc γ₀⁻¹ * (h y x * γ₀⁻¹) * γ₀ = γ₀⁻¹ * h y x * (γ₀⁻¹ * γ₀) := by
            rw [← mul_assoc γ₀⁻¹ (h y x) γ₀⁻¹, mul_assoc (γ₀⁻¹ * h y x) γ₀⁻¹ γ₀]
        _ = γ₀⁻¹ * h y x := by rw [inv_mul_cancel₀ hγ₀_ne, mul_one]
  }
  have hh₁_zero : ∀ x y : H, h₁ x y = 0 ↔ h x y = 0 := fun x y ↦ by
    change (γ₀⁻¹ * h x y : K) = 0 ↔ h x y = 0
    rw [mul_eq_zero, or_iff_right (inv_ne_zero hγ₀_ne)]
  have hperp_eq : ∀ S : Set H, (perpSubmodule h₁ S : Set H) = (perpSubmodule h S : Set H) :=
    fun S ↦ by ext x; simp only [SetLike.mem_coe, mem_perpSubmodule_iff, hh₁_zero]
  have hom₁ : IsOrthomodular h₁ := by
    refine ⟨fun x hx ↦ hom.isAnisotropic x ((hh₁_zero x x).mp hx), fun M hM ↦ ?_⟩
    let M' : Submodule Kᵐᵒᵖ H := {
      carrier := M
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      smul_mem' := fun c x hx ↦ M.smul_mem (op (c.unop : Rescaled K)) hx
    }
    have hM' : IsClosedSubmodule h M' := SetLike.coe_injective <| by
      change (perpSubmodule h (perpSubmodule h (M : Set H) : Set H) : Set H) = (M : Set H)
      rw [← hperp_eq, ← hperp_eq, hM]
    rw [eq_top_iff]; intro x _
    obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp
      (by rw [hom.sup_perp_eq_top hM']; trivial : x ∈ M' ⊔ perpSubmodule h (M' : Set H))
    exact Submodule.add_mem _ (Submodule.mem_sup_left hm)
      (Submodule.mem_sup_right
        (by change n ∈ (perpSubmodule h₁ (M : Set H) : Set H); rwa [hperp_eq]))
  let os₁ : OrthonormalSeq hom₁ := ⟨u, fun {_ _} hij ↦ (hh₁_zero _ _).mpr (hu_orth hij),
    fun i ↦ by change (γ₀⁻¹ * h (u i) (u i) : K) = 1; rw [hu_eq i, inv_mul_cancel₀ hγ₀_ne]⟩
  let _ : CharZero (Rescaled K) := os₁.charZero
  obtain ⟨ι, ⟨hι_sa, hι_cent, _, htwo_pos⟩, _⟩ :=
    exists_central_real_starAlg hom₁ os₁.e os₁.orth os₁.one
  let _ : Algebra ℝ (Rescaled K) := RingHom.toAlgebra' ι hι_cent
  have halg_eq : algebraMap ℝ (Rescaled K) = ι := RingHom.algebraMap_toAlgebra' ι hι_cent
  let _ : StarModule ℝ (Rescaled K) := ⟨fun r a ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, halg_eq, star_mul, (hι_sa (ι r)).mpr ⟨r, rfl⟩,
      star_trivial r, ← hι_cent]⟩
  let V₀ : Submodule ℝ (Rescaled K) := {
    carrier := {z : Rescaled K | star z = -z}
    add_mem' := fun {a b} ha hb ↦ by change star (a + b) = _; rw [star_add, ha, hb, neg_add]
    zero_mem' := by change star (0 : Rescaled K) = -0; rw [star_zero, neg_zero]
    smul_mem' := fun r {a} ha ↦ by
      change star (r • a) = -(r • a); rw [star_smul, star_trivial r, ha, smul_neg]
  }
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex ℝ V₀) := by
    by_contra hinf
    let _ : Infinite (Module.Basis.ofVectorSpaceIndex ℝ V₀) := not_finite_iff_infinite.mp hinf
    let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ V₀)
    let b4 : Fin 4 → V₀ := fun j ↦ Module.Basis.ofVectorSpace ℝ V₀ (emb j.val)
    have hli4 : LinearIndependent ℝ b4 :=
      (Module.Basis.ofVectorSpace ℝ V₀).linearIndependent.comp
        (fun j : Fin 4 ↦ emb j.val) (fun _ _ hij ↦ Fin.ext (emb.injective hij))
    exact skew_dim_le_three (fun s hs ↦ by rw [halg_eq]; exact (hι_sa s).mp hs) htwo_pos
      V₀ (fun _ ↦ Iff.rfl) b4 hli4
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℝ V₀) := Fintype.ofFinite _
  let _ : Module.Finite ℝ V₀ := Module.Finite.of_basis (Module.Basis.ofVectorSpace ℝ V₀)
  let _ : Module.Finite ℝ (ℝ × V₀) := inferInstance
  let spanMap : ℝ × V₀ →ₗ[ℝ] Rescaled K := {
    toFun := fun p ↦ algebraMap ℝ (Rescaled K) p.1 + p.2.val
    map_add' := fun p q ↦ by dsimp; rw [map_add]; abel
    map_smul' := fun r p ↦ by
      dsimp; rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul, smul_add]
  }
  have hspan_surj : Function.Surjective spanMap := fun x ↦ by
    obtain ⟨r, hr⟩ := (hι_sa (x + star x)).mp (by rw [star_add, star_star, add_comm])
    let v : V₀ := ⟨(1 / 2 : ℝ) • (x - star x), by
      change star _ = _; rw [star_smul, star_trivial, star_sub, star_star, ← smul_neg, neg_sub]⟩
    refine ⟨(r / 2, v), ?_⟩
    dsimp only [spanMap, v, LinearMap.coe_mk, AddHom.coe_mk]
    have hxr : algebraMap ℝ (Rescaled K) (r / 2) = (1 / 2 : ℝ) • (x + star x) := by
      rw [show r / 2 = (1 / 2 : ℝ) * r by ring, map_mul, halg_eq, hr, ← halg_eq, ← Algebra.smul_def]
    rw [hxr, ← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]; norm_num
  let _ : FiniteDimensional ℝ (Rescaled K) := Module.Finite.of_surjective spanMap hspan_surj
  have hk_ex : ∃ (k : RealDivKind), Nonempty (k.Carrier ≃⋆+* Rescaled K) := by
    rcases DivisionRing.exists_starAlgEquiv_real_complex_or_quaternion (Rescaled K) htwo_pos with
      hR | hC | hH
    · cases hR with | intro e =>
        exact ⟨.real, ⟨{ e.symm.toRingEquiv with map_star' := map_star e.symm }⟩⟩
    · cases hC with | intro e =>
        exact ⟨.complex, ⟨{ e.symm.toRingEquiv with map_star' := map_star e.symm }⟩⟩
    · cases hH with | intro e =>
        exact ⟨.quaternion, ⟨{ e.symm.toRingEquiv with map_star' := map_star e.symm }⟩⟩
  obtain ⟨k, ⟨φ₁⟩⟩ := hk_ex
  have hγ₀_s1 : s₁ γ₀ = γ₀ := by dsimp only [s₁]; rw [hγ₀_sa, inv_mul_cancel₀ hγ₀_ne, one_mul]
  obtain ⟨r_cent, hr_cent⟩ := (hι_sa (γ₀ : Rescaled K)).mp hγ₀_s1
  have hγ₀_comm : ∀ a : K, γ₀ * a = a * γ₀ := fun a ↦ by
    have hc := hι_cent r_cent (a : Rescaled K); rw [hr_cent] at hc; exact hc
  have hs₁_eq : ∀ a : K, s₁ a = star a := fun a ↦ by
    dsimp only [s₁]
    rw [mul_assoc, ← hγ₀_comm (star a), ← mul_assoc, inv_mul_cancel₀ hγ₀_ne, one_mul]
  let φ : k.Carrier ≃⋆+* K := {
    toFun := fun x ↦ (φ₁ x : K)
    invFun := fun y ↦ φ₁.symm (y : Rescaled K)
    left_inv := φ₁.left_inv
    right_inv := φ₁.right_inv
    map_mul' := φ₁.map_mul'
    map_add' := φ₁.map_add'
    map_star' := fun x ↦ (φ₁.map_star' x).trans (hs₁_eq (φ₁ x))
  }
  obtain ⟨r₀, hr₀⟩ :=
    selfAdjoint_realDivKind_eq_smul_one k (φ.symm γ₀) (by rw [← map_star, hγ₀_sa])
  have hγ₀_φ : γ₀ = φ (r₀ • 1) := by rw [← hr₀, φ.apply_symm_apply]
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hγ₀_ne (by rw [hγ₀_φ, h0, zero_smul, map_zero])
  exact ⟨k, φ, r₀, hr₀_ne, hγ₀_φ, hγ₀_comm⟩

/-- **Frobenius classification of Solèr division `*`-rings**: if an orthomodular space `(K, H, h)`
admits a sequence `u : ℕ → H` of nonzero pairwise orthogonal vectors with equal self-pairings
`h (u i) (u i) = h (u 0) (u 0)`, then `(K, star)` is `*`-ring isomorphic to `ℝ`, `ℂ`, or `ℍ[ℝ]`
(`k.Carrier` for some `k : StarAlgebra.RealDivKind`). -/
theorem exists_realDivKind_starRingEquiv {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) (u : ℕ → H)
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise fun i j ↦ h (u i) (u j) = 0)
    (hu_eq : ∀ i, h (u i) (u i) = h (u 0) (u 0)) :
    ∃ (k : RealDivKind), Nonempty (k.Carrier ≃⋆+* K) := by
  obtain ⟨k, φ, _⟩ := frobenius_and_central_scale hom u hu_ne hu_orth hu_eq
  exact ⟨k, ⟨φ⟩⟩

private lemma real_ringHom_carrier_apply (k : RealDivKind) (ι₀ : ℝ →+* k.Carrier)
    (hsa : ∀ s : k.Carrier, star s = s ↔ ∃ r : ℝ, ι₀ r = s) (r : ℝ) :
    ι₀ r = r • (1 : k.Carrier) := by
  have hex : ∀ x : ℝ, ∃ y : ℝ, ι₀ x = y • (1 : k.Carrier) := fun x ↦
    selfAdjoint_realDivKind_eq_smul_one k (ι₀ x) ((hsa (ι₀ x)).mpr ⟨x, rfl⟩)
  choose g hg using hex
  let gHom : ℝ →+* ℝ := {
    toFun := g
    map_one' := eq_of_real_smul_one_eq k (by rw [← hg 1, map_one, one_smul])
    map_mul' := fun x y ↦ eq_of_real_smul_one_eq k (by
      rw [← hg (x * y), map_mul, hg x, hg y, smul_mul_assoc, one_mul, smul_smul])
    map_zero' := eq_of_real_smul_one_eq k (by rw [← hg 0, map_zero, zero_smul])
    map_add' := fun x y ↦ eq_of_real_smul_one_eq k (by
      rw [← hg (x + y), map_add, hg x, hg y, add_smul])
  }
  have hgr : g r = r := DFunLike.congr_fun (real_ringHom_eq_id gHom) r
  rw [hg r, hgr]

private theorem exists_hilbertForm_iso_orthonormal (k : RealDivKind) {H₀ : Type v}
    [AddCommGroup H₀] [Module k.Carrierᵐᵒᵖ H₀] {h₀ : StarHermitianForm k.Carrier H₀}
    (hom₀ : IsOrthomodular h₀) (u : ℕ → H₀)
    (hu_orth : Pairwise fun i j ↦ h₀ (u i) (u j) = 0) (hu_one : ∀ i, h₀ (u i) (u i) = 1) :
    ∃ (ι : Type v) (Ψ : H₀ ≃+ lp (fun _ : ι ↦ k.Carrier) 2),
      Infinite ι ∧ (∀ (a : k.Carrier) (y : H₀), Ψ (op a • y) = op a • Ψ y) ∧
      ∀ y z : H₀, h₀ y z = hilbertForm k ι (Ψ y) (Ψ z) := by
  have hcone_iff : ∀ (s : OrthonormalSeq hom₀) (r : ℝ),
      0 ≤ r ↔ r • (1 : k.Carrier) ∈ s.cone := fun s r ↦ by
    obtain ⟨ι_f, ⟨hsa_f, _, hpos_f, _⟩, _⟩ :=
      exists_central_real_starAlg hom₀ s.e s.orth s.one
    rw [hpos_f r, real_ringHom_carrier_apply k ι_f hsa_f r]
  choose q₀ hq₀ using fun x : H₀ ↦
    selfAdjoint_realDivKind_eq_smul_one k (h₀ x x) (h₀.star_apply x x)
  let osu : OrthonormalSeq hom₀ := ⟨u, hu_orth, hu_one⟩
  have hq₀_nonneg : ∀ x : H₀, 0 ≤ q₀ x := fun x ↦ by
    have hE_nn : ∀ z ∈ osu.space, 0 ≤ q₀ z := fun z hz ↦
      (hcone_iff osu (q₀ z)).mpr ⟨z, hz, hq₀ z⟩
    have hEc_nn : ∀ y ∈ osu.spaceᶜ, 0 ≤ q₀ y := fun y hy ↦ by
      by_contra hlt; push Not at hlt
      let s : ℝ := Real.sqrt (-q₀ y); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      let w : H₀ := op (s • (1 : k.Carrier)) • u 0 + y
      have hu0_y : h₀ (u 0) y = 0 := (apply_eq_zero_comm h₀).mp (hy (u 0) (osu.mem 0))
      have hww : h₀ w w = 0 := by
        dsimp only [w]
        have hcross1 : h₀ (op (s • (1 : k.Carrier)) • u 0) y = 0 := by
          rw [h₀.op_smul_left, hu0_y, mul_zero]
        have hself1 : h₀ (op (s • (1 : k.Carrier)) • u 0) (op (s • (1 : k.Carrier)) • u 0) =
            (s * s) • (1 : k.Carrier) := by
          rw [h₀.op_smul_left, h₀.op_smul_right, hu_one 0, one_mul, star_real_smul_one,
            smul_mul_assoc, one_mul, smul_smul]
        rw [h₀.add_left, h₀.add_right, h₀.add_right, hcross1,
          (apply_eq_zero_comm h₀).mp hcross1, add_zero, zero_add, hself1,
          Real.mul_self_sqrt (by linarith), hq₀ y, ← add_smul, neg_add_cancel, zero_smul]
      have hpair : h₀ (u 0) w = s • (1 : k.Carrier) := by
        dsimp only [w]; rw [h₀.add_right, h₀.op_smul_right, hu_one 0, one_mul, hu0_y, add_zero]
      rw [hom₀.isAnisotropic w hww, h₀.zero_right] at hpair
      exact hs_pos.ne' (eq_of_real_smul_one_eq k (hpair.symm.trans (zero_smul ℝ 1).symm))
    let p : H₀ := hom₀.orthoProj osu.space x; let y : H₀ := x - p
    have hpy : h₀ p y = 0 := (apply_eq_zero_comm h₀).mp
      (hom₀.sub_orthoProj_mem_compl osu.space x p (hom₀.orthoProj_mem osu.space x))
    have hsum_q : q₀ x = q₀ p + q₀ y := eq_of_real_smul_one_eq k <| by
      rw [← hq₀ x, add_smul, ← hq₀ p, ← hq₀ y]; conv_lhs => rw [← add_sub_cancel p x]
      rw [h₀.add_left, h₀.add_right, h₀.add_right, hpy, (apply_eq_zero_comm h₀).mp hpy,
        add_zero, zero_add]
    linarith [hE_nn p (hom₀.orthoProj_mem osu.space x),
      hEc_nn y (hom₀.sub_orthoProj_mem_compl osu.space x)]
  let IsON (S : Set H₀) : Prop := (∀ x ∈ S, h₀ x x = 1) ∧ S.Pairwise fun x y ↦ h₀ x y = 0
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    by_contra hne; have h0 : h₀ (u i) (u j) = 0 := hu_orth hne
    rw [hij, hu_one j] at h0; exact one_ne_zero h0
  obtain ⟨B, huB, hB_max⟩ := zorn_subset_nonempty {S : Set H₀ | IsON S}
    (fun C hC hchain _ ↦ ⟨⋃₀ C, ⟨by rintro x ⟨S, hS, hx⟩; exact (hC hS).1 x hx, by
      rintro x ⟨Sx, hSx, hx⟩ y ⟨Sy, hSy, hy⟩ hxy
      rcases hchain.total hSx hSy with hle | hle
      · exact (hC hSy).2 (hle hx) hy hxy
      · exact (hC hSx).2 hx (hle hy) hxy⟩, fun S hS ↦ Set.subset_sUnion_of_mem hS⟩)
    (Set.range u) ⟨by rintro _ ⟨i, rfl⟩; exact hu_one i, by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hu_orth fun hEq ↦ hne (congrArg u hEq)⟩
  have hB_on : IsON B := hB_max.prop; let ι : Type v := B
  have hι_inf : Infinite ι := Infinite.of_injective (fun n : ℕ ↦ (⟨u n, huB ⟨n, rfl⟩⟩ : ι))
    fun _ _ hij ↦ hu_inj (congrArg Subtype.val hij)
  have hB_perp : ∀ v : H₀, (∀ b : ι, h₀ b.val v = 0) → v = 0 := fun v hv ↦ by
    by_contra hv_ne
    have hqv_pos : 0 < q₀ v := lt_of_le_of_ne (hq₀_nonneg v) fun h0 ↦ hv_ne <|
      hom₀.isAnisotropic v (by rw [hq₀ v, ← h0, zero_smul])
    let c : ℝ := (Real.sqrt (q₀ v))⁻¹; let v₁ : H₀ := op (c • (1 : k.Carrier)) • v
    have hv₁_one : h₀ v₁ v₁ = 1 := by
      dsimp only [v₁]; rw [h₀.op_smul_left, h₀.op_smul_right, hq₀ v, star_real_smul_one,
        smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, smul_smul, smul_smul,
        show c * q₀ v * c = 1 by
          dsimp only [c]; field_simp [(Real.sqrt_pos.mpr hqv_pos).ne']
          rw [sq, Real.mul_self_sqrt hqv_pos.le], one_smul]
    have hv₁_not : v₁ ∉ B := fun hmem ↦ one_ne_zero <| by
      rw [← hv₁_one]; dsimp only [v₁]; rw [h₀.op_smul_right, hv ⟨v₁, hmem⟩, zero_mul]
    have hins_on : IsON (insert v₁ B) := ⟨by
      rintro x (rfl | hx); · exact hv₁_one
      · exact hB_on.1 x hx, by
      rintro x (rfl | hx) y (rfl | hy) hne
      · exact (hne rfl).elim
      · exact (apply_eq_zero_comm h₀).mp
          (by dsimp only [v₁]; rw [h₀.op_smul_right, hv ⟨y, hy⟩, zero_mul])
      · dsimp only [v₁]; rw [h₀.op_smul_right, hv ⟨x, hx⟩, zero_mul]
      · exact hB_on.2 hx hy hne⟩
    exact hv₁_not (hB_max.eq_of_subset hins_on (Set.subset_insert v₁ B) ▸ Set.mem_insert v₁ B)
  have hbessel : ∀ (y : H₀) (F : Finset ι), ∑ b ∈ F, ‖h₀ b.val y‖ ^ 2 ≤ q₀ y := fun y F ↦ by
    classical
    let sF : H₀ := ∑ b ∈ F, op (h₀ b.val y) • b.val; let rem : H₀ := y - sF
    have hb_sF : ∀ b ∈ F, h₀ b.val sF = h₀ b.val y := fun b hb ↦ by
      dsimp only [sF]; rw [h₀.sum_right, Finset.sum_eq_single b
        (fun b' _ hbb' ↦ by
          rw [h₀.op_smul_right,
            hB_on.2 b.property b'.property (Subtype.coe_ne_coe.mpr hbb'.symm), zero_mul])
        (fun hnot ↦ (hnot hb).elim), h₀.op_smul_right, hB_on.1 b.val b.property, one_mul]
    have hsF_rem : h₀ sF rem = 0 := by
      dsimp only [sF, rem]; rw [h₀.sum_left]; exact Finset.sum_eq_zero fun b hb ↦ by
        rw [h₀.op_smul_left, h₀.sub_right, hb_sF b hb, sub_self, mul_zero]
    have hsF_self : h₀ sF sF = (∑ b ∈ F, ‖h₀ b.val y‖ ^ 2) • (1 : k.Carrier) := by
      dsimp only [sF]; rw [h₀.sum_left, Finset.sum_smul]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [h₀.op_smul_left, hb_sF b hb, star_mul_self_carrier]
    have hpyth : q₀ y = (∑ b ∈ F, ‖h₀ b.val y‖ ^ 2) + q₀ rem := eq_of_real_smul_one_eq k <| by
      rw [← hq₀ y, add_smul, ← hsF_self, ← hq₀ rem]; conv_lhs => rw [← add_sub_cancel sF y]
      rw [h₀.add_left, h₀.add_right, h₀.add_right, hsF_rem, (apply_eq_zero_comm h₀).mp hsF_rem,
        add_zero, zero_add]
    linarith [hq₀_nonneg rem]
  let Ψ : H₀ →+ lp (fun _ : ι ↦ k.Carrier) 2 := {
    toFun := fun y ↦ ⟨fun b ↦ h₀ b.val y, memℓp_gen' (C := q₀ y) fun F ↦ by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hbessel y F⟩
    map_zero' := DFunLike.ext _ _ fun b ↦ h₀.zero_right b.val
    map_add' := fun y₁ y₂ ↦ DFunLike.ext _ _ fun b ↦ h₀.add_right b.val y₁ y₂
  }
  have hΨ_smul : ∀ (a : k.Carrier) (y : H₀), Ψ (op a • y) = op a • Ψ y := fun a y ↦
    DFunLike.ext _ _ fun b ↦ h₀.op_smul_right b.val y a
  have hΨ_inj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).mpr fun y hy ↦
    hB_perp y fun b ↦ DFunLike.congr_fun hy b
  have hΨ_norm_le : ∀ y : H₀, ‖Ψ y‖ ^ 2 ≤ q₀ y := fun y ↦ by
    have hsum : HasSum (fun b : ι ↦ ‖(Ψ y) b‖ ^ 2) (‖Ψ y‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (Ψ y)
    change HasSum (fun b : ι ↦ ‖h₀ b.val y‖ ^ 2) (‖Ψ y‖ ^ 2) at hsum
    rw [← hsum.tsum_eq]; exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (hbessel y)
  have hΨ_surj_and_le : ∀ c : lp (fun _ : ι ↦ k.Carrier) 2,
      ∃ y : H₀, Ψ y = c ∧ q₀ y ≤ ‖c‖ ^ 2 := fun c ↦ by
    classical
    have hc_sum : ∀ F : Finset ι, ∑ b ∈ F, ‖c b‖ ^ 2 ≤ ‖c‖ ^ 2 := fun F ↦ by
      have hsum : HasSum (fun b : ι ↦ ‖c b‖ ^ 2) (‖c‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
      rw [← hsum.tsum_eq]; exact Summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _) hsum.summable
    let S_supp : Set ι := {b : ι | c b ≠ 0}
    have hS_cnt : S_supp.Countable := by
      have hsub : S_supp ⊆ ⋃ m : ℕ, {b : ι | 1 / (m + 1 : ℝ) ≤ ‖c b‖ ^ 2} := fun b hb ↦ by
        have hpos : 0 < ‖c b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / ‖c b‖ ^ 2)
        exact Set.mem_iUnion.mpr ⟨m, (div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)).mpr
          (by nlinarith [(div_lt_iff₀ hpos).mp hm])⟩
      refine Set.Countable.mono hsub (Set.countable_iUnion fun m ↦ Set.Finite.countable ?_)
      by_contra hinf
      obtain ⟨M, hM⟩ := exists_nat_gt ((m + 1 : ℝ) * ‖c‖ ^ 2)
      obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
      have hlo : ((M + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℝ)) ≤ ∑ b ∈ F, ‖c b‖ ^ 2 := by
        rw [← hF_card, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun b hb ↦ hF_sub hb
      have hm1_pos : (0 : ℝ) < m + 1 := by positivity
      have hmul_le := mul_le_mul_of_nonneg_left (hlo.trans (hc_sum F)) hm1_pos.le
      rw [← mul_assoc, mul_comm (m + 1 : ℝ), mul_assoc, mul_one_div_cancel hm1_pos.ne', mul_one]
        at hmul_le
      push_cast at hmul_le; linarith
    let _ : Countable S_supp := hS_cnt.to_subtype
    obtain ⟨g_inj, hg_inj⟩ := Countable.exists_injective_nat S_supp
    let nextElem (L : List ι) : ι :=
      if hex : ∃ b : S_supp, g_inj b = L.length ∧ b.val ∉ L.toFinset then (Classical.choose hex).val
      else Classical.choose (Infinite.exists_notMem_finset L.toFinset)
    have hnext_not : ∀ L : List ι, nextElem L ∉ L.toFinset := fun L ↦ by
      dsimp only [nextElem]; split_ifs with hex
      · exact (Classical.choose_spec hex).2
      · exact Classical.choose_spec (Infinite.exists_notMem_finset L.toFinset)
    let βList : ℕ → List ι := Nat.rec [] (fun _ L ↦ L ++ [nextElem L])
    have hβ_len : ∀ n, (βList n).length = n := fun n ↦ by
      induction n with | zero => rfl | succ n ih => simp [βList, ih]
    let β : ℕ → ι := fun n ↦ nextElem (βList n)
    have hβ_mem_iff : ∀ (n : ℕ) (x : ι), x ∈ (βList n).toFinset ↔ ∃ m < n, β m = x := fun n x ↦ by
      induction n with
      | zero => simp [βList]
      | succ n ih =>
        simp only [βList, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.insert_empty, Finset.mem_union, Finset.mem_singleton, ih]
        exact ⟨fun h ↦ h.elim (fun ⟨m, hm, hmx⟩ ↦ ⟨m, by omega, hmx⟩)
            (fun hx ↦ ⟨n, by omega, hx.symm⟩),
          fun ⟨m, hm, hmx⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hm).elim
            (fun hlt ↦ Or.inl ⟨m, hlt, hmx⟩) (fun heq ↦ Or.inr (heq ▸ hmx.symm))⟩
    have hβ_inj : Function.Injective β := fun m n hmn ↦ by
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact (hnext_not (βList n) ((hβ_mem_iff n (β n)).mpr ⟨m, hlt, hmn⟩)).elim
      · rfl
      · exact (hnext_not (βList m) ((hβ_mem_iff m (β m)).mpr ⟨n, hgt, hmn.symm⟩)).elim
    have hβ_supp : ∀ b : ι, c b ≠ 0 → ∃ n, β n = b := fun b hb ↦ by
      let sb : S_supp := ⟨b, hb⟩; let n := g_inj sb
      by_cases hmem : b ∈ (βList n).toFinset
      · obtain ⟨m, _, hm⟩ := (hβ_mem_iff n b).mp hmem; exact ⟨m, hm⟩
      · have hex : ∃ s : S_supp, g_inj s = (βList n).length ∧ s.val ∉ (βList n).toFinset :=
          ⟨sb, (hβ_len n).symm, hmem⟩
        exact ⟨n, by
          dsimp only [β, nextElem]; split_ifs
          exact congrArg Subtype.val (hg_inj ((Classical.choose_spec hex).1.trans (hβ_len n)))⟩
    let ph (n : ℕ) : k.Carrier := if c (β n) = 0 then 1 else (‖c (β n)‖⁻¹ : ℝ) • c (β n)
    have hph_unit : ∀ n, star (ph n) * ph n = 1 := fun n ↦ by
      dsimp only [ph]; split_ifs with hz; · rw [star_one, mul_one]
      · rw [star_mul_self_carrier, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_pow, one_smul]
    have hph_unit_r : ∀ n, ph n * star (ph n) = 1 := fun n ↦ mul_eq_one_comm.mp (hph_unit n)
    have hph_rec : ∀ n, ph n * ((‖c (β n)‖ : ℝ) • (1 : k.Carrier)) = c (β n) := fun n ↦ by
      rw [mul_smul_comm, mul_one]; dsimp only [ph]; split_ifs with hz
      · rw [hz, norm_zero, zero_smul]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    let osf : OrthonormalSeq hom₀ := ⟨fun n ↦ op (ph n) • (β n).val,
      fun {i j} hij ↦ by
        dsimp only
        rw [h₀.op_smul_left, h₀.op_smul_right,
          hB_on.2 (β i).property (β j).property (Subtype.coe_ne_coe.mpr (hβ_inj.ne hij)),
          zero_mul, mul_zero],
      fun i ↦ by
        rw [h₀.op_smul_left, h₀.op_smul_right, hB_on.1 _ (β i).property, one_mul, hph_unit]⟩
    let Mc : ℝ := ‖c‖ + 1; have hMc_pos : 0 < Mc := by positivity
    let aR : ℕ → ℝ := fun n ↦ ‖c (β n)‖ / Mc; let aK : ℕ → k.Carrier := fun n ↦ aR n • 1
    have haK_sa : ∀ n, star (aK n) = aK n := fun n ↦ star_real_smul_one k (aR n)
    have haK_comm : ∀ m n, aK m * aK n = aK n * aK m := fun m n ↦ by
      dsimp only [aK]
      rw [smul_mul_assoc, one_mul, smul_smul, smul_mul_assoc, one_mul, smul_smul, mul_comm]
    have haK_sq : ∀ j, aK j ^ 2 = (aR j ^ 2) • (1 : k.Carrier) := fun j ↦ by
      dsimp only [aK]; rw [sq, smul_mul_assoc, one_mul, smul_smul, ← sq]
    have haR_sum_le : ∀ K_idx, ∑ j ∈ Finset.range K_idx, aR j ^ 2 ≤ ‖c‖ ^ 2 / Mc ^ 2 :=
      fun K_idx ↦ by
        dsimp only [aR]; simp_rw [div_pow, ← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg Mc)
        rw [← Finset.sum_image (f := fun b : ι ↦ ‖c b‖ ^ 2) (fun _ _ _ _ hEq ↦ hβ_inj hEq)]
        exact hc_sum _
    have hc_le1 : ‖c‖ ^ 2 / Mc ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by dsimp only [Mc]; nlinarith [norm_nonneg c])
    have haK_bdd : ∀ K_idx, 1 - ∑ j ∈ Finset.range K_idx, aK j ^ 2 ∈ osf.cone := fun K_idx ↦ by
      have hsq_sum : ∑ j ∈ Finset.range K_idx, aK j ^ 2 =
          (∑ j ∈ Finset.range K_idx, aR j ^ 2) • (1 : k.Carrier) := by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ haK_sq j
      have h1_eq : (1 : k.Carrier) - ∑ j ∈ Finset.range K_idx, aK j ^ 2 =
          (1 - ∑ j ∈ Finset.range K_idx, aR j ^ 2) • (1 : k.Carrier) := by
        rw [hsq_sum, sub_smul, one_smul]
      rw [h1_eq, ← hcone_iff osf]
      linarith [haR_sum_le K_idx]
    obtain ⟨y₀, hy₀_F, hy₀_pair, _, _, _⟩ :=
      exists_rieszFischer_of_cone_bounded hom₀ osf.e osf.orth osf.one aK haK_sa haK_comm haK_bdd
    let S_part : Set ℝ := Set.range fun K_idx ↦ ∑ j ∈ Finset.range K_idx, aR j ^ 2
    have hS_bdd : BddAbove S_part :=
      ⟨‖c‖ ^ 2 / Mc ^ 2, by rintro _ ⟨K_idx, rfl⟩; exact haR_sum_le _⟩
    have hS_ne : S_part.Nonempty := ⟨0, 0, Finset.sum_range_zero _⟩
    let L : ℝ := sSup S_part
    have hL_le : L ≤ ‖c‖ ^ 2 / Mc ^ 2 :=
      csSup_le hS_ne (by rintro _ ⟨K_idx, rfl⟩; exact haR_sum_le _)
    have hrat_smul : ∀ q : ℚ, ((q : ℚ) : k.Carrier) = (q : ℝ) • (1 : k.Carrier) := fun q ↦ by
      rw [← Algebra.algebraMap_eq_smul_one, map_ratCast]
    have hq₀_y₀_le : q₀ y₀ ≤ L := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ0, hδ_lt⟩ :=
        exists_rat_btwn (show (0 : ℝ) < Real.sqrt ((q₀ y₀ - L) / 20) by positivity)
      have hδ_rat : 0 < δ := by exact_mod_cast hδ0
      have hδ2_lt : 20 * (δ : ℝ) ^ 2 < q₀ y₀ - L := by
        have h1 := mul_self_lt_mul_self hδ0.le hδ_lt
        rw [Real.mul_self_sqrt (by positivity)] at h1; nlinarith
      obtain ⟨_, ⟨N, rfl⟩, hN_gt⟩ := exists_lt_of_lt_csSup hS_ne
        (show L - (δ : ℝ) ^ 2 < L by nlinarith [sq_pos_of_pos hδ0])
      have htail_f : ∀ K_idx, ((δ ^ 2 : ℚ) : k.Carrier) -
          ∑ j ∈ Finset.Ico N K_idx, aK j ^ 2 ∈ osf.cone := fun K_idx ↦ by
        have hico_le : ∑ j ∈ Finset.Ico N K_idx, aR j ^ 2 ≤ (δ : ℝ) ^ 2 := by
          by_cases hNK : N ≤ K_idx
          · have htot := Finset.sum_range_add_sum_Ico (fun j ↦ aR j ^ 2) hNK
            linarith [le_csSup hS_bdd ⟨K_idx, rfl⟩]
          · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
        have hsq_sum : ∑ j ∈ Finset.Ico N K_idx, aK j ^ 2 =
            (∑ j ∈ Finset.Ico N K_idx, aR j ^ 2) • (1 : k.Carrier) := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ haK_sq j
        rw [hrat_smul, Rat.cast_pow, hsq_sum, ← sub_smul, ← hcone_iff osf]
        linarith
      obtain ⟨_, hy₀_decomp, _, hb_rem⟩ := rieszFischer_tail_bound hom₀ osf.e osf.orth osf.one
        aK haK_sa haK_comm hy₀_F hy₀_pair N hδ_rat htail_f
      let rem := y₀ - ∑ j ∈ Finset.range N, op (aK j) • osf.e j
      have h16_rem : q₀ rem ≤ 16 * (δ : ℝ) ^ 2 := by
        have hcast16 : ((16 * δ ^ 2 : ℚ) : k.Carrier) - h₀ rem rem =
            (16 * (δ : ℝ) ^ 2 - q₀ rem) • (1 : k.Carrier) := by
          rw [hrat_smul, hq₀ rem, sub_smul]; push_cast; rfl
        linarith [(hcone_iff osf _).mpr (hcast16 ▸ hb_rem)]
      have hq_decomp : q₀ y₀ = (∑ j ∈ Finset.range N, aR j ^ 2) + q₀ rem :=
        eq_of_real_smul_one_eq k <| by
          rw [← hq₀ y₀, add_smul, ← hq₀ rem, hy₀_decomp, Finset.sum_smul]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ haK_sq j
      linarith [le_csSup hS_bdd ⟨N, rfl⟩, sq_pos_of_pos hδ0]
    let y : H₀ := op (Mc • (1 : k.Carrier)) • y₀
    refine ⟨y, DFunLike.ext _ _ fun b ↦ ?_, ?_⟩
    · change h₀ b.val y = c b; dsimp only [y]
      by_cases hcb : c b = 0
      · rw [hcb, h₀.op_smul_right]
        by_cases hbr : ∃ n, β n = b
        · obtain ⟨n, rfl⟩ := hbr
          have hbn_f : (β n).val = op (star (ph n)) • osf.e n := by
            change _ = op (star (ph n)) • (op (ph n) • (β n).val)
            rw [smul_smul, ← op_mul, hph_unit_r n, op_one, one_smul]
          rw [hbn_f, h₀.op_smul_left, hy₀_pair n]; dsimp only [aK, aR]
          rw [hcb, norm_zero, zero_div, zero_smul, mul_zero, zero_mul]
        · push Not at hbr
          have hb_perp : b.val ∈ osf.spaceᶜ := mem_closure_compl_iff.mpr <| by
            rintro _ ⟨n, rfl⟩; change h₀ b.val (op (ph n) • (β n).val) = 0
            rw [h₀.op_smul_right,
              hB_on.2 b.property (β n).property (Subtype.coe_ne_coe.mpr (hbr n).symm), zero_mul]
          rw [hb_perp y₀ hy₀_F, zero_mul]
      · obtain ⟨n, rfl⟩ := hβ_supp b hcb
        have hbn_f : (β n).val = op (star (ph n)) • osf.e n := by
          change _ = op (star (ph n)) • (op (ph n) • (β n).val)
          rw [smul_smul, ← op_mul, hph_unit_r n, op_one, one_smul]
        rw [hbn_f, h₀.op_smul_left, h₀.op_smul_right, hy₀_pair n, star_star]; dsimp only [aK, aR]
        rw [← mul_assoc, mul_smul_comm, mul_one, mul_smul_comm, mul_one, smul_smul,
          mul_div_cancel₀ _ hMc_pos.ne']
        dsimp only [ph]
        rw [ite_eq_right hcb, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hcb), one_smul]
    · have hqy : q₀ y = Mc ^ 2 * q₀ y₀ := eq_of_real_smul_one_eq k <| by
        rw [← hq₀ y]; dsimp only [y]
        rw [h₀.op_smul_left, h₀.op_smul_right, hq₀ y₀, star_real_smul_one, smul_mul_assoc,
          smul_mul_assoc, one_mul, one_mul, smul_smul, smul_smul, sq, mul_assoc, mul_comm (q₀ y₀),
          ← mul_assoc]
      calc q₀ y = Mc ^ 2 * q₀ y₀ := hqy
        _ ≤ Mc ^ 2 * (‖c‖ ^ 2 / Mc ^ 2) :=
            mul_le_mul_of_nonneg_left (hq₀_y₀_le.trans hL_le) (sq_nonneg Mc)
        _ = ‖c‖ ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hMc_pos.ne')
  have hΨ_surj : Function.Surjective Ψ := fun c ↦ let ⟨y, hy, _⟩ := hΨ_surj_and_le c; ⟨y, hy⟩
  have hdiag_iso : ∀ z : H₀, h₀ z z = hilbertForm k ι (Ψ z) (Ψ z) := fun z ↦ by
    obtain ⟨y, hy, hqy⟩ := hΨ_surj_and_le (Ψ z)
    have hyz : y = z := hΨ_inj hy; subst hyz
    rw [hq₀ y, hilbertForm_self, le_antisymm hqy (hΨ_norm_le y)]
  have hfull_iso : ∀ y z : H₀, h₀ y z = hilbertForm k ι (Ψ y) (Ψ z) := fun y z ↦ by
    let Δ : k.Carrier := h₀ y z - hilbertForm k ι (Ψ y) (Ψ z)
    have hpol : ∀ a : k.Carrier, Δ * a + star a * star Δ = 0 := fun a ↦ by
      have hd := hdiag_iso (y + op a • z)
      rw [map_add, h₀.add_left, h₀.add_right, h₀.add_right, hdiag_iso y, hdiag_iso (op a • z),
        (hilbertForm k ι).add_left, (hilbertForm k ι).add_right, (hilbertForm k ι).add_right] at hd
      have hmid : h₀ y (op a • z) + h₀ (op a • z) y =
          (hilbertForm k ι) (Ψ y) (op a • Ψ z) + (hilbertForm k ι) (op a • Ψ z) (Ψ y) := by
        rw [← hΨ_smul]
        have h1 : (hilbertForm k ι) (Ψ y) (Ψ y) + (h₀ y (op a • z) + h₀ (op a • z) y) +
            (hilbertForm k ι) (Ψ (op a • z)) (Ψ (op a • z)) =
            (hilbertForm k ι) (Ψ y) (Ψ y) +
              ((hilbertForm k ι) (Ψ y) (Ψ (op a • z)) + (hilbertForm k ι) (Ψ (op a • z)) (Ψ y)) +
              (hilbertForm k ι) (Ψ (op a • z)) (Ψ (op a • z)) := by
          calc _ = ((hilbertForm k ι) (Ψ y) (Ψ y) + h₀ y (op a • z)) +
                (h₀ (op a • z) y + (hilbertForm k ι) (Ψ (op a • z)) (Ψ (op a • z))) := by abel
            _ = _ := by rw [hd]; abel
        exact add_left_cancel (add_right_cancel h1)
      rw [h₀.op_smul_right, h₀.op_smul_left, (hilbertForm k ι).op_smul_right,
        (hilbertForm k ι).op_smul_left] at hmid
      have hst : star Δ = h₀ z y - hilbertForm k ι (Ψ z) (Ψ y) := by
        dsimp only [Δ]; rw [star_sub, h₀.star_apply, (hilbertForm k ι).star_apply]
      dsimp only [Δ]; rw [hst, sub_mul, mul_sub,
        show h₀ y z * a - hilbertForm k ι (Ψ y) (Ψ z) * a +
            (star a * h₀ z y - star a * hilbertForm k ι (Ψ z) (Ψ y)) =
          (h₀ y z * a + star a * h₀ z y) -
            (hilbertForm k ι (Ψ y) (Ψ z) * a + star a * hilbertForm k ι (Ψ z) (Ψ y)) by abel]
      exact sub_eq_zero.mpr hmid
    have h2 : (2 : ℝ) • (Δ * star Δ) = 0 := by
      rw [two_smul]; simpa only [star_star] using hpol (star Δ)
    have h0 : Δ * star Δ = 0 := by
      have hn := congrArg norm h2; rw [norm_smul, Real.norm_eq_abs, norm_zero] at hn
      exact norm_eq_zero.mp (by nlinarith [abs_of_pos (by norm_num : (0 : ℝ) < 2)])
    exact sub_eq_zero.mp (star_eq_zero.mp (star_mul_self_eq_zero_iff.mp (by rwa [star_star])))
  exact ⟨ι, AddEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩, hι_inf, hΨ_smul, hfull_iso⟩

private def PullbackMod.{w} (H : Type w) : Type w := H

/-- **Solèr's Hilbert-space characterization theorem**: every orthomodular space `(K, H, h)` over an
associative division `*`-ring `K` admitting an infinite sequence `u : ℕ → H` of nonzero pairwise
orthogonal vectors with equal self-pairings `h (u i) (u i) = h (u 0) (u 0)` is isomorphic (up to an
overall sign `±1` on the form) to a classical infinite-dimensional Hilbert space
`lp (fun _ : ι ↦ k.Carrier) 2` over `k ∈ {ℝ, ℂ, ℍ[ℝ]}`. -/
theorem exists_hilbertForm_iso_of_equalLength.{u', v'} {K : Type u'} {H : Type v'}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) (u : ℕ → H)
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise fun i j ↦ h (u i) (u j) = 0)
    (hu_eq : ∀ i, h (u i) (u i) = h (u 0) (u 0)) :
    ∃ (k : RealDivKind) (ι : Type v') (φ : k.Carrier ≃⋆+* K)
      (e : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ H),
      Infinite ι ∧
      (∀ (a : k.Carrier) (x : lp (fun _ : ι ↦ k.Carrier) 2),
        e (op a • x) = op (φ a) • e x) ∧
      ((∀ x y, h (e x) (e y) = φ (hilbertForm k ι x y)) ∨
        (∀ x y, h (e x) (e y) = -φ (hilbertForm k ι x y))) := by
  obtain ⟨k, φ, r₀, hr₀_ne, hγ₀_φ, hγ₀_comm⟩ :=
    frobenius_and_central_scale hom u hu_ne hu_orth hu_eq
  let γ₀ : K := h (u 0) (u 0)
  have hγ₀_ne : γ₀ ≠ 0 := fun h0 ↦ hu_ne 0 (hom.isAnisotropic (u 0) h0)
  have hγ₀_sa : star γ₀ = γ₀ := h.star_apply (u 0) (u 0)
  have hγ₀_inv_comm : ∀ a : K, γ₀⁻¹ * a = a * γ₀⁻¹ :=
    fun a ↦ (Commute.inv_left₀ (hγ₀_comm a)).eq
  let toH (x : PullbackMod H) : H := x
  let ofH (x : H) : PullbackMod H := x
  let _ : AddCommGroup (PullbackMod H) := inferInstanceAs (AddCommGroup H)
  let _ : Module k.Carrierᵐᵒᵖ (PullbackMod H) := {
    smul := fun a x ↦ ofH (op (φ a.unop) • toH x)
    one_smul := fun x ↦ by
      change ofH (op (φ 1) • toH x) = ofH (toH x); rw [map_one, op_one, one_smul]
    mul_smul := fun a b x ↦ by
      change ofH (op (φ (a * b).unop) • toH x) = ofH (op (φ a.unop) • (op (φ b.unop) • toH x))
      rw [unop_mul, map_mul, op_mul, mul_smul]
    smul_zero := fun a ↦ by change ofH (op (φ a.unop) • (0 : H)) = ofH 0; rw [smul_zero]
    smul_add := fun a x y ↦ by
      change ofH (op (φ a.unop) • (toH x + toH y)) =
        ofH (op (φ a.unop) • toH x + op (φ a.unop) • toH y)
      rw [smul_add]
    add_smul := fun a b x ↦ by
      change ofH (op (φ (a + b).unop) • toH x) =
        ofH (op (φ a.unop) • toH x + op (φ b.unop) • toH x)
      rw [unop_add, map_add, op_add, add_smul]
    zero_smul := fun x ↦ by
      change ofH (op (φ 0) • toH x) = ofH 0; rw [map_zero, op_zero, zero_smul]
  }
  let h₀ : StarHermitianForm k.Carrier (PullbackMod H) := {
    toFun := fun x y ↦ φ.symm (γ₀⁻¹ * h (toH x) (toH y))
    map_add_right' := fun x y₁ y₂ ↦ by
      change φ.symm (γ₀⁻¹ * h (toH x) (toH y₁ + toH y₂)) = _; rw [h.add_right, mul_add, map_add]
    map_op_smul_right' := fun x y a ↦ by
      change φ.symm (γ₀⁻¹ * h (toH x) (op (φ a) • toH y)) = φ.symm (γ₀⁻¹ * h (toH x) (toH y)) * a
      rw [h.op_smul_right, ← mul_assoc, map_mul, φ.symm_apply_apply]
    star_apply' := fun x y ↦ by
      rw [← map_star, star_mul, h.star_apply, star_inv₀, hγ₀_sa, hγ₀_inv_comm]
  }
  have hh₀_zero : ∀ x y : PullbackMod H, h₀ x y = 0 ↔ h (toH x) (toH y) = 0 := fun x y ↦ by
    change φ.symm (γ₀⁻¹ * h (toH x) (toH y)) = 0 ↔ h (toH x) (toH y) = 0
    rw [map_eq_zero_iff φ.symm φ.symm.injective, mul_eq_zero, or_iff_right (inv_ne_zero hγ₀_ne)]
  have hom₀ : IsOrthomodular h₀ := by
    refine ⟨fun x hx ↦ hom.isAnisotropic (toH x) ((hh₀_zero x x).mp hx), fun M hM ↦ ?_⟩
    let M' : Submodule Kᵐᵒᵖ H := {
      carrier := {x : H | ofH x ∈ M}
      add_mem' := fun {a b} ha hb ↦ M.add_mem ha hb
      zero_mem' := M.zero_mem
      smul_mem' := fun c x hx ↦ by
        have hmem := M.smul_mem (op (φ.symm c.unop)) hx
        change ofH (op (φ (φ.symm c.unop)) • x) ∈ M at hmem
        rwa [φ.apply_symm_apply, op_unop] at hmem
    }
    have hM_perp : ∀ x : H, ofH x ∈ perpSubmodule h₀ (M : Set (PullbackMod H)) ↔
        x ∈ perpSubmodule h (M' : Set H) := fun x ↦ by
      simp only [mem_perpSubmodule_iff]
      exact ⟨fun H0 y hy ↦ (hh₀_zero (ofH x) (ofH y)).mp (H0 (ofH y) hy),
        fun H0 y hy ↦ (hh₀_zero (ofH x) y).mpr (H0 (toH y) hy)⟩
    have hM' : IsClosedSubmodule h M' := SetLike.ext fun x ↦ by
      change x ∈ perpSubmodule h (perpSubmodule h (M' : Set H) : Set H) ↔ ofH x ∈ M
      have h1 : x ∈ perpSubmodule h (perpSubmodule h (M' : Set H) : Set H) ↔
          ofH x ∈ perpSubmodule h₀ (perpSubmodule h₀ (M : Set (PullbackMod H)) :
            Set (PullbackMod H)) := by
        simp only [mem_perpSubmodule_iff]
        exact ⟨fun H0 y hy ↦ (hh₀_zero (ofH x) y).mpr (H0 (toH y) ((hM_perp (toH y)).mp hy)),
          fun H0 y hy ↦ (hh₀_zero (ofH x) (ofH y)).mp (H0 (ofH y) ((hM_perp y).mpr hy))⟩
      rw [h1]; exact SetLike.ext_iff.mp hM (ofH x)
    rw [eq_top_iff]; intro x _
    obtain ⟨m, hm, n, hn, hmn⟩ := Submodule.mem_sup.mp
      (by rw [hom.sup_perp_eq_top hM']; trivial : toH x ∈ M' ⊔ perpSubmodule h (M' : Set H))
    have hx_eq : x = ofH m + ofH n := (congrArg ofH hmn).symm
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hm)
      (Submodule.mem_sup_right ((hM_perp n).mpr hn))
  let u₀ : ℕ → PullbackMod H := fun i ↦ ofH (u i)
  have hu₀_orth : Pairwise fun i j ↦ h₀ (u₀ i) (u₀ j) = 0 :=
    fun {_ _} hij ↦ (hh₀_zero _ _).mpr (hu_orth hij)
  have hu₀_one : ∀ i, h₀ (u₀ i) (u₀ i) = 1 := fun i ↦ by
    change φ.symm (γ₀⁻¹ * h (u i) (u i)) = 1; rw [hu_eq i, inv_mul_cancel₀ hγ₀_ne, map_one]
  obtain ⟨ι, Ψ, hι_inf, hΨ_smul, hΨ_iso⟩ :=
    exists_hilbertForm_iso_orthonormal k hom₀ u₀ hu₀_orth hu₀_one
  have hΨ_symm_smul : ∀ (a : k.Carrier) (x : lp (fun _ : ι ↦ k.Carrier) 2),
      Ψ.symm (op a • x) = op a • Ψ.symm x := fun a x ↦
    Ψ.injective (by rw [Ψ.apply_symm_apply, hΨ_smul, Ψ.apply_symm_apply])
  let s₀ : ℝ := Real.sqrt |r₀|; have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (abs_pos.mpr hr₀_ne)
  let c_inv : k.Carrier := s₀⁻¹ • 1; let c_fwd : k.Carrier := s₀ • 1
  have hc_lr : c_fwd * c_inv = 1 := by
    dsimp only [c_fwd, c_inv]
    rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hs₀_pos.ne', one_smul]
  have hc_rl : c_inv * c_fwd = 1 := mul_eq_one_comm.mp hc_lr
  let scaleEquiv : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ lp (fun _ : ι ↦ k.Carrier) 2 := {
    toFun := fun x ↦ op c_inv • x
    invFun := fun x ↦ op c_fwd • x
    left_inv := fun x ↦ by dsimp only; rw [smul_smul, ← op_mul, hc_rl, op_one, one_smul]
    right_inv := fun x ↦ by dsimp only; rw [smul_smul, ← op_mul, hc_lr, op_one, one_smul]
    map_add' := fun x y ↦ smul_add _ x y
  }
  let toHEquiv : PullbackMod H ≃+ H :=
    { toFun := toH, invFun := ofH, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl }
  let e : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ H := (scaleEquiv.trans Ψ.symm).trans toHEquiv
  have he_smul : ∀ (a : k.Carrier) (x : lp (fun _ : ι ↦ k.Carrier) 2),
      e (op a • x) = op (φ a) • e x := fun a x ↦ by
    change toH (Ψ.symm (op c_inv • (op a • x))) = op (φ a) • toH (Ψ.symm (op c_inv • x))
    have hcomm_c : op c_inv * op a = op a * op c_inv := by
      rw [← op_mul, ← op_mul]; congr 1; dsimp only [c_inv]
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    rw [smul_smul, hcomm_c, ← smul_smul, hΨ_symm_smul]; rfl
  have he_form : ∀ x y : lp (fun _ : ι ↦ k.Carrier) 2,
      h (e x) (e y) = φ (((r₀ * (s₀⁻¹) ^ 2) : ℝ) • hilbertForm k ι x y) := fun x y ↦ by
    have h0_eq := hΨ_iso (ofH (e x)) (ofH (e y))
    have hΨe : ∀ z, Ψ (ofH (e z)) = op c_inv • z := fun z ↦ Ψ.apply_symm_apply _
    rw [hΨe x, hΨe y, (hilbertForm k ι).op_smul_left, (hilbertForm k ι).op_smul_right] at h0_eq
    have hh_rec : h (e x) (e y) = γ₀ * φ (h₀ (ofH (e x)) (ofH (e y))) := by
      change _ = γ₀ * φ (φ.symm (γ₀⁻¹ * h (e x) (e y)))
      rw [φ.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hγ₀_ne, one_mul]
    rw [hh_rec]; dsimp only [γ₀]; rw [hγ₀_φ, h0_eq, ← map_mul]; congr 1; dsimp only [c_inv]
    rw [star_real_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      smul_mul_assoc, one_mul, smul_smul, smul_smul, mul_assoc, ← sq]
  refine ⟨k, ι, φ, e, hι_inf, he_smul, ?_⟩
  rcases lt_or_gt_of_ne hr₀_ne with hneg | hpos
  · right; intro x y; rw [he_form x y]
    have hs2 : s₀ ^ 2 = -r₀ := by dsimp only [s₀]; rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg hneg]
    rw [show r₀ * (s₀⁻¹) ^ 2 = -1 by rw [inv_pow, hs2, inv_neg, mul_neg, mul_inv_cancel₀ hr₀_ne],
      neg_one_smul, map_neg]
  · left; intro x y; rw [he_form x y]
    have hs2 : s₀ ^ 2 = r₀ := by dsimp only [s₀]; rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hpos]
    rw [show r₀ * (s₀⁻¹) ^ 2 = 1 by rw [inv_pow, hs2, mul_inv_cancel₀ hr₀_ne], one_smul]

end FrobeniusAndHilbert

end PaperLib.OrthomodularSpace
