/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.HaglundSigned
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# A class function for the positive Haglund–Haiman–Loehr transfer sum

We take all letters positive in `haglundSigned`. When `q ≠ 0`, this specialization
equals the ordinary filling sum by `haglundSigned_pos`.

In at least `n` variables a symmetric homogeneous polynomial of degree `n` is the
Frobenius characteristic of a unique class function on `Sₙ`. Both the filling sum
and the cycle-type formula are stable under adding a zero letter. Restricting to
`n` letters shows that the same class function works for all finite alphabets.

## References

* J. Haglund, M. Haiman and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  J. Amer. Math. Soc. **18** (2005), Theorem 3.1.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995),
  Chapter I, §§2 and 7, (7.2)–(7.3).
-/

public section

namespace PaperLib.GarsiaHaiman

open Equiv MvPolynomial TauCeti

/-- Evaluation of the power-sum product of a partition. -/
theorem eval_psumPart {R α : Type*} [CommSemiring R] [Fintype α] {n : ℕ}
    (z : α → R) (μ : n.Partition) :
    eval z (psumPart α R μ) = (μ.parts.map fun k ↦ ∑ i, z i ^ k).prod := by
  simp only [psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def, psum,
    map_sum, map_pow, eval_X]

variable (μ : YoungDiagram) (t q : ℂ)

private def Represents (d : ℕ) (f : ClassFunction ℂ (Perm (Fin μ.card))) : Prop :=
  ∀ z : Fin d → ℂ, μ.haglundSigned t q (fun _ ↦ false) z =
    (μ.card.factorial : ℂ)⁻¹ * ∑ σ, f.val σ *
      (σ.partition.parts.map fun k ↦ ∑ i, z i ^ k).prod

private lemma existsUnique_represents {d : ℕ} (h : μ.card ≤ d) :
    ∃! f, Represents μ t q d f := by
  obtain ⟨w, hw⟩ := μ.haglundSigned_expansion t q (fun _ : Fin d ↦ false)
  let p : MvPolynomial (Fin d) ℂ := ∑ σ : ↥μ.cells → Fin d, C (w σ) * ∏ u, X (σ u)
  have he (z : Fin d → ℂ) : eval z p = μ.haglundSigned t q (fun _ ↦ false) z := by
    simp [p, hw]
  have hp : p ∈ symmetricHomogeneousSubmodule (Fin d) ℂ μ.card := by
    refine mem_symmetricHomogeneousSubmodule.mpr ⟨fun e ↦ MvPolynomial.funext fun z ↦ ?_, ?_⟩
    · rw [eval_rename, he, he]
      exact μ.haglundSigned_equiv t q e (fun _ ↦ false) z
    · refine IsHomogeneous.sum _ _ _ fun σ _ ↦ IsHomogeneous.C_mul ?_ _
      simpa using IsHomogeneous.prod Finset.univ (fun u ↦ X (σ u)) (fun _ ↦ 1)
        (fun u _ ↦ isHomogeneous_X ℂ _)
  let F := frobeniusCharacteristic (Fin d) μ.card (by simpa using h)
  have hf (f) : Represents μ t q d f ↔ F f = ⟨p, hp⟩ := by
    have hc (z : Fin d → ℂ) : eval z (F f).val =
        (μ.card.factorial : ℂ)⁻¹ * ∑ σ, f.val σ *
          (σ.partition.parts.map fun k ↦ ∑ i, z i ^ k).prod := by
      simp only [F, frobeniusCharacteristic_eq_sum_psumPart, smul_eq_C_mul, map_mul, eval_C,
        map_sum, eval_psumPart]
    exact ⟨fun H ↦ Subtype.ext (MvPolynomial.funext fun z ↦ by rw [hc, ← H z, he]),
      fun H z ↦ by rw [← hc, H]; exact (he z).symm⟩
  exact ⟨F.symm ⟨p, hp⟩, (hf _).mpr (F.apply_symm_apply _),
    fun f H ↦ F.eq_symm_apply.mpr ((hf f).mp H)⟩

private lemma Represents.restrict {d e : ℕ} (h : d ≤ e) {f} (hf : Represents μ t q e f) :
    Represents μ t q d f := by
  induction h with
  | refl => exact hf
  | @step e h ih =>
    apply ih
    intro z
    let a : Fin (e + 1) ≃ Option (Fin e) := finSuccEquiv' 0
    let y : Option (Fin e) → ℂ := fun i ↦ i.elim 0 z
    have hz : μ.haglundSigned t q (fun _ ↦ false) z =
        μ.haglundSigned t q (fun _ ↦ false) (y ∘ a) := by
      refine Eq.trans ?_ (μ.haglundSigned_equiv t q a (fun _ ↦ false) y).symm
      rw [← μ.haglundSigned_option_zero t q (fun _ ↦ false) z false]
      congr 1
      funext i
      cases i <;> rfl
    rw [hz, hf]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 2
    refine Multiset.map_congr rfl fun k hk ↦ ?_
    refine Eq.trans (a.sum_comp (fun i ↦ y i ^ k)) ?_
    simp [Fintype.sum_option, y, (σ.partition.parts_pos hk).ne']

/-- The positive specialization of `haglundSigned` is the Frobenius characteristic
of one normalized class function on every finite alphabet. For `q ≠ 0` this
specialization is the ordinary filling sum. -/
theorem exists_haglund_frobenius :
    ∃ f ∈ ClassFunction ℂ (Perm (Fin μ.card)),
      (∑ σ, f σ = μ.card.factorial) ∧ ∀ (d : ℕ) (z : Fin d → ℂ),
        μ.haglundSigned t q (fun _ ↦ false) z =
          (μ.card.factorial : ℂ)⁻¹ * ∑ σ, f σ *
            (σ.partition.parts.map fun k ↦ ∑ i, z i ^ k).prod := by
  obtain ⟨f, hf, hu⟩ := existsUnique_represents μ t q le_rfl
  have he (d : ℕ) : Represents μ t q d f := by
    rcases le_total d μ.card with hd | hd
    · exact Represents.restrict μ t q hd hf
    obtain ⟨g, hg, _⟩ := existsUnique_represents μ t q hd
    exact hu g (Represents.restrict μ t q hd hg) ▸ hg
  refine ⟨f.val, f.property, ?_, he⟩
  have h := he 1 (fun _ ↦ 1)
  have hn : (μ.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr μ.card.factorial_ne_zero
  simpa [YoungDiagram.haglundSigned_one, ← mul_assoc, hn, Multiset.prod_map_one] using
    congrArg (fun x ↦ (μ.card.factorial : ℂ) * x) h.symm

end PaperLib.GarsiaHaiman
