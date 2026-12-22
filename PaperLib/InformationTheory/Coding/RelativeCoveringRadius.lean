/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Hamming

/-!
# Relative Covering Radius of Codes Inside Target Subsets

This module develops the relative covering radius `InformationTheory.relativeCoveringRadius C S`
of a code $C \subseteq \alpha^\iota$ inside an arbitrary target subset $S \subseteq \alpha^\iota$,
$\rho(C, S) = \sup_{f \in S} d_{\mathrm{H}}(f, C)$, on canonical `Mathlib` and `TauCeti`
carriers (`TauCeti.hammingDistInf` and `TauCeti.coveringRadius`):

1. **Definition and basic bounds**: empty-set vanishing, pointwise distance bound, attainment
   for nonempty `S`, block-length upper bound, threshold and exact characterizations,
   monotonicity in `S`, and antitonicity in nonempty `C`.
2. **Bridge to ambient covering radius**: `relativeCoveringRadius C S ≤ TauCeti.coveringRadius C`
   for nonempty `C`, and equality `relativeCoveringRadius C Set.univ = TauCeti.coveringRadius C`.
3. **Nontrivial binary coding witnesses**: exact evaluation `1` for `TauCeti.repetitionCode` inside
   `TauCeti.singleParityCheckCode` on `Fin 3 → ZMod 2`, and strict separation
   `relativeCoveringRadius {0} singleParityCheckCode = 2 < coveringRadius {0}`.

## Main definitions

* `InformationTheory.relativeCoveringRadius`: covering radius of `C` relative to a target subset
  `S ⊆ ι → α` (taking value `0` when `S = ∅`).

## Main results

* `InformationTheory.relativeCoveringRadius_def`,
  `InformationTheory.relativeCoveringRadius_empty`,
  `InformationTheory.hammingDistInf_le_relativeCoveringRadius`,
  `InformationTheory.exists_mem_hammingDistInf_eq_relativeCoveringRadius`,
  `InformationTheory.relativeCoveringRadius_le_card`,
  `InformationTheory.relativeCoveringRadius_le_iff`,
  `InformationTheory.relativeCoveringRadius_eq_iff`,
  `InformationTheory.relativeCoveringRadius_mono`,
  `InformationTheory.relativeCoveringRadius_anti_code`: order, attainment, and bound properties of
  `relativeCoveringRadius`.
* `InformationTheory.relativeCoveringRadius_le_coveringRadius`,
  `InformationTheory.relativeCoveringRadius_eq_coveringRadius_univ`: bridges to the ambient covering
  radius `TauCeti.coveringRadius`.
* `InformationTheory.relativeCoveringRadius_repetitionCode_singleParityCheck_fin_three`,
  `InformationTheory.relativeCoveringRadius_singleton_zero_singleParityCheck_fin_three`: concrete
  binary coding witnesses and strict separation from ambient covering radius.

## References

* G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland Mathematical
  Library, Elsevier, Amsterdam, 1997, `ISBN 0-444-82511-8`.
* G. Cohen, M. G. Karpovsky, H. F. Mattson, and J. R. Schatz, *Covering radius—Survey and recent
  results*, IEEE Transactions on Information Theory, 1985, `doi:10.1109/tit.1985.1057043`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, North-Holland, Amsterdam, 1977, `doi:10.1016/s0924-6509(08)x7030-8`,
  `ISBN 0-444-85193-3`.
* Yueying Lou, Youle Xu, Qichun Wang, *The Maximum Nonlinearity of 8-variable Balanced Boolean
  Functions is 116*, arXiv:2610.17897 (2026) (source licensed under CC BY 4.0).

## Tags

coding theory, covering radius, relative covering radius, Hamming distance
-/

public section

open Finset Function Set TauCeti

namespace InformationTheory

/-! ### 1. Definition, bounds, monotonicity, and covering-radius bridges -/

section RelativeCovering

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The covering radius $\rho(C, S) = \sup_{f \in S} d_{\mathrm{H}}(f, C)$ of a code
`C ⊆ ι → α` relative to a target subset `S ⊆ ι → α` (taking value `0` when `S = ∅`). -/
noncomputable def relativeCoveringRadius (C S : Set (ι → α)) : ℕ :=
  sSup ((fun f ↦ TauCeti.hammingDistInf f C) '' S)

/-- Definitional expansion of `InformationTheory.relativeCoveringRadius`. -/
theorem relativeCoveringRadius_def (C S : Set (ι → α)) :
    relativeCoveringRadius C S = sSup ((fun f ↦ TauCeti.hammingDistInf f C) '' S) := by rfl

/-- The relative covering radius inside the empty subset is `0`. -/
@[simp]
theorem relativeCoveringRadius_empty (C : Set (ι → α)) :
    relativeCoveringRadius C (∅ : Set (ι → α)) = 0 := by
  simp [relativeCoveringRadius_def]

private lemma bddAbove_hammingDistInf_image (C S : Set (ι → α)) :
    BddAbove ((fun g ↦ TauCeti.hammingDistInf g C) '' S) :=
  ⟨Fintype.card ι, by rintro _ ⟨g, _, rfl⟩; exact TauCeti.hammingDistInf_le_card g C⟩

/-- Every word `f ∈ S` satisfies `TauCeti.hammingDistInf f C ≤ relativeCoveringRadius C S`. -/
theorem hammingDistInf_le_relativeCoveringRadius {C S : Set (ι → α)} {f : ι → α} (hf : f ∈ S) :
    TauCeti.hammingDistInf f C ≤ relativeCoveringRadius C S := by
  rw [relativeCoveringRadius_def]
  exact le_csSup (bddAbove_hammingDistInf_image C S) (Set.mem_image_of_mem _ hf)

/-- When `S` is nonempty, the relative covering radius is attained by some `f ∈ S`. -/
theorem exists_mem_hammingDistInf_eq_relativeCoveringRadius (C : Set (ι → α))
    {S : Set (ι → α)} (hS : S.Nonempty) :
    ∃ f ∈ S, TauCeti.hammingDistInf f C = relativeCoveringRadius C S := by
  rw [relativeCoveringRadius_def]
  exact Nat.sSup_mem (hS.image (fun g ↦ TauCeti.hammingDistInf g C))
    (bddAbove_hammingDistInf_image C S)

/-- The relative covering radius never exceeds the coordinate length `Fintype.card ι`. -/
theorem relativeCoveringRadius_le_card (C S : Set (ι → α)) :
    relativeCoveringRadius C S ≤ Fintype.card ι := by
  rw [relativeCoveringRadius_def]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · refine csSup_le (hS.image _) ?_
    rintro _ ⟨f, _, rfl⟩
    exact TauCeti.hammingDistInf_le_card f C

/-- For nonempty `S`, `relativeCoveringRadius C S ≤ m` if and only if every `f ∈ S` has
`TauCeti.hammingDistInf f C ≤ m`. -/
theorem relativeCoveringRadius_le_iff {C S : Set (ι → α)} (hS : S.Nonempty) {m : ℕ} :
    relativeCoveringRadius C S ≤ m ↔ ∀ f ∈ S, TauCeti.hammingDistInf f C ≤ m := by
  refine ⟨fun h f hf ↦ (hammingDistInf_le_relativeCoveringRadius hf).trans h, fun h ↦ ?_⟩
  obtain ⟨f, hf, hfeq⟩ := exists_mem_hammingDistInf_eq_relativeCoveringRadius C hS
  exact hfeq ▸ h f hf

/-- For nonempty `S`, `relativeCoveringRadius C S = m` if and only if `m` bounds
`TauCeti.hammingDistInf f C` for all `f ∈ S` and is attained by some `f ∈ S`. -/
theorem relativeCoveringRadius_eq_iff {C S : Set (ι → α)} (hS : S.Nonempty) {m : ℕ} :
    relativeCoveringRadius C S = m ↔
      (∀ f ∈ S, TauCeti.hammingDistInf f C ≤ m) ∧
        ∃ f ∈ S, TauCeti.hammingDistInf f C = m := by
  constructor
  · rintro rfl
    exact ⟨fun _ hf ↦ hammingDistInf_le_relativeCoveringRadius hf,
      exists_mem_hammingDistInf_eq_relativeCoveringRadius C hS⟩
  · rintro ⟨hle, f, hf, hfeq⟩
    exact le_antisymm ((relativeCoveringRadius_le_iff hS).mpr hle)
      (hfeq ▸ hammingDistInf_le_relativeCoveringRadius hf)

/-- Monotonicity of `relativeCoveringRadius` in the target subset `S`. -/
theorem relativeCoveringRadius_mono (C : Set (ι → α)) {S₁ S₂ : Set (ι → α)} (hS : S₁ ⊆ S₂) :
    relativeCoveringRadius C S₁ ≤ relativeCoveringRadius C S₂ := by
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁
  · simp
  · rw [relativeCoveringRadius_le_iff hS₁]
    exact fun f hf ↦ hammingDistInf_le_relativeCoveringRadius (hS hf)

/-- Antitonicity of `relativeCoveringRadius` in the nonempty code `C`: enlarging a nonempty code
can only decrease its relative covering radius. -/
theorem relativeCoveringRadius_anti_code {C₁ C₂ : Set (ι → α)} (hC₁ : C₁.Nonempty)
    (hC : C₁ ⊆ C₂) (S : Set (ι → α)) :
    relativeCoveringRadius C₂ S ≤ relativeCoveringRadius C₁ S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [relativeCoveringRadius_le_iff hS]
    intro f hf
    obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf f hC₁
    calc
      TauCeti.hammingDistInf f C₂ ≤ hammingDist f c := TauCeti.hammingDistInf_le (hC hc)
      _ = TauCeti.hammingDistInf f C₁ := hdist
      _ ≤ relativeCoveringRadius C₁ S := hammingDistInf_le_relativeCoveringRadius hf

section FiniteAlphabet

variable [Fintype α]

/-- For a nonempty code `C ⊆ ι → α`, the relative covering radius inside any subset `S` is at
most the ambient covering radius `TauCeti.coveringRadius C`. -/
theorem relativeCoveringRadius_le_coveringRadius {C : Set (ι → α)} (hC : C.Nonempty)
    (S : Set (ι → α)) :
    relativeCoveringRadius C S ≤ TauCeti.coveringRadius C := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · exact (relativeCoveringRadius_le_iff hS).mpr fun f _ ↦
      TauCeti.hammingDistInf_le_coveringRadius hC f

/-- For a nonempty code `C ⊆ ι → α`, the relative covering radius inside `Set.univ` coincides
with `TauCeti.coveringRadius C`. -/
@[simp]
theorem relativeCoveringRadius_eq_coveringRadius_univ {C : Set (ι → α)}
    (hC : C.Nonempty) :
    relativeCoveringRadius C (Set.univ : Set (ι → α)) = TauCeti.coveringRadius C := by
  refine le_antisymm (relativeCoveringRadius_le_coveringRadius hC Set.univ) ?_
  refine (TauCeti.coveringRadius_le_iff hC).mpr fun y ↦ ?_
  obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf y hC
  refine ⟨c, hc, TauCeti.mem_hammingBall.mpr ?_⟩
  rw [hammingDist_comm, hdist]
  exact hammingDistInf_le_relativeCoveringRadius (Set.mem_univ y)

end FiniteAlphabet

end RelativeCovering

/-! ### 2. Concrete non-vacuity and separation witnesses over `ZMod 2` -/

section Witnesses

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma mem_singleParityCheck_two_ones :
    (fun i : Fin 3 ↦ if i = 0 then (0 : ZMod 2) else 1) ∈
      TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) := by
  rw [TauCeti.mem_singleParityCheckCode]
  decide

private lemma singleParityCheck_two_ones_notMem_repetitionCode :
    (fun i : Fin 3 ↦ if i = 0 then (0 : ZMod 2) else 1) ∉
      TauCeti.repetitionCode (ZMod 2) (Fin 3) := by
  rw [TauCeti.mem_repetitionCode]
  rintro ⟨a, ha⟩
  exact zero_ne_one ((congrFun ha 0).symm.trans (congrFun ha 1))

/-- **Nontrivial binary coding witness**: the covering radius of the triple-repetition code
`TauCeti.repetitionCode (ZMod 2) (Fin 3)` relative to `TauCeti.singleParityCheckCode (ZMod 2)
(Fin 3)` equals `1`. -/
theorem relativeCoveringRadius_repetitionCode_singleParityCheck_fin_three :
    relativeCoveringRadius
      (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 1 := by
  let C : Set (Fin 3 → ZMod 2) := (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
  let S : Set (Fin 3 → ZMod 2) :=
    (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
  have hC_ne : C.Nonempty := ⟨0, (TauCeti.repetitionCode (ZMod 2) (Fin 3)).zero_mem⟩
  have hC_nontriv : C.Nontrivial := ⟨0, (TauCeti.repetitionCode _ _).zero_mem,
    Function.const (Fin 3) 1, (TauCeti.mem_repetitionCode _ _).mpr ⟨1, rfl⟩,
    fun h ↦ zero_ne_one (congrFun h 0)⟩
  have hcov : TauCeti.coveringRadius C = 1 :=
    TauCeti.isPerfectCode_repetitionCode_fin_three_zmod_two.coveringRadius_eq hC_nontriv (by decide)
  refine le_antisymm ((relativeCoveringRadius_le_coveringRadius hC_ne S).trans_eq hcov) ?_
  let f₀ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  have hf₀_not_C : f₀ ∉ C := singleParityCheck_two_ones_notMem_repetitionCode
  obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf f₀ hC_ne
  have hne : f₀ ≠ c := fun h ↦ hf₀_not_C (h ▸ hc)
  exact (hammingDist_pos.mpr hne).trans_le
    (hdist.symm ▸ hammingDistInf_le_relativeCoveringRadius mem_singleParityCheck_two_ones)

/-- **Strict separation witness**: relative to `TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)`,
the zero singleton `{0}` has relative covering radius `2`, strictly less than its ambient
covering radius `TauCeti.coveringRadius {0}`. -/
theorem relativeCoveringRadius_singleton_zero_singleParityCheck_fin_three :
    relativeCoveringRadius ({0} : Set (Fin 3 → ZMod 2))
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 2 ∧
      relativeCoveringRadius ({0} : Set (Fin 3 → ZMod 2))
          (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) <
        TauCeti.coveringRadius ({0} : Set (Fin 3 → ZMod 2)) := by
  let S : Set (Fin 3 → ZMod 2) :=
    (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
  have hS_ne : S.Nonempty := ⟨0, (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)).zero_mem⟩
  have hdist_zero : ∀ f : Fin 3 → ZMod 2, TauCeti.hammingDistInf f {0} = hammingNorm f := by
    intro f
    rw [TauCeti.hammingDistInf_def, Set.image_singleton, csInf_singleton, hammingDist_zero_right]
  let f₀ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  have hrel : relativeCoveringRadius ({0} : Set (Fin 3 → ZMod 2)) S = 2 := by
    refine (relativeCoveringRadius_eq_iff hS_ne).mpr
      ⟨fun f hf ↦ ?_, f₀, mem_singleParityCheck_two_ones, ?_⟩
    · rw [hdist_zero]
      by_contra hlt
      have hcard3 : hammingNorm f = 3 := by
        have hle := hammingNorm_le_card_fintype (x := f)
        rw [Fintype.card_fin] at hle
        omega
      have hall : ∀ i : Fin 3, f i = 1 := fun i ↦ by
        have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ f j ≠ 0) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [hammingNorm] using hcard3)
        have hi_mem : i ∈ Finset.univ.filter (fun j : Fin 3 ↦ f j ≠ 0) := by
          rw [hfilt]
          exact Finset.mem_univ i
        have hi : f i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
        exact (zmod2_eq_zero_or_one (f i)).resolve_left hi
      have hsum := (TauCeti.mem_singleParityCheckCode (R := ZMod 2) (ι := Fin 3)).mp hf
      simp_rw [hall] at hsum
      revert hsum
      decide
    · rw [hdist_zero]
      dsimp only [f₀]
      decide
  have hlt : 2 < TauCeti.coveringRadius ({0} : Set (Fin 3 → ZMod 2)) := by
    let y₁ : Fin 3 → ZMod 2 := Function.const (Fin 3) 1
    have hy₁ : TauCeti.hammingDistInf y₁ ({0} : Set (Fin 3 → ZMod 2)) = 3 := by
      rw [hdist_zero]
      dsimp only [y₁]
      decide
    have hle :=
      TauCeti.hammingDistInf_le_coveringRadius (Set.singleton_nonempty (0 : Fin 3 → ZMod 2)) y₁
    omega
  exact ⟨hrel, lt_of_eq_of_lt hrel hlt⟩

end Witnesses

end InformationTheory
