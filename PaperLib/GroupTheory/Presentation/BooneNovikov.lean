module

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import Mathlib.GroupTheory.FinitelyPresentedGroup

import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Main

/-!
# The Boone--Novikov Theorem on Unsolvability of the Word Problem

Complete proof in Lean with standard axioms of the **Boone--Novikov Theorem** (Novikov 1955;
Boone 1959) via Higman's Embedding Theorem (Higman 1961): there exists a finitely presented group
whose word problem is algorithmically unsolvable (and $\Sigma^0_1$ many-one complete).

Starting from any countably generated computably enumerable presentation
`PresentedGroup S` (`S: Set (FreeGroup ℕ)`, `REPred (· ∈ S)`), the proof proceeds in three steps:
1. **Conjugate-basis freeness in `FreeGroup (Fin 2)`**: for distinct generators `x ≠ y` in `Fin 2`,
   the conjugates `y^(n+1) x y^(-(n+1))` (`n: ℕ`) freely generate a rank-`ℵ₀` free subgroup of
   `FreeGroup (Fin 2)` (`FreeGroup.conjLiftFinTwo_injective`).
2. **Effective Higman--Neumann--Neumann embedding into 3 generators**: an HNN extension of
   `PresentedGroup S ∗ FreeGroup (Fin 2)` identifying `b^(n+1) a b^(-(n+1))` with
   `g_n · a^(n+1) b a^(-(n+1))` embeds `PresentedGroup S` into a 3-generated c.e.-presented group
   `PresentedGroup T` (`T ⊆ FreeGroup (Fin 3)`) with a computable word-coding homomorphism
   `FreeGroup ℕ →* FreeGroup (Fin 3)` (`PresentedGroup.exists_three_gen_rePred_embedding`).
3. **Higman embedding into a finite presentation**: applying
   `HigmanEmbedding.exists_fp_embedding_of_rePred_relators` embeds `PresentedGroup T` into a
   finitely presented group `PresentedGroup R` (`R.Finite`) with a computable word-coding
   homomorphism `FreeGroup ℕ →* FreeGroup (Fin m)` preserving word triviality
   (`PresentedGroup.exists_finite_presentation_embedding_of_rePred_nat`). Specializing `S` to
   `PresentedGroup.natGenRelators Nat.Partrec.diagonalHaltingSet` yields a nontrivial finite
   presentation with $\Sigma^0_1$ many-one complete (hence unsolvable) word problem, together with
   isomorphism invariance across all finite-generator presentations.

## Main declarations

* `FreeGroup.conjLiftFinTwo`, `FreeGroup.conjLiftFinTwo_def`, `FreeGroup.conjLiftFinTwo_of`,
  `FreeGroup.conjLiftFinTwo_injective`, `FreeGroup.not_injective_conjLiftFinTwo_self`: rank-`ℵ₀`
  conjugate free subgroup of `FreeGroup (Fin 2)` and sharpness of `x ≠ y`.
* `PresentedGroup.exists_three_gen_rePred_embedding`: effective Higman--Neumann--Neumann embedding
  of any c.e. presentation on `ℕ` into a 3-generator c.e. presentation on `Fin 3`.
* `PresentedGroup.exists_finite_presentation_embedding_of_rePred_nat`,
  `PresentedGroup.exists_finite_presentation_encode_rePred`: effective Higman embedding of any c.e.
  presentation on `ℕ` (and encoding of any c.e. set `A ⊆ ℕ`) into a finite presentation.
* `PresentedGroup.HasSolvableWordProblem.of_mulEquiv_fin`,
  `PresentedGroup.hasSolvableWordProblem_iff_of_mulEquiv_fin`: isomorphism invariance of solvable
  word problems across finite generating sets.
* `PresentedGroup.exists_finite_presentation_isManyOneComplete_wordProblem`,
  `PresentedGroup.exists_finite_presentation_unsolvable_wordProblem`,
  `Group.exists_isFinitelyPresented_unsolvable_wordProblem`: the Boone--Novikov Theorem in strong
  $\Sigma^0_1$ many-one complete, finite-presentation, and intrinsic `Group.IsFinitelyPresented`
  forms.

*
, synthesizing:
  * P. S. Novikov, *On the algorithmic unsolvability of the word problem in group theory*, Trudy
    Mat. Inst. Steklov. 44 (1955), 1--143.
  * W. W. Boone, *The word problem*, Ann. of Math. (2) 70 (1959), 207--265.
  * G. Higman, B. H. Neumann, and H. Neumann, *Embedding theorems for groups*, J. London Math. Soc.
    24 (1949), 247--254.
  * G. Higman, *Subgroups of finitely presented groups*, Proc. Roy. Soc. Ser. A 262 (1961),
    455--475.

## References

* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Monoid.Coprod

/-! ### 1. Conjugate-Basis Freeness in `FreeGroup (Fin 2)` -/

namespace FreeGroup

/-- Homomorphism `FreeGroup ℕ →* FreeGroup (Fin 2)` sending `FreeGroup.of n` to the conjugate
`FreeGroup.of y ^ (n + 1) * FreeGroup.of x * (FreeGroup.of y ^ (n + 1))⁻¹`. -/
def conjLiftFinTwo (x y : Fin 2) : FreeGroup ℕ →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun n ↦ FreeGroup.of y ^ (n + 1) * FreeGroup.of x * (FreeGroup.of y ^ (n + 1))⁻¹

/-- Definitional unfolding of `FreeGroup.conjLiftFinTwo`. -/
theorem conjLiftFinTwo_def (x y : Fin 2) :
    conjLiftFinTwo x y = FreeGroup.lift fun n ↦
      FreeGroup.of y ^ (n + 1) * FreeGroup.of x * (FreeGroup.of y ^ (n + 1))⁻¹ := rfl

/-- Evaluation of `FreeGroup.conjLiftFinTwo` on a generator `FreeGroup.of n`. -/
@[simp, grind =]
theorem conjLiftFinTwo_of (x y : Fin 2) (n : ℕ) :
    conjLiftFinTwo x y (FreeGroup.of n) =
      FreeGroup.of y ^ (n + 1) * FreeGroup.of x * (FreeGroup.of y ^ (n + 1))⁻¹ := by
  simp [conjLiftFinTwo_def]

/-- For distinct generators `x ≠ y` in `Fin 2`, the conjugates
`FreeGroup.of y ^ (n + 1) * FreeGroup.of x * (FreeGroup.of y ^ (n + 1))⁻¹` (`n : ℕ`) freely
generate a subgroup of `FreeGroup (Fin 2)`: `conjLiftFinTwo x y` is injective. -/
theorem conjLiftFinTwo_injective {x y : Fin 2} (hxy : x ≠ y) :
    Function.Injective (conjLiftFinTwo x y) := by
  let oneVec : Fin 1 → ℤ := fun _ ↦ 1
  let natVec : ℕ → (Fin 1 → ℤ) := fun n _ ↦ (n : ℤ) + 1
  have hbasePow : ∀ k : ℕ,
      HigmanEmbedding.baseVec 1 (fun _ ↦ (k : ℤ)) = (HigmanEmbedding.baseVec 1 oneVec) ^ k := by
    intro k; induction k with
    | zero => change HigmanEmbedding.baseVec 1 0 = _; simp
    | succ k ih =>
      have hadd : (fun _ : Fin 1 ↦ ((k + 1 : ℕ) : ℤ)) = (fun _ ↦ (k : ℤ)) + oneVec := by
        ext; simp [oneVec]
      rw [hadd, HigmanEmbedding.baseVec_add, ih, pow_succ]
  let Φ : FreeGroup (Fin 2) →* HigmanEmbedding.HigmanBase 1 :=
    FreeGroup.lift fun i ↦
      if i = x then HigmanEmbedding.baseC 1 else (HigmanEmbedding.baseVec 1 oneVec)⁻¹
  have hΦx : Φ (of x) = HigmanEmbedding.baseC 1 := by simp [Φ]
  have hΦy : Φ (of y) = (HigmanEmbedding.baseVec 1 oneVec)⁻¹ := by simp [Φ, hxy.symm]
  have hcomp : Φ.comp (conjLiftFinTwo x y) =
      (HigmanEmbedding.conjCHom 1).comp (FreeGroup.map natVec) := by
    ext n
    simp only [MonoidHom.comp_apply, conjLiftFinTwo_of, FreeGroup.map.of,
      HigmanEmbedding.conjCHom_of, HigmanEmbedding.conjC_def]
    have hvec : natVec n = fun _ ↦ ((n + 1 : ℕ) : ℤ) := by ext; simp [natVec]
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_pow, hΦx, hΦy, hvec,
      hbasePow (n + 1), inv_pow, inv_inv]
  have hnatVec_inj : Function.Injective natVec := fun m n h ↦ by
    have h0 := congrFun h 0; dsimp only [natVec] at h0; omega
  refine Function.Injective.of_comp (f := Φ) ?_
  change Function.Injective (Φ.comp (conjLiftFinTwo x y))
  rw [hcomp]
  exact (HigmanEmbedding.conjCHom_injective 1).comp (FreeGroup.map_injective hnatVec_inj)

/-- Sharpness of `x ≠ y` in `FreeGroup.conjLiftFinTwo_injective`: when `x = y`, every generator
maps to `FreeGroup.of x`, so `conjLiftFinTwo x x` is not injective. -/
theorem not_injective_conjLiftFinTwo_self (x : Fin 2) :
    ¬ Function.Injective (conjLiftFinTwo x x) := by
  intro hinj
  have h01 : conjLiftFinTwo x x (FreeGroup.of 0) = conjLiftFinTwo x x (FreeGroup.of 1) := by
    simp [conjLiftFinTwo_of]; group
  exact Nat.zero_ne_one (FreeGroup.of_injective (hinj h01))

end FreeGroup

/-! ### 2. Effective HNN Embedding into 3 Generators and Boone--Novikov Theorem -/

namespace PresentedGroup

section ThreeGenHNN

private def hnnU (S : Set (FreeGroup ℕ)) (n : ℕ) : PresentedGroup S ∗ FreeGroup (Fin 2) :=
  Monoid.Coprod.inr (FreeGroup.conjLiftFinTwo 0 1 (FreeGroup.of n))

private def hnnV (S : Set (FreeGroup ℕ)) (n : ℕ) : PresentedGroup S ∗ FreeGroup (Fin 2) :=
  Monoid.Coprod.inl (PresentedGroup.of n) *
    Monoid.Coprod.inr (FreeGroup.conjLiftFinTwo 1 0 (FreeGroup.of n))

private lemma injective_lift_hnnU (S : Set (FreeGroup ℕ)) :
    Function.Injective (FreeGroup.lift (hnnU S)) := by
  let proj : PresentedGroup S ∗ FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    Monoid.Coprod.lift 1 (MonoidHom.id (FreeGroup (Fin 2)))
  have hcomp : proj.comp (FreeGroup.lift (hnnU S)) = FreeGroup.conjLiftFinTwo 0 1 := by
    ext n; simp [proj, hnnU]
  have hinj : Function.Injective (proj.comp (FreeGroup.lift (hnnU S))) := by
    rw [hcomp]; exact FreeGroup.conjLiftFinTwo_injective (by decide)
  exact Function.Injective.of_comp hinj

private lemma injective_lift_hnnV (S : Set (FreeGroup ℕ)) :
    Function.Injective (FreeGroup.lift (hnnV S)) := by
  let proj : PresentedGroup S ∗ FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    Monoid.Coprod.lift 1 (MonoidHom.id (FreeGroup (Fin 2)))
  have hcomp : proj.comp (FreeGroup.lift (hnnV S)) = FreeGroup.conjLiftFinTwo 1 0 := by
    ext n; simp [proj, hnnV]
  have hinj : Function.Injective (proj.comp (FreeGroup.lift (hnnV S))) := by
    rw [hcomp]; exact FreeGroup.conjLiftFinTwo_injective (by decide)
  exact Function.Injective.of_comp hinj

private abbrev hnnSubA (S : Set (FreeGroup ℕ)) : Subgroup (PresentedGroup S ∗ FreeGroup (Fin 2)) :=
  (FreeGroup.lift (hnnU S)).range

private abbrev hnnSubB (S : Set (FreeGroup ℕ)) : Subgroup (PresentedGroup S ∗ FreeGroup (Fin 2)) :=
  (FreeGroup.lift (hnnV S)).range

private noncomputable def hnnSubIso (S : Set (FreeGroup ℕ)) : hnnSubA S ≃* hnnSubB S :=
  (MonoidHom.ofInjective (injective_lift_hnnU S)).symm.trans
    (MonoidHom.ofInjective (injective_lift_hnnV S))

private abbrev hnnThreeGenGroup (S : Set (FreeGroup ℕ)) : Type :=
  HNNExtension (PresentedGroup S ∗ FreeGroup (Fin 2)) (hnnSubA S) (hnnSubB S) (hnnSubIso S)

private lemma hnnThreeGen_conj_eq (S : Set (FreeGroup ℕ)) (n : ℕ) :
    (HNNExtension.t : hnnThreeGenGroup S) * HNNExtension.of (hnnU S n) * HNNExtension.t⁻¹ =
      HNNExtension.of (hnnV S n) := by
  let aSub : hnnSubA S := MonoidHom.ofInjective (injective_lift_hnnU S) (FreeGroup.of n)
  have ha : (aSub : PresentedGroup S ∗ FreeGroup (Fin 2)) = hnnU S n := FreeGroup.lift_apply_of
  have hφa : (hnnSubIso S aSub : PresentedGroup S ∗ FreeGroup (Fin 2)) = hnnV S n := by
    simp only [hnnSubIso, MulEquiv.trans_apply, aSub, MulEquiv.symm_apply_apply]
    exact FreeGroup.lift_apply_of
  have hconj := HNNExtension.equiv_eq_conj (φ := hnnSubIso S) aSub
  rw [ha, hφa] at hconj
  exact hconj.symm

private noncomputable def threeGenAssign (S : Set (FreeGroup ℕ)) : Fin 3 → hnnThreeGenGroup S
  | ⟨0, _⟩ => HNNExtension.t
  | ⟨1, _⟩ => HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0))
  | ⟨2, _⟩ => HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1))

private noncomputable def threeGenHom (S : Set (FreeGroup ℕ)) :
    FreeGroup (Fin 3) →* hnnThreeGenGroup S :=
  FreeGroup.lift (threeGenAssign S)

private def genCodeThree (n : ℕ) : FreeGroup (Fin 3) :=
  let t : FreeGroup (Fin 3) := FreeGroup.of 0
  let a : FreeGroup (Fin 3) := FreeGroup.of 1
  let b : FreeGroup (Fin 3) := FreeGroup.of 2
  t * (b ^ (n + 1) * a * (b ^ (n + 1))⁻¹) * t⁻¹ * (a ^ (n + 1) * b * (a ^ (n + 1))⁻¹)⁻¹

private def natToThreeGenHom : FreeGroup ℕ →* FreeGroup (Fin 3) :=
  FreeGroup.lift genCodeThree

private lemma computable_genCodeThree : Computable genCodeThree := by
  let t : FreeGroup (Fin 3) := FreeGroup.of 0
  let a : FreeGroup (Fin 3) := FreeGroup.of 1
  let b : FreeGroup (Fin 3) := FreeGroup.of 2
  have hsucc : Computable (fun n : ℕ ↦ n + 1) := Primrec.succ.to_comp
  have hbPow : Computable (fun n : ℕ ↦ b ^ (n + 1)) := (Computable.const b).pow hsucc
  have haPow : Computable (fun n : ℕ ↦ a ^ (n + 1)) := (Computable.const a).pow hsucc
  have hu : Computable (fun n : ℕ ↦ b ^ (n + 1) * a * (b ^ (n + 1))⁻¹) :=
    (hbPow.mul (Computable.const a)).mul (computable_inv.comp hbPow)
  have hv : Computable (fun n : ℕ ↦ a ^ (n + 1) * b * (a ^ (n + 1))⁻¹) :=
    (haPow.mul (Computable.const b)).mul (computable_inv.comp haPow)
  exact (((Computable.const t).mul hu).mul (Computable.const t⁻¹)).mul (computable_inv.comp hv)

private lemma computable_natToThreeGenHom : Computable natToThreeGenHom :=
  FreeGroup.computable_lift computable_genCodeThree

private lemma threeGenHom_comp_natToThreeGenHom (S : Set (FreeGroup ℕ)) :
    (threeGenHom S).comp natToThreeGenHom =
      (HNNExtension.of.comp Monoid.Coprod.inl).comp (mk S) := by
  ext n
  simp only [MonoidHom.comp_apply, natToThreeGenHom, FreeGroup.lift_apply_of, genCodeThree,
    map_mul, map_inv, map_pow, threeGenHom]
  rw [show threeGenAssign S 0 = HNNExtension.t from rfl,
    show threeGenAssign S 1 = HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0)) from rfl,
    show threeGenAssign S 2 = HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1)) from rfl]
  have huEq : (HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1)) : hnnThreeGenGroup S) ^
        (n + 1) * HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0)) *
        ((HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1))) ^ (n + 1))⁻¹ =
      HNNExtension.of (hnnU S n) := by simp [hnnU, FreeGroup.conjLiftFinTwo_of]
  have hvRightEq : (HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0)) : hnnThreeGenGroup S) ^
        (n + 1) * HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1)) *
        ((HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0))) ^ (n + 1))⁻¹ =
      HNNExtension.of (Monoid.Coprod.inr (FreeGroup.conjLiftFinTwo 1 0 (FreeGroup.of n))) := by
    simp [FreeGroup.conjLiftFinTwo_of]
  rw [huEq, hvRightEq, hnnThreeGen_conj_eq S n]
  simp only [hnnV, map_mul, PresentedGroup.of]; group

private lemma coprod_inl_injective {G₁ G₂ : Type*} [Group G₁] [Group G₂] :
    Function.Injective (Monoid.Coprod.inl : G₁ →* G₁ ∗ G₂) :=
  Function.LeftInverse.injective (Monoid.Coprod.lift_apply_inl (MonoidHom.id G₁) (1 : G₂ →* G₁))

/-! #### Auxiliary C.E. Presentation on `ℕ ⊕ Fin 2 ⊕ Unit` Isomorphic to `hnnThreeGenGroup S` -/

private abbrev BigGen : Type := ℕ ⊕ Fin 2 ⊕ Unit

private def bigGenN (n : ℕ) : FreeGroup BigGen := FreeGroup.of (Sum.inl n)

private def bigGenA : FreeGroup BigGen := FreeGroup.of (Sum.inr (Sum.inl 0))

private def bigGenB : FreeGroup BigGen := FreeGroup.of (Sum.inr (Sum.inl 1))

private def bigGenT : FreeGroup BigGen := FreeGroup.of (Sum.inr (Sum.inr ()))

private def bigInclN : FreeGroup ℕ →* FreeGroup BigGen := FreeGroup.map Sum.inl

private def bigInclF₂ : FreeGroup (Fin 2) →* FreeGroup BigGen :=
  FreeGroup.map (Sum.inr ∘ Sum.inl)

private def hnnBigRelator (n : ℕ) : FreeGroup BigGen :=
  let u := bigGenB ^ (n + 1) * bigGenA * (bigGenB ^ (n + 1))⁻¹
  let v := bigGenN n * (bigGenA ^ (n + 1) * bigGenB * (bigGenA ^ (n + 1))⁻¹)
  bigGenT * u * bigGenT⁻¹ * v⁻¹

private def hnnBigRelators (S : Set (FreeGroup ℕ)) : Set (FreeGroup BigGen) :=
  (bigInclN '' S) ∪ Set.range hnnBigRelator

private lemma computable_hnnBigRelator : Computable hnnBigRelator := by
  have hsucc : Computable (fun n : ℕ ↦ n + 1) := Primrec.succ.to_comp
  have hN : Computable bigGenN := FreeGroup.computable_of.comp Primrec.sumInl.to_comp
  have hbPow : Computable (fun n : ℕ ↦ bigGenB ^ (n + 1)) := (Computable.const bigGenB).pow hsucc
  have haPow : Computable (fun n : ℕ ↦ bigGenA ^ (n + 1)) := (Computable.const bigGenA).pow hsucc
  have hu : Computable (fun n : ℕ ↦ bigGenB ^ (n + 1) * bigGenA * (bigGenB ^ (n + 1))⁻¹) :=
    (hbPow.mul (Computable.const bigGenA)).mul (computable_inv.comp hbPow)
  have hvRight : Computable (fun n : ℕ ↦ bigGenA ^ (n + 1) * bigGenB * (bigGenA ^ (n + 1))⁻¹) :=
    (haPow.mul (Computable.const bigGenB)).mul (computable_inv.comp haPow)
  have hv : Computable (fun n : ℕ ↦
      bigGenN n * (bigGenA ^ (n + 1) * bigGenB * (bigGenA ^ (n + 1))⁻¹)) := hN.mul hvRight
  exact (((Computable.const bigGenT).mul hu).mul (Computable.const bigGenT⁻¹)).mul
    (computable_inv.comp hv)

private lemma rePred_hnnBigRelators {S : Set (FreeGroup ℕ)} (hS : REPred (· ∈ S)) :
    REPred (· ∈ hnnBigRelators S) := by
  have h1 : REPred (· ∈ bigInclN '' S) :=
    PaperLib.REPred.image hS (FreeGroup.computable_map Primrec.sumInl.to_comp)
  have h2 : REPred (· ∈ Set.range hnnBigRelator) :=
    (PaperLib.REPred.image PaperLib.REPred.true computable_hnnBigRelator).of_eq fun w ↦ by simp
  exact (h1.or h2).of_eq fun _ ↦ Iff.rfl

private noncomputable def bigGenToHNN (S : Set (FreeGroup ℕ)) : BigGen → hnnThreeGenGroup S
  | Sum.inl n => HNNExtension.of (Monoid.Coprod.inl (PresentedGroup.of n))
  | Sum.inr (Sum.inl i) => HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of i))
  | Sum.inr (Sum.inr ()) => HNNExtension.t

private lemma bigGenToHNN_rel (S : Set (FreeGroup ℕ)) :
    ∀ r ∈ hnnBigRelators S, FreeGroup.lift (bigGenToHNN S) r = 1 := by
  rintro r (⟨s, hs, rfl⟩ | ⟨n, rfl⟩)
  · have hcomp : (FreeGroup.lift (bigGenToHNN S)).comp bigInclN =
        (HNNExtension.of.comp Monoid.Coprod.inl).comp (mk S) := by
      ext k; rfl
    calc FreeGroup.lift (bigGenToHNN S) (bigInclN s)
        = HNNExtension.of (Monoid.Coprod.inl (mk S s)) :=
          DFunLike.congr_fun hcomp s
      _ = 1 := by rw [PresentedGroup.one_of_mem hs, map_one, map_one]
  · simp only [hnnBigRelator, map_mul, map_inv, map_pow, bigGenT, bigGenA, bigGenB, bigGenN,
      FreeGroup.lift_apply_of, bigGenToHNN]
    have huEq : (HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1)) : hnnThreeGenGroup S) ^
          (n + 1) * HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0)) *
          ((HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1))) ^ (n + 1))⁻¹ =
        HNNExtension.of (hnnU S n) := by
      simp [hnnU, FreeGroup.conjLiftFinTwo_of]
    have hvEq : HNNExtension.of (Monoid.Coprod.inl (PresentedGroup.of n)) *
          ((HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0)) : hnnThreeGenGroup S) ^ (n + 1) *
            HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1)) *
            ((HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0))) ^ (n + 1))⁻¹) =
        HNNExtension.of (hnnV S n) := by
      simp [hnnV, FreeGroup.conjLiftFinTwo_of]
    rw [huEq, hvEq, hnnThreeGen_conj_eq S n, mul_inv_cancel]

private noncomputable def hnnBigToGroup (S : Set (FreeGroup ℕ)) :
    PresentedGroup (hnnBigRelators S) →* hnnThreeGenGroup S :=
  PresentedGroup.toGroup (bigGenToHNN_rel S)

private lemma sRel_big (S : Set (FreeGroup ℕ)) :
    ∀ s ∈ S, FreeGroup.lift (fun n ↦ mk (hnnBigRelators S) (bigGenN n)) s = 1 := fun s hs ↦ by
  have hcomp : FreeGroup.lift (fun n ↦ mk (hnnBigRelators S) (bigGenN n)) =
      (mk (hnnBigRelators S)).comp bigInclN := by
    ext k; rfl
  rw [hcomp, MonoidHom.comp_apply]
  exact one_of_mem (Or.inl ⟨s, hs, rfl⟩)

private def coprodToHNNBig (S : Set (FreeGroup ℕ)) :
    PresentedGroup S ∗ FreeGroup (Fin 2) →* PresentedGroup (hnnBigRelators S) :=
  Monoid.Coprod.lift (PresentedGroup.toGroup (sRel_big S))
    ((mk (hnnBigRelators S)).comp bigInclF₂)

private lemma coprodToHNNBig_conj (S : Set (FreeGroup ℕ)) (a : hnnSubA S) :
    mk (hnnBigRelators S) bigGenT * coprodToHNNBig S a =
      coprodToHNNBig S (hnnSubIso S a) * mk (hnnBigRelators S) bigGenT := by
  let q := mk (hnnBigRelators S)
  have hconj_free :
      ((MulAut.conj (q bigGenT)).toMonoidHom.comp (coprodToHNNBig S)).comp
          (FreeGroup.lift (hnnU S)) =
        (coprodToHNNBig S).comp (FreeGroup.lift (hnnV S)) := by
    ext n
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      FreeGroup.lift_apply_of]
    have hu_q : coprodToHNNBig S (hnnU S n) =
        q (bigGenB ^ (n + 1) * bigGenA * (bigGenB ^ (n + 1))⁻¹) := by
      simp [coprodToHNNBig, q, hnnU, FreeGroup.conjLiftFinTwo_of, bigInclF₂, bigGenA, bigGenB]
    have hv_q : coprodToHNNBig S (hnnV S n) =
        q (bigGenN n * (bigGenA ^ (n + 1) * bigGenB * (bigGenA ^ (n + 1))⁻¹)) := by
      simp [coprodToHNNBig, q, hnnV, FreeGroup.conjLiftFinTwo_of, bigInclF₂, bigGenN, bigGenA,
        bigGenB]
    have hrel : q (hnnBigRelator n) = 1 := one_of_mem (Or.inr ⟨n, rfl⟩)
    rw [hu_q, hv_q, ← map_inv, ← map_mul, ← map_mul]
    exact mul_inv_eq_one.mp (by simpa [hnnBigRelator, map_mul, map_inv] using hrel)
  let eA := MonoidHom.ofInjective (injective_lift_hnnU S)
  let w : FreeGroup ℕ := eA.symm a
  have ha_eq : (a : PresentedGroup S ∗ FreeGroup (Fin 2)) = FreeGroup.lift (hnnU S) w := by
    have hw_eq : eA w = a := eA.apply_symm_apply a
    rw [← hw_eq]; rfl
  have hφ_eq : (hnnSubIso S a : PresentedGroup S ∗ FreeGroup (Fin 2)) =
      FreeGroup.lift (hnnV S) w := rfl
  have hw := DFunLike.congr_fun hconj_free w
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hw
  change q bigGenT * coprodToHNNBig S a = coprodToHNNBig S (hnnSubIso S a) * q bigGenT
  rw [ha_eq, hφ_eq, ← hw]
  group

private noncomputable def groupToHNNBig (S : Set (FreeGroup ℕ)) :
    hnnThreeGenGroup S →* PresentedGroup (hnnBigRelators S) :=
  HNNExtension.lift (coprodToHNNBig S) (mk (hnnBigRelators S) bigGenT) (coprodToHNNBig_conj S)

private lemma hnnBigToGroup_injective (S : Set (FreeGroup ℕ)) :
    Function.Injective (hnnBigToGroup S) := by
  refine Function.LeftInverse.injective (g := groupToHNNBig S) fun x ↦ ?_
  have hcomp : (groupToHNNBig S).comp (hnnBigToGroup S) = MonoidHom.id _ := by
    refine PresentedGroup.ext fun gen ↦ ?_
    rcases gen with n | (i | ⟨⟩)
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hnnBigToGroup, toGroup.of, bigGenToHNN,
        groupToHNNBig, HNNExtension.lift_of, coprodToHNNBig, Monoid.Coprod.lift_apply_inl]; rfl
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hnnBigToGroup, toGroup.of, bigGenToHNN,
        groupToHNNBig, HNNExtension.lift_of, coprodToHNNBig, Monoid.Coprod.lift_apply_inr,
        bigInclF₂, FreeGroup.map.of]; rfl
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hnnBigToGroup, toGroup.of, bigGenToHNN,
        groupToHNNBig, HNNExtension.lift_t]; rfl
  exact DFunLike.congr_fun hcomp x

private def threeToBigAssign : Fin 3 → FreeGroup BigGen
  | ⟨0, _⟩ => bigGenT
  | ⟨1, _⟩ => bigGenA
  | ⟨2, _⟩ => bigGenB

private lemma rePred_ker_threeGenHom {S : Set (FreeGroup ℕ)} (hS : REPred (· ∈ S)) :
    REPred (· ∈ ((threeGenHom S).ker : Set (FreeGroup (Fin 3)))) := by
  let liftThree : FreeGroup (Fin 3) →* FreeGroup BigGen := FreeGroup.lift threeToBigAssign
  have hlift_comp : Computable liftThree :=
    FreeGroup.computable_lift (Primrec.dom_finite threeToBigAssign).to_comp
  have hcomm : (hnnBigToGroup S).comp ((mk (hnnBigRelators S)).comp liftThree) = threeGenHom S := by
    ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | omega
  have hker_iff : ∀ w : FreeGroup (Fin 3),
      w ∈ ((threeGenHom S).ker : Set (FreeGroup (Fin 3))) ↔
        mk (hnnBigRelators S) (liftThree w) = 1 := fun w ↦ by
    change threeGenHom S w = 1 ↔ _
    rw [← DFunLike.congr_fun hcomm w, MonoidHom.comp_apply, MonoidHom.comp_apply,
      map_eq_one_iff (hnnBigToGroup S) (hnnBigToGroup_injective S)]
  exact (PaperLib.REPred.preimage hlift_comp (rePred_mk_eq_one (rePred_hnnBigRelators hS))).of_eq
    fun w ↦ (hker_iff w).symm

/-- **Effective Higman--Neumann--Neumann 3-Generator Embedding**: every countably generated
computably enumerable group presentation `PresentedGroup S` (`S : Set (FreeGroup ℕ)`) embeds into
a 3-generator c.e. presentation `PresentedGroup T` (`T : Set (FreeGroup (Fin 3))`) via an
injective group homomorphism `ι` intertwined with a computable word homomorphism
`f : FreeGroup ℕ →* FreeGroup (Fin 3)`. -/
theorem exists_three_gen_rePred_embedding {S : Set (FreeGroup ℕ)} (hS : REPred (· ∈ S)) :
    ∃ (T : Set (FreeGroup (Fin 3))) (ι : PresentedGroup S →* PresentedGroup T)
      (f : FreeGroup ℕ →* FreeGroup (Fin 3)),
      REPred (· ∈ T) ∧ Function.Injective ι ∧ Computable f ∧
        (mk T).comp f = ι.comp (mk S) := by
  let T : Set (FreeGroup (Fin 3)) := ((threeGenHom S).ker : Set (FreeGroup (Fin 3)))
  have hker_rel : ∀ r ∈ T, FreeGroup.lift (threeGenAssign S) r = 1 := fun _ hr ↦ hr
  let πT : PresentedGroup T →* hnnThreeGenGroup S := PresentedGroup.toGroup hker_rel
  have hπT_mk : πT.comp (mk T) = threeGenHom S := by
    ext i
    change πT (PresentedGroup.of i) = threeGenHom S (FreeGroup.of i)
    rw [PresentedGroup.toGroup.of, threeGenHom, FreeGroup.lift_apply_of]
  have hπT_inj : Function.Injective πT := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨w, rfl⟩ := mk_surjective T x
    have hw : w ∈ T := by
      change threeGenHom S w = 1
      rw [← DFunLike.congr_fun hπT_mk w]; exact hx
    exact one_of_mem hw
  have hS_rel : ∀ s ∈ S, FreeGroup.lift (fun n ↦ mk T (genCodeThree n)) s = 1 := fun s hs ↦ by
    have hlift : FreeGroup.lift (fun n ↦ mk T (genCodeThree n)) = (mk T).comp natToThreeGenHom := by
      ext k; rfl
    rw [hlift, MonoidHom.comp_apply, ← map_eq_one_iff πT hπT_inj]
    change (πT.comp (mk T)) (natToThreeGenHom s) = 1
    rw [hπT_mk]
    calc threeGenHom S (natToThreeGenHom s)
        = HNNExtension.of (Monoid.Coprod.inl (mk S s)) :=
          DFunLike.congr_fun (threeGenHom_comp_natToThreeGenHom S) s
      _ = 1 := by rw [one_of_mem hs, map_one, map_one]
  let ι : PresentedGroup S →* PresentedGroup T := PresentedGroup.toGroup hS_rel
  have hcomm : (mk T).comp natToThreeGenHom = ι.comp (mk S) := by
    ext n
    change mk T (natToThreeGenHom (FreeGroup.of n)) = ι (PresentedGroup.of n)
    simp [ι, natToThreeGenHom]
  have hι_comp : πT.comp ι = HNNExtension.of.comp Monoid.Coprod.inl := by
    refine PresentedGroup.ext fun n ↦ ?_
    change πT ((ι.comp (mk S)) (FreeGroup.of n)) = _
    rw [← hcomm, MonoidHom.comp_apply, ← MonoidHom.comp_apply, hπT_mk]
    exact DFunLike.congr_fun (threeGenHom_comp_natToThreeGenHom S) (FreeGroup.of n)
  have hι_inj : Function.Injective ι := by
    refine Function.Injective.of_comp (f := πT) ?_
    change Function.Injective (πT.comp ι)
    rw [hι_comp]
    exact (HNNExtension.of_injective (φ := hnnSubIso S)).comp coprod_inl_injective
  exact ⟨T, ι, natToThreeGenHom, rePred_ker_threeGenHom hS, hι_inj, computable_natToThreeGenHom,
    hcomm⟩

end ThreeGenHNN

/-! ### 3. Effective Higman Embedding for Countable Presentations and Boone--Novikov Theorem -/

section BooneNovikov

/-- **Effective Countable Higman Embedding Theorem**: every countably generated computably
enumerable group presentation `PresentedGroup S` (`S : Set (FreeGroup ℕ)`) embeds into a finite
presentation `PresentedGroup R` (`R : Set (FreeGroup (Fin m))`, `R.Finite`) via an injective
homomorphism `ι` intertwined with a computable word homomorphism
`f : FreeGroup ℕ →* FreeGroup (Fin m)`. -/
theorem exists_finite_presentation_embedding_of_rePred_nat {S : Set (FreeGroup ℕ)}
    (hS : REPred (· ∈ S)) :
    ∃ (m : ℕ) (R : Set (FreeGroup (Fin m))) (ι : PresentedGroup S →* PresentedGroup R)
      (f : FreeGroup ℕ →* FreeGroup (Fin m)),
      R.Finite ∧ Function.Injective ι ∧ Computable f ∧
        (mk R).comp f = ι.comp (mk S) := by
  obtain ⟨T, ιT, fT, hT_re, hιT_inj, hfT_comp, hcommT⟩ := exists_three_gen_rePred_embedding hS
  obtain ⟨H, _, _, ιH, hιH_inj⟩ := HigmanEmbedding.exists_fp_embedding_of_rePred_relators hT_re
  obtain ⟨m, R, hRfin, ⟨eH⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := H)
  choose g hg using fun i : Fin 3 ↦ mk_surjective R (eH (ιH (PresentedGroup.of i)))
  let liftR : FreeGroup (Fin 3) →* FreeGroup (Fin m) := FreeGroup.lift g
  have hliftR_comp : Computable liftR := FreeGroup.computable_lift (Primrec.dom_finite g).to_comp
  have hcommR : (mk R).comp liftR = eH.toMonoidHom.comp (ιH.comp (mk T)) := by
    ext i; simp [liftR, hg, PresentedGroup.of]
  let ι : PresentedGroup S →* PresentedGroup R := eH.toMonoidHom.comp (ιH.comp ιT)
  have hι_inj : Function.Injective ι := eH.injective.comp (hιH_inj.comp hιT_inj)
  refine ⟨m, R, ι, liftR.comp fT, hRfin, hι_inj, hliftR_comp.comp hfT_comp, ?_⟩
  rw [← MonoidHom.comp_assoc, hcommR, MonoidHom.comp_assoc, MonoidHom.comp_assoc, hcommT]
  rfl

/-- Every computably enumerable subset `A ⊆ ℕ` is computably many-one encoded into the word problem
of some finite group presentation `PresentedGroup R` (`R.Finite`). -/
theorem exists_finite_presentation_encode_rePred {A : Set ℕ} (hA : REPred (· ∈ A)) :
    ∃ (m : ℕ) (R : Set (FreeGroup (Fin m))) (code : ℕ → FreeGroup (Fin m)),
      R.Finite ∧ Computable code ∧ ∀ n : ℕ, mk R (code n) = 1 ↔ n ∈ A := by
  obtain ⟨m, R, ι, f, hRfin, hι_inj, hf_comp, hcomm⟩ :=
    exists_finite_presentation_embedding_of_rePred_nat (rePred_natGenRelators_iff.mpr hA)
  refine ⟨m, R, fun n ↦ f (FreeGroup.of n), hRfin, hf_comp.comp FreeGroup.computable_of,
    fun n ↦ ?_⟩
  have h1 := DFunLike.congr_fun hcomm (FreeGroup.of n)
  simp only [MonoidHom.comp_apply] at h1
  rw [h1, map_eq_one_iff ι hι_inj, mk_natGenRelators_of_eq_one_iff]

/-- Solvability of the word problem transfers across any group isomorphism between presentations on
finite alphabets `Fin m` and `Fin n`. -/
theorem HasSolvableWordProblem.of_mulEquiv_fin {m n : ℕ}
    {R₁ : Set (FreeGroup (Fin m))} {R₂ : Set (FreeGroup (Fin n))}
    (e : PresentedGroup R₁ ≃* PresentedGroup R₂) (h₂ : HasSolvableWordProblem R₂) :
    HasSolvableWordProblem R₁ := by
  choose g hg using fun i : Fin m ↦ mk_surjective R₂ (e (PresentedGroup.of i))
  let f : FreeGroup (Fin m) →* FreeGroup (Fin n) := FreeGroup.lift g
  have hf : Computable f := FreeGroup.computable_lift (Primrec.dom_finite g).to_comp
  have hcomm : (mk R₂).comp f = e.toMonoidHom.comp (mk R₁) := by
    ext i; simp [f, hg, PresentedGroup.of]
  have hred : ManyOneReducible (fun w : FreeGroup (Fin m) ↦ mk R₁ w = 1)
      (fun w : FreeGroup (Fin n) ↦ mk R₂ w = 1) := by
    refine ⟨f, hf, fun w ↦ ?_⟩
    dsimp only
    have hw := DFunLike.congr_fun hcomm w
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hw
    rw [hw, map_eq_one_iff e e.injective]
  exact hasSolvableWordProblem_iff.mpr
    (ComputablePred.computable_of_manyOneReducible hred (hasSolvableWordProblem_iff.mp h₂))

/-- Isomorphic group presentations on `Fin m` and `Fin n` have equivalent word-problem
solvability. -/
theorem hasSolvableWordProblem_iff_of_mulEquiv_fin {m n : ℕ}
    {R₁ : Set (FreeGroup (Fin m))} {R₂ : Set (FreeGroup (Fin n))}
    (e : PresentedGroup R₁ ≃* PresentedGroup R₂) :
    HasSolvableWordProblem R₁ ↔ HasSolvableWordProblem R₂ :=
  ⟨HasSolvableWordProblem.of_mulEquiv_fin e.symm, HasSolvableWordProblem.of_mulEquiv_fin e⟩

/-- **Strong Boone--Novikov Theorem**: there exists a finite presentation `PresentedGroup R` on
`Fin m` (`R.Finite`) such that `PresentedGroup R` is nontrivial and its word problem is
$\Sigma^0_1$ many-one complete (and in particular algorithmically unsolvable). -/
theorem exists_finite_presentation_isManyOneComplete_wordProblem :
    ∃ (m : ℕ) (R : Set (FreeGroup (Fin m))),
      R.Finite ∧ Nontrivial (PresentedGroup R) ∧ ¬ HasSolvableWordProblem R ∧
        REPred.IsManyOneComplete (fun w : FreeGroup (Fin m) ↦ mk R w = 1) := by
  obtain ⟨m, R, code, hRfin, hcode, hiff⟩ :=
    exists_finite_presentation_encode_rePred PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet
  have hredK : ManyOneReducible (· ∈ Nat.Partrec.diagonalHaltingSet)
      (fun w : FreeGroup (Fin m) ↦ mk R w = 1) :=
    ⟨code, hcode, fun n ↦ (hiff n).symm⟩
  have hcomp : REPred.IsManyOneComplete (fun w : FreeGroup (Fin m) ↦ mk R w = 1) :=
    REPred.isManyOneComplete_iff.mpr
      ⟨rePred_mk_eq_one_of_finite hRfin, fun _ hp ↦
        (Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.manyOneReducible
          hp).trans hredK⟩
  obtain ⟨w, hw⟩ := hcomp.exists_neg
  have hnt : Nontrivial (PresentedGroup R) := ⟨⟨mk R w, 1, hw⟩⟩
  exact ⟨m, R, hRfin, hnt, mt hasSolvableWordProblem_iff.mp hcomp.not_computablePred, hcomp⟩

/-- **The Boone--Novikov Theorem (Novikov 1955; Boone 1959)**: there exists a finite group
presentation `⟨Fin m | R⟩` (`R.Finite`) with unsolvable word problem. -/
theorem exists_finite_presentation_unsolvable_wordProblem :
    ∃ (m : ℕ) (R : Set (FreeGroup (Fin m))), R.Finite ∧ ¬ HasSolvableWordProblem R := by
  obtain ⟨m, R, hRfin, -, hunsolv, -⟩ := exists_finite_presentation_isManyOneComplete_wordProblem
  exact ⟨m, R, hRfin, hunsolv⟩

end BooneNovikov

end PresentedGroup

namespace Group

/-- **Intrinsic Boone--Novikov Theorem**: there exists a nontrivial finitely presented group `G`
such that *no* presentation `G ≃* PresentedGroup R` on finitely many generators `Fin n` has
solvable word problem. -/
theorem exists_isFinitelyPresented_unsolvable_wordProblem :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Group.IsFinitelyPresented G),
      ∀ (n : ℕ) (R : Set (FreeGroup (Fin n))),
        Nonempty (G ≃* PresentedGroup R) → ¬ PresentedGroup.HasSolvableWordProblem R := by
  obtain ⟨m, R₀, hR₀fin, hnt, hunsolv, -⟩ :=
    PresentedGroup.exists_finite_presentation_isManyOneComplete_wordProblem
  have : Finite R₀ := hR₀fin.to_subtype
  refine ⟨PresentedGroup R₀, inferInstance, hnt, inferInstance, fun n R ⟨e⟩ hsolv ↦
    hunsolv (PresentedGroup.HasSolvableWordProblem.of_mulEquiv_fin e hsolv)⟩

end Group
