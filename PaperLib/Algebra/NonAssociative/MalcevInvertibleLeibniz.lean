module

public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import PaperLib.Algebra.NonAssociative.BracketLeibnizDerivation

import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Semisimple.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import PaperLib.Algebra.NonAssoc.Malcev.Sagle
import PaperLib.Algebra.NonAssociative.LeibnizJordanChevalley
import PaperLib.Algebra.NonAssociative.MalcevInvertibleDer
import PaperLib.Algebra.NonAssociative.MalcevLieAlg
import TauCeti.Algebra.Lie.Derivation.Solvable

/-!
# Nilpotency of Finite-Dimensional Malcev Algebras with Invertible Left Leibniz Derivations

This module completes the unconditional proof under standard Lean axioms of the Malcev algebra
case of the Kaygorodov–Popov theorem (2016): every finite-dimensional Malcev algebra over a field
of characteristic zero that admits an invertible left Leibniz derivation of some order $n \ge 2$
on `MalcevBracketRing M` is nilpotent.

## Proof outline

1. **Vanishing of left-power fixed points**: no nonzero finite-dimensional Malcev algebra $M$
   over an algebraically closed field of characteristic zero satisfies $M^{[d+1]} = M$ while
   admitting an invertible left Leibniz derivation of order $d + 2$. By minimal counterexample,
   the center vanishes, $\mathrm{ad}_S$ stabilizes `mulLieAlg K M`, Lie's theorem on the
   augmented algebra $\langle S \rangle + \mathcal{L}(M)$ forces `mulLieAlg K M` to be Killing,
   and innerness of derivations on a Killing Lie algebra forces $S$ to be an ordinary derivation,
   contradicting `isSolvable_mulLieAlg_of_isUnit_der` from
   `PaperLib.Algebra.NonAssociative.MalcevInvertibleDer`.
2. **Top-level induction and base-change descent**: for $I = M^{[d+1]} < M$, strong induction
   yields nilpotency of $I$, hence an abelian ideal chain from $\bot$ to $I$ (from
   `PaperLib.Algebra.NonAssociative.MalcevLieAlg`), which extends upwards to $M$ via
   $A_k = M^{[k]} + I$, proving solvability of `mulLieAlg K M` and nilpotency of $M$ via
   `isNilpotent_of_isSolvable_mulLieAlg`. Base change to `AlgebraicClosure K` via
   `MalcevBaseChange` removes the algebraic-closure assumption.

## Main declarations

* `PaperLib.MalcevAlgebra.isNilpotent_of_exists_isUnit_leftLeibnizDer`

## References

* I. Kaygorodov and Yu. Popov, *A characterization of nilpotent nonassociative algebras by
  invertible Leibniz-derivations*, J. Algebra 456 (2016), 323–347.
* W. A. Moens, *A characterisation of nilpotent Lie algebras by invertible Leibniz-derivations*,
  Comm. Algebra 41 (2013), no. 7, 2427–2440.
* A. A. Sagle, *Malcev algebras*, Trans. Amer. Math. Soc. 101 (1961), 426–458.
* E. N. Kuz'min, *Mal'tsev algebras and their representations*, Algebra and Logic 7 (1968),
  233–244.
* Zeyu Hao, Liangyun Chen, *Local derivations is a Lie algebra*, arXiv:2609.09198 (2026) (source
  licensed under CC0 1.0).
-/

public section

open scoped TensorProduct

namespace PaperLib.MalcevAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Left powers and nonexistence of nonzero $M$ with $M^{[d+1]} = M$ -/

section LeftPowerAndTheorem1

/-- Iterated left powers $M^{[k]}$ of a Malcev algebra `M`: $M^{[0]} = M$,
$M^{[k+1]} = [M^{[k]}, M]$. -/
private def leftPower (K M : Type*) [Field K] [MalcevRing M] [MalcevAlgebra K M] :
    ℕ → Submodule K M
  | 0 => ⊤
  | k + 1 => Submodule.span K {z : M | ∃ x ∈ leftPower K M k, ∃ y : M, z = ⁅x, y⁆}

private theorem leftPower_antitone {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M] :
    ∀ k : ℕ, leftPower K M (k + 1) ≤ leftPower K M k
  | 0 => le_top
  | k + 1 => by
    rw [leftPower, Submodule.span_le]
    rintro _ ⟨x, hx, y, rfl⟩
    exact Submodule.subset_span ⟨x, leftPower_antitone k hx, y, rfl⟩

private theorem leftPower_ideal_lie_mem {K M : Type*} [Field K] [MalcevRing M]
    [MalcevAlgebra K M] :
    ∀ (k : ℕ) (m : M) {x : M}, x ∈ leftPower K M k → ⁅m, x⁆ ∈ leftPower K M k
  | 0, _, _, _ => Submodule.mem_top
  | k + 1, m, x, hx => by
    have hxk : x ∈ leftPower K M k := leftPower_antitone k hx
    rw [MalcevRing.lie_skew m x]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨x, hxk, m, rfl⟩)

private def leftPowerIdeal (K M : Type*) [Field K] [MalcevRing M] [MalcevAlgebra K M] (k : ℕ) :
    MalcevIdeal K M where
  toSubmodule := leftPower K M k
  lie_mem m _ hx := leftPower_ideal_lie_mem k m hx

private theorem malcev_sum_lie {M : Type*} [MalcevRing M] {ι : Type*} (s : Finset ι)
    (f : ι → M) (y : M) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MalcevRing.zero_lie]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MalcevRing.add_lie, ih]

private theorem toMalcev_sum {M : Type*} [MalcevRing M] {ι : Type*} (s : Finset ι)
    (f : ι → MalcevBracketRing M) :
    MalcevBracketRing.toMalcev (∑ i ∈ s, f i) = ∑ i ∈ s, MalcevBracketRing.toMalcev (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private theorem leftPower_eq_span_eval {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M] :
    ∀ k : ℕ, leftPower K M k =
      Submodule.span K {z : M | ∃ x : Fin (k + 1) → M,
        z = MalcevBracketRing.toMalcev
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
            (fun i ↦ MalcevBracketRing.of (x i)))}
  | 0 => by
    refine le_antisymm ?_ le_top
    intro z _
    exact Submodule.subset_span ⟨fun _ ↦ z, by simp [NonAssocRing.leftArrangement_eval_one]⟩
  | k + 1 => by
    refine le_antisymm ?_ ?_
    · rw [leftPower, Submodule.span_le]
      rintro _ ⟨u, hu, y, rfl⟩
      rw [leftPower_eq_span_eval k] at hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, rfl⟩
        refine Submodule.subset_span ⟨Fin.snoc (α := fun _ ↦ M) x y, ?_⟩
        rw [NonAssocRing.leftArrangement_eval_add_two]
        have h1 : (fun i : Fin (k + 1) ↦
            MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x y i.castSucc)) =
            fun i ↦ MalcevBracketRing.of (x i) := by
          funext i; simp [Fin.snoc_castSucc]
        rw [h1, Fin.snoc_last]; rfl
      · rw [MalcevRing.zero_lie]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [MalcevRing.add_lie]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [MalcevAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [NonAssocRing.leftArrangement_eval_add_two]
      refine Submodule.subset_span ⟨MalcevBracketRing.toMalcev
        ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
          (fun i ↦ MalcevBracketRing.of (x i.castSucc))), ?_, x (Fin.last (k + 1)), rfl⟩
      rw [leftPower_eq_span_eval k]
      exact Submodule.subset_span ⟨fun i ↦ x i.castSucc, rfl⟩

/-- Transport an endomorphism of `MalcevBracketRing M` to `Module.End K M`. -/
private def endToMalcev {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    (S : Module.End K (MalcevBracketRing M)) : Module.End K M where
  toFun x := MalcevBracketRing.toMalcev (S (MalcevBracketRing.of x))
  map_add' _ _ := congrArg MalcevBracketRing.toMalcev (map_add S _ _)
  map_smul' r _ := congrArg MalcevBracketRing.toMalcev (map_smul S r _)

/-- Transport an endomorphism of `M` to `Module.End K (MalcevBracketRing M)`. -/
private def endOfMalcev {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    (S : Module.End K M) : Module.End K (MalcevBracketRing M) where
  toFun x := MalcevBracketRing.of (S (MalcevBracketRing.toMalcev x))
  map_add' _ _ := congrArg MalcevBracketRing.of (map_add S _ _)
  map_smul' r _ := congrArg MalcevBracketRing.of (map_smul S r _)

private theorem isUnit_of_bijective_end {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} (hf : Function.Bijective f) : IsUnit f := by
  let e := LinearEquiv.ofBijective f hf
  refine ⟨⟨f, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · ext x; exact e.apply_symm_apply x
  · ext x; exact e.symm_apply_apply x

private theorem isUnit_endToMalcev {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    {S : Module.End K (MalcevBracketRing M)} (hSu : IsUnit S) : IsUnit (endToMalcev S) := by
  obtain ⟨u, hu⟩ := hSu
  refine ⟨⟨endToMalcev S, endToMalcev (↑u⁻¹), ?_, ?_⟩, rfl⟩
  · ext x
    have hmul : S * (↑u⁻¹ : Module.End K (MalcevBracketRing M)) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    exact congrArg MalcevBracketRing.toMalcev (LinearMap.congr_fun hmul (MalcevBracketRing.of x))
  · ext x
    have hmul : (↑u⁻¹ : Module.End K (MalcevBracketRing M)) * S = 1 := by
      rw [← hu]; exact Units.inv_mul u
    exact congrArg MalcevBracketRing.toMalcev (LinearMap.congr_fun hmul (MalcevBracketRing.of x))

private theorem iSup_eigenspace_endToMalcev {K M : Type*} [Field K] [MalcevRing M]
    [MalcevAlgebra K M] {S : Module.End K (MalcevBracketRing M)}
    (hSspan : ⨆ μ : K, S.eigenspace μ = ⊤) :
    ⨆ μ : K, (endToMalcev S).eigenspace μ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hmem : MalcevBracketRing.of x ∈ ⨆ μ : K, S.eigenspace μ := hSspan ▸ Submodule.mem_top
  let e : MalcevBracketRing M →ₗ[K] M :=
    { toFun := MalcevBracketRing.toMalcev
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : (⨆ μ : K, S.eigenspace μ).map e ≤ ⨆ μ : K, (endToMalcev S).eigenspace μ := by
    rw [Submodule.map_iSup]
    refine iSup_le fun μ ↦ le_iSup_of_le μ ?_
    rintro _ ⟨v, hv, rfl⟩
    change v ∈ S.eigenspace μ at hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    exact congrArg MalcevBracketRing.toMalcev hv
  exact hle ⟨MalcevBracketRing.of x, hmem, rfl⟩

private theorem eval_isDer_eq_sum {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    {D : Module.End K M} (hD : IsDer D) :
    ∀ (k : ℕ) (x : Fin (k + 1) → M),
      D (MalcevBracketRing.toMalcev
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
            (fun i ↦ MalcevBracketRing.of (x i)))) =
        ∑ i : Fin (k + 1), MalcevBracketRing.toMalcev
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
            (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
              (MalcevBracketRing.of (D (x i)))))
  | 0, x => by
    simp [NonAssocRing.leftArrangement_eval_one]
  | k + 1, x => by
    rw [NonAssocRing.leftArrangement_eval_add_two]
    change D ⁅MalcevBracketRing.toMalcev
        ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
          (fun i ↦ MalcevBracketRing.of (x i.castSucc))), x (Fin.last (k + 1))⁆ = _
    rw [hD, eval_isDer_eq_sum hD k (fun i ↦ x i.castSucc), malcev_sum_lie]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [NonAssocRing.leftArrangement_eval_add_two]
      have h1 : (fun j : Fin (k + 1) ↦
          Function.update (fun j ↦ MalcevBracketRing.of (x j)) i.castSucc
            (MalcevBracketRing.of (D (x i.castSucc))) j.castSucc) =
          Function.update (fun j : Fin (k + 1) ↦ MalcevBracketRing.of (x j.castSucc)) i
            (MalcevBracketRing.of (D (x i.castSucc))) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hj (Fin.castSucc_injective _ h)
          simp [hj, hne]
      have h2 : Function.update (fun j ↦ MalcevBracketRing.of (x j)) i.castSucc
          (MalcevBracketRing.of (D (x i.castSucc))) (Fin.last (k + 1)) =
          MalcevBracketRing.of (x (Fin.last (k + 1))) := by
        rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm]
      rw [h1, h2]; rfl
    · rw [NonAssocRing.leftArrangement_eval_add_two]
      have h1 : (fun j : Fin (k + 1) ↦
          Function.update (fun j ↦ MalcevBracketRing.of (x j)) (Fin.last (k + 1))
            (MalcevBracketRing.of (D (x (Fin.last (k + 1))))) j.castSucc) =
          fun j ↦ MalcevBracketRing.of (x j.castSucc) := by
        funext j; rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
      rw [h1, Function.update_self]; rfl

private theorem eval_centroid_eq {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    {C : Module.End K M} (hC : ∀ x y : M, C ⁅x, y⁆ = ⁅x, C y⁆) :
    ∀ (k : ℕ) (x : Fin (k + 1) → M) (i : Fin (k + 1)),
      C (MalcevBracketRing.toMalcev
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
            (fun j ↦ MalcevBracketRing.of (x j)))) =
        MalcevBracketRing.toMalcev
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
            (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
              (MalcevBracketRing.of (C (x i)))))
  | 0, x, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp [NonAssocRing.leftArrangement_eval_one]
  | k + 1, x, i => by
    have hC_left : ∀ a b : M, C ⁅a, b⁆ = ⁅C a, b⁆ := fun a b ↦ by
      rw [MalcevRing.lie_skew a b, map_neg, hC b a, ← MalcevRing.lie_skew (C a) b]
    rw [NonAssocRing.leftArrangement_eval_add_two, NonAssocRing.leftArrangement_eval_add_two]
    refine Fin.lastCases ?_ ?_ i
    · have h1 : (fun j : Fin (k + 1) ↦
          Function.update (fun j ↦ MalcevBracketRing.of (x j)) (Fin.last (k + 1))
            (MalcevBracketRing.of (C (x (Fin.last (k + 1))))) j.castSucc) =
          fun j ↦ MalcevBracketRing.of (x j.castSucc) := by
        funext j; rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
      rw [h1, Function.update_self]
      exact hC _ _
    · intro j
      have h1 : (fun l : Fin (k + 1) ↦
          Function.update (fun l ↦ MalcevBracketRing.of (x l)) j.castSucc
            (MalcevBracketRing.of (C (x j.castSucc))) l.castSucc) =
          Function.update (fun l : Fin (k + 1) ↦ MalcevBracketRing.of (x l.castSucc)) j
            (MalcevBracketRing.of (C (x j.castSucc))) := by
        funext l
        by_cases hl : l = j
        · subst hl; simp
        · have hne : l.castSucc ≠ j.castSucc := fun h ↦ hl (Fin.castSucc_injective _ h)
          simp [hl, hne]
      have h2 : Function.update (fun l ↦ MalcevBracketRing.of (x l)) j.castSucc
          (MalcevBracketRing.of (C (x j.castSucc))) (Fin.last (k + 1)) =
          MalcevBracketRing.of (x (Fin.last (k + 1))) := by
        rw [Function.update_of_ne (Fin.castSucc_ne_last j).symm]
      rw [h1, h2]
      change C ⁅MalcevBracketRing.toMalcev _, x (Fin.last (k + 1))⁆ =
        ⁅MalcevBracketRing.toMalcev _, x (Fin.last (k + 1))⁆
      rw [hC_left, eval_centroid_eq hC k (fun l ↦ x l.castSucc) j]

private theorem lieNucleus_ideal_lie_mem {K M : Type*} [Field K] [CharZero K]
    [MalcevRing M] [MalcevAlgebra K M] (x : M) {n : M} (hn : n ∈ MalcevAlgebra.lieNucleus K M) :
    ⁅x, n⁆ ∈ MalcevAlgebra.lieNucleus K M := by
  have hmulL_der : IsDer (mulL K M n) := fun p q ↦ by
    rw [mulL_apply, mulL_apply, mulL_apply]
    exact MalcevRing.leibniz_lie_of_mem_lieNucleus hn p q
  have h2eq : (2 : K) • mulL K M ⁅n, x⁆ = innerD K M n x := by
    ext y
    have hder := hmulL_der x y
    rw [mulL_apply, mulL_apply, mulL_apply] at hder
    rw [LinearMap.smul_apply, two_smul, mulL_apply, innerD_apply, hder]
    abel
  have hder_nx : IsDer (mulL K M ⁅n, x⁆) := by
    intro p q
    have h2 := innerD_isDer K M n x p q
    rw [← h2eq] at h2
    have h2' : (2 : K) • (mulL K M ⁅n, x⁆ ⁅p, q⁆ -
        (⁅mulL K M ⁅n, x⁆ p, q⁆ + ⁅p, mulL K M ⁅n, x⁆ q⁆)) = 0 := by
      simp only [LinearMap.smul_apply, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul] at h2
      rw [smul_sub, smul_add, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2').resolve_left two_ne_zero)
  rw [MalcevRing.lie_skew x n]
  refine Submodule.neg_mem _ ?_
  rw [MalcevAlgebra.mem_lieNucleus_iff]
  intro p q
  have h := hder_nx p q
  rw [mulL_apply, mulL_apply, mulL_apply] at h
  rw [malcevJacobian_apply, MalcevRing.lie_skew ⁅p, q⁆ ⁅n, x⁆,
    MalcevRing.lie_skew ⁅q, ⁅n, x⁆⁆ p, MalcevRing.lie_skew q ⁅n, x⁆,
    MalcevRing.lie_neg, neg_neg, h]
  abel

private theorem isDer_preserves_lieNucleus {K M : Type*} [Field K] [MalcevRing M]
    [MalcevAlgebra K M] {D : Module.End K M} (hD : IsDer D) {n : M}
    (hn : n ∈ MalcevAlgebra.lieNucleus K M) :
    D n ∈ MalcevAlgebra.lieNucleus K M := by
  rw [MalcevAlgebra.mem_lieNucleus_iff] at hn ⊢
  intro x y
  have h := congrArg D (hn x y)
  simp only [malcevJacobian_apply, map_add, map_zero] at h
  rw [hD, hD, hD, hD, hD, hD, MalcevRing.add_lie, MalcevRing.add_lie, MalcevRing.add_lie] at h
  have h1 := hn (D x) y
  have h2 := hn x (D y)
  rw [malcevJacobian_apply] at h1 h2
  have hsum : malcevJacobian (D n) x y =
      (⁅⁅D n, x⁆, y⁆ + ⁅⁅n, D x⁆, y⁆ + ⁅⁅n, x⁆, D y⁆ +
        (⁅⁅D x, y⁆, n⁆ + ⁅⁅x, D y⁆, n⁆ + ⁅⁅x, y⁆, D n⁆) +
        (⁅⁅D y, n⁆, x⁆ + ⁅⁅y, D n⁆, x⁆ + ⁅⁅y, n⁆, D x⁆)) -
      (⁅⁅n, D x⁆, y⁆ + ⁅⁅D x, y⁆, n⁆ + ⁅⁅y, n⁆, D x⁆) -
      (⁅⁅n, x⁆, D y⁆ + ⁅⁅x, D y⁆, n⁆ + ⁅⁅D y, n⁆, x⁆) := by
    rw [malcevJacobian_apply]; abel
  rw [hsum, h, h1, h2, sub_zero, sub_zero]

private theorem mem_lieNucleus_of_isDer_mulL {K M : Type*} [Field K] [MalcevRing M]
    [MalcevAlgebra K M] {n : M} (hn : IsDer (mulL K M n)) :
    n ∈ MalcevAlgebra.lieNucleus K M := by
  rw [MalcevAlgebra.mem_lieNucleus_iff]
  intro x y
  have h := hn x y
  rw [mulL_apply, mulL_apply, mulL_apply] at h
  rw [malcevJacobian_apply, MalcevRing.lie_skew ⁅x, y⁆ n,
    MalcevRing.lie_skew ⁅y, n⁆ x, MalcevRing.lie_skew y n,
    MalcevRing.lie_neg, neg_neg, h]
  abel

/-- **Theorem 1**: Over an algebraically closed field of characteristic zero, no nonzero
finite-dimensional Malcev algebra `M` with $M^{[d+1]} = M$ admits an invertible left Leibniz
derivation of order $d + 2$. -/
private theorem subsingleton_of_leftPower_eq_top {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] (d : ℕ) :
    ∀ (dim : ℕ) {M : Type*} [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M],
      Module.finrank K M ≤ dim →
      leftPower K M (d + 1) = ⊤ →
      ∀ {D : Module.End K (MalcevBracketRing M)},
        NonAssocRing.IsFLeibnizDer K (MalcevBracketRing M)
          (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)) D →
        IsUnit D →
        Subsingleton M := by
  intro dim
  induction dim with
  | zero =>
    intro M _ _ _ hdim _ _ _ _
    have h0 : Module.finrank K M = 0 := Nat.eq_zero_of_le_zero hdim
    exact Module.finrank_zero_iff.mp h0
  | succ dim ih =>
    intro M _ _ _ hdim htop D hDf hDu
    let : FiniteDimensional K (MalcevBracketRing M) := ‹FiniteDimensional K M›
    obtain ⟨S, hSf, hSu, _, hSspan, _, _⟩ :=
      PaperLib.NonAssocRing.exists_semisimple_isFLeibnizDer_of_isUnit hDf hDu
    have hSf_app : ∀ x : Fin (d + 2) → MalcevBracketRing M,
        S ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval x) =
          ∑ i : Fin (d + 2), (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
            (Function.update x i (S (x i))) := by
      rwa [NonAssocRing.isFLeibnizDer_def] at hSf
    by_contra hnot_sub
    have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hnot_sub
    let Sm : Module.End K M := endToMalcev S
    have hSm_unit : IsUnit Sm := isUnit_endToMalcev hSu
    have hSm_span : ⨆ μ : K, Sm.eigenspace μ = ⊤ := iSup_eigenspace_endToMalcev hSspan
    have hSm_surj : Function.Surjective Sm := by
      obtain ⟨u, hu⟩ := hSm_unit
      intro y
      refine ⟨(↑u⁻¹ : Module.End K M) y, ?_⟩
      have hmul : Sm * (↑u⁻¹ : Module.End K M) = 1 := by rw [← hu]; exact Units.mul_inv u
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun hmul y
    -- Step 5.1: Minimality — every Sm-invariant ideal of M is ⊥ or ⊤
    have hmin : ∀ (I : MalcevIdeal K M), (∀ x ∈ I.toSubmodule, Sm x ∈ I.toSubmodule) →
        I.toSubmodule = ⊥ ∨ I.toSubmodule = ⊤ := by
      intro I hIinv
      by_cases hbot : I.toSubmodule = ⊥
      · exact Or.inl hbot
      · by_cases hItop : I.toSubmodule = ⊤
        · exact Or.inr hItop
        · exfalso
          let q := MalcevQuot.mkQLin I
          let e := MalcevQuot.equivQuot I
          let SmQ : Module.End K (MalcevQuot I) :=
            e.symm.toLinearMap.comp ((I.toSubmodule.mapQ I.toSubmodule Sm hIinv).comp e.toLinearMap)
          have hSmQ_mk : ∀ x : M, SmQ (q x) = q (Sm x) := fun x ↦ by
            apply e.injective
            simp only [SmQ, q, e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.apply_symm_apply, MalcevQuot.equivQuot_mkQLin]
            exact Submodule.mapQ_apply _ _ _ x
          let SQ : Module.End K (MalcevBracketRing (MalcevQuot I)) := endOfMalcev SmQ
          have hSQ_f : NonAssocRing.IsFLeibnizDer K (MalcevBracketRing (MalcevQuot I))
              (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)) SQ := by
            rw [NonAssocRing.isFLeibnizDer_def]
            intro x
            choose y hy using fun i ↦
              MalcevQuot.mkQLin_surjective I (MalcevBracketRing.toMalcev (x i))
            have hq_eval : ∀ (k : ℕ) (z : Fin (k + 1) → M),
                (NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
                  (fun i ↦ MalcevBracketRing.of (q (z i))) =
                MalcevBracketRing.of (q (MalcevBracketRing.toMalcev
                  ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
                    (fun i ↦ MalcevBracketRing.of (z i))))) := by
              intro k
              induction k with
              | zero => intro z; simp [NonAssocRing.leftArrangement_eval_one]
              | succ k ihk =>
                intro z
                rw [NonAssocRing.leftArrangement_eval_add_two,
                  NonAssocRing.leftArrangement_eval_add_two, ihk]
                apply congrArg MalcevBracketRing.of
                exact MalcevQuot.mkQLin_lie I _ _
            have hx_eq : x = fun i ↦ MalcevBracketRing.of (q (y i)) := by
              funext i; exact congrArg MalcevBracketRing.of (hy i).symm
            rw [hx_eq, hq_eval]
            change MalcevBracketRing.of (SmQ (q _)) = _
            rw [hSmQ_mk]
            have hSapp := congrArg MalcevBracketRing.toMalcev
              (hSf_app (fun i ↦ MalcevBracketRing.of (y i)))
            change MalcevBracketRing.of (q (MalcevBracketRing.toMalcev
              (S ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                (fun i ↦ MalcevBracketRing.of (y i)))))) = _
            rw [hSapp, toMalcev_sum, map_sum]
            have hsum_of : ∀ (s : Finset (Fin (d + 2))) (g : Fin (d + 2) → MalcevQuot I),
                MalcevBracketRing.of (∑ i ∈ s, g i) = ∑ i ∈ s, MalcevBracketRing.of (g i) := by
              intro s g
              classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihs]; rfl
            rw [hsum_of]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hupd : Function.update (fun j ↦ MalcevBracketRing.of (q (y j))) i
                (SQ (MalcevBracketRing.of (q (y i)))) =
                fun j ↦ MalcevBracketRing.of (q (Function.update y i (Sm (y i)) j)) := by
              funext j
              by_cases hj : j = i
              · subst hj; simp only [Function.update_self]; exact congrArg MalcevBracketRing.of
                  (hSmQ_mk (y j))
              · simp only [Function.update_of_ne hj]
            rw [hupd, hq_eval]
            congr 2
          have hSmQ_surj : Function.Surjective SmQ := by
            intro z
            obtain ⟨x, rfl⟩ := MalcevQuot.mkQLin_surjective I z
            obtain ⟨w, hw⟩ := hSm_surj x
            exact ⟨q w, by rw [hSmQ_mk, hw]⟩
          have hSmQ_bij : Function.Bijective SmQ :=
            ⟨LinearMap.injective_iff_surjective.mpr hSmQ_surj, hSmQ_surj⟩
          have hSQ_unit : IsUnit SQ := by
            let : FiniteDimensional K (MalcevBracketRing (MalcevQuot I)) :=
              inferInstanceAs (FiniteDimensional K (MalcevQuot I))
            refine isUnit_of_bijective_end ⟨?_, ?_⟩
            · intro a b hab
              exact congrArg MalcevBracketRing.of
                (hSmQ_bij.1 (congrArg MalcevBracketRing.toMalcev hab))
            · intro y
              obtain ⟨x, hx⟩ := hSmQ_bij.2 (MalcevBracketRing.toMalcev y)
              exact ⟨MalcevBracketRing.of x, congrArg MalcevBracketRing.of hx⟩
          have hQ_top : leftPower K (MalcevQuot I) (d + 1) = ⊤ := by
            have hmap : ∀ k : ℕ, (leftPower K M k).map q ≤ leftPower K (MalcevQuot I) k := by
              intro k
              induction k with
              | zero => exact le_top
              | succ k ihk =>
                rw [leftPower, Submodule.map_span, Submodule.span_le]
                rintro _ ⟨_, ⟨u, hu, y, rfl⟩, rfl⟩
                rw [← MalcevQuot.mkQLin_lie I u y]
                exact Submodule.subset_span ⟨q u, ihk (Submodule.mem_map_of_mem hu), q y, rfl⟩
            rw [eq_top_iff]
            intro z _
            obtain ⟨x, rfl⟩ := MalcevQuot.mkQLin_surjective I z
            exact hmap (d + 1) (Submodule.mem_map_of_mem (htop ▸ Submodule.mem_top))
          have hfin_lt : Module.finrank K (MalcevQuot I) < Module.finrank K M := by
            have heq : Module.finrank K (MalcevQuot I) = Module.finrank K (M ⧸ I.toSubmodule) :=
              e.finrank_eq
            have hadd := Submodule.finrank_quotient_add_finrank I.toSubmodule
            have hpos : 0 < Module.finrank K I.toSubmodule := by
              obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
              exact Module.finrank_pos_iff_exists_ne_zero.mpr
                ⟨⟨v, hv_mem⟩, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
            omega
          have hsubQ : Subsingleton (MalcevQuot I) := ih (by omega) hQ_top hSQ_f hSQ_unit
          obtain ⟨x, hx⟩ : ∃ x : M, x ∉ I.toSubmodule := by
            by_contra hall; push Not at hall
            exact hItop (eq_top_iff.mpr fun x _ ↦ hall x)
          exact hx ((MalcevQuot.mkQLin_eq_zero I x).mp (Subsingleton.elim (q x) 0))
    -- Note leftPower K M d = ⊤ and leftPower K M 1 = ⊤
    have hpow_le : ∀ k : ℕ, k ≤ d + 1 → leftPower K M k = ⊤ := by
      intro k hk
      have hanti : leftPower K M (d + 1) ≤ leftPower K M k := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
        rw [hm]
        clear hk hm
        induction m with
        | zero => exact le_rfl
        | succ m ihm => exact (leftPower_antitone (k + m)).trans ihm
      exact eq_top_iff.mpr (htop ▸ hanti)
    have hpow_d : leftPower K M d = ⊤ := hpow_le d (by omega)
    have hpow_1 : leftPower K M 1 = ⊤ := hpow_le 1 (by omega)
    -- Step 5.2: Center Z(M) = ⊥
    let Z : MalcevIdeal K M :=
      { toSubmodule :=
          { carrier := {z : M | ∀ x : M, ⁅x, z⁆ = 0}
            zero_mem' := fun x ↦ MalcevRing.lie_zero x
            add_mem' := fun {a b} ha hb x ↦ by rw [MalcevRing.lie_add, ha x, hb x, add_zero]
            smul_mem' := fun r {a} ha x ↦ by rw [MalcevAlgebra.lie_smul, ha x, smul_zero] }
        lie_mem := fun m z hz x ↦ by rw [hz m, MalcevRing.lie_zero] }
    have hZ_inv : ∀ z ∈ Z.toSubmodule, Sm z ∈ Z.toSubmodule := by
      intro z hz
      let φ : M →ₗ[K] M :=
        { toFun := fun w ↦ ⁅w, Sm z⁆
          map_add' := fun u v ↦ MalcevRing.add_lie u v (Sm z)
          map_smul' := fun r u ↦ MalcevAlgebra.smul_lie r u (Sm z) }
      have hker : LinearMap.ker φ = ⊤ := by
        rw [eq_top_iff, ← hpow_d, leftPower_eq_span_eval d, Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have hSapp := congrArg MalcevBracketRing.toMalcev
          (hSf_app (fun i ↦ MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x z i)))
        rw [NonAssocRing.leftArrangement_eval_add_two] at hSapp
        have hsnoc1 : (fun i : Fin (d + 1) ↦
            MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x z i.castSucc)) =
            fun i ↦ MalcevBracketRing.of (x i) := by
          funext i; simp [Fin.snoc_castSucc]
        rw [hsnoc1, Fin.snoc_last] at hSapp
        have hLHS : MalcevBracketRing.toMalcev
            (S (((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
              (fun i ↦ MalcevBracketRing.of (x i))) * MalcevBracketRing.of z)) = 0 := by
          change Sm ⁅MalcevBracketRing.toMalcev _, z⁆ = 0
          rw [hz _, map_zero]
        rw [hLHS, Fin.sum_univ_castSucc] at hSapp
        have hsum0 : ∑ i : Fin (d + 1),
            (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
              (Function.update (fun j ↦ MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x z j))
                i.castSucc (S (MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x z i.castSucc)))) =
            0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [NonAssocRing.leftArrangement_eval_add_two,
            Function.update_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last]
          change MalcevBracketRing.of ⁅MalcevBracketRing.toMalcev _, z⁆ = 0
          rw [hz _]; rfl
        rw [hsum0, zero_add, NonAssocRing.leftArrangement_eval_add_two, Function.update_self,
          Fin.snoc_last] at hSapp
        have hsnoc2 : (fun i : Fin (d + 1) ↦
            Function.update (fun j ↦ MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x z j))
              (Fin.last (d + 1)) (S (MalcevBracketRing.of z)) i.castSucc) =
            fun i ↦ MalcevBracketRing.of (x i) := by
          funext i; rw [Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc]
        rw [hsnoc2] at hSapp
        exact hSapp.symm
      intro w
      exact LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top : w ∈ LinearMap.ker φ)
    have hZ_bot : Z.toSubmodule = ⊥ := by
      rcases hmin Z hZ_inv with hbot | htopZ
      · exact hbot
      · exfalso
        have hzero : leftPower K M 1 = ⊥ := by
          rw [leftPower, eq_bot_iff, Submodule.span_le]
          rintro _ ⟨x, _, y, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_bot]
          exact (htopZ ▸ Submodule.mem_top : y ∈ Z.toSubmodule) x
        obtain ⟨x, hx⟩ := exists_ne (0 : M)
        have : x ∈ (⊥ : Submodule K M) := hzero ▸ hpow_1 ▸ Submodule.mem_top
        exact hx ((Submodule.mem_bot K).mp this)
    -- Step 5.3: ad_Sm maps mulL into L(M), hence stabilizes mulLieAlg K M
    have hSm_mulL : ∀ w : M, ⁅Sm, mulL K M w⁆ ∈ (mulL K M).range := by
      let φ : M →ₗ[K] Module.End K M :=
        { toFun := fun w ↦ ⁅Sm, mulL K M w⁆
          map_add' := fun u v ↦ by rw [map_add, lie_add]
          map_smul' := fun r u ↦ by
            rw [map_smul, RingHom.id_apply]
            change Sm * (r • mulL K M u) - (r • mulL K M u) * Sm =
              r • (Sm * mulL K M u - mulL K M u * Sm)
            rw [mul_smul_comm, smul_mul_assoc, smul_sub] }
      have hle : (⊤ : Submodule K M) ≤ (mulL K M).range.comap φ := by
        rw [← hpow_d, leftPower_eq_span_eval d, Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        refine ⟨∑ i : Fin (d + 1), MalcevBracketRing.toMalcev
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
            (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
              (S (MalcevBracketRing.of (x i))))), ?_⟩
        ext y
        have hSapp := congrArg MalcevBracketRing.toMalcev
          (hSf_app (fun i ↦ MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x y i)))
        rw [NonAssocRing.leftArrangement_eval_add_two] at hSapp
        have hsnoc1 : (fun i : Fin (d + 1) ↦
            MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x y i.castSucc)) =
            fun i ↦ MalcevBracketRing.of (x i) := by
          funext i; simp [Fin.snoc_castSucc]
        rw [hsnoc1, Fin.snoc_last, Fin.sum_univ_castSucc] at hSapp
        have hlast : (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
            (Function.update (fun j ↦ MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x y j))
              (Fin.last (d + 1))
              (S (MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x y (Fin.last (d + 1)))))) =
            ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
              (fun i ↦ MalcevBracketRing.of (x i))) * S (MalcevBracketRing.of y) := by
          rw [NonAssocRing.leftArrangement_eval_add_two, Function.update_self, Fin.snoc_last]
          congr 2
          funext i; rw [Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc]
        rw [hlast] at hSapp
        have hinit : ∀ i : Fin (d + 1),
            (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
              (Function.update (fun j ↦ MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x y j))
                i.castSucc
                (S (MalcevBracketRing.of (Fin.snoc (α := fun _ ↦ M) x y i.castSucc)))) =
            ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
              (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
                (S (MalcevBracketRing.of (x i))))) * MalcevBracketRing.of y := fun i ↦ by
          rw [NonAssocRing.leftArrangement_eval_add_two,
            Function.update_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last, Fin.snoc_castSucc]
          congr 2
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hj (Fin.castSucc_injective _ h)
            simp [hj, hne, Fin.snoc_castSucc]
        simp_rw [hinit] at hSapp
        have hto_sum : MalcevBracketRing.toMalcev
            (∑ i : Fin (d + 1),
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
                (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
                  (S (MalcevBracketRing.of (x i))))) * MalcevBracketRing.of y) =
            ⁅∑ i : Fin (d + 1), MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
                (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
                  (S (MalcevBracketRing.of (x i))))), y⁆ := by
          rw [malcev_sum_lie, toMalcev_sum]
          rfl
        have hSapp' : Sm ⁅MalcevBracketRing.toMalcev
            ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
              (fun i ↦ MalcevBracketRing.of (x i))), y⁆ =
            ⁅∑ i : Fin (d + 1), MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
                (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
                  (S (MalcevBracketRing.of (x i))))), y⁆ +
            ⁅MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
                (fun i ↦ MalcevBracketRing.of (x i))), Sm y⁆ := by
          change Sm _ = (MalcevBracketRing.toMalcev (∑ i : Fin (d + 1),
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
                (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
                  (S (MalcevBracketRing.of (x i))))) * MalcevBracketRing.of y)) +
              ⁅_, Sm y⁆ at hSapp
          rw [hto_sum] at hSapp
          exact hSapp
        change (mulL K M _) y = (Sm * mulL K M _ - mulL K M _ * Sm) y
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, mulL_apply]
        rw [hSapp', add_sub_cancel_right]
      exact fun w ↦ hle Submodule.mem_top
    let 𝔤 := mulLieAlg K M
    have hSm_stab : ∀ T ∈ 𝔤, ⁅Sm, T⁆ ∈ 𝔤 := by
      intro T hT
      change T ∈ mulLieAlg K M at hT
      rw [mulLieAlg_eq_lieSpan] at hT
      induction hT using LieSubalgebra.lieSpan_induction with
      | mem u hu =>
        obtain ⟨w, rfl⟩ := hu
        obtain ⟨v, hv⟩ := hSm_mulL w
        rw [← hv]; exact mulL_mem_mulLieAlg K M v
      | zero => rw [lie_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
      | smul r u _ hu => rw [lie_smul]; exact Submodule.smul_mem _ r hu
      | lie u v hu_mem hv_mem hu hv =>
        rw [← mulLieAlg_eq_lieSpan] at hu_mem hv_mem
        rw [leibniz_lie]
        exact add_mem (LieSubalgebra.lie_mem _ hu hv_mem) (LieSubalgebra.lie_mem _ hu_mem hv)
    let δ : LieDerivation K 𝔤 𝔤 :=
      { toFun := fun T ↦ ⟨⁅Sm, T.val⁆, hSm_stab T.val T.property⟩
        map_add' := fun u v ↦ Subtype.ext (lie_add Sm u.val v.val)
        map_smul' := fun r u ↦ Subtype.ext (lie_smul r Sm u.val)
        leibniz' := fun u v ↦ Subtype.ext (by
          change ⁅Sm, ⁅u.val, v.val⁆⁆ = ⁅u.val, ⁅Sm, v.val⁆⁆ - ⁅v.val, ⁅Sm, u.val⁆⁆
          rw [leibniz_lie Sm u.val v.val, ← lie_skew ⁅Sm, u.val⁆ v.val]
          abel) }
    -- Step 5.4: 𝔤 has trivial radical, hence IsKilling K 𝔤
    have htr_𝔤 : ∀ T : 𝔤, LinearMap.trace K M T.val = 0 := by
      suffices h : ∀ U ∈ mulLieAlg K M, LinearMap.trace K M U = 0 from fun T ↦ h T.val T.property
      intro U hU
      rw [mulLieAlg_eq_lieSpan] at hU
      induction hU using LieSubalgebra.lieSpan_induction with
      | mem u hu =>
        obtain ⟨x, rfl⟩ := hu
        exact trace_mulL_eq_zero_of_isUnit_leftLeibnizDer (by omega : 2 ≤ d + 2) hSf hSu hSspan x
      | zero => simp
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul r u _ hu => rw [map_smul, hu, smul_zero]
      | lie u v _ _ _ _ =>
        change LinearMap.trace K M (u * v - v * u) = 0
        rw [map_sub, LinearMap.trace_mul_comm K u v, sub_self]
    have hrad_bot : LieAlgebra.radical K 𝔤 = ⊥ := by
      let 𝔯 := LieAlgebra.radical K 𝔤
      have hδ_rad : ∀ T ∈ 𝔯, δ T ∈ 𝔯 := fun T hT ↦
        TauCeti.LieAlgebra.nilradical_le_radical K 𝔤
          (LieDerivation.apply_mem_nilradical_of_mem_radical δ hT)
      let 𝔤S : LieSubalgebra K (Module.End K M) :=
        { toSubmodule := (K ∙ Sm) ⊔ 𝔤.toSubmodule
          lie_mem' := by
            intro A B hA hB
            change A ∈ (K ∙ Sm) ⊔ 𝔤.toSubmodule at hA
            change B ∈ (K ∙ Sm) ⊔ 𝔤.toSubmodule at hB
            change ⁅A, B⁆ ∈ (K ∙ Sm) ⊔ 𝔤.toSubmodule
            rw [Submodule.mem_sup] at hA hB
            obtain ⟨_, hA1, G1, hG1, rfl⟩ := hA
            obtain ⟨_, hB1, G2, hG2, rfl⟩ := hB
            obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hA1
            obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hB1
            rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_self, smul_zero, smul_zero,
              zero_add, smul_lie, lie_smul]
            refine add_mem ?_ (add_mem ?_ ?_)
            · exact Submodule.mem_sup_right (Submodule.smul_mem _ c1 (hSm_stab G2 hG2))
            · rw [← lie_skew G1 Sm]
              exact Submodule.mem_sup_right
                (Submodule.smul_mem _ c2 (neg_mem (hSm_stab G1 hG1)))
            · exact Submodule.mem_sup_right (LieSubalgebra.lie_mem _ hG1 hG2) }
      let 𝔯S : LieIdeal K 𝔤S :=
        { toSubmodule := (𝔯.toSubmodule.map 𝔤.toSubmodule.subtype).comap 𝔤S.toSubmodule.subtype
          lie_mem := by
            intro A B hB
            change ⁅A.val, B.val⁆ ∈ 𝔯.toSubmodule.map 𝔤.toSubmodule.subtype
            obtain ⟨B₀, hB₀_mem, hB₀_eq⟩ := Submodule.mem_map.mp hB
            change B₀.val = B.val at hB₀_eq
            have hA := A.property
            change A.val ∈ (K ∙ Sm) ⊔ 𝔤.toSubmodule at hA
            rw [Submodule.mem_sup] at hA
            obtain ⟨_, hA1, G, hG, hAeq⟩ := hA
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA1
            rw [← hAeq, ← hB₀_eq, add_lie, smul_lie]
            refine add_mem ?_ ?_
            · refine Submodule.smul_mem _ c ?_
              exact ⟨δ B₀, hδ_rad B₀ hB₀_mem, rfl⟩
            · exact ⟨⁅(⟨G, hG⟩ : 𝔤), B₀⁆, 𝔯.lie_mem hB₀_mem, rfl⟩ }
      have h𝔯S_solv : LieAlgebra.IsSolvable 𝔯S := by
        let e : 𝔯S ≃ₗ⁅K⁆ 𝔯 :=
          { toFun := fun x ↦
              ⟨⟨x.val.val, by
                obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp x.property
                change y.val = x.val.val at hy
                rw [← hy]; exact y.property⟩, by
                obtain ⟨y, hy, hyeq⟩ := Submodule.mem_map.mp x.property
                change y.val = x.val.val at hyeq
                have : (⟨x.val.val, by rw [← hyeq]; exact y.property⟩ : 𝔤) = y :=
                    Subtype.ext hyeq.symm
                rwa [this]⟩
            invFun := fun y ↦
              ⟨⟨y.val.val, Submodule.mem_sup_right y.val.property⟩, ⟨y.val, y.property, rfl⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            map_lie' := fun {_ _} ↦ rfl }
        exact (LieAlgebra.solvable_iff_equiv_solvable e (R := K)).mpr inferInstance
      obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K 𝔯S M
      let W : LieSubmodule K 𝔤S M := LieModule.weightSpaceOfIsLieTower K M χ
      let WI : MalcevIdeal K M :=
        { toSubmodule := W.toSubmodule
          lie_mem := fun m x hx ↦ by
            have h := W.lie_mem (x := ⟨mulL K M m,
              Submodule.mem_sup_right (mulL_mem_mulLieAlg K M m)⟩) hx
            change (mulL K M m) x ∈ W.toSubmodule at h
            rwa [mulL_apply] at h }
      have hWI_inv : ∀ x ∈ WI.toSubmodule, Sm x ∈ WI.toSubmodule := fun x hx ↦
        W.lie_mem (x := ⟨Sm, Submodule.mem_sup_left (Submodule.mem_span_singleton_self Sm)⟩) hx
      have hWI_ne : WI.toSubmodule ≠ ⊥ := by
        obtain ⟨v, hv⟩ := exists_ne (0 : LieModule.weightSpace M χ)
        intro hbot
        have hv0 : (v : M) ∈ (⊥ : Submodule K M) := hbot ▸ v.property
        exact hv (Subtype.ext ((Submodule.mem_bot K).mp hv0))
      have hWI_top : WI.toSubmodule = ⊤ := (hmin WI hWI_inv).resolve_left hWI_ne
      rw [eq_bot_iff]
      intro T hT
      rw [LieSubmodule.mem_bot]
      let TS : 𝔯S := ⟨⟨T.val, Submodule.mem_sup_right T.property⟩, ⟨T, hT, rfl⟩⟩
      have hT_scal : T.val = χ TS • LinearMap.id := by
        ext v
        have hvW : v ∈ WI.toSubmodule := hWI_top ▸ Submodule.mem_top
        have hv : v ∈ LieModule.weightSpace M χ := hvW
        rw [LieModule.mem_weightSpace] at hv
        exact hv TS
      have htr0 : LinearMap.trace K M T.val = 0 := htr_𝔤 T
      rw [hT_scal, map_smul, LinearMap.trace_id, smul_eq_mul] at htr0
      have hfin_ne : (Module.finrank K M : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr hnt).ne'
      have hχ0 : χ TS = 0 := (mul_eq_zero.mp htr0).resolve_right hfin_ne
      rw [hχ0, zero_smul] at hT_scal
      exact Subtype.ext hT_scal
    have htriv : LieAlgebra.HasTrivialRadical K 𝔤 :=
      (LieAlgebra.hasTrivialRadical_iff K 𝔤).mpr hrad_bot
    let : LieAlgebra.HasTrivialRadical K 𝔤 := htriv
    let : LieAlgebra.IsKilling K 𝔤 := LieAlgebra.HasTrivialRadical.instIsKilling K 𝔤
    -- Step 5.5: Force Sm to be a derivation of M
    obtain ⟨X, hX⟩ := LieDerivation.IsKilling.exists_eq_ad δ
    have hX_comm : ∀ T : 𝔤, ⁅X.val, T.val⁆ = ⁅Sm, T.val⁆ := fun T ↦ by
      have h := congrArg Subtype.val (congrArg (fun f : LieDerivation K 𝔤 𝔤 ↦ f T) hX)
      simpa [δ] using h
    obtain ⟨a, D0, hD0, hXeq⟩ := exists_mulL_add_innerDer K M X.property
    have hD0_der : IsDer D0 := isDer_of_mem_innerDerSubmodule K M hD0
    have hinnerD_a : ∀ z : M, innerD K M a z ∈ (mulL K M).range := by
      intro z
      have h1 := hX_comm ⟨mulL K M z, mulL_mem_mulLieAlg K M z⟩
      change ⁅X.val, mulL K M z⁆ = ⁅Sm, mulL K M z⁆ at h1
      rw [hXeq, add_lie, lie_mulL_mulL, lie_isDer_mulL hD0_der z] at h1
      obtain ⟨w, hw⟩ := hSm_mulL z
      have heq : innerD K M a z = mulL K M (w + ⁅a, z⁆ - D0 z) := by
        rw [map_sub, map_add, hw]
        have h2 : innerD K M a z - mulL K M ⁅a, z⁆ + mulL K M (D0 z) = ⁅Sm, mulL K M z⁆ := h1
        rw [← h2]; abel
      exact ⟨w + ⁅a, z⁆ - D0 z, heq.symm⟩
    choose f hf using hinnerD_a
    have hf_nuc : ∀ z : M, f z ∈ MalcevAlgebra.lieNucleus K M := fun z ↦
      mem_lieNucleus_of_isDer_mulL (hf z ▸ innerD_isDer K M a z)
    have ha_br_nuc : ∀ z y : M, ⁅a, ⁅z, y⁆⁆ ∈ MalcevAlgebra.lieNucleus K M := by
      intro z y
      have h2eq : (2 : K) • ⁅a, ⁅z, y⁆⁆ = innerD K M a z y - innerD K M a y z := by
        rw [two_smul, innerD_apply, innerD_apply, MalcevRing.lie_skew y z, MalcevRing.lie_neg,
          MalcevRing.lie_skew ⁅a, y⁆ z, MalcevRing.lie_skew ⁅a, z⁆ y]
        abel
      have hrhs : innerD K M a z y - innerD K M a y z ∈ MalcevAlgebra.lieNucleus K M := by
        rw [← hf z, ← hf y, mulL_apply, mulL_apply]
        refine Submodule.sub_mem _ ?_ ?_
        · rw [MalcevRing.lie_skew (f z) y]
          exact Submodule.neg_mem _ (lieNucleus_ideal_lie_mem y (hf_nuc z))
        · rw [MalcevRing.lie_skew (f y) z]
          exact Submodule.neg_mem _ (lieNucleus_ideal_lie_mem z (hf_nuc y))
      rw [← h2eq] at hrhs
      have hinv : (2 : K)⁻¹ • ((2 : K) • ⁅a, ⁅z, y⁆⁆) = ⁅a, ⁅z, y⁆⁆ := by
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [← hinv]
      exact Submodule.smul_mem _ (2 : K)⁻¹ hrhs
    have ha_all_nuc : ∀ w : M, ⁅a, w⁆ ∈ MalcevAlgebra.lieNucleus K M := by
      have hle : leftPower K M 1 ≤ (MalcevAlgebra.lieNucleus K M).comap (mulL K M a) := by
        rw [leftPower, Submodule.span_le]
        rintro _ ⟨z, _, y, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, mulL_apply]
        exact ha_br_nuc z y
      intro w
      have hmem := hle (hpow_1 ▸ Submodule.mem_top : w ∈ leftPower K M 1)
      rwa [Submodule.mem_comap, mulL_apply] at hmem
    -- L(J) as a LieIdeal of 𝔤
    let Jsub : Submodule K (Module.End K M) := (MalcevAlgebra.lieNucleus K M).map (mulL K M)
    let J_ideal : LieIdeal K 𝔤 :=
      { toSubmodule := Jsub.comap 𝔤.toSubmodule.subtype
        lie_mem := by
          intro T U hU
          change ⁅T.val, U.val⁆ ∈ Jsub
          obtain ⟨b, D1, hD1, hTeq⟩ := exists_mulL_add_innerDer K M T.property
          obtain ⟨n, hn, hUeq⟩ := Submodule.mem_map.mp hU
          change mulL K M n = U.val at hUeq
          rw [hTeq, ← hUeq, add_lie]
          refine Submodule.add_mem _ ?_ ?_
          · rw [lie_mulL_mulL, innerD_skew K M b n]
            have h2eq : (2 : K) • mulL K M ⁅n, b⁆ = innerD K M n b := by
              ext y
              rw [LinearMap.smul_apply, two_smul, mulL_apply, innerD_apply,
                MalcevRing.leibniz_lie_of_mem_lieNucleus hn b y]
              abel
            rw [← h2eq, MalcevRing.lie_skew n b, map_neg, smul_neg, neg_neg, two_smul,
              add_sub_cancel_right]
            exact ⟨⁅b, n⁆, lieNucleus_ideal_lie_mem b hn, rfl⟩
          · rw [lie_isDer_mulL (isDer_of_mem_innerDerSubmodule K M hD1) n]
            exact ⟨D1 n,
              isDer_preserves_lieNucleus (isDer_of_mem_innerDerSubmodule K M hD1) hn, rfl⟩ }
    let La : 𝔤 := ⟨mulL K M a, mulL_mem_mulLieAlg K M a⟩
    have hLa_J : ∀ T : 𝔤, ⁅La, T⁆ ∈ J_ideal := by
      intro T
      have hmem : ∀ U ∈ 𝔤, ⁅mulL K M a, U⁆ ∈ Jsub := by
        intro U hU
        change U ∈ mulLieAlg K M at hU
        rw [mulLieAlg_eq_lieSpan] at hU
        induction hU using LieSubalgebra.lieSpan_induction with
        | mem u hu =>
          obtain ⟨z, rfl⟩ := hu
          rw [lie_mulL_mulL, ← hf z, ← map_sub]
          exact ⟨f z - ⁅a, z⁆, Submodule.sub_mem _ (hf_nuc z) (ha_all_nuc z), rfl⟩
        | zero => rw [lie_zero]; exact Submodule.zero_mem _
        | add u v _ _ hu hv => rw [lie_add]; exact Submodule.add_mem _ hu hv
        | smul r u _ hu => rw [lie_smul]; exact Submodule.smul_mem _ r hu
        | lie u v hu_mem hv_mem hu hv =>
          rw [← mulLieAlg_eq_lieSpan] at hu_mem hv_mem
          rw [leibniz_lie]
          have h1 : ⁅(⟨⁅mulL K M a, u⁆, LieSubalgebra.lie_mem _ La.property hu_mem⟩ : 𝔤),
              ⟨v, hv_mem⟩⁆ ∈ J_ideal := by
            rw [← lie_skew]
            exact neg_mem (J_ideal.lie_mem (x := ⟨v, hv_mem⟩) hu)
          have h2 : ⁅(⟨u, hu_mem⟩ : 𝔤),
              ⟨⁅mulL K M a, v⁆, LieSubalgebra.lie_mem _ La.property hv_mem⟩⁆ ∈ J_ideal :=
            J_ideal.lie_mem (x := ⟨u, hu_mem⟩) hv
          exact Submodule.add_mem _ h1 h2
      exact hmem T.val T.property
    have hLa_in_J : La ∈ J_ideal := by
      have hcompl := LieIdeal.isCompl_killingCompl J_ideal
      have hmem_sup : La ∈ J_ideal ⊔ J_ideal.killingCompl := hcompl.codisjoint.eq_top ▸ trivial
      rw [LieSubmodule.mem_sup] at hmem_sup
      obtain ⟨u, hu, v, hv, huv⟩ := hmem_sup
      have hv_center : v ∈ LieAlgebra.center K 𝔤 := by
        rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
        intro T
        have h1 : ⁅T, v⁆ ∈ J_ideal := by
          have : v = La - u := eq_sub_of_add_eq' huv
          rw [this, lie_sub]
          refine Submodule.sub_mem _ ?_ (J_ideal.lie_mem (x := T) hu)
          rw [← lie_skew]
          exact neg_mem (hLa_J T)
        have h2 : ⁅T, v⁆ ∈ J_ideal.killingCompl := J_ideal.killingCompl.lie_mem (x := T) hv
        have h3 : ⁅T, v⁆ ∈ J_ideal ⊓ J_ideal.killingCompl := ⟨h1, h2⟩
        rw [hcompl.disjoint.eq_bot, LieSubmodule.mem_bot] at h3
        exact h3
      rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hv_center
      rw [← huv, hv_center, add_zero]
      exact hu
    have hX_der : IsDer X.val := by
      obtain ⟨n, hn, hna⟩ := Submodule.mem_map.mp hLa_in_J
      change mulL K M n = mulL K M a at hna
      have hLa_der : IsDer (mulL K M a) := by
        rw [← hna]
        exact fun p q ↦ by
          rw [mulL_apply, mulL_apply, mulL_apply]
          exact MalcevRing.leibniz_lie_of_mem_lieNucleus hn p q
      intro p q
      rw [hXeq, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
        hLa_der p q, hD0_der p q, MalcevRing.add_lie, MalcevRing.lie_add]
      abel
    -- Let C = Sm - X.1; then C is a centroid and C = 0 on M^{[d+1]} = M
    let C : Module.End K M := Sm - X.val
    have hC_cent : ∀ x y : M, C ⁅x, y⁆ = ⁅x, C y⁆ := fun x y ↦ by
      have h0 : ⁅C, mulL K M x⁆ = 0 := by
        change ⁅Sm - X.val, mulL K M x⁆ = 0
        rw [sub_lie, hX_comm ⟨mulL K M x, mulL_mem_mulLieAlg K M x⟩, sub_self]
      have hy := LinearMap.congr_fun h0 y
      change C ((mulL K M x) y) - (mulL K M x) (C y) = 0 at hy
      rw [mulL_apply, mulL_apply] at hy
      exact sub_eq_zero.mp hy
    have hC_zero : C = 0 := by
      rw [← LinearMap.ker_eq_top, eq_top_iff, ← htop, leftPower_eq_span_eval (d + 1),
        Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hSapp := congrArg MalcevBracketRing.toMalcev
        (hSf_app (fun i ↦ MalcevBracketRing.of (x i)))
      have hXapp := eval_isDer_eq_sum hX_der (d + 1) x
      have hSm_eq : Sm = X.val + C := by simp [C]
      have hC_eval : C (MalcevBracketRing.toMalcev
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
            (fun j ↦ MalcevBracketRing.of (x j)))) =
          ∑ i : Fin (d + 2), MalcevBracketRing.toMalcev
            ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
              (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
                (MalcevBracketRing.of (C (x i))))) := by
        have hsub : MalcevBracketRing.toMalcev
            (S ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
              (fun j ↦ MalcevBracketRing.of (x j)))) -
            X.val (MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                (fun j ↦ MalcevBracketRing.of (x j)))) =
            C (MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                (fun j ↦ MalcevBracketRing.of (x j)))) := rfl
        rw [← hsub, hSapp, hXapp, toMalcev_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let μ := (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).toMultilinearMap K
          (MalcevBracketRing M)
        have hadd := μ.map_update_add (fun j ↦ MalcevBracketRing.of (x j)) i
          (MalcevBracketRing.of (X.val (x i))) (MalcevBracketRing.of (C (x i)))
        simp only [μ, NonAssocRing.BracketArrangement.toMultilinearMap_apply] at hadd
        have hSi : S (MalcevBracketRing.of (x i)) =
            MalcevBracketRing.of (X.val (x i)) + MalcevBracketRing.of (C (x i)) := by
          change MalcevBracketRing.of (Sm (x i)) = MalcevBracketRing.of (X.val (x i) + C (x i))
          rw [hSm_eq, LinearMap.add_apply]
        have heq := congrArg MalcevBracketRing.toMalcev (hSi ▸ hadd)
        exact sub_eq_of_eq_add' heq
      have hsum_const : ∑ i : Fin (d + 2), MalcevBracketRing.toMalcev
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
            (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
              (MalcevBracketRing.of (C (x i))))) =
          ((d + 2 : ℕ) : K) • C (MalcevBracketRing.toMalcev
            ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
              (fun j ↦ MalcevBracketRing.of (x j)))) := by
        have hterm : ∀ i : Fin (d + 2), MalcevBracketRing.toMalcev
            ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
              (Function.update (fun j ↦ MalcevBracketRing.of (x j)) i
                (MalcevBracketRing.of (C (x i))))) =
            C (MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                (fun j ↦ MalcevBracketRing.of (x j)))) := fun i ↦
          (eval_centroid_eq hC_cent (d + 1) x i).symm
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul K]
      rw [hsum_const] at hC_eval
      have hd1 : ((d + 1 : ℕ) : K) • C (MalcevBracketRing.toMalcev
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
            (fun j ↦ MalcevBracketRing.of (x j)))) = 0 := by
        have hcalc : ((d + 1 : ℕ) : K) • C (MalcevBracketRing.toMalcev
            ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
              (fun j ↦ MalcevBracketRing.of (x j)))) =
            ((d + 2 : ℕ) : K) • C (MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                (fun j ↦ MalcevBracketRing.of (x j)))) -
            C (MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                (fun j ↦ MalcevBracketRing.of (x j)))) := by
          have : ((d + 2 : ℕ) : K) = ((d + 1 : ℕ) : K) + 1 := by push_cast; ring
          rw [this, add_smul, one_smul, add_sub_cancel_right]
        rw [hcalc, ← hC_eval, sub_self]
      exact (smul_eq_zero.mp hd1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hSm_der : IsDer Sm := by
      have : Sm = X.val := sub_eq_zero.mp hC_zero
      rwa [this]
    -- Step 5.6: Ordinary-derivation case gives IsSolvable 𝔤, contradicting IsKilling + Nontrivial
    have hsolv : LieAlgebra.IsSolvable 𝔤 :=
      isSolvable_mulLieAlg_of_isUnit_der hSm_der hSm_unit hSm_span
    have htop_bot : (⊤ : LieIdeal K 𝔤) = ⊥ := by
      have hsolv_top : LieAlgebra.IsSolvable (⊤ : LieIdeal K 𝔤) :=
        (LieAlgebra.solvable_iff_equiv_solvable LieIdeal.topEquiv (R := K)).mpr hsolv
      exact LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable _
    have hZ_top : Z.toSubmodule = ⊤ := by
      rw [eq_top_iff]
      intro z _ x
      have hmem : (⟨mulL K M x, mulL_mem_mulLieAlg K M x⟩ : 𝔤) ∈ (⊥ : LieIdeal K 𝔤) :=
        htop_bot ▸ LieSubmodule.mem_top _
      rw [LieSubmodule.mem_bot] at hmem
      have h := LinearMap.congr_fun (congrArg Subtype.val hmem) z
      change (mulL K M x) z = 0 at h
      rwa [mulL_apply] at h
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have : x ∈ (⊥ : Submodule K M) := hZ_bot ▸ hZ_top ▸ Submodule.mem_top
    exact hx ((Submodule.mem_bot K).mp this)

end LeftPowerAndTheorem1

/-! ### 2. Top-level induction over algebraically closed fields and base-change descent -/

section MainTheorem

private theorem isNilpotent_of_isUnit_leftLeibnizDer_algClosed {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] (d : ℕ) :
    ∀ (dim : ℕ) {M : Type*} [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M],
      Module.finrank K M ≤ dim →
      ∀ {D : Module.End K (MalcevBracketRing M)},
        NonAssocRing.IsFLeibnizDer K (MalcevBracketRing M)
          (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)) D →
        IsUnit D →
        NonAssocAlgebra.IsNilpotent K (MalcevBracketRing M) := by
  intro dim
  induction dim with
  | zero =>
    intro M _ _ _ hdim _ _ _
    have hsub : Subsingleton M := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hdim)
    refine ⟨1, le_rfl, eq_bot_iff.mpr fun x _ ↦ ?_⟩
    rw [Submodule.mem_bot]
    exact congrArg MalcevBracketRing.of (Subsingleton.elim (MalcevBracketRing.toMalcev x) 0)
  | succ dim ih =>
    intro M _ _ _ hdim D hDf hDu
    let : FiniteDimensional K (MalcevBracketRing M) := ‹FiniteDimensional K M›
    obtain ⟨S, hSf, hSu, _, hSspan, _, _⟩ :=
      PaperLib.NonAssocRing.exists_semisimple_isFLeibnizDer_of_isUnit hDf hDu
    have hSf_app : ∀ x : Fin (d + 2) → MalcevBracketRing M,
        S ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval x) =
          ∑ i : Fin (d + 2), (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
            (Function.update x i (S (x i))) := by
      rwa [NonAssocRing.isFLeibnizDer_def] at hSf
    let I := leftPowerIdeal K M (d + 1)
    by_cases hItop : I.toSubmodule = ⊤
    · have hsub : Subsingleton M := subsingleton_of_leftPower_eq_top d (dim + 1) hdim hItop hSf hSu
      refine ⟨1, le_rfl, eq_bot_iff.mpr fun x _ ↦ ?_⟩
      rw [Submodule.mem_bot]
      exact congrArg MalcevBracketRing.of (Subsingleton.elim (MalcevBracketRing.toMalcev x) 0)
    · -- I < ⊤, so finrank K I < finrank K M; restrict S to I and apply IH
      let Sm : Module.End K M := endToMalcev S
      have hI_inv : ∀ x ∈ I.toSubmodule, Sm x ∈ I.toSubmodule := by
        intro x hx
        change x ∈ leftPower K M (d + 1) at hx
        change Sm x ∈ leftPower K M (d + 1)
        rw [leftPower_eq_span_eval (d + 1)] at hx ⊢
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨y, rfl⟩
          have hSapp := congrArg MalcevBracketRing.toMalcev
            (hSf_app (fun i ↦ MalcevBracketRing.of (y i)))
          change MalcevBracketRing.toMalcev
            (S ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
              (fun i ↦ MalcevBracketRing.of (y i)))) ∈ _
          rw [hSapp, toMalcev_sum]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          refine Submodule.subset_span ⟨Function.update y i (Sm (y i)), ?_⟩
          congr 2
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu
      let B := I.toSubMalcev.toSubmodule
      let SI : Module.End K B := Sm.restrict hI_inv
      let SBr : Module.End K (MalcevBracketRing B) := endOfMalcev SI
      have hSBr_f : NonAssocRing.IsFLeibnizDer K (MalcevBracketRing B)
          (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)) SBr := by
        rw [NonAssocRing.isFLeibnizDer_def]
        intro x
        have hinc : ∀ (k : ℕ) (z : Fin (k + 1) → B),
            MalcevBracketRing.of ((MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
                (fun i ↦ MalcevBracketRing.of (z i)))).val) =
            (NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval
              (fun i ↦ MalcevBracketRing.of (z i).val) := by
          intro k
          induction k with
          | zero => intro z; simp [NonAssocRing.leftArrangement_eval_one]
          | succ k ihk =>
            intro z
            rw [NonAssocRing.leftArrangement_eval_add_two,
              NonAssocRing.leftArrangement_eval_add_two, ← ihk]
            rfl
        have hval_eq : (MalcevBracketRing.toMalcev
            (SBr ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval x))).val =
            (MalcevBracketRing.toMalcev (∑ i : Fin (d + 2),
              (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                (Function.update x i (SBr (x i))))).val := by
          have hSapp := congrArg MalcevBracketRing.toMalcev
            (hSf_app (fun i ↦ MalcevBracketRing.of (MalcevBracketRing.toMalcev (x i)).val))
          have hLHS : (MalcevBracketRing.toMalcev
              (SBr ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval x))).val =
              Sm (MalcevBracketRing.toMalcev
                ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                  (fun i ↦ MalcevBracketRing.of (MalcevBracketRing.toMalcev (x i)).val))) := by
            change Sm (MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval x)).val = _
            congr 1
            exact congrArg MalcevBracketRing.toMalcev
              (hinc (d + 1) (fun i ↦ MalcevBracketRing.toMalcev (x i)))
          rw [hLHS]
          change MalcevBracketRing.toMalcev
            (S ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
              (fun i ↦ MalcevBracketRing.of (MalcevBracketRing.toMalcev (x i)).val))) = _
          rw [hSapp, toMalcev_sum, toMalcev_sum]
          change _ = B.subtype (∑ i : Fin (d + 2), _)
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hupd := congrArg MalcevBracketRing.toMalcev
            (hinc (d + 1) (fun j ↦ MalcevBracketRing.toMalcev
              (Function.update x i (SBr (x i)) j)))
          change _ = MalcevBracketRing.toMalcev (MalcevBracketRing.of
            (MalcevBracketRing.toMalcev
              ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                (fun j ↦ MalcevBracketRing.of
                  (MalcevBracketRing.toMalcev (Function.update x i (SBr (x i)) j))))).val)
          rw [hupd]
          congr 2
          funext j
          by_cases hj : j = i
          · subst hj; simp; rfl
          · simp [hj]
        exact congrArg MalcevBracketRing.of (Subtype.ext hval_eq)
      have hSI_inj : Function.Injective SI := by
        intro u v huv
        have hSm_inj : Function.Injective Sm := by
          obtain ⟨w, hw⟩ := isUnit_endToMalcev hSu
          intro a b hab
          have hmul : (↑w⁻¹ : Module.End K M) * Sm = 1 := by
            change (↑w⁻¹ : Module.End K M) * endToMalcev S = 1
            rw [← hw]; exact Units.inv_mul w
          have ha := LinearMap.congr_fun hmul a
          have hb := LinearMap.congr_fun hmul b
          simp only [mul_apply_eq_comp, one_apply_eq_self] at ha hb
          rw [← ha, ← hb, hab]
        exact Subtype.ext (hSm_inj (congrArg Subtype.val huv))
      have hSI_bij : Function.Bijective SI :=
        ⟨hSI_inj, LinearMap.injective_iff_surjective.mp hSI_inj⟩
      have hSBr_unit : IsUnit SBr := by
        refine isUnit_of_bijective_end ⟨?_, ?_⟩
        · intro a b hab
          exact congrArg MalcevBracketRing.of
            (hSI_bij.1 (congrArg MalcevBracketRing.toMalcev hab))
        · intro y
          obtain ⟨x, hx⟩ := hSI_bij.2 (MalcevBracketRing.toMalcev y)
          exact ⟨MalcevBracketRing.of x, congrArg MalcevBracketRing.of hx⟩
      have hfin_lt : Module.finrank K B < Module.finrank K M :=
        Submodule.finrank_lt hItop
      have hI_nil : NonAssocAlgebra.IsNilpotent K (MalcevBracketRing B) :=
        ih (by omega) hSBr_f hSBr_unit
      -- Build abelian ideal chain for I, then extend upwards via A_k = leftPower K M k ⊔ I
      obtain ⟨r, C, hC0, hCr, hCle, hCab⟩ :=
        hasAbelianIdealChain_of_nilpotent_ideal (Module.finrank K I.toSubmodule) I le_rfl hI_nil
      let topIdeal : MalcevIdeal K M :=
        { toSubmodule := ⊤
          lie_mem := fun _ _ _ ↦ Submodule.mem_top }
      let extIdeal : ℕ → MalcevIdeal K M := fun k ↦
        { toSubmodule := leftPower K M k ⊔ I.toSubmodule
          lie_mem := fun m x hx ↦ by
            rw [Submodule.mem_sup] at hx ⊢
            obtain ⟨u, hu, v, hv, rfl⟩ := hx
            rw [MalcevRing.lie_add]
            exact ⟨⁅m, u⁆, leftPower_ideal_lie_mem k m hu, ⁅m, v⁆, I.lie_mem m v hv, rfl⟩ }
      have hext_step : ∀ k : ℕ, ∀ x ∈ (extIdeal k).toSubmodule, ∀ y ∈ (extIdeal k).toSubmodule,
          ⁅x, y⁆ ∈ (extIdeal (k + 1)).toSubmodule := by
        intro k x hx y hy
        rw [Submodule.mem_sup] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := hx
        rw [MalcevRing.add_lie]
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨u, hu, y, rfl⟩)
        · exact Submodule.mem_sup_right (I.lie_mem_right hv y)
      let chain : Fin (r + (d + 1) + 1) → MalcevIdeal K M := fun idx ↦
        if h : idx.val ≤ r then C ⟨idx.val, by omega⟩
        else extIdeal (r + (d + 1) - idx.val)
      have hchain : HasAbelianIdealChain topIdeal := by
        refine ⟨r + (d + 1), chain, ?_, ?_, ?_, ?_⟩
        · simp [chain, hC0]
        · have hne : ¬ (r + (d + 1) ≤ r) := by omega
          simp [chain, Fin.last, hne, extIdeal, leftPower, topIdeal]
        · intro i
          by_cases h1 : i.val + 1 ≤ r
          · have h0 : i.val ≤ r := by omega
            simp only [chain, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
            exact hCle ⟨i.val, by omega⟩
          · by_cases h0 : i.val ≤ r
            · have hi_eq : i.val = r := by omega
              simp only [chain, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
              have hCeq : (⟨i.val, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hi_eq
              rw [hCeq, hCr]
              exact le_sup_right
            · simp only [chain, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
              have heq : r + (d + 1) - i.val = (r + (d + 1) - (i.val + 1)) + 1 := by omega
              rw [heq]
              exact sup_le_sup_right (leftPower_antitone _) _
        · intro i x hx y hy
          by_cases h1 : i.val + 1 ≤ r
          · have h0 : i.val ≤ r := by omega
            simp only [chain, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte] at hx hy ⊢
            exact hCab ⟨i.val, by omega⟩ x hx y hy
          · by_cases h0 : i.val ≤ r
            · have hi_eq : i.val = r := by omega
              simp only [chain, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte] at hx hy ⊢
              have hCeq : (⟨i.val, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hi_eq
              rw [hCeq, hCr]
              have hsub_eq : r + (d + 1) - (i.val + 1) = d := by omega
              rw [hsub_eq] at hx hy
              have hmem := hext_step d x hx y hy
              simpa [extIdeal, I, leftPowerIdeal] using hmem
            · simp only [chain, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte] at hx hy ⊢
              have heq : r + (d + 1) - i.val = (r + (d + 1) - (i.val + 1)) + 1 := by omega
              rw [heq]
              exact hext_step (r + (d + 1) - (i.val + 1)) x hx y hy
      have hsolv : LieAlgebra.IsSolvable (mulLieAlg K M) :=
        isSolvable_mulLieAlg_of_chain rfl hchain
      exact isNilpotent_of_isSolvable_mulLieAlg (by omega : 2 ≤ d + 2) hSf hSu hSspan hsolv

/-- **Kaygorodov–Popov (2016), Malcev case**: every finite-dimensional Malcev algebra over a
field of characteristic zero that admits an invertible left Leibniz derivation on
`MalcevBracketRing M` is nilpotent.

Reference: I. Kaygorodov and Yu. Popov, *A characterization of nilpotent nonassociative algebras
by invertible Leibniz-derivations*, J. Algebra 456 (2016), 323–347. -/
theorem isNilpotent_of_exists_isUnit_leftLeibnizDer
    {K : Type*} {M : Type*} [Field K] [CharZero K]
    [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M]
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (MalcevBracketRing M), IsUnit D) :
    NonAssocAlgebra.IsNilpotent K (MalcevBracketRing M) := by
  obtain ⟨D, hD_mem, hD_unit⟩ := h
  let Kbar := AlgebraicClosure K
  let : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  let : FiniteDimensional K (MalcevBracketRing M) := ‹FiniteDimensional K M›
  have hD_bc_mem := PaperLib.NonAssocRing.mem_leftLeibnizDerSet_baseChange (S := Kbar) hD_mem
  have hD_bc_unit := PaperLib.NonAssocRing.isUnit_baseChange (S := Kbar) hD_unit
  rw [NonAssocRing.mem_leftLeibnizDerSet_iff] at hD_bc_mem
  obtain ⟨n, hn2, hD_sub⟩ := hD_bc_mem
  have hD_f : NonAssocRing.IsFLeibnizDer Kbar (Kbar ⊗[K] MalcevBracketRing M)
      (NonAssocRing.leftArrangement (by omega : 1 ≤ n)) (D.baseChange Kbar) :=
    (NonAssocRing.mem_leftLeibnizDerSubmodule_iff).mp hD_sub
  rw [NonAssocRing.isFLeibnizDer_def] at hD_f
  let e : MalcevBracketRing (MalcevBaseChange K Kbar M) ≃ₗ[Kbar]
      (Kbar ⊗[K] MalcevBracketRing M) :=
    { toFun := fun x ↦ (MalcevBracketRing.toMalcev x).val
      invFun := fun y ↦ MalcevBracketRing.of ⟨y⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he_mul : ∀ x y : MalcevBracketRing (MalcevBaseChange K Kbar M),
      e (x * y) = e x * e y := fun _ _ ↦ rfl
  let Dbc := LinearMap.baseChange Kbar D
  let D' : Module.End Kbar (MalcevBracketRing (MalcevBaseChange K Kbar M)) :=
    e.symm.toLinearMap.comp (Dbc.comp e.toLinearMap)
  have hD'_f : NonAssocRing.IsFLeibnizDer Kbar (MalcevBracketRing (MalcevBaseChange K Kbar M))
      (NonAssocRing.leftArrangement (by omega : 1 ≤ n)) D' := by
    rw [NonAssocRing.isFLeibnizDer_def]
    intro x
    have he_eval : ∀ (k : ℕ) (z : Fin (k + 1) → MalcevBracketRing (MalcevBaseChange K Kbar M)),
        e ((NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval z) =
          (NonAssocRing.leftArrangement (by omega : 1 ≤ k + 1)).eval (fun i ↦ e (z i)) := by
      intro k
      induction k with
      | zero => intro z; simp [NonAssocRing.leftArrangement_eval_one]
      | succ k ihk =>
        intro z
        rw [NonAssocRing.leftArrangement_eval_add_two,
          NonAssocRing.leftArrangement_eval_add_two, he_mul, ihk]
    apply e.injective
    have he_D' : ∀ z, e (D' z) = Dbc (e z) := fun z ↦ e.apply_symm_apply (Dbc (e z))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [he_D', he_eval m x, hD_f (fun i ↦ e (x i)), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [he_eval m]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp [he_D']; rfl
    · simp [hj]
  have hD'_unit : IsUnit D' := by
    obtain ⟨u, hu⟩ := hD_bc_unit
    refine ⟨⟨D', e.symm.toLinearMap.comp ((↑u⁻¹ : Module.End Kbar _).comp e.toLinearMap),
      ?_, ?_⟩, rfl⟩
    · ext x
      apply e.injective
      have hmul : Dbc * (↑u⁻¹ : Module.End Kbar _) = 1 := by
        change LinearMap.baseChange Kbar D * (↑u⁻¹ : Module.End Kbar _) = 1
        rw [← hu]; exact Units.mul_inv u
      simpa [D', mul_apply_eq_comp] using LinearMap.congr_fun hmul (e x)
    · ext x
      apply e.injective
      have hmul : (↑u⁻¹ : Module.End Kbar _) * Dbc = 1 := by
        change (↑u⁻¹ : Module.End Kbar _) * LinearMap.baseChange Kbar D = 1
        rw [← hu]; exact Units.inv_mul u
      simpa [D', mul_apply_eq_comp] using LinearMap.congr_fun hmul (e x)
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  have hnil_Mbar : NonAssocAlgebra.IsNilpotent Kbar
      (MalcevBracketRing (MalcevBaseChange K Kbar M)) :=
    isNilpotent_of_isUnit_leftLeibnizDer_algClosed d
      (Module.finrank Kbar (MalcevBaseChange K Kbar M)) le_rfl hD'_f hD'_unit
  have hnil_bc : NonAssocAlgebra.IsNilpotent Kbar (Kbar ⊗[K] MalcevBracketRing M) := by
    obtain ⟨k, hk1, hk0⟩ := hnil_Mbar
    refine ⟨k, hk1, ?_⟩
    have hmap : ∀ m : ℕ, 1 ≤ m →
        NonAssocAlgebra.lowerPower Kbar (Kbar ⊗[K] MalcevBracketRing M) m ≤
        (NonAssocAlgebra.lowerPower Kbar (MalcevBracketRing (MalcevBaseChange K Kbar M)) m).map
          e.toLinearMap := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro hm1
        rcases m with _ | m
        · omega
        · rcases m with _ | m
          · rw [NonAssocAlgebra.lowerPower_one, NonAssocAlgebra.lowerPower_one]
            intro y _
            exact ⟨e.symm y, Submodule.mem_top, e.apply_symm_apply y⟩
          · rw [NonAssocAlgebra.lowerPower_eq_iSup _ _ (by omega : 2 ≤ m + 2)]
            refine iSup₂_le fun i hi ↦ ?_
            rw [NonAssocAlgebra.mulSubmodule_le_iff]
            simp only [Finset.mem_Ico] at hi
            intro u hu v hv
            have hu' := ihm i (by omega) (by omega) hu
            have hv' := ihm (m + 2 - i) (by omega) (by omega) hv
            obtain ⟨u₀, hu₀, rfl⟩ := Submodule.mem_map.mp hu'
            obtain ⟨v₀, hv₀, rfl⟩ := Submodule.mem_map.mp hv'
            change e u₀ * e v₀ ∈ _
            rw [← he_mul u₀ v₀]
            refine Submodule.mem_map_of_mem ?_
            rw [NonAssocAlgebra.lowerPower_eq_iSup _ _ (by omega : 2 ≤ m + 2)]
            refine Submodule.mem_iSup_of_mem i ?_
            refine Submodule.mem_iSup_of_mem (Finset.mem_Ico.mpr hi) ?_
            exact NonAssocAlgebra.mul_mem_mulSubmodule hu₀ hv₀
    refine eq_bot_iff.mpr ((hmap k hk1).trans ?_)
    rw [hk0, Submodule.map_bot]
  exact PaperLib.NonAssocRing.isNilpotent_of_baseChange hnil_bc

end MainTheorem

end PaperLib.MalcevAlgebra

end
