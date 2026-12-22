module

public import PaperLib.Algebra.NonAssociative.BracketLeibnizDerivation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Eigenspace.Minpoly

/-!
# Jordan–Chevalley Theory, Base Change, and Trace Vanishing for Leibniz Derivations

Base-change stability, generalized eigenspace grading, Jordan–Chevalley semisimple decomposition,
universal trace vanishing, and multiplication-operator nilpotency criteria for higher-order
Leibniz derivations of nonassociative algebras.

## Main results

- **Base change and nilpotency descent**:
  `PaperLib.NonAssocRing.isFLeibnizDer_baseChange`,
  `PaperLib.NonAssocRing.mem_leibnizDerSubmodule_baseChange`,
  `PaperLib.NonAssocRing.mem_leftLeibnizDerSet_baseChange`,
  `PaperLib.NonAssocRing.isUnit_baseChange`,
  `PaperLib.NonAssocRing.isNilpotent_of_baseChange`.
- **Generalized eigenspace grading**:
  `PaperLib.NonAssocRing.bracketArrangement_eval_mem_maxGenEigenspace`.
- **Jordan–Chevalley semisimple part**:
  `PaperLib.NonAssocRing.isFLeibnizDer_of_isNilpotent_sub`,
  `PaperLib.NonAssocRing.exists_semisimple_isFLeibnizDer_of_isUnit`,
  `PaperLib.NonAssocRing.exists_semisimple_mem_leibnizDerSubmodule_of_isUnit`.
- **Universal trace vanishing**:
  `PaperLib.NonAssocRing.isNilpotent_mulRight_of_mem_eigenspace_leftLeibnizDer`,
  `PaperLib.NonAssocRing.trace_mulRight_eq_zero_of_exists_isUnit_leftLeibnizDer`,
  `PaperLib.NonAssocRing.trace_mulLeft_eq_zero_of_exists_isUnit_leftLeibnizDer`.
- **Multiplication-operator nilpotency criterion**:
  `PaperLib.NonAssocRing.lowerPower_two_pow_eq_bot_of_forall_mulOp_prod_eq_zero`,
  `PaperLib.NonAssocRing.isNilpotent_of_forall_mulOp_prod_eq_zero`.

## References

- N. Jacobson, *A note on automorphisms and derivations of Lie algebras*,
  Proc. Amer. Math. Soc. 6 (1955), 281–283.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
  Graduate Texts in Mathematics 9, Springer, 1972, §4.2.
- K. A. Zhevlakov, A. M. Slin'ko, I. P. Shestakov, and A. I. Shirshov,
  *Rings That Are Nearly Associative*, Academic Press, 1982.
* Zeyu Hao, Liangyun Chen, *Local derivations is a Lie algebra*, arXiv:2609.09198 (2026) (source
  licensed under CC0 1.0).
-/

public section

open scoped TensorProduct

namespace PaperLib.NonAssocRing

/-! ### 1. Base change for Leibniz derivations, units, and nilpotency descent -/

section BaseChange

private theorem bracketTree_eval_tmul {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    ∀ (t : NonAssocRing.BracketTree) (s : Fin t.leaves → S) (a : Fin t.leaves → A),
      t.eval (fun i ↦ s i ⊗ₜ[R] a i) = (∏ i : Fin t.leaves, s i) ⊗ₜ[R] t.eval a
  | .leaf, s, a => by
    dsimp only [NonAssocRing.BracketTree.leaves] at s a ⊢
    rw [NonAssocRing.BracketTree.eval_leaf, NonAssocRing.BracketTree.eval_leaf]
    exact congrArg (· ⊗ₜ[R] a 0) (Fin.prod_univ_one s).symm
  | .node l r, s, a => by
    dsimp only [NonAssocRing.BracketTree.leaves] at s a ⊢
    rw [NonAssocRing.BracketTree.eval_node, NonAssocRing.BracketTree.eval_node,
      bracketTree_eval_tmul l, bracketTree_eval_tmul r, Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg (· ⊗ₜ[R] _) (Fin.prod_univ_add s).symm

private theorem bracketArrangement_eval_tmul {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] {n : ℕ} (f : NonAssocRing.BracketArrangement n)
    (s : Fin n → S) (a : Fin n → A) :
    f.eval (fun i ↦ s i ⊗ₜ[R] a i) = (∏ i : Fin n, s i) ⊗ₜ[R] f.eval a := by
  rw [NonAssocRing.BracketArrangement.eval_def, NonAssocRing.BracketArrangement.eval_def]
  have h := bracketTree_eval_tmul (R := R) f.tree
    (s ∘ Fin.cast f.leaves_eq) (a ∘ Fin.cast f.leaves_eq)
  have hprod : ∏ i : Fin f.tree.leaves, s (Fin.cast f.leaves_eq i) = ∏ i : Fin n, s i :=
    Fintype.prod_equiv (finCongr f.leaves_eq) _ _ fun _ ↦ rfl
  have hcomp : ((fun i ↦ s i ⊗ₜ[R] a i) ∘ Fin.cast f.leaves_eq) =
      fun i ↦ (s ∘ Fin.cast f.leaves_eq) i ⊗ₜ[R] (a ∘ Fin.cast f.leaves_eq) i := rfl
  rw [hcomp, h]
  exact congrArg (· ⊗ₜ[R] _) hprod

private theorem multilinear_eq_of_forall_tmul {R S A M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module S M]
    {n : ℕ} (Φ Ψ : (Fin n → S ⊗[R] A) →ₘₗ[S] M)
    (h : ∀ (s : Fin n → S) (a : Fin n → A),
      Φ (fun i ↦ s i ⊗ₜ[R] a i) = Ψ (fun i ↦ s i ⊗ₜ[R] a i)) :
    Φ = Ψ := by
  suffices aux : ∀ (k : ℕ) (x : Fin n → S ⊗[R] A),
      (∀ i : Fin n, k ≤ i.val → ∃ s a, x i = s ⊗ₜ[R] a) → Φ x = Ψ x by
    ext x
    exact aux n x fun i hi ↦ absurd i.isLt (not_lt_of_ge hi)
  intro k
  induction k with
  | zero =>
    intro x hx
    choose s a hsa using fun i : Fin n ↦ hx i (Nat.zero_le i.val)
    have hfun : x = fun i ↦ s i ⊗ₜ[R] a i := funext hsa
    rw [hfun]
    exact h s a
  | succ k ih =>
    intro x hx
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      have hupd : ∀ z : S ⊗[R] A,
          Φ (Function.update x j z) = Ψ (Function.update x j z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul s a =>
          refine ih (Function.update x j (s ⊗ₜ[R] a)) fun i hi ↦ ?_
          by_cases hij : i = j
          · subst hij
            exact ⟨s, a, by simp⟩
          · rw [Function.update_of_ne hij]
            have hval : i.val ≠ k := fun heq ↦ hij (Fin.ext heq)
            exact hx i (by omega)
        | add z₁ z₂ hz₁ hz₂ =>
          rw [MultilinearMap.map_update_add, MultilinearMap.map_update_add, hz₁, hz₂]
      simpa only [Function.update_eq_self] using hupd (x j)
    · exact ih x fun i hi ↦ absurd i.isLt (by omega)

/-- Extension of scalars preserves $f$-Leibniz derivations for every bracket arrangement $f$. -/
theorem isFLeibnizDer_baseChange {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} {f : NonAssocRing.BracketArrangement n} {D : Module.End R A}
    (hD : NonAssocRing.IsFLeibnizDer R A f D) :
    NonAssocRing.IsFLeibnizDer S (S ⊗[R] A) f (D.baseChange S) := by
  classical
  let μ := f.toMultilinearMap S (S ⊗[R] A)
  let Φ : (Fin n → S ⊗[R] A) →ₘₗ[S] (S ⊗[R] A) :=
    (D.baseChange S).compMultilinearMap μ
  let Ψ : (Fin n → S ⊗[R] A) →ₘₗ[S] (S ⊗[R] A) :=
    ∑ i : Fin n, μ.compLinearMap (fun j ↦ if j = i then D.baseChange S else LinearMap.id)
  have hEq : Φ = Ψ := by
    refine multilinear_eq_of_forall_tmul Φ Ψ fun s a ↦ ?_
    simp only [Φ, Ψ, μ, LinearMap.compMultilinearMap_apply, sum_apply,
      MultilinearMap.compLinearMap_apply, NonAssocRing.BracketArrangement.toMultilinearMap_apply]
    rw [bracketArrangement_eval_tmul, LinearMap.baseChange_tmul,
      NonAssocRing.isFLeibnizDer_iff.mp hD a, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun j : Fin n ↦
        (if j = i then D.baseChange S else LinearMap.id) (s j ⊗ₜ[R] a j)) =
        fun j : Fin n ↦ s j ⊗ₜ[R] Function.update a i (D (a i)) j := by
      funext j
      split_ifs with hji
      · subst hji
        simp only [LinearMap.baseChange_tmul, Function.update_self]
      · simp only [LinearMap.id_apply, Function.update_of_ne hji]
    rw [hfun, bracketArrangement_eval_tmul]
  rw [NonAssocRing.isFLeibnizDer_iff]
  intro x
  have hx := DFunLike.congr_fun hEq x
  simp only [Φ, Ψ, μ, LinearMap.compMultilinearMap_apply, sum_apply,
    MultilinearMap.compLinearMap_apply,
    NonAssocRing.BracketArrangement.toMultilinearMap_apply] at hx
  rw [hx]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg f.eval <| funext fun j ↦ ?_
  split_ifs with hji
  · subst hji; simp only [Function.update_self]
  · simp only [LinearMap.id_apply, Function.update_of_ne hji]

/-- Extension of scalars preserves the submodule of order-$n$ Leibniz derivations. -/
theorem mem_leibnizDerSubmodule_baseChange {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] {n : ℕ} {D : Module.End R A}
    (hD : D ∈ NonAssocRing.leibnizDerSubmodule R A n) :
    D.baseChange S ∈ NonAssocRing.leibnizDerSubmodule S (S ⊗[R] A) n := by
  rw [NonAssocRing.mem_leibnizDerSubmodule_iff] at hD ⊢
  exact fun f ↦ isFLeibnizDer_baseChange (hD f)

/-- Extension of scalars preserves the set of left Leibniz derivations. -/
theorem mem_leftLeibnizDerSet_baseChange {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] {D : Module.End R A}
    (hD : D ∈ NonAssocRing.leftLeibnizDerSet R A) :
    D.baseChange S ∈ NonAssocRing.leftLeibnizDerSet S (S ⊗[R] A) := by
  rw [NonAssocRing.mem_leftLeibnizDerSet_iff] at hD ⊢
  obtain ⟨n, hn, hDn⟩ := hD
  rw [NonAssocRing.mem_leftLeibnizDerSubmodule_iff] at hDn
  exact ⟨n, hn, (NonAssocRing.mem_leftLeibnizDerSubmodule_iff).mpr
    (isFLeibnizDer_baseChange hDn)⟩

/-- Extension of scalars preserves invertibility of endomorphisms. -/
theorem isUnit_baseChange {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] {D : Module.End R M} (hD : IsUnit D) :
    IsUnit (D.baseChange S) := by
  obtain ⟨u, rfl⟩ := hD
  refine isUnit_iff_exists.mpr ⟨(u⁻¹ : (Module.End R M)ˣ).val.baseChange S, ?_, ?_⟩
  · rw [← LinearMap.baseChange_mul, Units.mul_inv]
    exact LinearMap.baseChange_one R M
  · rw [← LinearMap.baseChange_mul, Units.inv_mul]
    exact LinearMap.baseChange_one R M

private theorem tmul_one_mem_lowerPower {K S A : Type*} [CommRing K] [CommRing S] [Algebra K S]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A] :
    ∀ (k : ℕ), 1 ≤ k → ∀ {x : A}, x ∈ NonAssocAlgebra.lowerPower K A k →
      (1 : S) ⊗ₜ[K] x ∈ NonAssocAlgebra.lowerPower S (S ⊗[K] A) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases k with _ | _ | k
    · omega
    · intro x _
      simp [NonAssocAlgebra.lowerPower_one]
    · let ι : A →ₗ[K] S ⊗[K] A := TensorProduct.mk K S A 1
      change ∀ {x : A}, x ∈ NonAssocAlgebra.lowerPower K A (k + 2) →
        ι x ∈ (NonAssocAlgebra.lowerPower S (S ⊗[K] A) (k + 2)).restrictScalars K
      suffices hle : NonAssocAlgebra.lowerPower K A (k + 2) ≤
          ((NonAssocAlgebra.lowerPower S (S ⊗[K] A) (k + 2)).restrictScalars K).comap ι from
        fun {_} hx ↦ hle hx
      rw [NonAssocAlgebra.lowerPower_eq_iSup K A (by omega)]
      refine iSup₂_le fun i hi ↦ ?_
      rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro x hx y hy
      simp only [Finset.mem_Ico] at hi
      have hx' : (1 : S) ⊗ₜ[K] x ∈ NonAssocAlgebra.lowerPower S (S ⊗[K] A) i :=
        ih i hi.2 hi.1 hx
      have hy' : (1 : S) ⊗ₜ[K] y ∈ NonAssocAlgebra.lowerPower S (S ⊗[K] A) (k + 2 - i) :=
        ih (k + 2 - i) (by omega) (by omega) hy
      have hmul := NonAssocAlgebra.mul_mem_lowerPower (R := S) (A := S ⊗[K] A)
        hi.1 (by omega) hx' hy'
      rw [show i + (k + 2 - i) = k + 2 by omega] at hmul
      change (1 : S) ⊗ₜ[K] (x * y) ∈ NonAssocAlgebra.lowerPower S (S ⊗[K] A) (k + 2)
      rwa [show (1 : S) ⊗ₜ[K] (x * y) = ((1 : S) ⊗ₜ[K] x) * ((1 : S) ⊗ₜ[K] y) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]

/-- Nilpotency of a nonassociative algebra descends along field extensions. -/
theorem isNilpotent_of_baseChange {K S A : Type*} [Field K] [Field S] [Algebra K S]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    (h : NonAssocAlgebra.IsNilpotent S (S ⊗[K] A)) :
    NonAssocAlgebra.IsNilpotent K A := by
  obtain ⟨k, hk, hbot⟩ := h
  refine ⟨k, hk, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hmem : (1 : S) ⊗ₜ[K] x ∈ NonAssocAlgebra.lowerPower S (S ⊗[K] A) k :=
    tmul_one_mem_lowerPower k hk hx
  rw [hbot, Submodule.mem_bot] at hmem
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K S)
    (LinearMap.ker_eq_bot.mpr (algebraMap K S).injective)
  have hφ1 : φ 1 = 1 := by
    have h1 := LinearMap.congr_fun hφ (1 : K)
    simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, LinearMap.id_apply] using h1
  have hzero : (TensorProduct.lid K A) ((TensorProduct.map φ LinearMap.id) ((1 : S) ⊗ₜ[K] x)) =
      0 := by
    rw [hmem, map_zero, map_zero]
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, hφ1, one_smul,
    Submodule.mem_bot] using hzero

end BaseChange

/-! ### 2. Generalized eigenspace grading for arbitrary bracket arrangements -/

section GenEigenspaceGrading

private theorem sub_sum_smul_apply_eval {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} (f : NonAssocRing.BracketArrangement n) (D : Module.End R A)
    (hD : NonAssocRing.IsFLeibnizDer R A f D) (μ : Fin n → R) (x : Fin n → A) :
    (D - (∑ i : Fin n, μ i) • (1 : Module.End R A)) (f.eval x) =
      ∑ i : Fin n, f.eval (Function.update x i ((D - μ i • (1 : Module.End R A)) (x i))) := by
  have hterm : ∀ i : Fin n,
      f.eval (Function.update x i ((D - μ i • (1 : Module.End R A)) (x i))) =
        f.eval (Function.update x i (D (x i))) - μ i • f.eval x := by
    intro i
    rw [← NonAssocRing.BracketArrangement.toMultilinearMap_apply R A f,
      LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      MultilinearMap.map_update_sub, MultilinearMap.map_update_smul, Function.update_eq_self,
      RingHom.id_apply, NonAssocRing.BracketArrangement.toMultilinearMap_apply,
      NonAssocRing.BracketArrangement.toMultilinearMap_apply]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← NonAssocRing.isFLeibnizDer_iff.mp hD x]
  rfl

private theorem pow_sub_sum_smul_apply_eval_eq_zero {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} (f : NonAssocRing.BracketArrangement n) (D : Module.End R A)
    (hD : NonAssocRing.IsFLeibnizDer R A f D) (μ : Fin n → R) :
    ∀ (M : ℕ) (k : Fin n → ℕ) (x : Fin n → A),
      (∑ i : Fin n, k i) = M →
      (∀ i : Fin n, ((D - μ i • (1 : Module.End R A)) ^ k i) (x i) = 0) →
      ((D - (∑ i : Fin n, μ i) • (1 : Module.End R A)) ^ M) (f.eval x) = 0 := by
  have hn : 0 < n := f.leaves_eq ▸ f.tree.leaves_pos
  intro M
  induction M with
  | zero =>
    intro k x hsum hk
    let i₀ : Fin n := ⟨0, hn⟩
    have hi₀ : k i₀ = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) i₀ (Finset.mem_univ i₀)
    have hx₀ : x i₀ = 0 := by
      have h := hk i₀
      rwa [hi₀, pow_zero, one_apply_eq_self] at h
    have hev : f.eval x = 0 := by
      rw [← NonAssocRing.BracketArrangement.toMultilinearMap_apply R A f]
      exact (f.toMultilinearMap R A).map_coord_zero i₀ hx₀
    rw [pow_zero, one_apply_eq_self, hev]
  | succ M ih =>
    intro k x hsum hk
    by_cases hzero : ∃ i : Fin n, k i = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hx₀ : x i₀ = 0 := by
        have h := hk i₀
        rwa [hi₀, pow_zero, one_apply_eq_self] at h
      have hev : f.eval x = 0 := by
        rw [← NonAssocRing.BracketArrangement.toMultilinearMap_apply R A f]
        exact (f.toMultilinearMap R A).map_coord_zero i₀ hx₀
      rw [hev, map_zero]
    · push Not at hzero
      rw [pow_succ, mul_apply_eq_comp, sub_sum_smul_apply_eval f D hD μ x, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hki : 1 ≤ k i := Nat.one_le_iff_ne_zero.mpr (hzero i)
      refine ih (Function.update k i (k i - 1))
        (Function.update x i ((D - μ i • (1 : Module.End R A)) (x i))) ?_ ?_
      · have hsplit := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i)
        have hsplit' := Finset.add_sum_erase Finset.univ (Function.update k i (k i - 1))
          (Finset.mem_univ i)
        have herase : ∑ j ∈ Finset.univ.erase i, Function.update k i (k i - 1) j =
            ∑ j ∈ Finset.univ.erase i, k j :=
          Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [Function.update_self, herase] at hsplit'
        omega
      · intro j
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, Function.update_self, ← mul_apply_eq_comp, ← pow_succ,
            Nat.sub_add_cancel hki]
          exact hk j
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
          exact hk j

/-- The evaluation of a bracket arrangement $f$ on generalized eigenvectors of an $f$-Leibniz
derivation $D$ lies in the generalized eigenspace for the sum of the eigenvalues. -/
theorem bracketArrangement_eval_mem_maxGenEigenspace {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} {f : NonAssocRing.BracketArrangement n} {D : Module.End R A}
    (hD : NonAssocRing.IsFLeibnizDer R A f D) {μ : Fin n → R} {x : Fin n → A}
    (hx : ∀ i : Fin n, x i ∈ Module.End.maxGenEigenspace D (μ i)) :
    f.eval x ∈ Module.End.maxGenEigenspace D (∑ i : Fin n, μ i) := by
  rw [Module.End.mem_maxGenEigenspace]
  have hx' : ∀ i : Fin n, ∃ k : ℕ, ((D - μ i • (1 : Module.End R A)) ^ k) (x i) = 0 :=
    fun i ↦ (Module.End.mem_maxGenEigenspace D (μ i) (x i)).mp (hx i)
  choose k hk using hx'
  exact ⟨∑ i : Fin n, k i, pow_sub_sum_smul_apply_eval_eq_zero f D hD μ _ k x rfl hk⟩

end GenEigenspaceGrading

/-! ### 3. Jordan–Chevalley semisimple part of Leibniz derivations -/

section JordanChevalley

private theorem multilinear_eq_of_iSup_eq_top {K A M ι : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]
    {p : ι → Submodule K A} (hp : ⨆ i, p i = ⊤) {n : ℕ}
    (Φ Ψ : (Fin n → A) →ₘₗ[K] M)
    (h : ∀ (μ : Fin n → ι) (x : Fin n → A), (∀ j : Fin n, x j ∈ p (μ j)) → Φ x = Ψ x) :
    Φ = Ψ := by
  suffices aux : ∀ (k : ℕ) (x : Fin n → A),
      (∀ i : Fin n, k ≤ i.val → ∃ μ, x i ∈ p μ) → Φ x = Ψ x by
    ext x
    exact aux n x fun i hi ↦ absurd i.isLt (not_lt_of_ge hi)
  intro k
  induction k with
  | zero =>
    intro x hx
    choose μ hμ using fun i : Fin n ↦ hx i (Nat.zero_le i.val)
    exact h μ x hμ
  | succ k ih =>
    intro x hx
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      have hxj : x j ∈ ⨆ i, p i := hp ▸ Submodule.mem_top
      have hupd : ∀ z ∈ ⨆ i, p i, Φ (Function.update x j z) = Ψ (Function.update x j z) := by
        intro z hz
        induction hz using Submodule.iSup_induction' with
        | mem μ z hz =>
          refine ih (Function.update x j z) fun i hi ↦ ?_
          by_cases hij : i = j
          · subst hij
            exact ⟨μ, by simpa only [Function.update_self] using hz⟩
          · rw [Function.update_of_ne hij]
            have hval : i.val ≠ k := fun heq ↦ hij (Fin.ext heq)
            exact hx i (by omega)
        | zero =>
          simp only [MultilinearMap.map_update_zero]
        | add z₁ z₂ _ _ hz₁ hz₂ =>
          rw [MultilinearMap.map_update_add, MultilinearMap.map_update_add, hz₁, hz₂]
      simpa only [Function.update_eq_self] using hupd (x j) hxj
    · exact ih x fun i hi ↦ absurd i.isLt (by omega)

/-- If $D$ is an $f$-Leibniz derivation whose generalized eigenspaces span $A$, then any finitely
semisimple endomorphism $S$ commuting with $D$ such that $D - S$ is nilpotent is also an
$f$-Leibniz derivation. -/
theorem isFLeibnizDer_of_isNilpotent_sub {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    {n : ℕ} {f : NonAssocRing.BracketArrangement n} {D S : Module.End K A}
    (hD : NonAssocRing.IsFLeibnizDer K A f D)
    (hspan : ⨆ μ, Module.End.maxGenEigenspace D μ = ⊤)
    (hDS : Commute D S) (hS : S.IsFinitelySemisimple) (hN : IsNilpotent (D - S)) :
    NonAssocRing.IsFLeibnizDer K A f S := by
  classical
  have hev : ∀ {μ : K} {z : A}, z ∈ Module.End.maxGenEigenspace D μ → S z = μ • z :=
    fun hz ↦ Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hz hDS hS hN
  let μmap := f.toMultilinearMap K A
  let Φ : (Fin n → A) →ₘₗ[K] A := S.compMultilinearMap μmap
  let Ψ : (Fin n → A) →ₘₗ[K] A :=
    ∑ i : Fin n, μmap.compLinearMap (fun j ↦ if j = i then S else LinearMap.id)
  have hEq : Φ = Ψ := by
    refine multilinear_eq_of_iSup_eq_top hspan Φ Ψ fun μ x hx ↦ ?_
    simp only [Φ, Ψ, μmap, LinearMap.compMultilinearMap_apply, sum_apply,
      MultilinearMap.compLinearMap_apply, NonAssocRing.BracketArrangement.toMultilinearMap_apply]
    rw [hev (bracketArrangement_eval_mem_maxGenEigenspace hD hx), Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun j : Fin n ↦ (if j = i then S else LinearMap.id) (x j)) =
        Function.update x i (μ i • x i) := by
      funext j
      split_ifs with hji
      · subst hji
        rw [Function.update_self, hev (hx j)]
      · rw [Function.update_of_ne hji, LinearMap.id_apply]
    rw [hfun]
    conv_rhs =>
      rw [← NonAssocRing.BracketArrangement.toMultilinearMap_apply K A f,
        MultilinearMap.map_update_smul, Function.update_eq_self, RingHom.id_apply,
        NonAssocRing.BracketArrangement.toMultilinearMap_apply]
  rw [NonAssocRing.isFLeibnizDer_iff]
  intro x
  have hx := DFunLike.congr_fun hEq x
  simp only [Φ, Ψ, μmap, LinearMap.compMultilinearMap_apply, sum_apply,
    MultilinearMap.compLinearMap_apply,
    NonAssocRing.BracketArrangement.toMultilinearMap_apply] at hx
  rw [hx]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg f.eval <| funext fun j ↦ ?_
  split_ifs with hji
  · subst hji; simp only [Function.update_self]
  · simp only [LinearMap.id_apply, Function.update_of_ne hji]

private theorem isUnit_of_commute_of_isNilpotent_sub {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A] {D S : Module.End K A}
    (hu : IsUnit D) (hDS : Commute D S) (hN : IsNilpotent (D - S)) :
    IsUnit S := by
  have hDN : Commute D (D - S) := Commute.sub_right (Commute.refl D) hDS
  have hinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hdx : D x = (D - S) x := by
      simp only [LinearMap.sub_apply, hx, sub_zero]
    have hpow : ∀ k : ℕ, (D ^ k) x = ((D - S) ^ k) x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, ← mul_apply_eq_comp,
          (hDN.pow_right k).eq, mul_apply_eq_comp, hdx, ← mul_apply_eq_comp, ← pow_succ]
    obtain ⟨k, hk⟩ := hN
    have hdk : (D ^ k) x = 0 := by
      rw [hpow k, hk, LinearMap.zero_apply]
    obtain ⟨v, hv⟩ := hu.pow k
    have hvx : (v⁻¹ : (Module.End K A)ˣ).val ((v : Module.End K A) x) = x := by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    rw [← hvx, hv, hdk, map_zero]
  let e := LinearEquiv.ofInjectiveEndo S hinj
  exact isUnit_iff_exists.mpr ⟨e.symm.toLinearMap,
    LinearMap.ext fun x ↦ e.apply_symm_apply x,
    LinearMap.ext fun x ↦ e.symm_apply_apply x⟩

open Polynomial in
private theorem exists_jordanChevalley_semisimple_of_isUnit {K A : Type*} [Field K]
    [IsAlgClosed K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    {D : Module.End K A} (hu : IsUnit D) :
    ∃ S : Module.End K A,
      IsUnit S ∧
      S.IsFinitelySemisimple ∧
      ⨆ μ, S.eigenspace μ = ⊤ ∧
      Commute D S ∧
      IsNilpotent (D - S) := by
  classical
  have hD : ⨆ μ, Module.End.maxGenEigenspace D μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top D
  set T := (Module.End.finite_hasEigenvalue D).toFinset
  have hsep : (∏ μ ∈ T, (X - C μ)).Separable :=
    separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ ↦ id
  have hdvd : minpoly K D ∣ (∏ μ ∈ T, (X - C μ)) ^ Module.finrank K A :=
    Module.End.minpoly_dvd_prod_X_sub_C_pow_of_iSup_maxGenEigenspace_eq_top hD
  obtain ⟨N, _, S, hSmem, hN_nil, hS_ss, hDNS⟩ :=
    Module.End.exists_isNilpotent_isSemisimple_of_separable_of_dvd_pow hsep hdvd
  have hDS : Commute D S := Algebra.commute_of_mem_adjoin_self hSmem
  have hsub : D - S = N := by rw [hDNS, add_sub_cancel_right]
  have hN : IsNilpotent (D - S) := hsub ▸ hN_nil
  have hSfin : S.IsFinitelySemisimple := hS_ss.isFinitelySemisimple
  have hSspan : ⨆ μ, S.eigenspace μ = ⊤ := by
    rw [eq_top_iff, ← hD]
    refine iSup_le fun μ ↦ le_trans ?_ (le_iSup (fun ν ↦ S.eigenspace ν) μ)
    intro z hz
    rw [Module.End.mem_eigenspace_iff]
    exact Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hz hDS hSfin hN
  exact ⟨S, isUnit_of_commute_of_isNilpotent_sub hu hDS hN, hSfin, hSspan, hDS, hN⟩

/-- Over an algebraically closed field, every invertible $f$-Leibniz derivation of a
finite-dimensional nonassociative algebra admits an invertible semisimple part $S$ which is again
an $f$-Leibniz derivation and satisfies $\bigsqcup_\mu E_S(\mu) = \top$. -/
theorem exists_semisimple_isFLeibnizDer_of_isUnit {K A : Type*} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] {n : ℕ} {f : NonAssocRing.BracketArrangement n} {D : Module.End K A}
    (hD : NonAssocRing.IsFLeibnizDer K A f D) (hu : IsUnit D) :
    ∃ S : Module.End K A,
      NonAssocRing.IsFLeibnizDer K A f S ∧
      IsUnit S ∧
      S.IsFinitelySemisimple ∧
      ⨆ μ, S.eigenspace μ = ⊤ ∧
      Commute D S ∧
      IsNilpotent (D - S) := by
  obtain ⟨S, hSu, hSfin, hSspan, hDS, hN⟩ := exists_jordanChevalley_semisimple_of_isUnit hu
  have hSf := isFLeibnizDer_of_isNilpotent_sub hD (Module.End.iSup_maxGenEigenspace_eq_top D)
    hDS hSfin hN
  exact ⟨S, hSf, hSu, hSfin, hSspan, hDS, hN⟩

/-- Over an algebraically closed field, every invertible order-$n$ Leibniz derivation of a
finite-dimensional nonassociative algebra admits an invertible semisimple part $S$ in the same
order-$n$ Leibniz derivation submodule. -/
theorem exists_semisimple_mem_leibnizDerSubmodule_of_isUnit {K A : Type*} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] {n : ℕ} {D : Module.End K A}
    (hD : D ∈ NonAssocRing.leibnizDerSubmodule K A n) (hu : IsUnit D) :
    ∃ S : Module.End K A,
      S ∈ NonAssocRing.leibnizDerSubmodule K A n ∧
      IsUnit S ∧
      S.IsFinitelySemisimple ∧
      ⨆ μ, S.eigenspace μ = ⊤ ∧
      Commute D S ∧
      IsNilpotent (D - S) := by
  obtain ⟨S, hSu, hSfin, hSspan, hDS, hN⟩ := exists_jordanChevalley_semisimple_of_isUnit hu
  rw [NonAssocRing.mem_leibnizDerSubmodule_iff] at hD
  have hSmem : S ∈ NonAssocRing.leibnizDerSubmodule K A n := by
    rw [NonAssocRing.mem_leibnizDerSubmodule_iff]
    exact fun f ↦ isFLeibnizDer_of_isNilpotent_sub (hD f)
      (Module.End.iSup_maxGenEigenspace_eq_top D) hDS hSfin hN
  exact ⟨S, hSmem, hSu, hSfin, hSspan, hDS, hN⟩

end JordanChevalley

/-! ### 4. Universal trace vanishing for left Leibniz derivations -/

section TraceVanishing

private theorem mulRight_pow_eq_leftArrangement_eval {K A : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    (x y : A) :
    ∀ d : ℕ, ((LinearMap.mulRight K x) ^ (d + 1)) y =
      (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
        (Fin.cons y (fun _ : Fin (d + 1) ↦ x))
  | 0 => by
    rw [pow_one, LinearMap.mulRight_apply, NonAssocRing.leftArrangement_eval_add_two]
    have hlast : Fin.last (0 + 1) = Fin.succ (0 : Fin 1) := rfl
    rw [hlast]
    simp only [NonAssocRing.leftArrangement_eval_one, Fin.castSucc_zero, Fin.cons_zero,
      Fin.cons_succ]
  | d + 1 => by
    rw [pow_succ', mul_apply_eq_comp, LinearMap.mulRight_apply,
      mulRight_pow_eq_leftArrangement_eval x y d]
    conv_rhs => rw [NonAssocRing.leftArrangement_eval_add_two (d + 1)]
    have hcons : (fun i : Fin (d + 2) ↦
        (Fin.cons y (fun _ : Fin (d + 2) ↦ x) : Fin (d + 3) → A) i.castSucc) =
        Fin.cons y (fun _ : Fin (d + 1) ↦ x) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp
    have hlast : Fin.last (d + 2) = (Fin.last (d + 1)).succ := rfl
    rw [hcons, hlast, Fin.cons_succ]

private theorem mulRight_pow_mem_eigenspace {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    {d : ℕ} {S : Module.End K A}
    (hS : NonAssocRing.IsFLeibnizDer K A (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)) S)
    {l μ : K} {x y : A} (hx : x ∈ S.eigenspace l) (hy : y ∈ S.eigenspace μ) :
    ((LinearMap.mulRight K x) ^ (d + 1)) y ∈ S.eigenspace (μ + (d + 1 : ℕ) • l) := by
  rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
  rw [mulRight_pow_eq_leftArrangement_eval x y d, NonAssocRing.isFLeibnizDer_iff.mp hS,
    Fin.sum_univ_succ]
  set f := NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)
  set v : Fin (d + 2) → A := Fin.cons y (fun _ : Fin (d + 1) ↦ x)
  have h0 : f.eval (Function.update v 0 (S (v 0))) = μ • f.eval v := by
    have hv0 : v 0 = y := rfl
    rw [← NonAssocRing.BracketArrangement.toMultilinearMap_apply K A f, hv0, hy, ← hv0,
      MultilinearMap.map_update_smul, Function.update_eq_self, RingHom.id_apply,
      NonAssocRing.BracketArrangement.toMultilinearMap_apply]
  have hsucc : ∀ j : Fin (d + 1),
      f.eval (Function.update v j.succ (S (v j.succ))) = l • f.eval v := by
    intro j
    have hvj : v j.succ = x := by simp [v]
    rw [← NonAssocRing.BracketArrangement.toMultilinearMap_apply K A f, hvj, hx, ← hvj,
      MultilinearMap.map_update_smul, Function.update_eq_self, RingHom.id_apply,
      NonAssocRing.BracketArrangement.toMultilinearMap_apply]
  simp_rw [h0, hsucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_smul, smul_assoc]

/-- For an invertible diagonalizable left Leibniz derivation $S$ of order $n \ge 2$ over a field
of characteristic zero, right multiplication by any eigenvector of $S$ is nilpotent. -/
theorem isNilpotent_mulRight_of_mem_eigenspace_leftLeibnizDer {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] {n : ℕ} (hn : 2 ≤ n) {S : Module.End K A}
    (hS : NonAssocRing.IsFLeibnizDer K A (NonAssocRing.leftArrangement (by omega : 1 ≤ n)) S)
    (hu : IsUnit S) (hspan : ⨆ μ, S.eigenspace μ = ⊤)
    {l : K} {x : A} (hx : x ∈ S.eigenspace l) :
    IsNilpotent (LinearMap.mulRight K x) := by
  by_cases hl : l = 0
  · subst hl
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hx
    obtain ⟨u, hu_eq⟩ := hu
    have hx0 : x = 0 := by
      have h1 : (u⁻¹ : (Module.End K A)ˣ).val (S x) = 0 := by rw [hx, map_zero]
      rwa [← hu_eq, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at h1
    have hmul0 : LinearMap.mulRight K x = 0 := by
      ext y
      simp [hx0]
    rw [hmul0]
    exact IsNilpotent.zero
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hle : ∀ μ : K, S.eigenspace μ ≤
        Module.End.maxGenEigenspace (LinearMap.mulRight K x) 0 := by
      intro μ y hy
      rw [Module.End.mem_maxGenEigenspace]
      have hpow_mem : ∀ k : ℕ,
          ((LinearMap.mulRight K x) ^ (k * (d + 1))) y ∈
            S.eigenspace (μ + (k * (d + 1) : ℕ) • l) := by
        intro k
        induction k with
        | zero => simpa only [zero_mul, pow_zero, one_apply_eq_self, zero_smul, add_zero] using hy
        | succ k ih =>
          have hstep := mulRight_pow_mem_eigenspace hS hx ih
          rw [← mul_apply_eq_comp, ← pow_add, show d + 1 + k * (d + 1) = (k + 1) * (d + 1) by
            rw [Nat.succ_mul, Nat.add_comm], add_assoc, ← add_nsmul,
            show k * (d + 1) + (d + 1) = (k + 1) * (d + 1) by rw [Nat.succ_mul]] at hstep
          exact hstep
      by_contra hne
      push Not at hne
      have hne' : ∀ k : ℕ, ((LinearMap.mulRight K x) ^ (k * (d + 1))) y ≠ 0 :=
        fun k ↦ by simpa only [zero_smul, sub_zero] using hne (k * (d + 1))
      have heig : Set.range (fun k : ℕ ↦ μ + (k * (d + 1) : ℕ) • l) ⊆
          {ν : K | S.HasEigenvalue ν} := by
        rintro _ ⟨k, rfl⟩
        refine Module.End.hasEigenvalue_iff.mpr fun hbot ↦ hne' k ?_
        have hmem := hpow_mem k
        rwa [hbot, Submodule.mem_bot] at hmem
      have hinj : Function.Injective (fun k : ℕ ↦ μ + (k * (d + 1) : ℕ) • l) := by
        intro k₁ k₂ heq
        have h1 : ((k₁ * (d + 1) : ℕ) : K) * l = ((k₂ * (d + 1) : ℕ) : K) * l := by
          simpa only [add_right_inj, nsmul_eq_mul] using heq
        have h2 : ((k₁ * (d + 1) : ℕ) : K) = ((k₂ * (d + 1) : ℕ) : K) :=
          mul_right_cancel₀ hl h1
        have h3 : k₁ * (d + 1) = k₂ * (d + 1) := Nat.cast_injective h2
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) h3
      exact (Set.infinite_range_of_injective hinj)
        ((Module.End.finite_hasEigenvalue S).subset heig)
    have htop : Module.End.maxGenEigenspace (LinearMap.mulRight K x) 0 = ⊤ := by
      rw [eq_top_iff, ← hspan]
      exact iSup_le hle
    have hall : ∀ y : A, ∃ m : ℕ, ((LinearMap.mulRight K x) ^ m) y = 0 := by
      intro y
      have hy : y ∈ Module.End.maxGenEigenspace (LinearMap.mulRight K x) 0 :=
        htop ▸ Submodule.mem_top
      simpa only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] using hy
    exact ((LinearMap.charpoly_nilpotent_tfae (LinearMap.mulRight K x)).out 1 3).mpr hall

private theorem mulRight_baseChange {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (x : A) :
    (LinearMap.mulRight R x).baseChange S = LinearMap.mulRight S ((1 : S) ⊗ₜ[R] x) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s a
  simp only [LinearMap.baseChange_tmul, LinearMap.mulRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- **Universal trace vanishing for left Leibniz derivations.** If a finite-dimensional
nonassociative algebra over a field of characteristic zero admits an invertible left Leibniz
derivation of some order $n \ge 2$, then every right multiplication operator has trace zero. -/
theorem trace_mulRight_eq_zero_of_exists_isUnit_leftLeibnizDer {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K A, IsUnit D) (x : A) :
    LinearMap.trace K A (LinearMap.mulRight K x) = 0 := by
  obtain ⟨D, hD, hu⟩ := h
  let Kbar := AlgebraicClosure K
  let : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  have hDbar : D.baseChange Kbar ∈ NonAssocRing.leftLeibnizDerSet Kbar (Kbar ⊗[K] A) :=
    mem_leftLeibnizDerSet_baseChange hD
  have hubar : IsUnit (D.baseChange Kbar) := isUnit_baseChange hu
  rw [NonAssocRing.mem_leftLeibnizDerSet_iff] at hDbar
  obtain ⟨n, hn, hDn⟩ := hDbar
  rw [NonAssocRing.mem_leftLeibnizDerSubmodule_iff] at hDn
  obtain ⟨S, hSf, hSu, _, hSspan, _, _⟩ := exists_semisimple_isFLeibnizDer_of_isUnit hDn hubar
  let τ : (Kbar ⊗[K] A) →ₗ[Kbar] Kbar :=
    (LinearMap.trace Kbar (Kbar ⊗[K] A)).comp (LinearMap.mul Kbar (Kbar ⊗[K] A)).flip
  have hker : LinearMap.ker τ = ⊤ := by
    rw [eq_top_iff, ← hSspan]
    refine iSup_le fun μ v hv ↦ ?_
    rw [LinearMap.mem_ker]
    have hnil := isNilpotent_mulRight_of_mem_eigenspace_leftLeibnizDer hn hSf hSu hSspan hv
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have hzero : τ ((1 : Kbar) ⊗ₜ[K] x) = 0 := by
    have hmem : (1 : Kbar) ⊗ₜ[K] x ∈ LinearMap.ker τ := hker ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp hmem
  have htr : algebraMap K Kbar (LinearMap.trace K A (LinearMap.mulRight K x)) = 0 := by
    rw [← LinearMap.trace_baseChange (LinearMap.mulRight K x) Kbar, mulRight_baseChange]
    exact hzero
  exact (algebraMap K Kbar).injective (by rwa [map_zero])

/-- In a commutative nonassociative algebra over a field of characteristic zero admitting an
invertible left Leibniz derivation, every left multiplication operator has trace zero. -/
theorem trace_mulLeft_eq_zero_of_exists_isUnit_leftLeibnizDer {K J : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsScalarTower K J J]
    [FiniteDimensional K J] (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K J, IsUnit D) (x : J) :
    LinearMap.trace K J (LinearMap.mulLeft K x) = 0 := by
  have heq : LinearMap.mulLeft K x = LinearMap.mulRight K x := by
    ext y
    exact mul_comm x y
  rw [heq]
  exact trace_mulRight_eq_zero_of_exists_isUnit_leftLeibnizDer h x

end TraceVanishing

/-! ### 5. Nilpotency criterion from vanishing multiplication-operator words -/

section MulOpNilpotency

private theorem lowerPower_two_pow_le_ker {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    ∀ (m : ℕ) (L : Module.End R A),
      (∀ (T : Fin m → Module.End R A),
        (∀ i : Fin m, ∃ x : A, T i = LinearMap.mulLeft R x ∨ T i = LinearMap.mulRight R x) →
        L * (List.ofFn T).prod = 0) →
      NonAssocAlgebra.lowerPower R A (2 ^ m) ≤ LinearMap.ker L := by
  intro m
  induction m with
  | zero =>
    intro L hL
    have h0 : L = 0 := by
      have h := hL Fin.elim0 fun i ↦ Fin.elim0 i
      simpa only [List.ofFn_zero, List.prod_nil, mul_one] using h
    rw [h0, LinearMap.ker_zero]
    exact le_top
  | succ m ih =>
    intro L hL
    have h2 : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [NonAssocAlgebra.lowerPower_eq_iSup R A h2]
    refine iSup₂_le fun i hi ↦ ?_
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y hy
    simp only [Finset.mem_Ico] at hi
    rw [LinearMap.mem_ker]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    by_cases hle : 2 ^ m ≤ i
    · have hx' : x ∈ NonAssocAlgebra.lowerPower R A (2 ^ m) :=
        NonAssocAlgebra.lowerPower_antitone R A Nat.one_le_two_pow hle hx
      have hker := ih (L * LinearMap.mulRight R y) fun T hT ↦ by
        let T' : Fin (m + 1) → Module.End R A := Fin.cons (LinearMap.mulRight R y) T
        have hT' : ∀ j : Fin (m + 1),
            ∃ z : A, T' j = LinearMap.mulLeft R z ∨ T' j = LinearMap.mulRight R z := by
          intro j
          cases j using Fin.cases with
          | zero => exact ⟨y, Or.inr rfl⟩
          | succ j => exact hT j
        have hprod := hL T' hT'
        simpa only [T', List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
          mul_assoc] using hprod
      have hxy := hker hx'
      simpa only [LinearMap.mem_ker, mul_apply_eq_comp, LinearMap.mulRight_apply] using hxy
    · have hle' : 2 ^ m ≤ 2 ^ (m + 1) - i := by omega
      have hy' : y ∈ NonAssocAlgebra.lowerPower R A (2 ^ m) :=
        NonAssocAlgebra.lowerPower_antitone R A Nat.one_le_two_pow hle' hy
      have hker := ih (L * LinearMap.mulLeft R x) fun T hT ↦ by
        let T' : Fin (m + 1) → Module.End R A := Fin.cons (LinearMap.mulLeft R x) T
        have hT' : ∀ j : Fin (m + 1),
            ∃ z : A, T' j = LinearMap.mulLeft R z ∨ T' j = LinearMap.mulRight R z := by
          intro j
          cases j using Fin.cases with
          | zero => exact ⟨x, Or.inl rfl⟩
          | succ j => exact hT j
        have hprod := hL T' hT'
        simpa only [T', List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
          mul_assoc] using hprod
      have hxy := hker hy'
      simpa only [LinearMap.mem_ker, mul_apply_eq_comp, LinearMap.mulLeft_apply] using hxy

/-- If every $m$-fold composition of left and right multiplication operators on a nonassociative
algebra $A$ vanishes, then the $2^m$-th lower power $A^{2^m}$ vanishes. -/
theorem lowerPower_two_pow_eq_bot_of_forall_mulOp_prod_eq_zero {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {m : ℕ}
    (h : ∀ (T : Fin m → Module.End R A),
      (∀ i : Fin m, ∃ x : A, T i = LinearMap.mulLeft R x ∨ T i = LinearMap.mulRight R x) →
      (List.ofFn T).prod = 0) :
    NonAssocAlgebra.lowerPower R A (2 ^ m) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  have hker := lowerPower_two_pow_le_ker m (1 : Module.End R A) fun T hT ↦ by
    rw [one_mul, h T hT]
  simpa only [Module.End.one_eq_id, LinearMap.ker_id] using hker

/-- If every $m$-fold composition of left and right multiplication operators on a nonassociative
algebra $A$ vanishes, then $A$ is nilpotent. -/
theorem isNilpotent_of_forall_mulOp_prod_eq_zero {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {m : ℕ}
    (h : ∀ (T : Fin m → Module.End R A),
      (∀ i : Fin m, ∃ x : A, T i = LinearMap.mulLeft R x ∨ T i = LinearMap.mulRight R x) →
      (List.ofFn T).prod = 0) :
    NonAssocAlgebra.IsNilpotent R A :=
  ⟨2 ^ m, Nat.one_le_two_pow, lowerPower_two_pow_eq_bot_of_forall_mulOp_prod_eq_zero h⟩

end MulOpNilpotency

end PaperLib.NonAssocRing
