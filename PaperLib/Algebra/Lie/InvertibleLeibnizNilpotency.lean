module

public import PaperLib.Algebra.NonAssociative.BracketLeibnizDerivation
public import Mathlib.Algebra.Lie.Solvable

import PaperLib.Algebra.NonAssociative.LeibnizJordanChevalley
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.Lie.BaseChange.Radical
import TauCeti.Algebra.Lie.Derivation.Solvable
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.Eigenspace.Minpoly

/-!
# Moens' Nilpotency Theorem for Lie Algebras with Invertible Leibniz Derivations

Over a field of characteristic zero, a finite-dimensional Lie algebra admitting an invertible
(left) Leibniz derivation of some order $n \ge 2$ is nilpotent. This generalizes Jacobson's 1955
theorem for ordinary invertible derivations ($n = 2$) to higher-order Leibniz derivations.

The proof proceeds by extension of scalars to an algebraic closure and Jordan–Chevalley reduction
to a diagonalizable invertible left Leibniz derivation $S$:
1. **Commutation nilpotency**: any element $x \in L$ whose adjoint operator commutes with an
   invertible left Leibniz derivation $S$ has nilpotent $\mathrm{ad}_x$.
2. **Solvability**: $\mathrm{ad}_S$ restricts to a semisimple derivation on
   $\mathfrak{a} = \mathrm{ad}(L^{(n-2)})$; if $L$ were not solvable, a Levi complement would
   embed into $\mathfrak{a}$, so $\mathfrak{a}/\mathrm{rad}(\mathfrak{a})$ would be nontrivial
   and semisimple, producing a non-nilpotent $\mathrm{ad}_x$ commuting with $S$.
3. **Nilpotency from solvability**: every eigenvector of $S$ has nilpotent adjoint action, and
   Lie's theorem yields a strictly ascending central series of ideals, forcing nilpotency of $L$.

## Main results

- `PaperLib.LieAlgebra.isNilpotent_ad_of_commute_isUnit_leftLeibnizDer`:
  if an invertible left Leibniz derivation commutes with $\mathrm{ad}_x$, then $\mathrm{ad}_x$
  is nilpotent.
- `PaperLib.LieAlgebra.isSolvable_of_exists_isUnit_leftLeibnizDer`:
  a finite-dimensional Lie algebra over a characteristic-zero field admitting an invertible left
  Leibniz derivation is solvable.
- `PaperLib.LieAlgebra.isSolvable_of_exists_isUnit_leibnizDer`:
  solvability from an invertible Leibniz derivation.
- `PaperLib.LieAlgebra.isNilpotent_of_isSolvable_of_exists_isUnit_leftLeibnizDer`:
  a finite-dimensional solvable Lie algebra over a characteristic-zero field admitting an
  invertible left Leibniz derivation is nilpotent.
- `PaperLib.LieAlgebra.isNilpotent_of_exists_isUnit_leftLeibnizDer`:
  nilpotency from an invertible left Leibniz derivation.
- `PaperLib.LieAlgebra.isNilpotent_of_exists_isUnit_leibnizDer`:
  Moens' theorem — a finite-dimensional Lie algebra over a characteristic-zero field admitting an
  invertible Leibniz derivation is nilpotent.

## References

- W. A. Moens, *A characterisation of nilpotent Lie algebras by invertible Leibniz-derivations*,
  Comm. Algebra 41 (2013), no. 7, 2427–2440.
- N. Jacobson, *A note on automorphisms and derivations of Lie algebras*,
  Proc. Amer. Math. Soc. 6 (1955), 281–283.
* Zeyu Hao, Liangyun Chen, *Local derivations is a Lie algebra*, arXiv:2609.09198 (2026) (source
  licensed under CC0 1.0).
-/

public section

open scoped TensorProduct

namespace PaperLib.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ### 1. Base change between `CommutatorRing (S ⊗[R] L)` and `S ⊗[R] CommutatorRing L` -/

section BaseChange

private noncomputable def commutatorRingBaseChangeEquiv (R S L : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [LieRing L] [LieAlgebra R L] :
    CommutatorRing (S ⊗[R] L) ≃ₗ[S] S ⊗[R] CommutatorRing L :=
  LinearEquiv.refl S (S ⊗[R] L)

private theorem commutatorRingBaseChangeEquiv_tmul {R S L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [LieRing L] [LieAlgebra R L] (s : S) (x : L) :
    commutatorRingBaseChangeEquiv R S L (s ⊗ₜ[R] x) = s ⊗ₜ[R] (x : CommutatorRing L) :=
  rfl

private theorem commutatorRingBaseChangeEquiv_symm_tmul {R S L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [LieRing L] [LieAlgebra R L] (s : S) (x : CommutatorRing L) :
    (commutatorRingBaseChangeEquiv R S L).symm (s ⊗ₜ[R] x) = s ⊗ₜ[R] (x : L) :=
  rfl

private theorem commutatorRingBaseChangeEquiv_mul_aux {R S L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [LieRing L] [LieAlgebra R L] (x y : S ⊗[R] L) :
    commutatorRingBaseChangeEquiv R S L (⁅x, y⁆ : S ⊗[R] L) =
      commutatorRingBaseChangeEquiv R S L x * commutatorRingBaseChangeEquiv R S L y := by
  let e := commutatorRingBaseChangeEquiv R S L
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    induction y using TensorProduct.inductionOn with
    | tmul t b =>
      let a' : CommutatorRing L := a
      let b' : CommutatorRing L := b
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      change (s * t) ⊗ₜ[R] (a' * b') = (s ⊗ₜ[R] a') * (t ⊗ₜ[R] b')
      rw [Algebra.TensorProduct.tmul_mul_tmul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [lie_add]
      have haddL : e ((⁅s ⊗ₜ[R] a, y₁⁆ + ⁅s ⊗ₜ[R] a, y₂⁆ : S ⊗[R] L) : CommutatorRing (S ⊗[R] L)) =
          e (⁅s ⊗ₜ[R] a, y₁⁆ : S ⊗[R] L) + e (⁅s ⊗ₜ[R] a, y₂⁆ : S ⊗[R] L) :=
        map_add e _ _
      have haddR : e ((y₁ + y₂ : S ⊗[R] L) : CommutatorRing (S ⊗[R] L)) = e y₁ + e y₂ :=
        map_add e _ _
      change e ((⁅s ⊗ₜ[R] a, y₁⁆ + ⁅s ⊗ₜ[R] a, y₂⁆ : S ⊗[R] L) : CommutatorRing (S ⊗[R] L)) =
        e (s ⊗ₜ[R] a) * e ((y₁ + y₂ : S ⊗[R] L) : CommutatorRing (S ⊗[R] L))
      rw [haddL, haddR, mul_add]
      exact congrArg₂ (· + ·) hy₁ hy₂
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_lie]
    have haddL : e ((⁅x₁, y⁆ + ⁅x₂, y⁆ : S ⊗[R] L) : CommutatorRing (S ⊗[R] L)) =
        e (⁅x₁, y⁆ : S ⊗[R] L) + e (⁅x₂, y⁆ : S ⊗[R] L) :=
      map_add e _ _
    have haddR : e ((x₁ + x₂ : S ⊗[R] L) : CommutatorRing (S ⊗[R] L)) = e x₁ + e x₂ :=
      map_add e _ _
    change e ((⁅x₁, y⁆ + ⁅x₂, y⁆ : S ⊗[R] L) : CommutatorRing (S ⊗[R] L)) =
      e ((x₁ + x₂ : S ⊗[R] L) : CommutatorRing (S ⊗[R] L)) * e y
    rw [haddL, haddR, add_mul]
    exact congrArg₂ (· + ·) hx₁ hx₂

private theorem commutatorRingBaseChangeEquiv_mul {R S L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [LieRing L] [LieAlgebra R L] (x y : CommutatorRing (S ⊗[R] L)) :
    commutatorRingBaseChangeEquiv R S L (x * y) =
      commutatorRingBaseChangeEquiv R S L x * commutatorRingBaseChangeEquiv R S L y :=
  commutatorRingBaseChangeEquiv_mul_aux x y

private theorem bracketTree_eval_map {S A B : Type*} [CommRing S] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module S A] [Module S B] (e : A ≃ₗ[S] B)
    (hmul : ∀ x y : A, e (x * y) = e x * e y) :
    ∀ (t : NonAssocRing.BracketTree) (x : Fin t.leaves → A),
      e (t.eval x) = t.eval (e ∘ x)
  | .leaf, x => by
    dsimp only [NonAssocRing.BracketTree.leaves] at x ⊢
    rw [NonAssocRing.BracketTree.eval_leaf, NonAssocRing.BracketTree.eval_leaf,
      Function.comp_apply]
  | .node l r, x => by
    dsimp only [NonAssocRing.BracketTree.leaves] at x ⊢
    rw [NonAssocRing.BracketTree.eval_node, NonAssocRing.BracketTree.eval_node, hmul,
      bracketTree_eval_map e hmul l, bracketTree_eval_map e hmul r]
    rfl

private theorem bracketArrangement_eval_map {S A B : Type*} [CommRing S] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module S A] [Module S B] (e : A ≃ₗ[S] B)
    (hmul : ∀ x y : A, e (x * y) = e x * e y) {n : ℕ} (f : NonAssocRing.BracketArrangement n)
    (x : Fin n → A) :
    e (f.eval x) = f.eval (e ∘ x) := by
  rw [NonAssocRing.BracketArrangement.eval_def, NonAssocRing.BracketArrangement.eval_def]
  exact bracketTree_eval_map e hmul f.tree (x ∘ Fin.cast f.leaves_eq)

private theorem isFLeibnizDer_conj_of_map_mul {S A B : Type*} [CommRing S]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module S A] [Module S B]
    (e : A ≃ₗ[S] B) (hmul : ∀ x y : A, e (x * y) = e x * e y)
    {n : ℕ} {f : NonAssocRing.BracketArrangement n} {D : Module.End S B}
    (hD : NonAssocRing.IsFLeibnizDer S B f D) :
    NonAssocRing.IsFLeibnizDer S A f (e.symm.conj D) := by
  rw [NonAssocRing.isFLeibnizDer_iff] at hD ⊢
  intro x
  apply e.injective
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, map_sum,
    bracketArrangement_eval_map e hmul]
  rw [hD (e ∘ x)]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg f.eval <| funext fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [Function.comp_apply, Function.update_self, LinearEquiv.apply_symm_apply]
  · simp only [Function.comp_apply, Function.update_of_ne hji]

private theorem isUnit_conj {S A B : Type*} [CommRing S] [AddCommGroup A] [AddCommGroup B]
    [Module S A] [Module S B] (e : A ≃ₗ[S] B) {D : Module.End S B} (hD : IsUnit D) :
    IsUnit (e.symm.conj D) := by
  obtain ⟨u, rfl⟩ := hD
  refine isUnit_iff_exists.mpr ⟨e.symm.conj (u⁻¹ : (Module.End S B)ˣ).val, ?_, ?_⟩
  · ext x
    simp only [mul_apply_eq_comp, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      one_apply_eq_self]
    change e.symm (((u : Module.End S B) * (u⁻¹ : (Module.End S B)ˣ).val) (e x)) = x
    rw [Units.mul_inv, one_apply_eq_self, LinearEquiv.symm_apply_apply]
  · ext x
    simp only [mul_apply_eq_comp, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      one_apply_eq_self]
    change e.symm (((u⁻¹ : (Module.End S B)ˣ).val * (u : Module.End S B)) (e x)) = x
    rw [Units.inv_mul, one_apply_eq_self, LinearEquiv.symm_apply_apply]

private theorem isNilpotent_of_baseChange_field {K S L : Type*} [Field K] [Field S] [Algebra K S]
    [LieRing L] [LieAlgebra K L] (h : LieRing.IsNilpotent (S ⊗[K] L)) :
    LieRing.IsNilpotent L := by
  change LieModule.IsNilpotent (S ⊗[K] L) (S ⊗[K] L) at h
  change LieModule.IsNilpotent L L
  rw [LieModule.isNilpotent_iff (R := S) (L := S ⊗[K] L) (M := S ⊗[K] L)] at h
  rw [LieModule.isNilpotent_iff (R := K) (L := L) (M := L)]
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hbc : (LieModule.lowerCentralSeries K L L k).baseChange S =
      (⊥ : LieIdeal K L).baseChange S := by
    rw [LieSubmodule.baseChange_bot]
    have h1 := LieIdeal.lcs_baseChange (R := K) (L := L) (M := L) S (⊤ : LieIdeal K L) k
    rw [LieSubmodule.baseChange_top] at h1
    exact h1.symm.trans hk
  exact (LieSubmodule.baseChange_inj (A := S) _ _).mp hbc

private theorem isSolvable_of_baseChange_field {K S L : Type*} [Field K] [Field S] [Algebra K S]
    [LieRing L] [LieAlgebra K L] (h : LieAlgebra.IsSolvable (S ⊗[K] L)) :
    LieAlgebra.IsSolvable L := by
  have htop : LieAlgebra.IsSolvable ↥(⊤ : LieIdeal S (S ⊗[K] L)) :=
    (LieAlgebra.solvable_iff_equiv_solvable (LieIdeal.topEquiv (R := S) (L := S ⊗[K] L))).mpr h
  have hbc : LieAlgebra.IsSolvable ↥((⊤ : LieIdeal K L).baseChange S) := by
    rwa [LieSubmodule.baseChange_top]
  have htopK : LieAlgebra.IsSolvable ↥(⊤ : LieIdeal K L) :=
    (LieIdeal.isSolvable_baseChange_iff S (⊤ : LieIdeal K L)).mp hbc
  exact (LieAlgebra.solvable_iff_equiv_solvable (LieIdeal.topEquiv (R := K) (L := L))).mp htopK

private theorem isNilpotent_end_of_baseChange {K S M : Type*} [Field K] [Field S] [Algebra K S]
    [AddCommGroup M] [Module K M] {f : Module.End K M} (h : IsNilpotent (f.baseChange S)) :
    IsNilpotent f := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K S)
    (LinearMap.ker_eq_bot.mpr (algebraMap K S).injective)
  have hφ1 : φ 1 = 1 := by
    have h1 := LinearMap.congr_fun hφ (1 : K)
    simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, LinearMap.id_apply] using h1
  have hpow : ∀ k : ℕ, (f.baseChange S) ^ k = (f ^ k).baseChange S := by
    intro k
    induction k with
    | zero => exact (LinearMap.baseChange_one K M).symm
    | succ k ih => rw [pow_succ, ih, ← LinearMap.baseChange_mul, ← pow_succ]
  rw [hpow m] at hm
  ext x
  have hx : ((f ^ m).baseChange S) ((1 : S) ⊗ₜ[K] x) = 0 := by
    rw [hm, LinearMap.zero_apply]
  rw [LinearMap.baseChange_tmul] at hx
  have h0 : (TensorProduct.lid K M)
      ((TensorProduct.map φ LinearMap.id) ((1 : S) ⊗ₜ[K] (f ^ m) x)) = 0 := by
    rw [hx, map_zero, map_zero]
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, hφ1, one_smul,
    LinearMap.zero_apply] using h0

private theorem exists_isUnit_leftLeibnizDer_baseChange {K S L : Type*} [Field K] [Field S]
    [Algebra K S] [LieRing L] [LieAlgebra K L]
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (CommutatorRing L), IsUnit D) :
    ∃ D ∈ NonAssocRing.leftLeibnizDerSet S (CommutatorRing (S ⊗[K] L)), IsUnit D := by
  obtain ⟨D, hD, hDu⟩ := h
  rw [NonAssocRing.mem_leftLeibnizDerSet_iff] at hD
  obtain ⟨n, hn, hDn⟩ := hD
  rw [NonAssocRing.mem_leftLeibnizDerSubmodule_iff] at hDn
  let e := commutatorRingBaseChangeEquiv K S L
  refine ⟨e.symm.conj (D.baseChange S), ?_,
    isUnit_conj e (PaperLib.NonAssocRing.isUnit_baseChange hDu)⟩
  rw [NonAssocRing.mem_leftLeibnizDerSet_iff]
  refine ⟨n, hn, (NonAssocRing.mem_leftLeibnizDerSubmodule_iff).mpr ?_⟩
  exact isFLeibnizDer_conj_of_map_mul e commutatorRingBaseChangeEquiv_mul
    (PaperLib.NonAssocRing.isFLeibnizDer_baseChange hDn)

end BaseChange

/-! ### 2. Commuting adjoint nilpotency lemma -/

section CommutationNilpotency

private def crToL {L : Type*} (x : CommutatorRing L) : L := x

private def snocConst {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) : Fin (n + 1) → α :=
  Fin.snoc (α := fun _ ↦ α) f a

private theorem snocConst_castSucc {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) (i : Fin n) :
    snocConst f a i.castSucc = f i :=
  Fin.snoc_castSucc (α := fun _ ↦ α) a f i

private theorem snocConst_last {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) :
    snocConst f a (Fin.last n) = a :=
  Fin.snoc_last (α := fun _ ↦ α) a f

private theorem leftArrangement_eval_eq_zero_of_mul_zero {L : Type*} [LieRing L] :
    ∀ (m : ℕ) (w : Fin (m + 2) → CommutatorRing L),
      w 0 * w 1 = 0 →
      (NonAssocRing.leftArrangement (by omega : 1 ≤ m + 2)).eval (A := CommutatorRing L) w = 0
  | 0, w, hw => by
    rw [NonAssocRing.leftArrangement_eval_add_two]
    have hlast : Fin.last (0 + 1) = (1 : Fin 2) := rfl
    rw [hlast]
    simpa only [NonAssocRing.leftArrangement_eval_one, Fin.castSucc_zero] using hw
  | m + 1, w, hw => by
    rw [NonAssocRing.leftArrangement_eval_add_two]
    have hih := leftArrangement_eval_eq_zero_of_mul_zero m (fun i ↦ w i.castSucc) hw
    rw [hih, zero_mul]

private theorem leftArrangement_eval_cons_const {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {x v : L} {α : K} (hv : ⁅x, v⁆ = α • v) :
    ∀ d : ℕ,
      let v' : CommutatorRing L := v
      let x' : CommutatorRing L := x
      ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval (A := CommutatorRing L)
          (Fin.cons (α := fun _ ↦ CommutatorRing L) v' (fun _ : Fin d ↦ x')) : L) =
        (-α) ^ d • v
  | 0 => by
    dsimp only
    change ((NonAssocRing.leftArrangement (le_refl 1)).eval (A := CommutatorRing L)
      (Fin.cons (α := fun _ ↦ CommutatorRing L) (v : CommutatorRing L)
        (fun _ : Fin 0 ↦ (x : CommutatorRing L))) : L) = _
    rw [NonAssocRing.leftArrangement_eval_one]
    simp only [pow_zero, one_smul]
    rfl
  | d + 1 => by
    dsimp only
    let v' : CommutatorRing L := v
    let x' : CommutatorRing L := x
    let g : Fin (d + 2) → CommutatorRing L :=
      Fin.cons (α := fun _ ↦ CommutatorRing L) v' (fun _ : Fin (d + 1) ↦ x')
    rw [NonAssocRing.leftArrangement_eval_add_two]
    have hcons : (fun i : Fin (d + 1) ↦ g i.castSucc) =
        Fin.cons (α := fun _ ↦ CommutatorRing L) v' (fun _ : Fin d ↦ x') := by
      funext i
      cases i using Fin.cases with
      | zero => simp [g]
      | succ j => simp [g]
    have hlast : g (Fin.last (d + 1)) = x' := by
      rw [show Fin.last (d + 1) = (Fin.last d).succ from rfl]
      exact Fin.cons_succ (α := fun _ ↦ CommutatorRing L) v' (fun _ : Fin (d + 1) ↦ x') (Fin.last d)
    change ⁅crToL ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
        (A := CommutatorRing L) (fun i : Fin (d + 1) ↦ g i.castSucc)),
      crToL (g (Fin.last (d + 1)))⁆ = _
    rw [hcons, hlast]
    have hih : crToL ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 1)).eval
        (A := CommutatorRing L)
        (Fin.cons (α := fun _ ↦ CommutatorRing L) v' (fun _ : Fin d ↦ x'))) = (-α) ^ d • v :=
      leftArrangement_eval_cons_const hv d
    rw [hih]
    change ⁅(-α) ^ d • v, x⁆ = (-α) ^ (d + 1) • v
    rw [smul_lie, ← lie_skew, hv, smul_neg, ← neg_smul, smul_smul, pow_succ, neg_mul, mul_neg]

private theorem leftArrangement_eval_update_succ {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {x v y : L} {α : K} (hv : ⁅x, v⁆ = α • v) (hy : ⁅x, y⁆ = 0) :
    ∀ (d : ℕ) (j : Fin (d + 1)),
      let v' : CommutatorRing L := v
      let x' : CommutatorRing L := x
      let y' : CommutatorRing L := y
      ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval (A := CommutatorRing L)
          (Function.update
            (Fin.cons (α := fun _ ↦ CommutatorRing L) v' (fun _ : Fin (d + 1) ↦ x'))
            j.succ y') : L) =
        (-α) ^ d • ⁅v, y⁆
  | 0, j => by
    dsimp only
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    rw [NonAssocRing.leftArrangement_eval_add_two]
    change ⁅((NonAssocRing.leftArrangement (le_refl 1)).eval (A := CommutatorRing L) _ : L), _⁆ = _
    rw [NonAssocRing.leftArrangement_eval_one]
    simp only [pow_zero, one_smul]
    rfl
  | d + 1, j => by
    dsimp only
    let v' : CommutatorRing L := v
    let x' : CommutatorRing L := x
    let y' : CommutatorRing L := y
    let g2 : Fin (d + 3) → CommutatorRing L :=
      Fin.cons (α := fun _ ↦ CommutatorRing L) v' (fun _ : Fin (d + 2) ↦ x')
    let g1 : Fin (d + 2) → CommutatorRing L :=
      Fin.cons (α := fun _ ↦ CommutatorRing L) v' (fun _ : Fin (d + 1) ↦ x')
    have hvy : ⁅x, ⁅v, y⁆⁆ = α • ⁅v, y⁆ := by
      rw [leibniz_lie, hv, hy, smul_lie, lie_zero, add_zero]
    rw [NonAssocRing.leftArrangement_eval_add_two]
    change ⁅crToL ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
      (A := CommutatorRing L) (fun i ↦ Function.update g2 j.succ y' i.castSucc)),
      crToL (Function.update g2 j.succ y' (Fin.last (d + 2)))⁆ = _
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · have hprefix : (fun i : Fin (d + 2) ↦
          Function.update g2 (Fin.last (d + 1)).succ y' i.castSucc) = g1 := by
        funext i
        have hne : i.castSucc ≠ (Fin.last (d + 1)).succ := by
          intro h; have hv' := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hv'; omega
        rw [Function.update_of_ne hne]
        cases i using Fin.cases with
        | zero => simp [g1, g2]
        | succ k => simp [g1, g2]
      have hlast : Fin.last (d + 2) = (Fin.last (d + 1)).succ := rfl
      rw [hprefix, hlast, Function.update_self]
      have hcc : crToL ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
          (A := CommutatorRing L) g1) = (-α) ^ (d + 1) • v :=
        leftArrangement_eval_cons_const hv (d + 1)
      rw [hcc]
      change ⁅(-α) ^ (d + 1) • v, y⁆ = (-α) ^ (d + 1) • ⁅v, y⁆
      rw [smul_lie]
    · have hprefix : (fun i : Fin (d + 2) ↦
          Function.update g2 j₀.castSucc.succ y' i.castSucc) =
          Function.update g1 j₀.succ y' := by
        funext i
        have hsucc : j₀.castSucc.succ = j₀.succ.castSucc := rfl
        rw [hsucc]
        by_cases hi : i = j₀.succ
        · subst hi; simp only [Function.update_self]
        · have hne : i.castSucc ≠ j₀.succ.castSucc := fun h ↦ hi (Fin.castSucc_injective _ h)
          rw [Function.update_of_ne hne, Function.update_of_ne hi]
          cases i using Fin.cases with
          | zero => simp [g1, g2]
          | succ k => simp [g1, g2]
      have hne_last : Fin.last (d + 2) ≠ j₀.castSucc.succ := by
        intro h; have hv' := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_succ, Fin.val_castSucc] at hv'; omega
      have hg2_last : g2 (Fin.last (d + 2)) = x' := by
        rw [show Fin.last (d + 2) = (Fin.last (d + 1)).succ from rfl]
        exact Fin.cons_succ (α := fun _ ↦ CommutatorRing L) v' (fun _ : Fin (d + 2) ↦ x')
          (Fin.last (d + 1))
      rw [hprefix, Function.update_of_ne hne_last, hg2_last]
      have hih : crToL ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
          (A := CommutatorRing L) (Function.update g1 j₀.succ y')) = (-α) ^ d • ⁅v, y⁆ :=
        leftArrangement_eval_update_succ hv hy d j₀
      rw [hih]
      change ⁅(-α) ^ d • ⁅v, y⁆, x⁆ = (-α) ^ (d + 1) • ⁅v, y⁆
      rw [smul_lie, ← lie_skew, hvy, smul_neg, ← neg_smul, smul_smul, pow_succ, neg_mul, mul_neg]

private theorem exists_nonzero_eigenvalue_of_not_isNilpotent {K V : Type*} [Field K]
    [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {f : Module.End K V}
    (hf : ¬ IsNilpotent f) :
    ∃ (α : K) (v : V), α ≠ 0 ∧ v ≠ 0 ∧ f v = α • v := by
  classical
  by_contra h
  push Not at h
  have hbot : ∀ μ : K, μ ≠ 0 → f.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra hne
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hex : ∃ k : ℕ, ((f - μ • (1 : Module.End K V)) ^ k) w = 0 :=
      (Module.End.mem_maxGenEigenspace f μ w).mp hw
    let k := Nat.find hex
    have hk : ((f - μ • (1 : Module.End K V)) ^ k) w = 0 := Nat.find_spec hex
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, pow_zero, one_apply_eq_self] at hk
      exact hw0 hk
    let v := ((f - μ • (1 : Module.End K V)) ^ (k - 1)) w
    have hv0 : v ≠ 0 := Nat.find_min hex (Nat.sub_lt hkpos Nat.zero_lt_one)
    have hfv : (f - μ • (1 : Module.End K V)) v = 0 := by
      dsimp only [v]
      rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hkpos]
      exact hk
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hfv
    exact h μ v hμ hv0 hfv
  have htop : f.maxGenEigenspace 0 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ ↦ ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · exact le_rfl
    · rw [hbot μ hμ]
      exact bot_le
  have hall : ∀ y : V, ∃ m : ℕ, (f ^ m) y = 0 := by
    intro y
    have hy : y ∈ f.maxGenEigenspace 0 := htop ▸ Submodule.mem_top
    simpa only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] using hy
  exact hf (((LinearMap.charpoly_nilpotent_tfae f).out 1 3).mpr hall)

private theorem minpoly_coeff_zero_ne_zero_of_isUnit {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {S : Module.End K V} (hSu : IsUnit S) :
    (minpoly K S).coeff 0 ≠ 0 := by
  intro h0
  have hint : IsIntegral K S := Algebra.IsIntegral.isIntegral S
  have hne : minpoly K S ≠ 0 := minpoly.ne_zero hint
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0
  have hQne : Q ≠ 0 := fun hq ↦ hne (by rw [hQ, hq, mul_zero])
  have hdeg : Q.natDegree < (minpoly K S).natDegree := by
    rw [hQ, Polynomial.natDegree_X_mul hQne]
    omega
  have haeval : Polynomial.aeval S Q = 0 := by
    have hP : Polynomial.aeval S (minpoly K S) = 0 := minpoly.aeval K S
    rw [hQ, map_mul, Polynomial.aeval_X] at hP
    obtain ⟨u, rfl⟩ := hSu
    have hmul := congrArg (fun T ↦ (u⁻¹ : (Module.End K V)ˣ).val * T) hP
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hmul
  have hdvd : minpoly K S ∣ Q := minpoly.dvd K S haeval
  have hle : (minpoly K S).natDegree ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd hdvd hQne
  omega

private theorem isNilpotent_ad_of_commute_isUnit_leftLeibnizDer_algClosed
    {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {n : ℕ} (hn : 2 ≤ n)
    {S : Module.End K (CommutatorRing L)}
    (hS : NonAssocRing.IsFLeibnizDer K (CommutatorRing L)
      (NonAssocRing.leftArrangement (by omega : 1 ≤ n)) S)
    (hSu : IsUnit S) {x : L}
    (hcomm : Commute (S : Module.End K L) (LieAlgebra.ad K L x)) :
    IsNilpotent (LieAlgebra.ad K L x) := by
  let S' : Module.End K L := S
  have hcomm_app : ∀ y : L, S' ⁅x, y⁆ = ⁅x, S' y⁆ := fun y ↦ by
    have h := LinearMap.congr_fun hcomm.eq y
    exact h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_contra hnot
  obtain ⟨α, v₀, hα, hv₀, hxv₀⟩ := exists_nonzero_eigenvalue_of_not_isNilpotent hnot
  change ⁅x, v₀⁆ = α • v₀ at hxv₀
  have hS_eig : ∀ {v : L}, ⁅x, v⁆ = α • v → ⁅x, S' v⁆ = α • S' v := by
    intro v hv
    rw [← hcomm_app v, hv, map_smul]
  have hcomm_pow : ∀ k : ℕ, ⁅x, (S' ^ k) x⁆ = 0 := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, one_apply_eq_self, lie_self]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ← hcomm_app ((S' ^ k) x), ih, map_zero]
  have hvanish : ∀ (k : ℕ) (v : L), ⁅x, v⁆ = α • v → ⁅v, (S' ^ (k + 1)) x⁆ = 0 := by
    intro k
    induction k with
    | zero =>
      intro v hv
      let v' : CommutatorRing L := v
      let x' : CommutatorRing L := x
      let f0 : Fin (d + 2) → CommutatorRing L := Fin.cons v' (fun _ : Fin (d + 1) ↦ x')
      have hact := NonAssocRing.isFLeibnizDer_iff.mp hS f0
      have hlhs : S' ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
          (A := CommutatorRing L) f0 : L) = (-α) ^ (d + 1) • S' v := by
        rw [leftArrangement_eval_cons_const hv (d + 1), map_smul]
      rw [Fin.sum_univ_succ] at hact
      have h0 : ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
          (A := CommutatorRing L) (Function.update f0 0 (S (f0 0))) : L) =
          (-α) ^ (d + 1) • S' v := by
        have hupd : Function.update f0 0 (S (f0 0)) =
            Fin.cons (S v') (fun _ : Fin (d + 1) ↦ x') := by
          funext i
          cases i using Fin.cases with
          | zero => simp [f0]
          | succ j => simp [f0]
        rw [hupd]
        exact leftArrangement_eval_cons_const (hS_eig hv) (d + 1)
      have hsucc : ∀ j : Fin (d + 1),
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval (A := CommutatorRing L)
            (Function.update f0 j.succ (S (f0 j.succ))) : L) =
          (-α) ^ d • ⁅v, S' x⁆ := by
        intro j
        have hxs : ⁅x, S' x⁆ = 0 := by
          simpa only [pow_one] using hcomm_pow 1
        have hf0j : f0 j.succ = x' := Fin.cons_succ _ _ _
        rw [hf0j]
        exact leftArrangement_eval_update_succ hv hxs d j
      have heq : (-α) ^ (d + 1) • S' v =
          (-α) ^ (d + 1) • S' v + ∑ _j : Fin (d + 1), (-α) ^ d • ⁅v, S' x⁆ := by
        calc (-α) ^ (d + 1) • S' v
            = S' ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                (A := CommutatorRing L) f0 : L) := hlhs.symm
          _ = _ := by
              change ((S _ : CommutatorRing L) : L) = _
              rw [hact]
              exact congrArg₂ (· + ·) h0 (Finset.sum_congr rfl fun j _ ↦ hsucc j)
      have hsum0 : (∑ _j : Fin (d + 1), (-α) ^ d • ⁅v, S' x⁆) = 0 :=
        add_left_cancel (heq.symm.trans (add_zero _).symm)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K,
        smul_smul] at hsum0
      have hcoeff : ((d + 1 : ℕ) : K) * (-α) ^ d ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) (pow_ne_zero d (neg_ne_zero.mpr hα))
      have hres := (smul_eq_zero.mp hsum0).resolve_left hcoeff
      simpa only [zero_add, pow_one] using hres
    | succ k ih =>
      intro v hv
      let v' : CommutatorRing L := v
      let x' : CommutatorRing L := x
      let yk : CommutatorRing L := (S' ^ (k + 1)) x
      let yk1 : CommutatorRing L := (S' ^ (k + 2)) x
      let u : Fin (d + 2) → CommutatorRing L :=
        Function.update (Fin.cons v' (fun _ : Fin (d + 1) ↦ x')) (0 : Fin (d + 1)).succ yk
      have hact := NonAssocRing.isFLeibnizDer_iff.mp hS u
      have hlhs : S' ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
          (A := CommutatorRing L) u : L) = 0 := by
        have hev := leftArrangement_eval_update_succ hv (hcomm_pow (k + 1)) d (0 : Fin (d + 1))
        rw [hev, ih v hv, smul_zero, map_zero]
      rw [Fin.sum_univ_succ] at hact
      have h0 : ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
          (A := CommutatorRing L) (Function.update u 0 (S (u 0))) : L) = 0 := by
        have hu0 : u 0 = v' := by
          dsimp only [u]
          rw [Function.update_of_ne (Fin.succ_ne_zero 0).symm, Fin.cons_zero]
        have hupd : Function.update u 0 (S (u 0)) =
            Function.update (Fin.cons (S v') (fun _ : Fin (d + 1) ↦ x'))
              (0 : Fin (d + 1)).succ yk := by
          funext i
          cases i using Fin.cases with
          | zero =>
            rw [Function.update_self, hu0, Function.update_of_ne (Fin.succ_ne_zero 0).symm,
              Fin.cons_zero]
          | succ j =>
            rw [Function.update_of_ne (Fin.succ_ne_zero j)]
            by_cases hj : j = 0
            · subst hj
              dsimp only [u]
              rw [Function.update_self, Function.update_self]
            · have hne : j.succ ≠ (0 : Fin (d + 1)).succ := fun h ↦ hj (Fin.succ_injective _ h)
              dsimp only [u]
              rw [Function.update_of_ne hne, Function.update_of_ne hne, Fin.cons_succ,
                Fin.cons_succ]
        have hstep := leftArrangement_eval_update_succ (hS_eig hv) (hcomm_pow (k + 1)) d 0
        rw [ih (S' v) (hS_eig hv), smul_zero] at hstep
        rw [hupd]
        exact hstep
      have hsucc_ne : ∀ j : Fin (d + 1), j ≠ 0 →
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval (A := CommutatorRing L)
            (Function.update u j.succ (S (u j.succ))) : L) = 0 := by
        intro j hj
        have hmul0 : Function.update u j.succ (S (u j.succ)) 0 *
            Function.update u j.succ (S (u j.succ)) 1 = 0 := by
          have h1 : (1 : Fin (d + 2)) = (0 : Fin (d + 1)).succ := rfl
          have hne1 : (1 : Fin (d + 2)) ≠ j.succ := by
            rw [h1]
            exact fun h ↦ hj (Fin.succ_injective _ h).symm
          rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_of_ne hne1]
          have hu0 : u 0 = v' := by
            dsimp only [u]
            rw [Function.update_of_ne (Fin.succ_ne_zero 0).symm, Fin.cons_zero]
          have hu1 : u 1 = yk := by
            rw [h1]
            exact Function.update_self _ _ _
          rw [hu0, hu1]
          exact ih v hv
        exact leftArrangement_eval_eq_zero_of_mul_zero d _ hmul0
      have hsucc0 : ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
          (A := CommutatorRing L)
          (Function.update u (0 : Fin (d + 1)).succ (S (u (0 : Fin (d + 1)).succ))) : L) =
          (-α) ^ d • ⁅v, (S' ^ (k + 2)) x⁆ := by
        have hupd : Function.update u (0 : Fin (d + 1)).succ (S (u (0 : Fin (d + 1)).succ)) =
            Function.update (Fin.cons v' (fun _ : Fin (d + 1) ↦ x'))
              (0 : Fin (d + 1)).succ yk1 := by
          funext i
          by_cases hi : i = (0 : Fin (d + 1)).succ
          · subst hi
            rw [Function.update_self, Function.update_self]
            have hu1 : u (0 : Fin (d + 1)).succ = yk := Function.update_self _ _ _
            rw [hu1]
            change ((S' ((S' ^ (k + 1)) x) : L) : CommutatorRing L) = yk1
            dsimp only [yk1]
            rw [← mul_apply_eq_comp, ← pow_succ']
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]
            exact Function.update_of_ne hi _ _
        rw [hupd]
        exact leftArrangement_eval_update_succ hv (hcomm_pow (k + 2)) d 0
      have hsum : (∑ j : Fin (d + 1),
          ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval (A := CommutatorRing L)
            (Function.update u j.succ (S (u j.succ))) : L)) =
          (-α) ^ d • ⁅v, (S' ^ (k + 2)) x⁆ := by
        rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · exact hsucc0
        · intro j _ hj; exact hsucc_ne j hj
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hzero : (-α) ^ d • ⁅v, (S' ^ (k + 2)) x⁆ = 0 := by
        have h1 : (0 : L) = 0 + (-α) ^ d • ⁅v, (S' ^ (k + 2)) x⁆ := by
          calc (0 : L)
              = S' ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
                  (A := CommutatorRing L) u : L) := hlhs.symm
            _ = _ := by
                change ((S _ : CommutatorRing L) : L) = _
                rw [hact]
                exact congrArg₂ (· + ·) h0 hsum
        simpa only [zero_add] using h1.symm
      exact (smul_eq_zero.mp hzero).resolve_left (pow_ne_zero d (neg_ne_zero.mpr hα))
  let P := minpoly K S'
  have hc0 : P.coeff 0 ≠ 0 := minpoly_coeff_zero_ne_zero_of_isUnit (S := S') hSu
  have haeval : (Polynomial.aeval S' P) x = 0 := by
    rw [minpoly.aeval K S', LinearMap.zero_apply]
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply] at haeval
  have hbr : ⁅v₀, ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i • S' ^ i) x⁆ = 0 := by
    rw [haeval, lie_zero]
  rw [Finset.sum_range_succ', lie_add] at hbr
  have htail : ⁅v₀, ∑ k ∈ Finset.range P.natDegree,
      (P.coeff (k + 1) • S' ^ (k + 1)) x⁆ = 0 := by
    change (LieAlgebra.ad K L v₀) (∑ k ∈ Finset.range P.natDegree,
      (P.coeff (k + 1) • S' ^ (k + 1)) x) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearMap.smul_apply, map_smul]
    change P.coeff (k + 1) • ⁅v₀, (S' ^ (k + 1)) x⁆ = 0
    rw [hvanish k v₀ hxv₀, smul_zero]
  rw [htail, zero_add] at hbr
  simp only [pow_zero, LinearMap.smul_apply, one_apply_eq_self, lie_smul] at hbr
  have hvx : ⁅v₀, x⁆ = (-α) • v₀ := by
    rw [← lie_skew, hxv₀, neg_smul]
  rw [hvx, smul_smul] at hbr
  exact hv₀ ((smul_eq_zero.mp hbr).resolve_left (mul_ne_zero hc0 (neg_ne_zero.mpr hα)))

/-- If an invertible left Leibniz derivation $S$ of order $n \ge 2$ of a finite-dimensional Lie
algebra $L$ over a field of characteristic zero commutes with $\mathrm{ad}_x$, then
$\mathrm{ad}_x$ is nilpotent. -/
theorem isNilpotent_ad_of_commute_isUnit_leftLeibnizDer
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {n : ℕ} (hn : 2 ≤ n)
    {S : Module.End K (CommutatorRing L)}
    (hS : S ∈ NonAssocRing.leftLeibnizDerSubmodule K (CommutatorRing L) (by omega : 1 ≤ n))
    (hSu : IsUnit S) {x : L}
    (hcomm : Commute (S : Module.End K L) (LieAlgebra.ad K L x)) :
    IsNilpotent (LieAlgebra.ad K L x) := by
  let Kbar := AlgebraicClosure K
  let : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  let S' : Module.End K L := S
  let e := commutatorRingBaseChangeEquiv K Kbar L
  let Sbar : Module.End Kbar (CommutatorRing (Kbar ⊗[K] L)) := e.symm.conj (S.baseChange Kbar)
  let Sbar' : Module.End Kbar (Kbar ⊗[K] L) := Sbar
  have hSf : NonAssocRing.IsFLeibnizDer K (CommutatorRing L)
      (NonAssocRing.leftArrangement (by omega : 1 ≤ n)) S :=
    (NonAssocRing.mem_leftLeibnizDerSubmodule_iff).mp hS
  have hSbar : NonAssocRing.IsFLeibnizDer Kbar (CommutatorRing (Kbar ⊗[K] L))
      (NonAssocRing.leftArrangement (by omega : 1 ≤ n)) Sbar :=
    isFLeibnizDer_conj_of_map_mul e commutatorRingBaseChangeEquiv_mul
      (PaperLib.NonAssocRing.isFLeibnizDer_baseChange hSf)
  have hSbaru : IsUnit Sbar :=
    isUnit_conj e (PaperLib.NonAssocRing.isUnit_baseChange hSu)
  have hSbar_eq : Sbar' = S'.baseChange Kbar := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a y
    let y' : CommutatorRing L := y
    have h1 : (S.baseChange Kbar) (a ⊗ₜ[K] y') = a ⊗ₜ[K] S y' := LinearMap.baseChange_tmul S a y'
    have h2 : (e.symm ((S.baseChange Kbar) (e (a ⊗ₜ[K] y))) : Kbar ⊗[K] L) = a ⊗ₜ[K] S' y := by
      change (e.symm ((S.baseChange Kbar) (a ⊗ₜ[K] y')) : Kbar ⊗[K] L) = _
      rw [h1, commutatorRingBaseChangeEquiv_symm_tmul]
      rfl
    exact h2
  have had_bc : LieAlgebra.ad Kbar (Kbar ⊗[K] L) ((1 : Kbar) ⊗ₜ[K] x) =
      (LieAlgebra.ad K L x).baseChange Kbar :=
    LieModule.toEnd_baseChange K Kbar L L x
  have hcomm_bar : Commute Sbar' (LieAlgebra.ad Kbar (Kbar ⊗[K] L) ((1 : Kbar) ⊗ₜ[K] x)) := by
    rw [hSbar_eq, had_bc]
    have hcomm' : S' * LieAlgebra.ad K L x = LieAlgebra.ad K L x * S' := hcomm.eq
    change S'.baseChange Kbar * (LieAlgebra.ad K L x).baseChange Kbar =
      (LieAlgebra.ad K L x).baseChange Kbar * S'.baseChange Kbar
    rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, hcomm']
  have hnil_bar : IsNilpotent (LieAlgebra.ad Kbar (Kbar ⊗[K] L) ((1 : Kbar) ⊗ₜ[K] x)) :=
    isNilpotent_ad_of_commute_isUnit_leftLeibnizDer_algClosed hn hSbar hSbaru hcomm_bar
  rw [had_bc] at hnil_bar
  exact isNilpotent_end_of_baseChange hnil_bar

end CommutationNilpotency

/-! ### 3. Solvability from an invertible left Leibniz derivation -/

section Solvability

private def evalLeft {L : Type*} [LieRing L] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → CommutatorRing L) : L :=
  (NonAssocRing.leftArrangement hn).eval (A := CommutatorRing L) x

private theorem evalLeft_one {L : Type*} [LieRing L] (x : Fin 1 → CommutatorRing L) :
    evalLeft (le_refl 1) x = crToL (x 0) :=
  NonAssocRing.leftArrangement_eval_one x

private theorem evalLeft_add_two {L : Type*} [LieRing L] (d : ℕ)
    (x : Fin (d + 2) → CommutatorRing L) :
    evalLeft (by omega : 1 ≤ d + 2) x =
      ⁅evalLeft (by omega : 1 ≤ d + 1) (fun i ↦ x i.castSucc), crToL (x (Fin.last (d + 1)))⁆ :=
  NonAssocRing.leftArrangement_eval_add_two d x

private theorem evalLeft_snoc {L : Type*} [LieRing L] (d : ℕ)
    (x : Fin (d + 1) → CommutatorRing L) (y : L) :
    let y' : CommutatorRing L := y
    evalLeft (by omega : 1 ≤ d + 2) (snocConst x y') =
      ⁅evalLeft (by omega : 1 ≤ d + 1) x, y⁆ := by
  intro y'
  rw [evalLeft_add_two]
  have hcast : (fun i : Fin (d + 1) ↦ snocConst x y' i.castSucc) = x :=
    funext fun i ↦ snocConst_castSucc x y' i
  rw [hcast, snocConst_last]
  rfl

private theorem lowerCentralSeries_eq_span_leftArrangement {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] :
    ∀ d : ℕ,
      (LieModule.lowerCentralSeries K L L d).toSubmodule =
        Submodule.span K (Set.range (evalLeft (L := L) (by omega : 1 ≤ d + 1)))
  | 0 => by
    rw [LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule]
    refine le_antisymm (fun x _ ↦ Submodule.subset_span ?_) le_top
    exact ⟨fun _ ↦ (x : CommutatorRing L), evalLeft_one _⟩
  | d + 1 => by
    refine le_antisymm ?_ ?_
    · rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, -, b, hb, rfl⟩
      have hb' : b ∈ (LieModule.lowerCentralSeries K L L d).toSubmodule := hb
      rw [lowerCentralSeries_eq_span_leftArrangement d] at hb'
      refine Submodule.span_induction (R := K) (M := L)
        (p := fun z _ ↦ ⁅a, z⁆ ∈
          Submodule.span K (Set.range (evalLeft (L := L) (by omega : 1 ≤ d + 2))))
        ?_ ?_ ?_ ?_ hb'
      · rintro _ ⟨y, rfl⟩
        rw [← lie_skew]
        let a' : CommutatorRing L := a
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨snocConst y a', evalLeft_snoc d y a⟩)
      · rw [lie_zero]; exact Submodule.zero_mem _
      · intro u₁ u₂ _ _ hu₁ hu₂; rw [lie_add]; exact Submodule.add_mem _ hu₁ hu₂
      · intro c u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ c hu
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      have hmem := NonAssocRing.BracketTree.eval_commutatorRing_mem_lowerCentralSeries
        (R := K) (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).tree
        (x ∘ Fin.cast (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).leaves_eq)
      have hleaves : (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).tree.leaves - 1 =
          d + 1 := by
        rw [(NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).leaves_eq]; omega
      rw [hleaves] at hmem
      rw [evalLeft, NonAssocRing.BracketArrangement.eval_def]
      exact hmem

private theorem ad_comm_mem_ad_lcs {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} {S : Module.End K (CommutatorRing L)}
    (hS : NonAssocRing.IsFLeibnizDer K (CommutatorRing L)
      (NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)) S) :
    ∀ a ∈ (LieIdeal.toLieSubalgebra K L (LieModule.lowerCentralSeries K L L d)).map
        (LieAlgebra.ad K L),
      let S' : Module.End K L := S
      ⁅S', a⁆ ∈
        (LieIdeal.toLieSubalgebra K L (LieModule.lowerCentralSeries K L L d)).map
          (LieAlgebra.ad K L) := by
  let S' : Module.End K L := S
  let I := LieModule.lowerCentralSeries K L L d
  let 𝔞 := (LieIdeal.toLieSubalgebra K L I).map (LieAlgebra.ad K L)
  intro a ha
  dsimp only
  rcases ha with ⟨z, hz, rfl⟩
  have hz' : z ∈ I.toSubmodule := hz
  rw [lowerCentralSeries_eq_span_leftArrangement d] at hz'
  refine Submodule.span_induction (R := K) (M := L)
    (p := fun w _ ↦ ⁅S', LieAlgebra.ad K L w⁆ ∈ 𝔞)
    ?_ ?_ ?_ ?_ hz'
  · rintro _ ⟨x, rfl⟩
    let z' : L := ∑ i : Fin (d + 1),
      evalLeft (by omega : 1 ≤ d + 1) (Function.update x i (S (x i)))
    have hz'_mem : z' ∈ I := I.toSubmodule.sum_mem fun i _ ↦ by
      rw [lowerCentralSeries_eq_span_leftArrangement d]
      exact Submodule.subset_span ⟨Function.update x i (S (x i)), rfl⟩
    refine ⟨z', hz'_mem, ?_⟩
    ext y
    change ⁅z', y⁆ = S' ⁅evalLeft (by omega : 1 ≤ d + 1) x, y⁆ -
      ⁅evalLeft (by omega : 1 ≤ d + 1) x, S' y⁆
    let y' : CommutatorRing L := y
    let sn : Fin (d + 2) → CommutatorRing L := snocConst x y'
    have hact := NonAssocRing.isFLeibnizDer_iff.mp hS sn
    rw [Fin.sum_univ_castSucc] at hact
    have hlast_term :
        evalLeft (by omega : 1 ≤ d + 2)
          (Function.update sn (Fin.last (d + 1)) (S (sn (Fin.last (d + 1))))) =
        ⁅evalLeft (by omega : 1 ≤ d + 1) x, S' y⁆ := by
      rw [evalLeft_add_two]
      have hcast : (fun i : Fin (d + 1) ↦
          Function.update sn (Fin.last (d + 1)) (S (sn (Fin.last (d + 1)))) i.castSucc) = x := by
        funext i
        rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
        exact snocConst_castSucc x y' i
      rw [hcast, Function.update_self]
      dsimp only [sn]
      rw [snocConst_last]
      rfl
    have hcast_term : ∀ i : Fin (d + 1),
        evalLeft (by omega : 1 ≤ d + 2)
          (Function.update sn i.castSucc (S (sn i.castSucc))) =
        ⁅evalLeft (by omega : 1 ≤ d + 1) (Function.update x i (S (x i))), y⁆ := by
      intro i
      rw [evalLeft_add_two]
      have hcast : (fun j : Fin (d + 1) ↦
          Function.update sn i.castSucc (S (sn i.castSucc)) j.castSucc) =
          Function.update x i (S (x i)) := by
        funext j
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, Function.update_self]
          exact congrArg S (snocConst_castSucc x y' j)
        · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_injective _ h)
          rw [Function.update_of_ne hne, Function.update_of_ne hji]
          exact snocConst_castSucc x y' j
      have hne_last : Fin.last (d + 1) ≠ i.castSucc := (Fin.castSucc_lt_last i).ne.symm
      rw [hcast, Function.update_of_ne hne_last]
      dsimp only [sn]
      rw [snocConst_last]
      rfl
    have hSval : S' ⁅evalLeft (by omega : 1 ≤ d + 1) x, y⁆ =
        ⁅z', y⁆ + ⁅evalLeft (by omega : 1 ≤ d + 1) x, S' y⁆ := by
      rw [← evalLeft_snoc d x y]
      change crToL (S ((NonAssocRing.leftArrangement (by omega : 1 ≤ d + 2)).eval
        (A := CommutatorRing L) sn)) = _
      rw [hact]
      have hsum : (∑ i : Fin (d + 1),
          evalLeft (by omega : 1 ≤ d + 2)
            (Function.update sn i.castSucc (S (sn i.castSucc)))) = ⁅z', y⁆ := by
        simp_rw [hcast_term]
        dsimp only [z']
        rw [← lie_skew]
        change _ = -(LieAlgebra.ad K L y) _
        rw [map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ⁅_, y⁆ = -⁅y, _⁆
        exact (lie_skew _ y).symm
      exact congrArg₂ (· + ·) hsum hlast_term
    rw [hSval, add_sub_cancel_right]
  · rw [map_zero, lie_zero]; exact 𝔞.zero_mem
  · intro u₁ u₂ _ _ hu₁ hu₂; rw [map_add, lie_add]; exact 𝔞.add_mem hu₁ hu₂
  · intro c u _ hu; rw [map_smul, lie_smul]; exact 𝔞.smul_mem c hu

private def adRestrictionDer {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Module.End K V) (𝔞 : LieSubalgebra K (Module.End K V))
    (hinv : ∀ a ∈ 𝔞, ⁅S, a⁆ ∈ 𝔞) :
    LieDerivation K 𝔞 𝔞 where
  toFun a := ⟨⁅S, a.val⁆, hinv a.val a.property⟩
  map_add' a b := Subtype.ext (lie_add S a.val b.val)
  map_smul' c a := Subtype.ext (lie_smul c S a.val)
  leibniz' a b := Subtype.ext (by
    change ⁅S, ⁅a.val, b.val⁆⁆ = ⁅a.val, ⁅S, b.val⁆⁆ - ⁅b.val, ⁅S, a.val⁆⁆
    rw [leibniz_lie, ← lie_skew b.val ⁅S, a.val⁆, sub_neg_eq_add, add_comm])

private def quotientLieDerivation {K 𝔤 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    (D : LieDerivation K 𝔤 𝔤) (I : LieIdeal K 𝔤) (hI : ∀ x ∈ I, D x ∈ I) :
    LieDerivation K (𝔤 ⧸ I) (𝔤 ⧸ I) where
  toLinearMap := Submodule.mapQ I.toSubmodule I.toSubmodule D.toLinearMap hI
  leibniz' x y := by
    obtain ⟨a, rfl⟩ := I.surjective_mkQ x
    obtain ⟨b, rfl⟩ := I.surjective_mkQ y
    change I.mkQ (D.toLinearMap ⁅a, b⁆) =
      ⁅I.mkQ a, I.mkQ (D.toLinearMap b)⁆ - ⁅I.mkQ b, I.mkQ (D.toLinearMap a)⁆
    rw [D.leibniz', map_sub, LieHom.map_lie, LieHom.map_lie]

private theorem quotientLieDerivation_mkQ {K 𝔤 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    (D : LieDerivation K 𝔤 𝔤) (I : LieIdeal K 𝔤) (hI : ∀ x ∈ I, D x ∈ I) (x : 𝔤) :
    quotientLieDerivation D I hI (I.mkQ x) = I.mkQ (D x) :=
  rfl

private theorem iSup_eigenspace_quotientLieDerivation_eq_top {K 𝔤 : Type*} [Field K]
    [LieRing 𝔤] [LieAlgebra K 𝔤] (D : LieDerivation K 𝔤 𝔤) (I : LieIdeal K 𝔤)
    (hI : ∀ x ∈ I, D x ∈ I) (hspan : ⨆ μ : K, Module.End.eigenspace D.toLinearMap μ = ⊤) :
    ⨆ μ : K, Module.End.eigenspace (quotientLieDerivation D I hI).toLinearMap μ = ⊤ := by
  have hall : ∀ x : 𝔤, x ∈ ⨆ μ : K, Module.End.eigenspace D.toLinearMap μ →
      I.mkQ x ∈ ⨆ μ : K, Module.End.eigenspace (quotientLieDerivation D I hI).toLinearMap μ := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem μ z hz =>
      refine Submodule.mem_iSup_of_mem μ ?_
      rw [Module.End.mem_eigenspace_iff] at hz ⊢
      change I.mkQ (D.toLinearMap z) = μ • I.mkQ z
      rw [hz, map_smul]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := I.surjective_mkQ y
  exact hall x (hspan ▸ Submodule.mem_top)

private theorem eq_zero_of_isNilpotent_of_iSup_eigenspace_eq_top {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f : Module.End K V}
    (hspan : ⨆ μ : K, f.eigenspace μ = ⊤) (hnil : IsNilpotent f) :
    f = 0 := by
  obtain ⟨m, hm⟩ := hnil
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← hspan]
  refine iSup_le fun μ v hv ↦ ?_
  rw [LinearMap.mem_ker]
  rw [Module.End.mem_eigenspace_iff] at hv
  have hpow : ∀ k : ℕ, (f ^ k) v = μ ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]
  have h0 : μ ^ m • v = 0 := by rw [← hpow m, hm, LinearMap.zero_apply]
  rcases smul_eq_zero.mp h0 with hμ | hv0
  · rw [hv, eq_zero_of_pow_eq_zero hμ, zero_smul]
  · rw [hv0, map_zero]

private theorem decomp_zero_add_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) {a : V} (ha : a ∈ ⨆ μ : K, f.eigenspace μ) :
    ∃ v ∈ f.eigenspace 0, ∃ w ∈ ⨆ (μ : K) (_ : μ ≠ 0), f.eigenspace μ, a = v + w := by
  induction ha using Submodule.iSup_induction' with
  | mem μ z hz =>
    rcases eq_or_ne μ 0 with rfl | hμ
    · exact ⟨z, hz, 0, Submodule.zero_mem _, (add_zero z).symm⟩
    · exact ⟨0, Submodule.zero_mem _, z,
        Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hz), (zero_add z).symm⟩
  | zero => exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ := h₁
    obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ := h₂
    exact ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, by abel⟩

private theorem eq_zero_of_mem_eigenspace_zero_of_mem_iSup_ne {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (f : Module.End K V) {x : V}
    (h0 : x ∈ f.eigenspace 0) (hne : x ∈ ⨆ (μ : K) (_ : μ ≠ 0), f.eigenspace μ) : x = 0 :=
  (Submodule.mem_bot K).mp ((Module.End.eigenspaces_iSupIndep f 0).le_bot ⟨h0, hne⟩)

private theorem mkQ_mem_iSup_ne_zero_eigenspace {K 𝔤 : Type*} [Field K] [LieRing 𝔤]
    [LieAlgebra K 𝔤] (D : LieDerivation K 𝔤 𝔤) (I : LieIdeal K 𝔤) (hI : ∀ x ∈ I, D x ∈ I)
    {w : 𝔤} (hw : w ∈ ⨆ (μ : K) (_ : μ ≠ 0), Module.End.eigenspace D.toLinearMap μ) :
    I.mkQ w ∈ ⨆ (μ : K) (_ : μ ≠ 0),
      Module.End.eigenspace (quotientLieDerivation D I hI).toLinearMap μ := by
  induction hw using Submodule.iSup_induction' with
  | mem μ z hz =>
    induction hz using Submodule.iSup_induction' with
    | mem hμ u hu =>
      refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_)
      rw [Module.End.mem_eigenspace_iff] at hu ⊢
      change I.mkQ (D.toLinearMap u) = μ • I.mkQ u
      rw [hu, map_smul]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂

private theorem exists_lift_ker_of_iSup_eigenspace_eq_top {K 𝔤 : Type*} [Field K]
    [LieRing 𝔤] [LieAlgebra K 𝔤] (D : LieDerivation K 𝔤 𝔤) (I : LieIdeal K 𝔤)
    (hI : ∀ x ∈ I, D x ∈ I) (hspan : ⨆ μ : K, Module.End.eigenspace D.toLinearMap μ = ⊤)
    {xbar : 𝔤 ⧸ I} (hxbar : quotientLieDerivation D I hI xbar = 0) :
    ∃ v : 𝔤, I.mkQ v = xbar ∧ D v = 0 := by
  obtain ⟨a, rfl⟩ := I.surjective_mkQ xbar
  have ha : a ∈ ⨆ μ : K, Module.End.eigenspace D.toLinearMap μ := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨v, hv, w, hw, rfl⟩ := decomp_zero_add_ne_zero D.toLinearMap ha
  have hv0 : D v = 0 := by
    change D.toLinearMap v = 0
    simpa only [Module.End.mem_eigenspace_iff, zero_smul] using hv
  have hmem0 : I.mkQ w ∈ Module.End.eigenspace (quotientLieDerivation D I hI).toLinearMap 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    have hDv : (quotientLieDerivation D I hI).toLinearMap (I.mkQ v) = 0 := by
      change quotientLieDerivation D I hI (I.mkQ v) = 0
      rw [quotientLieDerivation_mkQ, hv0, map_zero]
    have hsum : (quotientLieDerivation D I hI).toLinearMap (I.mkQ v) +
        (quotientLieDerivation D I hI).toLinearMap (I.mkQ w) = 0 := by
      rw [← map_add, ← map_add]
      exact hxbar
    rwa [hDv, zero_add] at hsum
  have hw0 : I.mkQ w = 0 :=
    eq_zero_of_mem_eigenspace_zero_of_mem_iSup_ne (quotientLieDerivation D I hI).toLinearMap
      hmem0 (mkQ_mem_iSup_ne_zero_eigenspace D I hI hw)
  exact ⟨v, by rw [map_add, hw0, add_zero], hv0⟩

private theorem not_isSolvable_of_isKilling_nontrivial {K 𝔤 : Type*} [Field K] [LieRing 𝔤]
    [LieAlgebra K 𝔤] [LieAlgebra.IsKilling K 𝔤] [Nontrivial 𝔤] :
    ¬ LieAlgebra.IsSolvable 𝔤 := by
  intro hsolv
  have hder : ∀ k : ℕ, LieAlgebra.derivedSeries K 𝔤 k = ⊤ := by
    intro k
    induction k with
    | zero =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
    | succ k ih =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      change ⁅LieAlgebra.derivedSeries K 𝔤 k, LieAlgebra.derivedSeries K 𝔤 k⁆ = ⊤
      rw [ih]
      exact TauCeti.derivedSeries_one_eq_top_of_isKilling K 𝔤
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff K 𝔤).mp hsolv
  rw [hder k] at hk
  obtain ⟨x, hx⟩ := exists_ne (0 : 𝔤)
  have hmem : x ∈ (⊥ : LieIdeal K 𝔤) := hk ▸ LieSubmodule.mem_top x
  exact hx ((LieSubmodule.mem_bot (R := K) (L := 𝔤) (M := 𝔤) _).mp hmem)

private theorem not_isSolvable_ad_lcs_of_not_isSolvable {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] (d : ℕ)
    (hnot : ¬ LieAlgebra.IsSolvable L) :
    ¬ LieAlgebra.IsSolvable
      ↥((LieIdeal.toLieSubalgebra K L (LieModule.lowerCentralSeries K L L d)).map
        (LieAlgebra.ad K L)) := by
  obtain ⟨s, hs⟩ := TauCeti.exists_leviComplement K L
  let π : s →ₗ⁅K⁆ L ⧸ LieAlgebra.radical K L := (LieAlgebra.radical K L).mkQ.comp s.incl
  have hπ_inj : Function.Injective π := by
    rw [← LieHom.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LieHom.mem_ker] at hx
    have hrad : (x : L) ∈ LieAlgebra.radical K L := by
      have h0 : (LieAlgebra.radical K L).mkQ (x : L) = 0 := hx
      rw [LieIdeal.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    have hbot : (x : L) ∈ (⊥ : Submodule K L) := hs.disjoint.le_bot ⟨hrad, x.property⟩
    exact Subtype.ext ((Submodule.mem_bot K).mp hbot)
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨x, rfl⟩ := (LieAlgebra.radical K L).surjective_mkQ y
    have hmem : x ∈ (LieAlgebra.radical K L).toSubmodule ⊔ s.toSubmodule := by
      rw [hs.codisjoint.eq_top]
      exact Submodule.mem_top
    obtain ⟨r, hr, t, ht, rfl⟩ := Submodule.mem_sup.mp hmem
    refine ⟨⟨t, ht⟩, ?_⟩
    change (LieAlgebra.radical K L).mkQ t = (LieAlgebra.radical K L).mkQ (r + t)
    have hr0 : (LieAlgebra.radical K L).mkQ r = 0 := by
      rw [LieIdeal.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hr
    rw [map_add, hr0, zero_add]
  let e : s ≃ₗ⁅K⁆ L ⧸ LieAlgebra.radical K L := LieEquiv.ofBijective π ⟨hπ_inj, hπ_surj⟩
  have : LieAlgebra.HasTrivialRadical K s := LieAlgebra.hasTrivialRadical_of_equiv e.symm
  have : LieAlgebra.IsKilling K s := (LieAlgebra.hasTrivialRadical_iff_isKilling K s).mp ‹_›
  have : Nontrivial s := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hqsub : Subsingleton (L ⧸ LieAlgebra.radical K L) := e.symm.injective.subsingleton
    have hqsolv : LieAlgebra.IsSolvable (L ⧸ LieAlgebra.radical K L) := inferInstance
    exact hnot ((LieAlgebra.isSolvable_iff_ideal_quotient (LieAlgebra.radical K L)).mpr
      ⟨inferInstance, hqsolv⟩)
  have hs_le : ∀ k : ℕ, s.toSubmodule ≤ (LieModule.lowerCentralSeries K L L k).toSubmodule := by
    intro k
    induction k with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule]
      exact le_top
    | succ k ih =>
      intro x hx
      have hx1 : (⟨x, hx⟩ : s) ∈ (LieAlgebra.derivedSeries K s 1).toSubmodule := by
        rw [TauCeti.derivedSeries_one_eq_top_of_isKilling K s, LieSubmodule.top_toSubmodule]
        exact Submodule.mem_top
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx1
      have him : (⟨x, hx⟩ : s).val ∈ (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule := by
        refine Submodule.span_induction (R := K) (M := s)
          (p := fun u _ ↦ (u : L) ∈ (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule)
          ?_ ?_ ?_ ?_ hx1
        · rintro _ ⟨a, -, b, -, rfl⟩
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (a : L)) (ih b.property)
        · exact Submodule.zero_mem _
        · intro u₁ u₂ _ _ hu₁ hu₂; exact Submodule.add_mem _ hu₁ hu₂
        · intro c u _ hu; exact Submodule.smul_mem _ c hu
      exact him
  let 𝔞 := (LieIdeal.toLieSubalgebra K L (LieModule.lowerCentralSeries K L L d)).map
    (LieAlgebra.ad K L)
  let ι : s →ₗ⁅K⁆ 𝔞 :=
    { toFun := fun x ↦ ⟨LieAlgebra.ad K L (x : L), ⟨x.val, hs_le d x.property, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (LieAlgebra.ad K L) x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (LieAlgebra.ad K L) c x.val)
      map_lie' := fun {x y} ↦ Subtype.ext (LieHom.map_lie (LieAlgebra.ad K L) x.val y.val) }
  have hι_inj : Function.Injective ι := by
    rw [← LieHom.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LieHom.mem_ker] at hx
    have had0 : LieAlgebra.ad K L (x : L) = 0 := congrArg Subtype.val hx
    have hcent : (x : L) ∈ LieAlgebra.center K L := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      have h : ⁅(x : L), y⁆ = 0 := LinearMap.congr_fun had0 y
      rw [← lie_skew, h, neg_zero]
    have hrad : (x : L) ∈ LieAlgebra.radical K L := LieAlgebra.center_le_radical K L hcent
    have hbot : (x : L) ∈ (⊥ : Submodule K L) := hs.disjoint.le_bot ⟨hrad, x.property⟩
    exact Subtype.ext ((Submodule.mem_bot K).mp hbot)
  intro hsolv
  have : LieAlgebra.IsSolvable 𝔞 := hsolv
  have : LieAlgebra.IsSolvable s := hι_inj.lieAlgebra_isSolvable
  exact not_isSolvable_of_isKilling_nontrivial (K := K) ‹_›

private theorem isNilpotent_ad_end_of_isNilpotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : Module.End K V} (hf : IsNilpotent f) :
    IsNilpotent (LieAlgebra.ad K (Module.End K V) f) := by
  obtain ⟨m, hm⟩ := hf
  have hL : IsNilpotent (LinearMap.mulLeft K f) := ⟨m, by
    have hpow : ∀ k : ℕ, (LinearMap.mulLeft K f) ^ k = LinearMap.mulLeft K (f ^ k) := fun k ↦ by
      induction k with
      | zero => ext g; simp
      | succ k ih =>
        ext g
        rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
          LinearMap.mulLeft_apply, pow_succ', mul_assoc]
    rw [hpow m, hm]; ext g; simp⟩
  have hR : IsNilpotent (LinearMap.mulRight K f) := ⟨m, by
    have hpow : ∀ k : ℕ, (LinearMap.mulRight K f) ^ k = LinearMap.mulRight K (f ^ k) := fun k ↦ by
      induction k with
      | zero => ext g; simp
      | succ k ih =>
        ext g
        rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
          LinearMap.mulRight_apply, pow_succ, mul_assoc]
    rw [hpow m, hm]; ext g; simp⟩
  have hcomm : Commute (LinearMap.mulLeft K f) (LinearMap.mulRight K f) := by
    ext g; simp [mul_assoc]
  have heq : LieAlgebra.ad K (Module.End K V) f =
      LinearMap.mulLeft K f - LinearMap.mulRight K f := by ext g x; rfl
  rw [heq]
  exact hcomm.isNilpotent_sub hL hR

private theorem isNilpotent_ad_quotient_of_isNilpotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (𝔞 : LieSubalgebra K (Module.End K V)) (I : LieIdeal K 𝔞)
    {v : 𝔞} (hv : IsNilpotent (v : Module.End K V)) :
    IsNilpotent (LieAlgebra.ad K (𝔞 ⧸ I) (I.mkQ v)) := by
  obtain ⟨N, hN⟩ := isNilpotent_ad_end_of_isNilpotent hv
  refine ⟨N, ?_⟩
  have hpow_sub : ∀ (k : ℕ) (a : 𝔞),
      (((LieAlgebra.ad K 𝔞 v) ^ k) a : Module.End K V) =
        ((LieAlgebra.ad K (Module.End K V) (v : Module.End K V)) ^ k) (a : Module.End K V) :=
    fun k a ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change ⁅(v : Module.End K V), (((LieAlgebra.ad K 𝔞 v) ^ k) a : Module.End K V)⁆ = _
        rw [ih]; rfl
  have hpow_q : ∀ (k : ℕ) (a : 𝔞),
      ((LieAlgebra.ad K (𝔞 ⧸ I) (I.mkQ v)) ^ k) (I.mkQ a) =
        I.mkQ (((LieAlgebra.ad K 𝔞 v) ^ k) a) := fun k a ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      change ⁅I.mkQ v, I.mkQ (((LieAlgebra.ad K 𝔞 v) ^ k) a)⁆ = _
      rw [← LieHom.map_lie]; rfl
  ext y
  obtain ⟨a, rfl⟩ := I.surjective_mkQ y
  rw [hpow_q N a, LinearMap.zero_apply]
  have h0 : ((LieAlgebra.ad K 𝔞 v) ^ N) a = 0 := Subtype.ext (by
    rw [hpow_sub N a, hN, LinearMap.zero_apply]; rfl)
  rw [h0, map_zero]

private theorem isSolvable_of_exists_isUnit_leftLeibnizDer_algClosed
    {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (CommutatorRing L), IsUnit D) :
    LieAlgebra.IsSolvable L := by
  have : FiniteDimensional K (CommutatorRing L) := ‹FiniteDimensional K L›
  obtain ⟨D, hD, hDu⟩ := h
  rw [NonAssocRing.mem_leftLeibnizDerSet_iff] at hD
  obtain ⟨n, hn, hDn⟩ := hD
  rw [NonAssocRing.mem_leftLeibnizDerSubmodule_iff] at hDn
  obtain ⟨S, hSf, hSu, hSfin, _, _, _⟩ :=
    PaperLib.NonAssocRing.exists_semisimple_isFLeibnizDer_of_isUnit hDn hDu
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_contra hnot
  let S' : Module.End K L := S
  let I := LieModule.lowerCentralSeries K L L d
  let 𝔞 := (LieIdeal.toLieSubalgebra K L I).map (LieAlgebra.ad K L)
  have hnot_𝔞 : ¬ LieAlgebra.IsSolvable 𝔞 := not_isSolvable_ad_lcs_of_not_isSolvable d hnot
  have hinv : ∀ a ∈ 𝔞, ⁅S', a⁆ ∈ 𝔞 := ad_comm_mem_ad_lcs hSf
  let δ : LieDerivation K 𝔞 𝔞 := adRestrictionDer S' 𝔞 hinv
  have hSss : S'.IsSemisimple := (Module.End.isFinitelySemisimple_iff_isSemisimple).mp hSfin
  have hadS_ss : (LieAlgebra.ad K (Module.End K L) S').IsSemisimple :=
    LieAlgebra.ad_isSemisimple_of_isSemisimple hSss
  have hinv_sub : 𝔞.toSubmodule ∈ (LieAlgebra.ad K (Module.End K L) S').invtSubmodule :=
    fun a ha ↦ hinv a ha
  have hδ_ss : Module.End.IsSemisimple (δ.toLinearMap : Module.End K 𝔞) :=
    hadS_ss.restrict hinv_sub
  have hδ_span : ⨆ μ : K, Module.End.eigenspace (δ.toLinearMap : Module.End K 𝔞) μ = ⊤ :=
    hδ_ss.iSup_eigenspace_eq_top
  let R := LieAlgebra.radical K 𝔞
  have hR_inv : ∀ a ∈ R, δ a ∈ R := fun a ha ↦
    TauCeti.LieAlgebra.nilradical_le_radical K 𝔞
      (LieDerivation.apply_mem_nilradical_of_mem_radical δ ha)
  let δbar : LieDerivation K (𝔞 ⧸ R) (𝔞 ⧸ R) := quotientLieDerivation δ R hR_inv
  have hδbar_span :
      ⨆ μ : K, Module.End.eigenspace (δbar.toLinearMap : Module.End K (𝔞 ⧸ R)) μ = ⊤ :=
    iSup_eigenspace_quotientLieDerivation_eq_top δ R hR_inv hδ_span
  have : LieAlgebra.IsKilling K (𝔞 ⧸ R) :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling K (𝔞 ⧸ R)).mp inferInstance
  have : Nontrivial (𝔞 ⧸ R) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hqsolv : LieAlgebra.IsSolvable (𝔞 ⧸ R) := inferInstance
    exact hnot_𝔞 ((LieAlgebra.isSolvable_iff_ideal_quotient R).mpr ⟨inferInstance, hqsolv⟩)
  obtain ⟨zbar, hzbar⟩ := LieDerivation.IsKilling.exists_eq_ad δbar
  have hex : ∃ xbar : 𝔞 ⧸ R, δbar xbar = 0 ∧ ¬ IsNilpotent (LieAlgebra.ad K (𝔞 ⧸ R) xbar) := by
    by_cases hz0 : zbar = 0
    · by_contra hall
      push Not at hall
      have hδbar0 : δbar = 0 := by rw [← hzbar, hz0, map_zero]
      have hnil : LieRing.IsNilpotent (𝔞 ⧸ R) :=
        (LieAlgebra.isNilpotent_iff_forall (R := K) (L := 𝔞 ⧸ R)).mpr fun xbar ↦
          hall xbar (by rw [hδbar0]; rfl)
      have : LieAlgebra.IsSolvable (𝔞 ⧸ R) := LieAlgebra.isSolvable_of_isNilpotent (𝔞 ⧸ R)
      exact not_isSolvable_of_isKilling_nontrivial (K := K) ‹_›
    · refine ⟨zbar, by rw [← hzbar, LieDerivation.ad_apply_apply]; exact lie_self zbar, ?_⟩
      intro hnil
      have hlin : (δbar.toLinearMap : Module.End K (𝔞 ⧸ R)) = LieAlgebra.ad K (𝔞 ⧸ R) zbar := by
        ext y; change δbar y = ⁅zbar, y⁆; rw [← hzbar, LieDerivation.ad_apply_apply]
      have h0 : (δbar.toLinearMap : Module.End K (𝔞 ⧸ R)) = 0 :=
        eq_zero_of_isNilpotent_of_iSup_eigenspace_eq_top hδbar_span (hlin ▸ hnil)
      have hd0 : LieDerivation.ad K (𝔞 ⧸ R) zbar = 0 := by
        rw [hzbar]; ext y; exact LinearMap.congr_fun h0 y
      exact hz0 ((LieDerivation.IsKilling.ad_apply_eq_zero_iff K (𝔞 ⧸ R) zbar).mp hd0)
  obtain ⟨xbar, hxbar0, hxbar_not_nil⟩ := hex
  obtain ⟨v, hv_mkQ, hv_ker⟩ :=
    exists_lift_ker_of_iSup_eigenspace_eq_top δ R hR_inv hδ_span hxbar0
  obtain ⟨x, _, hx_eq⟩ := v.property
  have hcomm : Commute S' (LieAlgebra.ad K L x) := by
    have h0 : ⁅S', (v : Module.End K L)⁆ = 0 := congrArg Subtype.val hv_ker
    rw [← hx_eq, Ring.lie_def, sub_eq_zero] at h0
    exact h0
  have hnil_x : IsNilpotent (LieAlgebra.ad K L x) :=
    isNilpotent_ad_of_commute_isUnit_leftLeibnizDer_algClosed (by omega) hSf hSu hcomm
  have hnil_v : IsNilpotent (v : Module.End K L) := hx_eq ▸ hnil_x
  have hnil_xbar : IsNilpotent (LieAlgebra.ad K (𝔞 ⧸ R) xbar) :=
    hv_mkQ ▸ isNilpotent_ad_quotient_of_isNilpotent 𝔞 R hnil_v
  exact hxbar_not_nil hnil_xbar

/-- Every finite-dimensional Lie algebra over a field of characteristic zero admitting an
invertible left Leibniz derivation of some order $n \ge 2$ is solvable. -/
theorem isSolvable_of_exists_isUnit_leftLeibnizDer
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (CommutatorRing L), IsUnit D) :
    LieAlgebra.IsSolvable L := by
  let Kbar := AlgebraicClosure K
  let : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  exact isSolvable_of_baseChange_field (isSolvable_of_exists_isUnit_leftLeibnizDer_algClosed
    (exists_isUnit_leftLeibnizDer_baseChange (S := Kbar) h))

private theorem exists_isUnit_leftLeibnizDer_of_leibnizDer {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (h : ∃ D ∈ NonAssocRing.leibnizDerSet K (CommutatorRing L), IsUnit D) :
    ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (CommutatorRing L), IsUnit D := by
  obtain ⟨D, hD, hDu⟩ := h
  rw [NonAssocRing.mem_leibnizDerSet_iff] at hD
  obtain ⟨n, hn, hDn⟩ := hD
  refine ⟨D, (NonAssocRing.mem_leftLeibnizDerSet_iff).mpr ⟨n, hn, ?_⟩, hDu⟩
  exact (NonAssocRing.mem_leftLeibnizDerSubmodule_iff).mpr
    ((NonAssocRing.mem_leibnizDerSubmodule_iff.mp hDn)
      (NonAssocRing.leftArrangement (by omega : 1 ≤ n)))

/-- Every finite-dimensional Lie algebra over a field of characteristic zero admitting an
invertible Leibniz derivation of some order $n \ge 2$ is solvable. -/
theorem isSolvable_of_exists_isUnit_leibnizDer
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ D ∈ NonAssocRing.leibnizDerSet K (CommutatorRing L), IsUnit D) :
    LieAlgebra.IsSolvable L :=
  isSolvable_of_exists_isUnit_leftLeibnizDer (exists_isUnit_leftLeibnizDer_of_leibnizDer h)

end Solvability

/-! ### 4. Nilpotency from solvability and Moens' theorem -/

section Nilpotency

private theorem isNilpotent_of_isSolvable_of_exists_isUnit_leftLeibnizDer_algClosed
    {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSolvable L]
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (CommutatorRing L), IsUnit D) :
    LieRing.IsNilpotent L := by
  have : FiniteDimensional K (CommutatorRing L) := ‹FiniteDimensional K L›
  obtain ⟨D, hD, hDu⟩ := h
  rw [NonAssocRing.mem_leftLeibnizDerSet_iff] at hD
  obtain ⟨n, hn, hDn⟩ := hD
  rw [NonAssocRing.mem_leftLeibnizDerSubmodule_iff] at hDn
  obtain ⟨S, hSf, hSu, _, hSspan, _, _⟩ :=
    PaperLib.NonAssocRing.exists_semisimple_isFLeibnizDer_of_isUnit hDn hDu
  let S' : Module.End K L := S
  have had_nil : ∀ (μ : K) (x : L),
      x ∈ S'.eigenspace μ → IsNilpotent (LieAlgebra.ad K L x) := by
    intro μ x hx
    let x' : CommutatorRing L := x
    have hmul : IsNilpotent (LinearMap.mulRight K x') :=
      PaperLib.NonAssocRing.isNilpotent_mulRight_of_mem_eigenspace_leftLeibnizDer
        hn hSf hSu hSspan hx
    have hneg : IsNilpotent (-LinearMap.mulRight K x') := hmul.neg
    have heq : (LieAlgebra.ad K L x : Module.End K (CommutatorRing L)) =
        -LinearMap.mulRight K x' := by
      ext y; change ⁅x, (y : L)⁆ = -⁅(y : L), x⁆; exact (lie_skew x (y : L)).symm
    exact heq ▸ hneg
  have hstep : ∀ (d : ℕ) (N : LieIdeal K L),
      Module.finrank K L - Module.finrank K N.toSubmodule = d →
      ∃ k : ℕ, LieModule.lowerCentralSeries K L L k ≤ N := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro N hd
      by_cases htop : N = ⊤
      · exact ⟨0, by rw [htop]; exact le_top⟩
      · have : Nontrivial (L ⧸ N) := by
          obtain ⟨x, hx⟩ : ∃ x : L, x ∉ N := by
            by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
          refine ⟨⟨N.mkQ x, 0, fun h0 ↦ hx ?_⟩⟩
          rwa [LieIdeal.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
        obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K L (L ⧸ N)
        obtain ⟨vbar, hvbar0⟩ := exists_ne (0 : LieModule.weightSpace (L ⧸ N) χ)
        have hvbar_val0 : (vbar : L ⧸ N) ≠ 0 := fun h0 ↦ hvbar0 (Subtype.ext h0)
        have hvbar_lie : ∀ x : L, ⁅x, (vbar : L ⧸ N)⁆ = χ x • (vbar : L ⧸ N) := by
          intro x; have hmem := vbar.property; rw [LieModule.mem_weightSpace] at hmem; exact hmem x
        have hχ0 : χ = 0 := by
          rw [← LinearMap.ker_eq_top, eq_top_iff]
          have hspan' : ⨆ μ : K, S'.eigenspace μ = ⊤ := hSspan
          rw [← hspan']
          refine iSup_le fun μ x hx ↦ ?_
          rw [LinearMap.mem_ker]
          obtain ⟨m, hm⟩ := had_nil μ x hx
          have htoEnd : ∀ (k : ℕ) (y : L),
              ((LieModule.toEnd K L (L ⧸ N) x) ^ k) (N.mkQ y) =
                N.mkQ (((LieAlgebra.ad K L x) ^ k) y) := fun k y ↦ by
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ihk]; rfl
          have hpow_v : ∀ k : ℕ,
              ((LieModule.toEnd K L (L ⧸ N) x) ^ k) (vbar : L ⧸ N) =
                (χ x) ^ k • (vbar : L ⧸ N) := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ', mul_apply_eq_comp, ihk, map_smul]
              change (χ x) ^ k • ⁅x, (vbar : L ⧸ N)⁆ = _
              rw [hvbar_lie x, smul_smul, pow_succ]
          obtain ⟨y, hy⟩ := N.surjective_mkQ (vbar : L ⧸ N)
          have h0 : (χ x) ^ m • (vbar : L ⧸ N) = 0 := by
            rw [← hpow_v m, ← hy, htoEnd m y, hm, LinearMap.zero_apply, map_zero]
          exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hvbar_val0)
        have hvbar_zero : ∀ x : L, ⁅x, (vbar : L ⧸ N)⁆ = 0 := fun x ↦ by
          have hχx : χ x = 0 := by rw [hχ0]; rfl
          rw [hvbar_lie x, hχx, zero_smul]
        let N' : LieIdeal K L :=
          { (Submodule.span K {(vbar : L ⧸ N)}).comap N.mkQ.toLinearMap with
            lie_mem := fun {x y} hy ↦ by
              obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
              have hxy : N.mkQ ⁅x, y⁆ = 0 := by
                change ⁅x, N.mkQ.toLinearMap y⁆ = 0; rw [← hc, lie_smul, hvbar_zero x, smul_zero]
              change N.mkQ ⁅x, y⁆ ∈ Submodule.span K {(vbar : L ⧸ N)}
              rw [hxy]; exact Submodule.zero_mem _ }
        have hN_le : N ≤ N' := fun y hy ↦ by
          have h0 : N.mkQ y = 0 := by rwa [LieIdeal.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change N.mkQ y ∈ Submodule.span K {(vbar : L ⧸ N)}
          rw [h0]; exact Submodule.zero_mem _
        have hN_lt : N.toSubmodule < N'.toSubmodule := by
          refine lt_of_le_of_ne hN_le fun heq ↦ ?_
          obtain ⟨v, hv⟩ := N.surjective_mkQ (vbar : L ⧸ N)
          have hvN : v ∈ N := by
            change v ∈ N.toSubmodule; rw [heq]
            change N.mkQ v ∈ Submodule.span K {(vbar : L ⧸ N)}
            rw [hv]; exact Submodule.subset_span (Set.mem_singleton _)
          have hv0 : N.mkQ v = 0 := by rwa [LieIdeal.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hvbar_val0 (hv ▸ hv0)
        have hfin_lt : Module.finrank K N.toSubmodule < Module.finrank K N'.toSubmodule :=
          Submodule.finrank_lt_finrank_of_lt hN_lt
        have hfin_le : Module.finrank K N'.toSubmodule ≤ Module.finrank K L :=
          Submodule.finrank_le N'.toSubmodule
        obtain ⟨k, hk⟩ := ih _ (by omega) N' rfl
        refine ⟨k + 1, ?_⟩
        rw [LieModule.lowerCentralSeries_succ]
        refine (LieSubmodule.mono_lie le_rfl hk).trans ?_
        rw [LieSubmodule.lie_le_iff]
        intro x _ y hy
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
        have hxy0 : N.mkQ ⁅x, y⁆ = 0 := by
          change ⁅x, N.mkQ.toLinearMap y⁆ = 0; rw [← hc, lie_smul, hvbar_zero x, smul_zero]
        rwa [LieIdeal.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hxy0
  obtain ⟨k, hk⟩ := hstep _ ⊥ rfl
  exact (LieModule.isNilpotent_iff (R := K) (L := L) (M := L)).mpr ⟨k, le_bot_iff.mp hk⟩

/-- Every finite-dimensional solvable Lie algebra over a field of characteristic zero admitting
an invertible left Leibniz derivation of some order $n \ge 2$ is nilpotent. -/
theorem isNilpotent_of_isSolvable_of_exists_isUnit_leftLeibnizDer
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSolvable L]
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (CommutatorRing L), IsUnit D) :
    LieRing.IsNilpotent L := by
  let Kbar := AlgebraicClosure K
  let : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  have : LieAlgebra.IsSolvable ↥(⊤ : LieIdeal K L) :=
    (LieAlgebra.solvable_iff_equiv_solvable (LieIdeal.topEquiv (R := K) (L := L))).mpr ‹_›
  have hbc_solv : LieAlgebra.IsSolvable ↥((⊤ : LieIdeal K L).baseChange Kbar) :=
    LieIdeal.isSolvable_baseChange Kbar (⊤ : LieIdeal K L)
  have : LieAlgebra.IsSolvable (Kbar ⊗[K] L) := by
    have htop : LieAlgebra.IsSolvable ↥(⊤ : LieIdeal Kbar (Kbar ⊗[K] L)) := by
      rwa [LieSubmodule.baseChange_top] at hbc_solv
    exact (LieAlgebra.solvable_iff_equiv_solvable
      (LieIdeal.topEquiv (R := Kbar) (L := Kbar ⊗[K] L))).mp htop
  exact isNilpotent_of_baseChange_field
    (isNilpotent_of_isSolvable_of_exists_isUnit_leftLeibnizDer_algClosed
      (exists_isUnit_leftLeibnizDer_baseChange (S := Kbar) h))

/-- Every finite-dimensional Lie algebra over a field of characteristic zero admitting an
invertible left Leibniz derivation of some order $n \ge 2$ is nilpotent. -/
theorem isNilpotent_of_exists_isUnit_leftLeibnizDer
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K (CommutatorRing L), IsUnit D) :
    LieRing.IsNilpotent L := by
  have : LieAlgebra.IsSolvable L := isSolvable_of_exists_isUnit_leftLeibnizDer h
  exact isNilpotent_of_isSolvable_of_exists_isUnit_leftLeibnizDer h

/-- **Moens' theorem (2013).** Every finite-dimensional Lie algebra over a field of characteristic
zero admitting an invertible Leibniz derivation of some order $n \ge 2$ is nilpotent. -/
theorem isNilpotent_of_exists_isUnit_leibnizDer
    {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ D ∈ NonAssocRing.leibnizDerSet K (CommutatorRing L), IsUnit D) :
    LieRing.IsNilpotent L :=
  isNilpotent_of_exists_isUnit_leftLeibnizDer (exists_isUnit_leftLeibnizDer_of_leibnizDer h)

end Nilpotency

end PaperLib.LieAlgebra

end
