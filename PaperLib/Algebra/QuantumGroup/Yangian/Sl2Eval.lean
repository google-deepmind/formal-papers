/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Basic
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Evaluation Representations $W_m(a)$ and $\mathfrak{sl}_2$-Triple for $Y(\mathfrak{sl}_2)$

This module constructs the canonical finite-dimensional evaluation representations $W_m(a)$
(`Yangian.Sl2EvalModule m a`, Chari–Pressley Proposition 3.5) for `YangianSl2`, establishes the
explicit generator actions on the standard basis (and the specialized $m = 1$ actions on $W_1(a)$),
and verifies that `(sl2H 0, sl2E 0, sl2F 0)` forms a canonical `IsSl2Triple` inside `YangianSl2`
(`Yangian.isSl2Triple_sl2`).

## Main declarations

* `Yangian.Sl2EvalModule`, `Yangian.Sl2EvalModule.basis`, `Yangian.Sl2EvalModule.stdBasis`,
  `Yangian.Sl2EvalModule.evalAlgHom`: the $(m+1)$-dimensional evaluation representation $W_m(a)$.
* `Yangian.Sl2EvalModule.sl2E_smul_basis`, `Yangian.Sl2EvalModule.sl2F_smul_basis`,
  `Yangian.Sl2EvalModule.sl2H_smul_basis`: Chari–Pressley basis formulas for $W_m(a)$.
* `Yangian.Sl2EvalModule.sl2E_one_basis_zero`, `Yangian.Sl2EvalModule.sl2E_one_basis_one`,
  `Yangian.Sl2EvalModule.sl2F_one_basis_zero`, `Yangian.Sl2EvalModule.sl2F_one_basis_one`,
  `Yangian.Sl2EvalModule.sl2H_one_basis_zero`, `Yangian.Sl2EvalModule.sl2H_one_basis_one`:
  specialized $m = 1$ actions on $W_1(a)$.
* `Yangian.isSl2Triple_sl2`: `IsSl2Triple (sl2H 0) (sl2E 0) (sl2F 0)` inside `YangianSl2`.

## References

* Yikun Zhou, Yilan Tan, Limeng Xia, *Simple weight modules for Yangian
  $\operatorname{Y}(\mathfrak{sl}_{2})$*, arXiv:2207.04432 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace Yangian

section EvalModule

/-- The finite-dimensional evaluation representation $W_m(a)$ of $Y(\mathfrak{sl}_2)$
($m \in \mathbb{N}$, $a \in \mathbb{C}$) with basis $\{w_0, \dots, w_m\}$. -/
@[ext]
structure Sl2EvalModule (m : ℕ) (a : ℂ) : Type where
  /-- Coordinate vector in `Fin (m + 1) →₀ ℂ`. -/
  toFinsupp : Fin (m + 1) →₀ ℂ

namespace Sl2EvalModule

variable {m : ℕ} {a : ℂ}

noncomputable instance : AddCommGroup (Sl2EvalModule m a) where
  add u v := ⟨u.toFinsupp + v.toFinsupp⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toFinsupp⟩
  sub u v := ⟨u.toFinsupp - v.toFinsupp⟩
  add_assoc u v w := congrArg mk (add_assoc u.toFinsupp v.toFinsupp w.toFinsupp)
  zero_add u := congrArg mk (zero_add u.toFinsupp)
  add_zero u := congrArg mk (add_zero u.toFinsupp)
  nsmul n u := ⟨n • u.toFinsupp⟩
  zsmul n u := ⟨n • u.toFinsupp⟩
  neg_add_cancel u := congrArg mk (neg_add_cancel u.toFinsupp)
  add_comm u v := congrArg mk (add_comm u.toFinsupp v.toFinsupp)
  sub_eq_add_neg u v := congrArg mk (sub_eq_add_neg u.toFinsupp v.toFinsupp)
  nsmul_zero u := congrArg mk (zero_nsmul u.toFinsupp)
  nsmul_succ n u := congrArg mk (succ_nsmul u.toFinsupp n)
  zsmul_zero' u := congrArg mk (zero_zsmul u.toFinsupp)
  zsmul_succ' n u := congrArg mk (SubNegMonoid.zsmul_succ' n u.toFinsupp)
  zsmul_neg' n u := congrArg mk (SubNegMonoid.zsmul_neg' n u.toFinsupp)

noncomputable instance : Module ℂ (Sl2EvalModule m a) where
  smul c u := ⟨c • u.toFinsupp⟩
  one_smul u := congrArg mk (one_smul ℂ u.toFinsupp)
  mul_smul c d u := congrArg mk (mul_smul c d u.toFinsupp)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c u v := congrArg mk (smul_add c u.toFinsupp v.toFinsupp)
  add_smul c d u := congrArg mk (add_smul c d u.toFinsupp)
  zero_smul u := congrArg mk (zero_smul ℂ u.toFinsupp)

variable (m a) in
/-- The standard basis vector $w_s$ ($s \in \mathrm{Fin}(m+1)$) of $W_m(a)$. -/
noncomputable def basis (s : Fin (m + 1)) : Sl2EvalModule m a :=
  ⟨Finsupp.single s 1⟩

/-- Linear equivalence identifying `Sl2EvalModule m a` with `Fin (m + 1) →₀ ℂ`. -/
def equivFinsupp : Sl2EvalModule m a ≃ₗ[ℂ] (Fin (m + 1) →₀ ℂ) where
  toFun := toFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard `Module.Basis` of `Sl2EvalModule m a` indexed by `Fin (m + 1)`. -/
noncomputable def stdBasis : Module.Basis (Fin (m + 1)) ℂ (Sl2EvalModule m a) :=
  Module.Basis.ofEquivFun
    (equivFinsupp.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin (m + 1))))

@[simp]
theorem stdBasis_apply (s : Fin (m + 1)) : stdBasis (m := m) (a := a) s = basis m a s := by
  ext j
  simp [stdBasis, basis, Module.Basis.ofEquivFun, equivFinsupp, Finsupp.single_apply]

noncomputable instance : Module.Finite ℂ (Sl2EvalModule m a) :=
  Module.Finite.of_basis stdBasis

theorem basis_ne_zero (s : Fin (m + 1)) : basis m a s ≠ 0 := by
  intro h0
  have h1 := congr_arg (fun u ↦ u.toFinsupp s) h0
  change Finsupp.single s (1 : ℂ) s = (0 : Fin (m + 1) →₀ ℂ) s at h1
  simp at h1

instance : Nontrivial (Sl2EvalModule m a) :=
  ⟨⟨basis m a 0, 0, basis_ne_zero 0⟩⟩

private noncomputable def xpOnBasis (k : ℕ) (s : Fin (m + 1)) : Sl2EvalModule m a :=
  if hs : s.val + 1 < m + 1 then
    (((s.val : ℂ) + a) ^ k * ((s.val : ℂ) + 1)) • basis m a ⟨s.val + 1, hs⟩
  else 0

private noncomputable def xmOnBasis (k : ℕ) (s : Fin (m + 1)) : Sl2EvalModule m a :=
  if hs : 0 < s.val then
    (((s.val : ℂ) + a - 1) ^ k * ((m : ℂ) - (s.val : ℂ) + 1)) • basis m a ⟨s.val - 1, by omega⟩
  else 0

private def hCoeff (m : ℕ) (a : ℂ) (k : ℕ) (s : Fin (m + 1)) : ℂ :=
  ((s.val : ℂ) + a - 1) ^ k * (s.val : ℂ) * ((m : ℂ) - (s.val : ℂ) + 1) -
    ((s.val : ℂ) + a) ^ k * ((s.val : ℂ) + 1) * ((m : ℂ) - (s.val : ℂ))

private noncomputable def hOnBasis (k : ℕ) (s : Fin (m + 1)) : Sl2EvalModule m a :=
  hCoeff m a k s • basis m a s

private noncomputable def xpEnd (k : ℕ) : Module.End ℂ (Sl2EvalModule m a) :=
  stdBasis.constr ℂ (xpOnBasis k)

private noncomputable def xmEnd (k : ℕ) : Module.End ℂ (Sl2EvalModule m a) :=
  stdBasis.constr ℂ (xmOnBasis k)

private noncomputable def hEnd (k : ℕ) : Module.End ℂ (Sl2EvalModule m a) :=
  stdBasis.constr ℂ (hOnBasis k)

private lemma xpEnd_basis (k : ℕ) (s : Fin (m + 1)) : xpEnd k (basis m a s) = xpOnBasis k s := by
  rw [← stdBasis_apply, xpEnd, Module.Basis.constr_basis]

private lemma xmEnd_basis (k : ℕ) (s : Fin (m + 1)) : xmEnd k (basis m a s) = xmOnBasis k s := by
  rw [← stdBasis_apply, xmEnd, Module.Basis.constr_basis]

private lemma hEnd_basis (k : ℕ) (s : Fin (m + 1)) : hEnd k (basis m a s) = hOnBasis k s := by
  rw [← stdBasis_apply, hEnd, Module.Basis.constr_basis]

private lemma basis_ext {f g : Module.End ℂ (Sl2EvalModule m a)}
    (h : ∀ s, f (basis m a s) = g (basis m a s)) : f = g := by
  apply stdBasis.ext
  intro s
  rw [stdBasis_apply]
  exact h s

private lemma hCoeff_zero (s : Fin (m + 1)) : hCoeff m a 0 s = 2 * (s.val : ℂ) - (m : ℂ) := by
  simp only [hCoeff, pow_zero, one_mul]
  ring

private lemma hCoeff_succ_sub (k : ℕ) (s : Fin (m + 1)) :
    hCoeff m a (k + 1) s - ((s.val : ℂ) + a) * hCoeff m a k s =
      -((s.val : ℂ) + a - 1) ^ k * (s.val : ℂ) * ((m : ℂ) - (s.val : ℂ) + 1) := by
  simp only [hCoeff, pow_succ']
  ring

private lemma hCoeff_succ_sub_prev (k : ℕ) (s : Fin (m + 1)) :
    hCoeff m a (k + 1) s - ((s.val : ℂ) + a - 1) * hCoeff m a k s =
      -((s.val : ℂ) + a) ^ k * ((s.val : ℂ) + 1) * ((m : ℂ) - (s.val : ℂ)) := by
  simp only [hCoeff, pow_succ']
  ring

/-- The `ℂ`-algebra homomorphism `YangianSl2 →ₐ[ℂ] Module.End ℂ (Sl2EvalModule m a)`
defining the evaluation representation $W_m(a)$. -/
noncomputable def evalAlgHom : YangianSl2 →ₐ[ℂ] Module.End ℂ (Sl2EvalModule m a) :=
  liftSl2 xpEnd xmEnd hEnd
    (fun k l ↦ basis_ext fun s ↦ by
      simp [mul_apply_eq_comp, hEnd_basis, hOnBasis, smul_smul, mul_comm])
    (fun k ↦ basis_ext fun s ↦ by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        hEnd_basis, xpEnd_basis, hOnBasis, xpOnBasis]
      split_ifs with hs
      · simp only [map_smul, hEnd_basis, xpEnd_basis, hOnBasis, xpOnBasis, hs, ↓reduceDIte,
          smul_smul, hCoeff_zero, Nat.cast_add, Nat.cast_one]
        rw [← sub_smul]
        congr 1
        ring
      · simp only [map_smul, xpEnd_basis, xpOnBasis, hs, ↓reduceDIte, map_zero, sub_self,
          smul_zero])
    (fun k ↦ basis_ext fun s ↦ by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        hEnd_basis, xmEnd_basis, hOnBasis, xmOnBasis]
      split_ifs with hs
      · have hs1 : ((s.val - 1 : ℕ) : ℂ) = (s.val : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        simp only [map_smul, hEnd_basis, xmEnd_basis, hOnBasis, xmOnBasis, hs, ↓reduceDIte,
          smul_smul, hCoeff_zero, hs1]
        rw [← sub_smul]
        congr 1
        ring
      · simp only [map_smul, xmEnd_basis, xmOnBasis, hs, ↓reduceDIte, map_zero, sub_self,
          smul_zero])
    (fun r s ↦ basis_ext fun j ↦ by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
        hEnd_basis, xpEnd_basis, hOnBasis, xpOnBasis]
      split_ifs with hs
      · have hc : ((j.val + 1 : ℕ) : ℂ) = (j.val : ℂ) + 1 := by simp
        simp only [map_smul, hEnd_basis, xpEnd_basis, hOnBasis, xpOnBasis, hs, ↓reduceDIte,
          smul_smul]
        rw [← sub_smul, ← sub_smul, ← sub_smul, ← add_smul]
        congr 1
        have hs1 := hCoeff_succ_sub (m := m) (a := a) r ⟨j.val + 1, hs⟩
        have hs0 := hCoeff_succ_sub (m := m) (a := a) r j
        dsimp only at hs1
        rw [hc] at hs1
        have hlin : (hCoeff m a (r + 1) ⟨j.val + 1, hs⟩ - ((j.val : ℂ) + a) *
              hCoeff m a r ⟨j.val + 1, hs⟩) -
            (hCoeff m a (r + 1) j - ((j.val : ℂ) + a) * hCoeff m a r j) =
            (hCoeff m a r ⟨j.val + 1, hs⟩ + hCoeff m a r j) := by
          have h1' : hCoeff m a (r + 1) ⟨j.val + 1, hs⟩ - ((j.val : ℂ) + a) *
              hCoeff m a r ⟨j.val + 1, hs⟩ =
              hCoeff m a r ⟨j.val + 1, hs⟩ -
                ((j.val : ℂ) + 1 + a - 1) ^ r * ((j.val : ℂ) + 1) *
                  ((m : ℂ) - ((j.val : ℂ) + 1) + 1) := by
            linear_combination hs1
          rw [h1', hs0]
          simp only [hCoeff, hc]
          ring
        calc ((j.val : ℂ) + a) ^ s * ((j.val : ℂ) + 1) * hCoeff m a (r + 1) ⟨j.val + 1, hs⟩ -
              hCoeff m a (r + 1) j * (((j.val : ℂ) + a) ^ s * ((j.val : ℂ) + 1)) -
            (((j.val : ℂ) + a) ^ (s + 1) * ((j.val : ℂ) + 1) * hCoeff m a r ⟨j.val + 1, hs⟩ -
              hCoeff m a r j * (((j.val : ℂ) + a) ^ (s + 1) * ((j.val : ℂ) + 1)))
          _ = ((j.val : ℂ) + a) ^ s * ((j.val : ℂ) + 1) *
                ((hCoeff m a (r + 1) ⟨j.val + 1, hs⟩ - ((j.val : ℂ) + a) *
                  hCoeff m a r ⟨j.val + 1, hs⟩) -
                (hCoeff m a (r + 1) j - ((j.val : ℂ) + a) * hCoeff m a r j)) := by
              rw [pow_succ']; ring
          _ = ((j.val : ℂ) + a) ^ s * ((j.val : ℂ) + 1) *
                (hCoeff m a r ⟨j.val + 1, hs⟩ + hCoeff m a r j) := by rw [hlin]
          _ = ((j.val : ℂ) + a) ^ s * ((j.val : ℂ) + 1) * hCoeff m a r ⟨j.val + 1, hs⟩ +
                hCoeff m a r j * (((j.val : ℂ) + a) ^ s * ((j.val : ℂ) + 1)) := by ring
      · simp [xpEnd_basis, xpOnBasis, hs])
    (fun r s ↦ basis_ext fun j ↦ by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
        LinearMap.neg_apply, hEnd_basis, xmEnd_basis, hOnBasis, xmOnBasis]
      split_ifs with hs
      · have hc : ((j.val - 1 : ℕ) : ℂ) = (j.val : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        simp only [map_smul, hEnd_basis, xmEnd_basis, hOnBasis, xmOnBasis, hs, ↓reduceDIte,
          smul_smul]
        rw [← sub_smul, ← sub_smul, ← sub_smul, ← add_smul, ← neg_smul]
        congr 1
        have hs1 := hCoeff_succ_sub_prev (m := m) (a := a) r ⟨j.val - 1, by omega⟩
        have hs0 := hCoeff_succ_sub_prev (m := m) (a := a) r j
        dsimp only at hs1
        rw [hc] at hs1
        have hlin : hCoeff m a (r + 1) ⟨j.val - 1, by omega⟩ - ((j.val : ℂ) + a - 1) *
              hCoeff m a r ⟨j.val - 1, by omega⟩ -
            (hCoeff m a (r + 1) j - ((j.val : ℂ) + a - 1) * hCoeff m a r j) =
            -(hCoeff m a r ⟨j.val - 1, by omega⟩ + hCoeff m a r j) := by
          have h1' : hCoeff m a (r + 1) ⟨j.val - 1, by omega⟩ - ((j.val : ℂ) + a - 1) *
              hCoeff m a r ⟨j.val - 1, by omega⟩ =
              -hCoeff m a r ⟨j.val - 1, by omega⟩ -
                ((j.val : ℂ) - 1 + a) ^ r * ((j.val : ℂ) - 1 + 1) *
                  ((m : ℂ) - ((j.val : ℂ) - 1)) := by
            linear_combination hs1
          rw [h1', hs0]
          simp only [hCoeff, hc]
          ring
        calc ((j.val : ℂ) + a - 1) ^ s * ((m : ℂ) - (j.val : ℂ) + 1) *
                hCoeff m a (r + 1) ⟨j.val - 1, by omega⟩ -
              hCoeff m a (r + 1) j * (((j.val : ℂ) + a - 1) ^ s * ((m : ℂ) - (j.val : ℂ) + 1)) -
            (((j.val : ℂ) + a - 1) ^ (s + 1) * ((m : ℂ) - (j.val : ℂ) + 1) *
                hCoeff m a r ⟨j.val - 1, by omega⟩ -
              hCoeff m a r j * (((j.val : ℂ) + a - 1) ^ (s + 1) * ((m : ℂ) - (j.val : ℂ) + 1)))
          _ = ((j.val : ℂ) + a - 1) ^ s * ((m : ℂ) - (j.val : ℂ) + 1) *
                (hCoeff m a (r + 1) ⟨j.val - 1, by omega⟩ - ((j.val : ℂ) + a - 1) *
                  hCoeff m a r ⟨j.val - 1, by omega⟩ -
                (hCoeff m a (r + 1) j - ((j.val : ℂ) + a - 1) * hCoeff m a r j)) := by
              rw [pow_succ']; ring
          _ = ((j.val : ℂ) + a - 1) ^ s * ((m : ℂ) - (j.val : ℂ) + 1) *
                (-(hCoeff m a r ⟨j.val - 1, by omega⟩ + hCoeff m a r j)) := by rw [hlin]
          _ = -(((j.val : ℂ) + a - 1) ^ s * ((m : ℂ) - (j.val : ℂ) + 1) *
                  hCoeff m a r ⟨j.val - 1, by omega⟩ +
                hCoeff m a r j * (((j.val : ℂ) + a - 1) ^ s * ((m : ℂ) - (j.val : ℂ) + 1))) := by
              ring
      · simp [xmEnd_basis, xmOnBasis, hs])
    (fun k l ↦ basis_ext fun s ↦ by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, xpEnd_basis, xmEnd_basis,
        hEnd_basis, xpOnBasis, xmOnBasis, hOnBasis]
      by_cases hs0 : 0 < s.val <;> by_cases hsm : s.val + 1 < m + 1
      · have h1 : s.val - 1 + 1 < m + 1 := by omega
        have h2 : 0 < s.val + 1 := by omega
        have hb1 : (⟨s.val - 1 + 1, h1⟩ : Fin (m + 1)) = s := Fin.ext (by dsimp; omega)
        have hb2 : (⟨s.val + 1 - 1, by omega⟩ : Fin (m + 1)) = s := Fin.ext (by dsimp)
        have hc1 : ((s.val - 1 : ℕ) : ℂ) = (s.val : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hc2 : ((s.val + 1 : ℕ) : ℂ) = (s.val : ℂ) + 1 := by simp
        simp only [hs0, hsm, h1, h2, ↓reduceDIte, xpEnd_basis, xmEnd_basis, xpOnBasis, xmOnBasis,
          map_smul, smul_smul, hc1, hc2, hb1, hb2]
        rw [← sub_smul]
        congr 1
        simp only [hCoeff, pow_add]
        ring
      · have hm_eq : s.val = m := by omega
        have h1 : s.val - 1 + 1 < m + 1 := by omega
        have hb1 : (⟨s.val - 1 + 1, h1⟩ : Fin (m + 1)) = s := Fin.ext (by dsimp; omega)
        have hc1 : ((s.val - 1 : ℕ) : ℂ) = (s.val : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        simp only [hs0, hsm, h1, ↓reduceDIte, xpEnd_basis, xpOnBasis,
          map_smul, map_zero, sub_zero, smul_smul, hc1, hb1]
        congr 1
        simp only [hCoeff, hm_eq, pow_add]
        ring
      · have hs_eq : s.val = 0 := by omega
        have h2 : 0 < s.val + 1 := by omega
        have hb2 : (⟨s.val + 1 - 1, by omega⟩ : Fin (m + 1)) = s := Fin.ext (by dsimp)
        have hc2 : ((s.val + 1 : ℕ) : ℂ) = (s.val : ℂ) + 1 := by simp
        simp only [hs0, hsm, h2, ↓reduceDIte, xmEnd_basis, xmOnBasis,
          map_smul, map_zero, zero_sub, smul_smul, hc2, hb2, ← neg_smul]
        congr 1
        simp only [hCoeff, hs_eq, pow_add]
        ring
      · have hm0 : m = 0 := by omega
        have hs0' : s.val = 0 := by omega
        simp [hCoeff, hm0, hs0'])
    (fun k l ↦ basis_ext fun s ↦ by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
        xpEnd_basis, xpOnBasis]
      by_cases hs1 : s.val + 1 < m + 1
      · by_cases hs2 : s.val + 1 + 1 < m + 1
        · have hc : ((s.val + 1 : ℕ) : ℂ) = (s.val : ℂ) + 1 := by simp
          simp only [hs1, hs2, ↓reduceDIte, map_smul, xpEnd_basis, xpOnBasis, smul_smul, hc]
          rw [← sub_smul, ← sub_smul, ← sub_smul, ← add_smul]
          congr 1
          rw [pow_succ', pow_succ', pow_succ', pow_succ']
          ring
        · simp [xpEnd_basis, xpOnBasis, hs1, hs2]
      · simp [hs1])
    (fun k l ↦ basis_ext fun s ↦ by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
        LinearMap.neg_apply, xmEnd_basis, xmOnBasis]
      by_cases hs1 : 0 < s.val
      · by_cases hs2 : 0 < s.val - 1
        · have hc : ((s.val - 1 : ℕ) : ℂ) = (s.val : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          simp only [hs1, hs2, ↓reduceDIte, map_smul, xmEnd_basis, xmOnBasis, smul_smul, hc]
          rw [← sub_smul, ← sub_smul, ← sub_smul, ← add_smul, ← neg_smul]
          congr 1
          rw [pow_succ', pow_succ', pow_succ', pow_succ']
          ring
        · simp [xmEnd_basis, xmOnBasis, hs1, hs2]
      · simp [hs1])

noncomputable instance : Module YangianSl2 (Sl2EvalModule m a) :=
  Module.compHom (Sl2EvalModule m a) (evalAlgHom (m := m) (a := a)).toRingHom

instance : IsScalarTower ℂ YangianSl2 (Sl2EvalModule m a) where
  smul_assoc c y u := by
    change (evalAlgHom (m := m) (a := a) (c • y)) u =
      c • (evalAlgHom (m := m) (a := a) y) u
    rw [map_smul, LinearMap.smul_apply]

theorem sl2E_smul_basis (k : ℕ) (s : Fin (m + 1)) :
    sl2E k • basis m a s =
      if hs : s.val + 1 < m + 1 then
        (((s.val : ℂ) + a) ^ k * ((s.val : ℂ) + 1)) • basis m a ⟨s.val + 1, hs⟩
      else 0 := by
  change (evalAlgHom (m := m) (a := a) (sl2E k)) (basis m a s) = _
  simp [evalAlgHom, xpEnd_basis, xpOnBasis]

theorem sl2F_smul_basis (k : ℕ) (s : Fin (m + 1)) :
    sl2F k • basis m a s =
      if hs : 0 < s.val then
        (((s.val : ℂ) + a - 1) ^ k * ((m : ℂ) - (s.val : ℂ) + 1)) • basis m a ⟨s.val - 1, by omega⟩
      else 0 := by
  change (evalAlgHom (m := m) (a := a) (sl2F k)) (basis m a s) = _
  simp [evalAlgHom, xmEnd_basis, xmOnBasis]

theorem sl2H_smul_basis (k : ℕ) (s : Fin (m + 1)) :
    sl2H k • basis m a s =
      (((s.val : ℂ) + a - 1) ^ k * (s.val : ℂ) * ((m : ℂ) - (s.val : ℂ) + 1) -
        ((s.val : ℂ) + a) ^ k * ((s.val : ℂ) + 1) * ((m : ℂ) - (s.val : ℂ))) • basis m a s := by
  change (evalAlgHom (m := m) (a := a) (sl2H k)) (basis m a s) = _
  simp [evalAlgHom, hEnd_basis, hOnBasis, hCoeff]

@[simp]
theorem sl2E_one_basis_zero (k : ℕ) :
    sl2E k • basis 1 a 0 = (a ^ k) • basis 1 a 1 := by
  rw [sl2E_smul_basis]
  simp

@[simp]
theorem sl2E_one_basis_one (k : ℕ) :
    sl2E k • basis 1 a 1 = 0 := by
  rw [sl2E_smul_basis]
  simp

@[simp]
theorem sl2F_one_basis_zero (k : ℕ) :
    sl2F k • basis 1 a 0 = 0 := by
  rw [sl2F_smul_basis]
  simp

@[simp]
theorem sl2F_one_basis_one (k : ℕ) :
    sl2F k • basis 1 a 1 = (a ^ k) • basis 1 a 0 := by
  rw [sl2F_smul_basis]
  simp

@[simp]
theorem sl2H_one_basis_zero (k : ℕ) :
    sl2H k • basis 1 a 0 = (-a ^ k) • basis 1 a 0 := by
  rw [sl2H_smul_basis]
  simp

@[simp]
theorem sl2H_one_basis_one (k : ℕ) :
    sl2H k • basis 1 a 1 = (a ^ k) • basis 1 a 1 := by
  rw [sl2H_smul_basis]
  simp

end Sl2EvalModule

end EvalModule

section Sl2Triple

attribute [local instance] LieRing.ofAssociativeRing

private lemma sl2H_zero_ne_zero : sl2H 0 ≠ 0 := by
  intro hh
  have h1 : sl2H 0 • Sl2EvalModule.basis 1 (0 : ℂ) 1 = 0 := by rw [hh, zero_smul]
  rw [Sl2EvalModule.sl2H_one_basis_one, pow_zero, one_smul] at h1
  exact Sl2EvalModule.basis_ne_zero (m := 1) (a := 0) 1 h1

/-- The canonical $\mathfrak{sl}_2$-triple `(sl2H 0, sl2E 0, sl2F 0)` inside `YangianSl2`. -/
theorem isSl2Triple_sl2 : IsSl2Triple (sl2H 0) (sl2E 0) (sl2F 0) where
  h_ne_zero := sl2H_zero_ne_zero
  lie_e_f := sl2E_comm_sl2F 0 0
  lie_h_e_nsmul := by
    change sl2H 0 * sl2E 0 - sl2E 0 * sl2H 0 = 2 • sl2E 0
    rw [sl2H_zero_comm_sl2E, two_smul, two_nsmul]
  lie_h_f_nsmul := by
    change sl2H 0 * sl2F 0 - sl2F 0 * sl2H 0 = -(2 • sl2F 0)
    rw [sl2H_zero_comm_sl2F, neg_smul, two_smul, two_nsmul]

end Sl2Triple

end Yangian
