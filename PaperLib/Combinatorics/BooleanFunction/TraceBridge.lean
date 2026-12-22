module

public import PaperLib.Combinatorics.BooleanFunction.MaioranaMcFarland
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Trace.Basic

import TauCeti.FieldTheory.Trace

/-!
# Finite-Field Trace Bridge for Maiorana–McFarland Bent Functions

This module connects the finite-field trace representation of Maiorana–McFarland Boolean functions
$f(x, y) = \mathrm{Tr}_{F/\mathbb{F}_2}(x \pi(y)) + h(y)$ on a finite field $F$ of characteristic
$2$ to the canonical vector-space Maiorana–McFarland theory in
`PaperLib.Combinatorics.BooleanFunction.MaioranaMcFarland`:

1. **Character orthogonality**: `BooleanFunction.sum_zmod2SignInt_trace_mul` via trace
   nondegeneracy (`TauCeti.Algebra.exists_trace_mul_ne_zero`).
2. **Trace–dot-product duality**: using Mathlib's trace-dual basis `Module.Basis.traceDual`,
   $\mathrm{Tr}_{F/\mathbb{F}_2}(xy) = B.\mathrm{equivFun}(x) \cdot
   B.\mathrm{traceDual}.\mathrm{equivFun}(y)$ (`BooleanFunction.trace_mul_eq_dotProduct`).
3. **Finite-field Maiorana–McFarland form, bentness, and bent dual**:
   `BooleanFunction.maioranaMcFarlandField`, `BooleanFunction.fieldPermToVecPerm`,
   `BooleanFunction.maioranaMcFarlandField_eq_equalMMForm`,
   `BooleanFunction.maioranaMcFarlandField_mem_mmClass`,
   `BooleanFunction.isBentZMod2_maioranaMcFarlandField`, and
   `BooleanFunction.bentDualZMod2_maioranaMcFarlandField`.
4. **Existence and sharpness witnesses**:
   `BooleanFunction.exists_maioranaMcFarlandField_isBentZMod2`
   and `BooleanFunction.exists_not_isBentZMod2_maioranaMcFarlandField`.

## Main declarations

- `BooleanFunction.sum_zmod2SignInt_trace_mul`
- `BooleanFunction.trace_mul_eq_dotProduct`
- `BooleanFunction.maioranaMcFarlandField`, `BooleanFunction.fieldPermToVecPerm`
- `BooleanFunction.maioranaMcFarlandField_eq_equalMMForm`
- `BooleanFunction.maioranaMcFarlandField_mem_mmClass`
- `BooleanFunction.isBentZMod2_maioranaMcFarlandField`
- `BooleanFunction.bentDualZMod2_maioranaMcFarlandField`
- `BooleanFunction.exists_maioranaMcFarlandField_isBentZMod2`
- `BooleanFunction.exists_not_isBentZMod2_maioranaMcFarlandField`

## References

* Alexandr Polujan, Enes Pasalic, Sadmir Kudin, Fengrong Zhang, *Bent functions satisfying the
  dual bent condition and permutations with the $(\mathcal{A}_m)$ property*, arXiv:2310.10162
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

open Finset

/-! ### 1. Trace Character Orthogonality -/

section TraceOrthogonality

/-- Finite-field trace character orthogonality: for a finite field `F` of characteristic `2`,
summing `zmod2SignInt (Algebra.trace (ZMod 2) F (u * x))` over `x : F` yields `|F|` if `u = 0`
and `0` otherwise. -/
theorem sum_zmod2SignInt_trace_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (u : F) :
    (∑ x : F, zmod2SignInt (Algebra.trace (ZMod 2) F (u * x))) =
      if u = 0 then (Fintype.card F : ℤ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [Finset.sum_const]
  · simp only [hu, ↓reduceIte]
    obtain ⟨e, he⟩ := TauCeti.Algebra.exists_trace_mul_ne_zero (F := ZMod 2) hu
    have he1 : Algebra.trace (ZMod 2) F (u * e) = 1 := by
      generalize Algebra.trace (ZMod 2) F (u * e) = z at he ⊢
      fin_cases z
      · exact absurd rfl he
      · rfl
    have hshift :
        (∑ x : F, zmod2SignInt (Algebra.trace (ZMod 2) F (u * x))) =
          ∑ x : F, zmod2SignInt (Algebra.trace (ZMod 2) F (u * (x + e))) :=
      (Equiv.sum_comp (Equiv.addRight e)
        (fun x ↦ zmod2SignInt (Algebra.trace (ZMod 2) F (u * x)))).symm
    have hneg :
        (∑ x : F, zmod2SignInt (Algebra.trace (ZMod 2) F (u * (x + e)))) =
          -(∑ x : F, zmod2SignInt (Algebra.trace (ZMod 2) F (u * x))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_add, map_add, he1, zmod2SignInt_add, zmod2SignInt_one, mul_neg_one]
    linarith

end TraceOrthogonality

/-! ### 2. Trace-Dual Coordinate Bridge and Finite-Field Maiorana–McFarland Form -/

section TraceBridge

/-- Trace–dot-product duality: $\mathrm{Tr}_{F/\mathbb{F}_2}(x y) = B.\mathrm{equivFun}(x) \cdot
B.\mathrm{traceDual}.\mathrm{equivFun}(y)$. -/
theorem trace_mul_eq_dotProduct {m : ℕ} {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F) (x y : F) :
    Algebra.trace (ZMod 2) F (x * y) =
      dotProduct (B.equivFun x) (B.traceDual.equivFun y) := by
  have hx : x = ∑ i : Fin m, B.equivFun x i • B i := (B.sum_equivFun x).symm
  conv_lhs => rw [hx, Finset.sum_mul, map_sum]
  simp only [dotProduct, Module.Basis.equivFun_apply, Module.Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mul_comm y]

/-- Finite-field Maiorana–McFarland function $f(x, y) = \mathrm{Tr}_{F/\mathbb{F}_2}(x \pi(y)) +
h(y)$ on $F \times F$, transported to $\mathbb{F}_2^{2m}$ via the basis $B$ and
`BooleanFunction.equalBlockEquiv`. -/
noncomputable def maioranaMcFarlandField {m : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : F → F) (h : F → ZMod 2) (z : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  Algebra.trace (ZMod 2) F
      (B.equivFun.symm ((equalBlockEquiv m).symm z).1 *
        π (B.equivFun.symm ((equalBlockEquiv m).symm z).2)) +
    h (B.equivFun.symm ((equalBlockEquiv m).symm z).2)

/-- Definitional unfolding of `BooleanFunction.maioranaMcFarlandField`. -/
lemma maioranaMcFarlandField_def {m : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : F → F) (h : F → ZMod 2) (z : Fin (2 * m) → ZMod 2) :
    maioranaMcFarlandField B π h z =
      Algebra.trace (ZMod 2) F
          (B.equivFun.symm ((equalBlockEquiv m).symm z).1 *
            π (B.equivFun.symm ((equalBlockEquiv m).symm z).2)) +
        h (B.equivFun.symm ((equalBlockEquiv m).symm z).2) := by rfl

@[simp, grind =]
lemma maioranaMcFarlandField_equalBlockEquiv {m : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : F → F) (h : F → ZMod 2) (x y : Fin m → ZMod 2) :
    maioranaMcFarlandField B π h (equalBlockEquiv m (x, y)) =
      Algebra.trace (ZMod 2) F (B.equivFun.symm x * π (B.equivFun.symm y)) +
        h (B.equivFun.symm y) := by
  simp [maioranaMcFarlandField_def]

/-- `BooleanFunction.maioranaMcFarlandField` coincides with `BooleanFunction.equalMMForm` under
trace-dual conjugation of $\pi$ and basis transport of $h$. -/
theorem maioranaMcFarlandField_eq_equalMMForm {m : ℕ} {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : F → F) (h : F → ZMod 2) :
    maioranaMcFarlandField B π h =
      equalMMForm (fun y ↦ B.traceDual.equivFun (π (B.equivFun.symm y)))
        (fun y ↦ h (B.equivFun.symm y)) := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := (equalBlockEquiv m).surjective z
  rw [maioranaMcFarlandField_equalBlockEquiv, equalMMForm_equalBlockEquiv,
    trace_mul_eq_dotProduct, LinearEquiv.apply_symm_apply]

/-- Conjugated permutation on `Fin m → ZMod 2` induced by a field permutation `π : Equiv.Perm F`
via `B.equivFun` and `B.traceDual.equivFun`. -/
noncomputable def fieldPermToVecPerm {m : ℕ} {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : Equiv.Perm F) : Equiv.Perm (Fin m → ZMod 2) :=
  B.equivFun.symm.toEquiv.trans (π.trans B.traceDual.equivFun.toEquiv)

@[simp, grind =]
lemma fieldPermToVecPerm_apply {m : ℕ} {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : Equiv.Perm F) (y : Fin m → ZMod 2) :
    fieldPermToVecPerm B π y = B.traceDual.equivFun (π (B.equivFun.symm y)) := by rfl

@[simp, grind =]
lemma fieldPermToVecPerm_symm_apply {m : ℕ} {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : Equiv.Perm F) (x : Fin m → ZMod 2) :
    (fieldPermToVecPerm B π).symm x =
      B.equivFun (π.symm (B.traceDual.equivFun.symm x)) := by rfl

/-- Every finite-field Maiorana–McFarland function associated to a permutation $\pi$ of $F$ belongs
to `BooleanFunction.mmClass m`. -/
theorem maioranaMcFarlandField_mem_mmClass {m : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : Equiv.Perm F) (h : F → ZMod 2) :
    maioranaMcFarlandField B π h ∈ mmClass m := by
  have : Finite F := Finite.of_equiv _ B.equivFun.symm.toEquiv
  rw [maioranaMcFarlandField_eq_equalMMForm]
  exact equalMMForm_mem_mmClass (fieldPermToVecPerm B π).bijective (fun y ↦ h (B.equivFun.symm y))

/-- Every finite-field Maiorana–McFarland function $\mathrm{Tr}_{F/\mathbb{F}_2}(x \pi(y)) + h(y)$
associated to a permutation $\pi$ of $F$ is bent. -/
theorem isBentZMod2_maioranaMcFarlandField {m : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : Equiv.Perm F) (h : F → ZMod 2) :
    IsBentZMod2 (maioranaMcFarlandField B π h) :=
  isBentZMod2_of_mem_mmClass (maioranaMcFarlandField_mem_mmClass B π h)

/-- Explicit dual formula for a finite-field Maiorana–McFarland bent function. -/
theorem bentDualZMod2_maioranaMcFarlandField {m : ℕ} {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    (π : Equiv.Perm F) (h : F → ZMod 2) (u v : Fin m → ZMod 2) :
    bentDualZMod2 (maioranaMcFarlandField B π h) (equalBlockEquiv m (u, v)) =
      dotProduct v (B.equivFun (π.symm (B.traceDual.equivFun.symm u))) +
        h (π.symm (B.traceDual.equivFun.symm u)) := by
  rw [maioranaMcFarlandField_eq_equalMMForm]
  have hbij : Function.Bijective (fun y ↦ B.traceDual.equivFun (π (B.equivFun.symm y))) :=
    (fieldPermToVecPerm B π).bijective
  have h1 := bentDualZMod2_equalMMForm hbij (fun y ↦ h (B.equivFun.symm y)) u v
  have hinv : (Equiv.ofBijective (fun y ↦ B.traceDual.equivFun (π (B.equivFun.symm y)))
      hbij).symm u = B.equivFun (π.symm (B.traceDual.equivFun.symm u)) := by
    apply hbij.1
    change B.traceDual.equivFun (π (B.equivFun.symm
      ((Equiv.ofBijective _ hbij).symm u))) =
      B.traceDual.equivFun (π (B.equivFun.symm
        (B.equivFun (π.symm (B.traceDual.equivFun.symm u)))))
    rw [LinearEquiv.symm_apply_apply, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (Equiv.ofBijective
      (fun y ↦ B.traceDual.equivFun (π (B.equivFun.symm y))) hbij).apply_symm_apply u
  rw [hinv, LinearEquiv.symm_apply_apply] at h1
  exact h1

end TraceBridge

/-! ### 3. Base and Sharpness Witnesses -/

section Witnesses

/-- Base witness: on $F = \mathbb{F}_2$ ($m = 1$) with the standard basis, the identity permutation
yields a finite-field Maiorana–McFarland bent function. -/
theorem exists_maioranaMcFarlandField_isBentZMod2 :
    ∃ (B : Module.Basis (Fin 1) (ZMod 2) (ZMod 2)) (π : Equiv.Perm (ZMod 2))
      (h : ZMod 2 → ZMod 2), IsBentZMod2 (maioranaMcFarlandField B π h) := by
  let B : Module.Basis (Fin 1) (ZMod 2) (ZMod 2) :=
    Module.Basis.singleton (Fin 1) (ZMod 2)
  exact ⟨B, Equiv.refl (ZMod 2), fun _ ↦ 0,
    isBentZMod2_maioranaMcFarlandField B (Equiv.refl (ZMod 2)) (fun _ ↦ 0)⟩

/-- Sharpness witness: dropping bijectivity of $\pi$ allows `maioranaMcFarlandField` to fail to be
bent (e.g., $\pi \equiv 0$ on $\mathbb{F}_2$). -/
theorem exists_not_isBentZMod2_maioranaMcFarlandField :
    ∃ (B : Module.Basis (Fin 1) (ZMod 2) (ZMod 2)) (π : ZMod 2 → ZMod 2)
      (h : ZMod 2 → ZMod 2), ¬ IsBentZMod2 (maioranaMcFarlandField B π h) := by
  let B : Module.Basis (Fin 1) (ZMod 2) (ZMod 2) :=
    Module.Basis.singleton (Fin 1) (ZMod 2)
  refine ⟨B, fun _ ↦ 0, fun _ ↦ 0, ?_⟩
  rw [maioranaMcFarlandField_eq_equalMMForm, isBentZMod2_equalMMForm_iff]
  intro hbij
  have h01 : (0 : Fin 1 → ZMod 2) = fun _ ↦ 1 :=
    hbij.1 (by simp)
  exact zero_ne_one (congrFun h01 0)

end Witnesses

end BooleanFunction
