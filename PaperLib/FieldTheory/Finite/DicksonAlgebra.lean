module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.FieldTheory.Finite.PlanarFunction.DicksonMatrix

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# The Dickson $q$-Linearized Operator Algebra Over Finite Fields

This module develops the operator-algebraic correspondence between $q$-linearized coefficient
tuples, $F$-linear endomorphisms of a finite field extension $E / F$, and Dickson ($q$-circulant)
matrices `PaperLib.FiniteField.dicksonMatrix (Nat.card F) c`:

1. **Evaluation linear map and $E$-linear equivalence (`FiniteField.qLinearizedEvalLinearMap`,
   `FiniteField.qLinearizedFinEquiv`)**: for a finite extension $E / F$ of degree
   $h = [E : F]$ with $q = |F|$, the map sending $c : \mathrm{Fin}\, h \to E$ to
   $x \mapsto \sum_{i = 0}^{h - 1} c_i x^{q^i}$ (factored via
   `PaperLib.Polynomial.qLinearizedFin` and `Polynomial.IsQLinearized.evalLinearMap`) is an
   $E$-linear isomorphism $(\mathrm{Fin}\, h \to E) \simeq_E \mathrm{End}_F(E)$, with explicit
   coefficient recovery for $\mathrm{id}_E$ and $E$-scalar multiples.
2. **Composition of $q$-linearized tuples and Dickson matrix multiplicativity
   (`FiniteField.qLinearizedComp`, `FiniteField.dicksonMatrix_qLinearizedComp`,
   `FiniteField.dicksonMatrix_submatrix_zero_det_ne_zero`)**: operator composition corresponds
   to twisted convolution $(c * d)_t = \sum_{r = 0}^{h - 1} c_r d_{t - r}^{q^r}$, making
   `PaperLib.FiniteField.dicksonMatrix` multiplicative into $M_h(E)$. For
   $f \in \mathrm{GL}_F(E)$, $D(c)$ is invertible, $D(c)^{\mathsf{T}} d = e_0$, and when
   $c_0 \neq 0$ the $(0, 0)$-minor of $D(d)^{\mathsf{T}}$ is nonzero via the adjugate identity
   $\det(D(d)^{\mathsf{T}}_{\succ, \succ}) = \det D(d) \cdot c_0$.
3. **Frobenius right-composition shift (`FiniteField.qFrobPowLinearEquiv`,
   `FiniteField.qLinearizedFinEquiv_symm_comp_qFrobPow`,
   `FiniteField.exists_comp_qFrobPow_coeff_zero_ne_zero`)**: composing $f \in \mathrm{End}_F(E)$ on
   the right with $x \mapsto x^{q^r}$ cyclically shifts its coefficient tuple by $-r \bmod h$,
   preserving the number of zero coefficients and ensuring that every nonzero $f$ has a Frobenius
   shift with nonzero constant-term coefficient $c_0$.

## Main declarations

* `FiniteField.qLinearizedEvalLinearMap`, `FiniteField.qLinearizedEvalLinearMap_def`,
  `FiniteField.qLinearizedEvalLinearMap_apply`,
  `FiniteField.qLinearizedEvalLinearMap_injective`: evaluation map from bounded coefficient tuples
  to $F$-linear endomorphisms of $E$.
* `FiniteField.qLinearizedFinEquiv`, `FiniteField.qLinearizedFinEquiv_def`,
  `FiniteField.qLinearizedFinEquiv_apply`, `FiniteField.qLinearizedFinEquiv_symm_eval`,
  `FiniteField.qLinearizedFinEquiv_symm_id`, `FiniteField.qLinearizedFinEquiv_symm_smul`:
  $E$-linear equivalence $(\mathrm{Fin}\, h \to E) \simeq_E (E \to_F E)$ and coefficient API.
* `FiniteField.qLinearizedComp`, `FiniteField.qLinearizedComp_def`,
  `FiniteField.qLinearizedComp_apply`, `FiniteField.qLinearizedEvalLinearMap_comp`,
  `FiniteField.qLinearizedFinEquiv_symm_comp`, `FiniteField.dicksonMatrix_qLinearizedComp`,
  `FiniteField.dicksonMatrix_single_zero`: twisted convolution of $q$-linearized coefficient
  vectors and multiplicativity of `PaperLib.FiniteField.dicksonMatrix`.
* `FiniteField.dicksonMatrix_mul_symm`, `FiniteField.dicksonMatrix_symm_mul`,
  `FiniteField.det_dicksonMatrix_ne_zero_of_linearEquiv`,
  `FiniteField.dicksonMatrix_transpose_mulVec_symm`,
  `FiniteField.dicksonMatrix_submatrix_zero_det`,
  `FiniteField.dicksonMatrix_submatrix_zero_det_ne_zero`: `PaperLib.FiniteField.dicksonMatrix`
  identities for $F$-linear automorphisms of $E$ and nonvanishing of the principal $(0, 0)$-minor
  of the inverse.
* `FiniteField.qFrobPowLinearEquiv`, `FiniteField.qFrobPowLinearEquiv_def`,
  `FiniteField.qFrobPowLinearEquiv_apply`, `FiniteField.qFrobPowLinearEquiv_zero`,
  `FiniteField.qFrobPowLinearEquiv_add`, `FiniteField.qLinearizedFinEquiv_symm_comp_qFrobPow`,
  `FiniteField.qLinearizedFinEquiv_symm_comp_qFrobPow_fin`,
  `FiniteField.card_filter_eq_zero_qLinearizedFinEquiv_symm_comp_qFrobPow`,
  `FiniteField.natCard_zero_coeff_qLinearizedFinEquiv_symm_comp_qFrobPow`,
  `FiniteField.exists_comp_qFrobPow_coeff_zero_ne_zero`: Frobenius right-composition cyclic shift
  and nonzero zeroth-coefficient alignment.
-/

public section

open Matrix

namespace FiniteField

/-! ### 1. Evaluation Linear Map and $E$-Linear Equivalence -/

section EvaluationEquiv

private lemma pow_natCard_pow_eq_self {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) (x : E) :
    x ^ (Nat.card F ^ h) = x := by
  let _ := Fintype.ofFinite E
  have hcard : Nat.card E = Nat.card F ^ h := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hh]
  rw [← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma pow_natCard_pow_mul_eq_self {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) (x : E) (k : ℕ) :
    x ^ (Nat.card F ^ (h * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, pow_natCard_pow_eq_self hh]

private lemma pow_natCard_pow_mod {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) (x : E) (n : ℕ) :
    x ^ (Nat.card F ^ n) = x ^ (Nat.card F ^ (n % h)) := by
  conv_lhs => rw [← Nat.div_add_mod n h]
  rw [pow_add, pow_mul, pow_natCard_pow_mul_eq_self hh]

private lemma pow_natCard_pow_add_fin {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) (x : E) (m i : Fin h) :
    x ^ (Nat.card F ^ ((m : ℕ) + (i : ℕ))) = x ^ (Nat.card F ^ ((m + i : Fin h) : ℕ)) := by
  rw [pow_natCard_pow_mod hh x ((m : ℕ) + (i : ℕ)), Fin.val_add]

private lemma pow_natCard_pow_add_nat {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) (x : E) (j : Fin h) (r : ℕ) :
    x ^ (Nat.card F ^ ((j : ℕ) + r)) =
      x ^ (Nat.card F ^ ((j + ⟨r % h, Nat.mod_lt r (hh ▸ Module.finrank_pos)⟩ : Fin h) : ℕ)) := by
  rw [pow_natCard_pow_mod hh x ((j : ℕ) + r), Fin.val_add]
  simp only [Nat.add_mod_mod]

/-- The $E$-linear evaluation map sending a coefficient tuple $c : \mathrm{Fin}\, h \to E$ to the
$F$-linear endomorphism $x \mapsto \sum_{i = 0}^{h - 1} c_i x^{|F|^i}$ of $E$. -/
@[expose] noncomputable def qLinearizedEvalLinearMap (F E : Type*) [Field F] [Finite F]
    [Field E] [Algebra F E] (h : ℕ) : (Fin h → E) →ₗ[E] (E →ₗ[F] E) where
  toFun c :=
    (PaperLib.Polynomial.isQLinearized_qLinearizedFin (Nat.card F) c).evalLinearMap
  map_add' c d := by
    ext x
    simp [PaperLib.Polynomial.eval_qLinearizedFin, Finset.sum_add_distrib, add_mul]
  map_smul' a c := by
    ext x
    simp [PaperLib.Polynomial.eval_qLinearizedFin, Finset.mul_sum, mul_assoc]

/-- Definitional unfolding of `FiniteField.qLinearizedEvalLinearMap`. -/
theorem qLinearizedEvalLinearMap_def (F E : Type*) [Field F] [Finite F]
    [Field E] [Algebra F E] (h : ℕ) :
    qLinearizedEvalLinearMap F E h =
      { toFun := fun c ↦
          { toFun := fun x ↦ ∑ i : Fin h, c i * x ^ (Nat.card F ^ (i : ℕ))
            map_add' := fun x y ↦ by
              let _ := Fintype.ofFinite F
              simp_rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E, map_add, mul_add,
                Finset.sum_add_distrib]
            map_smul' := fun r x ↦ by
              let _ := Fintype.ofFinite F
              simp_rw [RingHom.id_apply, ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E,
                map_smul, mul_smul_comm, ← Finset.smul_sum] }
        map_add' := fun c d ↦ by ext x; simp [Finset.sum_add_distrib, add_mul]
        map_smul' := fun a c ↦ by ext x; simp [Finset.mul_sum, mul_assoc] } := by
  ext c x
  simp [qLinearizedEvalLinearMap, PaperLib.Polynomial.eval_qLinearizedFin]

/-- Applying `FiniteField.qLinearizedEvalLinearMap F E h c` to $x \in E$ yields
$\sum_{i = 0}^{h - 1} c_i x^{|F|^i}$. -/
@[simp, grind =]
theorem qLinearizedEvalLinearMap_apply {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] {h : ℕ} (c : Fin h → E) (x : E) :
    (qLinearizedEvalLinearMap F E h c) x = ∑ i : Fin h, c i * x ^ (Nat.card F ^ (i : ℕ)) := by
  simp [qLinearizedEvalLinearMap, PaperLib.Polynomial.eval_qLinearizedFin]

/-- When $h = [E : F]$, `FiniteField.qLinearizedEvalLinearMap F E h` is injective because any
nonzero polynomial of degree $< |F|^h = |E|$ has strictly fewer than $|E|$ roots in $E$. -/
theorem qLinearizedEvalLinearMap_injective {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) :
    Function.Injective (qLinearizedEvalLinearMap F E h) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  let P : Polynomial E := PaperLib.Polynomial.qLinearizedFin (Nat.card F) c
  have hP0 : P = 0 := by
    classical
    let _ := Fintype.ofFinite E
    by_contra hne
    have hroots : ∀ x : E, x ∈ P.roots := fun x ↦ by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, PaperLib.Polynomial.eval_qLinearizedFin]
      simpa [qLinearizedEvalLinearMap_apply] using LinearMap.congr_fun hc x
    have hcard_le : Fintype.card E ≤ P.natDegree := by
      calc
        Fintype.card E = (Finset.univ : Finset E).card := Finset.card_univ.symm
        _ ≤ P.roots.toFinset.card :=
          Finset.card_le_card fun x _ ↦ Multiset.mem_toFinset.mpr (hroots x)
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' _
    let f : Polynomial E := ∑ i : Fin h, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    have hPf : P = Polynomial.qLinearizedMap E (Nat.card F) f :=
      PaperLib.Polynomial.qLinearizedFin_eq_qLinearizedMap (Nat.card F) c
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have hfne : f ≠ 0 := fun hf0 ↦ hne (by rw [hPf, hf0, map_zero])
    have hfdeg : f.natDegree < h := by
      rcases Nat.eq_zero_or_pos h with rfl | hhpos
      · simp [f] at hfne
      · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨hhpos, fun i _ ↦ ?_⟩
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.isLt
    have hdeg_lt : P.natDegree < Nat.card F ^ h := by
      rw [hPf, Polynomial.natDegree_qLinearizedMap hq hfne]
      exact Nat.pow_lt_pow_right hq hfdeg
    have hcardE : Fintype.card E = Nat.card F ^ h := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hh]
    omega
  ext i
  have hcoeff := PaperLib.Polynomial.coeff_qLinearizedFin_pow
    (Finite.one_lt_card (α := F)) c i
  rw [← hcoeff, show PaperLib.Polynomial.qLinearizedFin (Nat.card F) c = P from rfl,
    hP0, Polynomial.coeff_zero]
  rfl

/-- The $E$-linear isomorphism $(\mathrm{Fin}\, h \to E) \simeq_E (E \to_F E)$ identifying each
tuple $c$ with $x \mapsto \sum_{i = 0}^{h - 1} c_i x^{|F|^i}$ when $h = [E : F]$. -/
@[expose] noncomputable def qLinearizedFinEquiv (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) :
    (Fin h → E) ≃ₗ[E] (E →ₗ[F] E) :=
  LinearEquiv.ofBijective (qLinearizedEvalLinearMap F E h)
    ⟨qLinearizedEvalLinearMap_injective hh, by
      have hinj : Function.Injective ((qLinearizedEvalLinearMap F E h).restrictScalars F) :=
        qLinearizedEvalLinearMap_injective hh
      have hdim : Module.finrank F (Fin h → E) = Module.finrank F (E →ₗ[F] E) := by
        rw [Module.finrank_pi_fintype, Module.finrank_linearMap, hh,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Definitional unfolding of `FiniteField.qLinearizedFinEquiv` as a linear map. -/
theorem qLinearizedFinEquiv_def (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) :
    (qLinearizedFinEquiv F E hh : (Fin h → E) →ₗ[E] (E →ₗ[F] E)) =
      qLinearizedEvalLinearMap F E h := by
  rfl

/-- Applying `FiniteField.qLinearizedFinEquiv F E hh c` to $x \in E$ yields
$\sum_{i = 0}^{h - 1} c_i x^{|F|^i}$. -/
@[simp, grind =]
theorem qLinearizedFinEquiv_apply {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (c : Fin h → E) (x : E) :
    (qLinearizedFinEquiv F E hh c) x = ∑ i : Fin h, c i * x ^ (Nat.card F ^ (i : ℕ)) := by
  change (qLinearizedEvalLinearMap F E h c) x = _
  exact qLinearizedEvalLinearMap_apply c x

/-- Evaluating the $q$-linearized expansion of `(qLinearizedFinEquiv F E hh).symm f` at $x$ recovers
`f x`. -/
@[simp]
theorem qLinearizedFinEquiv_symm_eval {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f : E →ₗ[F] E) (x : E) :
    ∑ i : Fin h, (qLinearizedFinEquiv F E hh).symm f i * x ^ (Nat.card F ^ (i : ℕ)) = f x := by
  have h1 := DFunLike.congr_fun ((qLinearizedFinEquiv F E hh).apply_symm_apply f) x
  rw [qLinearizedFinEquiv_apply] at h1
  exact h1

private lemma qLinearizedFinEquiv_symm_eq_iff {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f : E →ₗ[F] E) (c : Fin h → E) :
    (qLinearizedFinEquiv F E hh).symm f = c ↔
      ∀ x : E, f x = ∑ i : Fin h, c i * x ^ (Nat.card F ^ (i : ℕ)) := by
  rw [(qLinearizedFinEquiv F E hh).symm_apply_eq, DFunLike.ext_iff]
  simp [qLinearizedFinEquiv_apply]

/-- The $q$-linearized coefficient tuple of `LinearMap.id` is `Pi.single ⟨0, _⟩ 1`. -/
@[simp]
theorem qLinearizedFinEquiv_symm_id {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) :
    (qLinearizedFinEquiv F E hh).symm LinearMap.id =
      Pi.single ⟨0, hh ▸ Module.finrank_pos⟩ (1 : E) := by
  rw [qLinearizedFinEquiv_symm_eq_iff]
  intro x
  rw [Finset.sum_eq_single ⟨0, hh ▸ Module.finrank_pos⟩]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

/-- Scalar multiplication on $E \to_F E$ corresponds to scalar multiplication on coefficient tuples.
-/
theorem qLinearizedFinEquiv_symm_smul {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (a : E) (f : E →ₗ[F] E) :
    (qLinearizedFinEquiv F E hh).symm (a • f) = a • (qLinearizedFinEquiv F E hh).symm f :=
  map_smul _ a f

end EvaluationEquiv

/-! ### 2. Composition of $q$-Linearized Tuples and Dickson Matrix Multiplicativity -/

section CompositionAndDickson

/-- Twisted convolution of two $q$-linearized coefficient tuples $c, d : \mathrm{Fin}\, h \to E$,
defined by $(c * d)_t = \sum_{r = 0}^{h - 1} c_r \, d_{t - r}^{q^r}$. -/
@[expose] def qLinearizedComp (q : ℕ) {E : Type*} [Semiring E] {h : ℕ}
    (c d : Fin h → E) : Fin h → E :=
  fun t ↦ ∑ r : Fin h, c r * d (t - r) ^ (q ^ (r : ℕ))

/-- Definitional unfolding of `FiniteField.qLinearizedComp`. -/
theorem qLinearizedComp_def (q : ℕ) {E : Type*} [Semiring E] {h : ℕ} (c d : Fin h → E) :
    qLinearizedComp q c d = fun t ↦ ∑ r : Fin h, c r * d (t - r) ^ (q ^ (r : ℕ)) :=
  rfl

/-- Entrywise evaluation of `FiniteField.qLinearizedComp`. -/
@[simp, grind =]
theorem qLinearizedComp_apply (q : ℕ) {E : Type*} [Semiring E] {h : ℕ} (c d : Fin h → E)
    (t : Fin h) :
    qLinearizedComp q c d t = ∑ r : Fin h, c r * d (t - r) ^ (q ^ (r : ℕ)) :=
  rfl

/-- `FiniteField.qLinearizedEvalLinearMap` intertwines `FiniteField.qLinearizedComp` with
composition of $F$-linear endomorphisms of $E$. -/
theorem qLinearizedEvalLinearMap_comp {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (c d : Fin h → E) :
    qLinearizedEvalLinearMap F E h (qLinearizedComp (Nat.card F) c d) =
      (qLinearizedEvalLinearMap F E h c).comp (qLinearizedEvalLinearMap F E h d) := by
  let _ := Fintype.ofFinite F
  let _ : NeZero h := ⟨(hh ▸ Module.finrank_pos (R := F) (M := E)).ne'⟩
  ext x
  simp only [qLinearizedEvalLinearMap_apply, qLinearizedComp_apply, LinearMap.comp_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E (r : ℕ), map_sum, Finset.mul_sum]
  have hterm : ∀ s : Fin h,
      c r * ((FiniteField.frobeniusAlgHom F E) ^ (r : ℕ)) (d s * x ^ (Nat.card F ^ (s : ℕ))) =
        c r * d s ^ (Nat.card F ^ (r : ℕ)) * x ^ (Nat.card F ^ ((s + r : Fin h) : ℕ)) :=
    fun s ↦ by
      rw [map_mul, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
        TauCeti.FiniteField.frobeniusAlgHom_pow_apply, ← pow_mul, ← pow_add,
        pow_natCard_pow_add_fin hh, mul_assoc]
  simp_rw [hterm]
  refine (Fintype.sum_equiv (Equiv.addRight r) _ _ fun s ↦ ?_).symm
  simp only [Equiv.coe_addRight, add_sub_cancel_right]

/-- `(qLinearizedFinEquiv F E hh).symm` sends operator composition to
`FiniteField.qLinearizedComp`. -/
theorem qLinearizedFinEquiv_symm_comp {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f g : E →ₗ[F] E) :
    (qLinearizedFinEquiv F E hh).symm (f.comp g) =
      qLinearizedComp (Nat.card F) ((qLinearizedFinEquiv F E hh).symm f)
        ((qLinearizedFinEquiv F E hh).symm g) := by
  rw [(qLinearizedFinEquiv F E hh).symm_apply_eq]
  change f.comp g = qLinearizedEvalLinearMap F E h (qLinearizedComp (Nat.card F)
    ((qLinearizedFinEquiv F E hh).symm f) ((qLinearizedFinEquiv F E hh).symm g))
  have hf : qLinearizedEvalLinearMap F E h ((qLinearizedFinEquiv F E hh).symm f) = f :=
    (qLinearizedFinEquiv F E hh).apply_symm_apply f
  have hg : qLinearizedEvalLinearMap F E h ((qLinearizedFinEquiv F E hh).symm g) = g :=
    (qLinearizedFinEquiv F E hh).apply_symm_apply g
  rw [qLinearizedEvalLinearMap_comp hh, hf, hg]

/-- **Dickson ($q$-circulant) matrix multiplicativity**: when $h = [E : F]$, the Dickson matrix
map $c \mapsto \bigl(c_{j - i}^{q^i}\bigr)_{i, j}$ sends `FiniteField.qLinearizedComp` to matrix
multiplication. -/
theorem dicksonMatrix_qLinearizedComp {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (c d : Fin h → E) :
    PaperLib.FiniteField.dicksonMatrix (Nat.card F) (qLinearizedComp (Nat.card F) c d) =
      PaperLib.FiniteField.dicksonMatrix (Nat.card F) c *
        PaperLib.FiniteField.dicksonMatrix (Nat.card F) d := by
  let _ := Fintype.ofFinite F
  let _ : NeZero h := ⟨(hh ▸ Module.finrank_pos (R := F) (M := E)).ne'⟩
  ext i j
  rw [PaperLib.FiniteField.dicksonMatrix_apply, qLinearizedComp_apply, Matrix.mul_apply,
    ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E (i : ℕ), map_sum]
  have hterm : ∀ r : Fin h,
      ((FiniteField.frobeniusAlgHom F E) ^ (i : ℕ))
          (c r * d (j - i - r) ^ (Nat.card F ^ (r : ℕ))) =
        c r ^ (Nat.card F ^ (i : ℕ)) *
          d (j - i - r) ^ (Nat.card F ^ ((r + i : Fin h) : ℕ)) := fun r ↦ by
    rw [map_mul, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply, ← pow_mul, ← pow_add,
      pow_natCard_pow_add_fin hh]
  simp_rw [hterm]
  refine Fintype.sum_equiv (Equiv.addRight i) _ _ fun r ↦ ?_
  simp only [Equiv.coe_addRight, PaperLib.FiniteField.dicksonMatrix_apply, add_sub_cancel_right]
  rw [add_comm r i, sub_add_eq_sub_sub]

/-- The Dickson ($q$-circulant) matrix of the identity coefficient tuple `Pi.single (0 : Fin h) 1`
is the identity matrix whenever `q ≠ 0`. -/
@[simp]
theorem dicksonMatrix_single_zero {q : ℕ} [NeZero q] {E : Type*} [Semiring E]
    {h : ℕ} [NeZero h] :
    PaperLib.FiniteField.dicksonMatrix q (Pi.single (0 : Fin h) (1 : E)) = 1 := by
  ext i j
  simp only [PaperLib.FiniteField.dicksonMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hsub : j - i ≠ 0 := fun h0 ↦ hij (sub_eq_zero.mp h0).symm
    rw [Pi.single_eq_of_ne hsub, zero_pow (pow_ne_zero _ (NeZero.ne q))]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hij).symm

/-- For an $F$-linear automorphism $f : E \simeq_F E$, the Dickson matrices of $f$ and
$f^{-1}$ multiply to $1$ on the right. -/
@[simp]
theorem dicksonMatrix_mul_symm {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f : E ≃ₗ[F] E) :
    PaperLib.FiniteField.dicksonMatrix (Nat.card F)
        ((qLinearizedFinEquiv F E hh).symm f.toLinearMap) *
      PaperLib.FiniteField.dicksonMatrix (Nat.card F)
        ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap) = 1 := by
  have : NeZero h := ⟨(hh ▸ Module.finrank_pos (R := F) (M := E)).ne'⟩
  have : NeZero (Nat.card F) := ⟨Nat.card_pos.ne'⟩
  rw [← dicksonMatrix_qLinearizedComp hh, ← qLinearizedFinEquiv_symm_comp hh, f.comp_symm,
    qLinearizedFinEquiv_symm_id]
  exact dicksonMatrix_single_zero

/-- For an $F$-linear automorphism $f : E \simeq_F E$, the Dickson matrices of $f^{-1}$ and
$f$ multiply to $1$ on the left. -/
@[simp]
theorem dicksonMatrix_symm_mul {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f : E ≃ₗ[F] E) :
    PaperLib.FiniteField.dicksonMatrix (Nat.card F)
        ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap) *
      PaperLib.FiniteField.dicksonMatrix (Nat.card F)
        ((qLinearizedFinEquiv F E hh).symm f.toLinearMap) = 1 :=
  dicksonMatrix_mul_symm hh f.symm

/-- For every $F$-linear automorphism $f : E \simeq_F E$, the Dickson matrix of $f$ has
nonzero determinant. -/
theorem det_dicksonMatrix_ne_zero_of_linearEquiv {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f : E ≃ₗ[F] E) :
    (PaperLib.FiniteField.dicksonMatrix (Nat.card F)
      ((qLinearizedFinEquiv F E hh).symm f.toLinearMap)).det ≠ 0 := by
  have hmul :
      (PaperLib.FiniteField.dicksonMatrix (Nat.card F)
          ((qLinearizedFinEquiv F E hh).symm f.toLinearMap)).det *
        (PaperLib.FiniteField.dicksonMatrix (Nat.card F)
          ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap)).det = 1 := by
    rw [← Matrix.det_mul, dicksonMatrix_mul_symm hh f, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hmul

/-- For an $F$-linear automorphism $f : E \simeq_F E$, multiplying the transpose of the
Dickson matrix of $f$ by the coefficient vector of $f^{-1}$ yields `Pi.single ⟨0, _⟩ 1`. -/
theorem dicksonMatrix_transpose_mulVec_symm {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f : E ≃ₗ[F] E) :
    (PaperLib.FiniteField.dicksonMatrix (Nat.card F)
      ((qLinearizedFinEquiv F E hh).symm f.toLinearMap))ᵀ.mulVec
      ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap) =
      Pi.single ⟨0, hh ▸ Module.finrank_pos⟩ 1 := by
  have hcomp :
      qLinearizedComp (Nat.card F)
        ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap)
        ((qLinearizedFinEquiv F E hh).symm f.toLinearMap) =
      Pi.single ⟨0, hh ▸ Module.finrank_pos⟩ (1 : E) := by
    rw [← qLinearizedFinEquiv_symm_comp hh, f.symm_comp, qLinearizedFinEquiv_symm_id]
  rw [← hcomp]
  ext t
  rw [Matrix.mulVec, dotProduct, qLinearizedComp_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_apply, PaperLib.FiniteField.dicksonMatrix_apply, mul_comm]

/-- Exact cofactor formula for the $(0, 0)$-minor of the transpose of the Dickson matrix of
$f^{-1}$: when $h = m + 1$,
$\det(D(f^{-1})^{\mathsf{T}}_{\succ, \succ}) = \det D(f^{-1}) \cdot c_0(f)$. -/
theorem dicksonMatrix_submatrix_zero_det {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {m : ℕ} (hh : Module.finrank F E = m + 1)
    (f : E ≃ₗ[F] E) :
    ((PaperLib.FiniteField.dicksonMatrix (Nat.card F)
        ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap))ᵀ.submatrix
        Fin.succ Fin.succ).det =
      (PaperLib.FiniteField.dicksonMatrix (Nat.card F)
        ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap)).det *
          (qLinearizedFinEquiv F E hh).symm f.toLinearMap 0 := by
  set B : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
    (PaperLib.FiniteField.dicksonMatrix (Nat.card F)
      ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap))ᵀ
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
    (PaperLib.FiniteField.dicksonMatrix (Nat.card F)
      ((qLinearizedFinEquiv F E hh).symm f.toLinearMap))ᵀ
  have hBA : B * A = 1 := by
    rw [← Matrix.transpose_mul, dicksonMatrix_mul_symm hh f, Matrix.transpose_one]
  have hadj : B.adjugate = B.det • A := by
    calc
      B.adjugate = B.adjugate * (B * A) := by rw [hBA, Matrix.mul_one]
      _ = (B.adjugate * B) * A := (Matrix.mul_assoc _ _ _).symm
      _ = (B.det • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E)) * A := by
        rw [Matrix.adjugate_mul]
      _ = B.det • A := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hadj00 : B.adjugate 0 0 = B.det * A 0 0 := by
    rw [hadj, Matrix.smul_apply, smul_eq_mul]
  have hB_minor : B.adjugate 0 0 = (B.submatrix Fin.succ Fin.succ).det := by
    have hsub : (B.updateRow 0 (Pi.single 0 1)).submatrix Fin.succ Fin.succ =
        B.submatrix Fin.succ Fin.succ := by
      ext i k
      simp [Fin.succ_ne_zero i]
    rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · simp [Fin.succAbove_zero, hsub]
    · intro j _ hj
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  have hA00 : A 0 0 = (qLinearizedFinEquiv F E hh).symm f.toLinearMap 0 := by
    simp [A, PaperLib.FiniteField.dicksonMatrix_apply]
  have hBdet : B.det =
      (PaperLib.FiniteField.dicksonMatrix (Nat.card F)
        ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap)).det :=
    Matrix.det_transpose _
  rw [← hB_minor, hadj00, hBdet, hA00]

/-- When $h = m + 1$ and the zeroth coefficient of $f \in \mathrm{GL}_F(E)$ is nonzero, the
principal $(0, 0)$-minor of $D(f^{-1})^{\mathsf{T}}$ has nonzero determinant. -/
theorem dicksonMatrix_submatrix_zero_det_ne_zero {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {m : ℕ} (hh : Module.finrank F E = m + 1)
    (f : E ≃ₗ[F] E)
    (hf0 : (qLinearizedFinEquiv F E hh).symm f.toLinearMap 0 ≠ 0) :
    ((PaperLib.FiniteField.dicksonMatrix (Nat.card F)
        ((qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap))ᵀ.submatrix
        Fin.succ Fin.succ).det ≠ 0 := by
  rw [dicksonMatrix_submatrix_zero_det hh f]
  exact mul_ne_zero (det_dicksonMatrix_ne_zero_of_linearEquiv hh f.symm) hf0

end CompositionAndDickson

/-! ### 3. Frobenius Right-Composition Shift -/

section FrobeniusShift

/-- The $r$-th $q$-power Frobenius map $x \mapsto x^{|F|^r}$ bundled as an $F$-linear automorphism
of $E$. -/
@[expose] noncomputable def qFrobPowLinearEquiv (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (r : ℕ) : E ≃ₗ[F] E :=
  let _ := Fintype.ofFinite F
  LinearEquiv.ofBijective
    ((FiniteField.frobeniusAlgHom F E) ^ r).toLinearMap
    ⟨fun _ _ hxy ↦ RingHom.injective _ hxy,
    Finite.injective_iff_surjective.mp
      (RingHom.injective ((FiniteField.frobeniusAlgHom F E) ^ r).toRingHom)⟩

/-- Definitional unfolding of `FiniteField.qFrobPowLinearEquiv`. -/
theorem qFrobPowLinearEquiv_def (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (r : ℕ) :
    let _ := Fintype.ofFinite F
    (qFrobPowLinearEquiv F E r : E →ₗ[F] E) =
      ((FiniteField.frobeniusAlgHom F E) ^ r).toLinearMap := by
  rfl

/-- Applying `FiniteField.qFrobPowLinearEquiv F E r` sends $x \in E$ to $x^{|F|^r}$. -/
@[simp, grind =]
theorem qFrobPowLinearEquiv_apply (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (r : ℕ) (x : E) :
    qFrobPowLinearEquiv F E r x = x ^ (Nat.card F ^ r) := by
  let _ := Fintype.ofFinite F
  exact TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E r x

/-- At $r = 0$, `FiniteField.qFrobPowLinearEquiv F E 0` is the identity equivalence. -/
@[simp]
theorem qFrobPowLinearEquiv_zero (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] :
    qFrobPowLinearEquiv F E 0 = LinearEquiv.refl F E := by
  ext x
  simp

/-- Composition law
`qFrobPowLinearEquiv F E (r + s) x = qFrobPowLinearEquiv F E r (qFrobPowLinearEquiv F E s x)`. -/
theorem qFrobPowLinearEquiv_add (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (r s : ℕ) (x : E) :
    qFrobPowLinearEquiv F E (r + s) x =
      qFrobPowLinearEquiv F E r (qFrobPowLinearEquiv F E s x) := by
  simp only [qFrobPowLinearEquiv_apply, pow_add, mul_comm (Nat.card F ^ r), pow_mul]

/-- Composing $f : E \to_F E$ on the right with `qFrobPowLinearEquiv F E r` (indexed by
$r : \mathrm{Fin}\, h$) cyclically shifts its $q$-linearized coefficients via $i \mapsto i - r$. -/
theorem qLinearizedFinEquiv_symm_comp_qFrobPow_fin {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f : E →ₗ[F] E) (r : Fin h) :
    (qLinearizedFinEquiv F E hh).symm (f.comp (qFrobPowLinearEquiv F E (r : ℕ)).toLinearMap) =
      fun i : Fin h ↦ (qLinearizedFinEquiv F E hh).symm f (i - r) := by
  have : NeZero h := ⟨(hh ▸ Module.finrank_pos (R := F) (M := E)).ne'⟩
  rw [qLinearizedFinEquiv_symm_eq_iff]
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, qFrobPowLinearEquiv_apply]
  rw [← qLinearizedFinEquiv_symm_eval hh f (x ^ (Nat.card F ^ (r : ℕ)))]
  have hterm : ∀ j : Fin h,
      (qLinearizedFinEquiv F E hh).symm f j *
          (x ^ (Nat.card F ^ (r : ℕ))) ^ (Nat.card F ^ (j : ℕ)) =
        (qLinearizedFinEquiv F E hh).symm f j * x ^ (Nat.card F ^ ((j + r : Fin h) : ℕ)) :=
    fun j ↦ by
      rw [← pow_mul, ← pow_add, add_comm (r : ℕ) (j : ℕ), pow_natCard_pow_add_fin hh]
  simp_rw [hterm]
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun j ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]

/-- Composing $f : E \to_F E$ on the right with `qFrobPowLinearEquiv F E r` for any $r : \mathbb{N}$
cyclically shifts its $q$-linearized coefficients by $-r \bmod h$. -/
theorem qLinearizedFinEquiv_symm_comp_qFrobPow {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f : E →ₗ[F] E) (r : ℕ) :
    (qLinearizedFinEquiv F E hh).symm (f.comp (qFrobPowLinearEquiv F E r).toLinearMap) =
      fun i : Fin h ↦
        (qLinearizedFinEquiv F E hh).symm f
          (i - ⟨r % h, Nat.mod_lt r (hh ▸ Module.finrank_pos)⟩) := by
  have : NeZero h := ⟨(hh ▸ Module.finrank_pos (R := F) (M := E)).ne'⟩
  rw [qLinearizedFinEquiv_symm_eq_iff]
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, qFrobPowLinearEquiv_apply]
  rw [← qLinearizedFinEquiv_symm_eval hh f (x ^ (Nat.card F ^ r))]
  set r₀ : Fin h := ⟨r % h, Nat.mod_lt r (hh ▸ Module.finrank_pos)⟩
  have hterm : ∀ j : Fin h,
      (qLinearizedFinEquiv F E hh).symm f j * (x ^ (Nat.card F ^ r)) ^ (Nat.card F ^ (j : ℕ)) =
        (qLinearizedFinEquiv F E hh).symm f j * x ^ (Nat.card F ^ ((j + r₀ : Fin h) : ℕ)) :=
    fun j ↦ by
      rw [← pow_mul, ← pow_add, add_comm r (j : ℕ), pow_natCard_pow_add_nat hh]
  simp_rw [hterm]
  refine Fintype.sum_equiv (Equiv.addRight r₀) _ _ fun j ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]

/-- Right-composition with `qFrobPowLinearEquiv F E r` preserves the number of zero coefficients in
the $q$-linearized representation of any $f : E \to_F E$. -/
theorem card_filter_eq_zero_qLinearizedFinEquiv_symm_comp_qFrobPow {F E : Type*} [Field F]
    [Finite F] [Field E] [Finite E] [DecidableEq E] [Algebra F E] {h : ℕ}
    (hh : Module.finrank F E = h) (f : E →ₗ[F] E) (r : ℕ) :
    (Finset.univ.filter fun i : Fin h ↦
      (qLinearizedFinEquiv F E hh).symm
        (f.comp (qFrobPowLinearEquiv F E r).toLinearMap) i = 0).card =
    (Finset.univ.filter fun i : Fin h ↦
      (qLinearizedFinEquiv F E hh).symm f i = 0).card := by
  have : NeZero h := ⟨(hh ▸ Module.finrank_pos (R := F) (M := E)).ne'⟩
  rw [qLinearizedFinEquiv_symm_comp_qFrobPow hh f r]
  set r₀ : Fin h := ⟨r % h, Nat.mod_lt r (hh ▸ Module.finrank_pos)⟩
  refine Finset.card_bij (fun i _ ↦ i - r₀) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i₁ _ i₂ _ h12
    exact sub_left_inj.mp h12
  · intro j hj
    refine ⟨j + r₀, ?_, add_sub_cancel_right j r₀⟩
    simpa using hj

/-- Right-composition with `qFrobPowLinearEquiv F E r` preserves the `Nat.card` count of zero
coefficients in the $q$-linearized representation of any $f : E \to_F E$ without requiring
`DecidableEq E`. -/
theorem natCard_zero_coeff_qLinearizedFinEquiv_symm_comp_qFrobPow {F E : Type*} [Field F]
    [Finite F] [Field E] [Finite E] [Algebra F E] {h : ℕ}
    (hh : Module.finrank F E = h) (f : E →ₗ[F] E) (r : ℕ) :
    Nat.card {i : Fin h //
      (qLinearizedFinEquiv F E hh).symm
        (f.comp (qFrobPowLinearEquiv F E r).toLinearMap) i = 0} =
    Nat.card {i : Fin h //
      (qLinearizedFinEquiv F E hh).symm f i = 0} := by
  have : NeZero h := ⟨(hh ▸ Module.finrank_pos (R := F) (M := E)).ne'⟩
  rw [qLinearizedFinEquiv_symm_comp_qFrobPow hh f r]
  set r₀ : Fin h := ⟨r % h, Nat.mod_lt r (hh ▸ Module.finrank_pos)⟩
  refine Nat.card_congr
    { toFun := fun i ↦ ⟨i.val - r₀, i.property⟩
      invFun := fun j ↦ ⟨j.val + r₀, by simpa using j.property⟩
      left_inv := fun i ↦ Subtype.ext (sub_add_cancel i.val r₀)
      right_inv := fun j ↦ Subtype.ext (add_sub_cancel_right j.val r₀) }

/-- For every nonzero $F$-linear endomorphism $f : E \to_F E$, there exists $r : \mathbb{N}$ such
that the zeroth $q$-linearized coefficient of `f.comp (qFrobPowLinearEquiv F E r).toLinearMap` is
nonzero. -/
theorem exists_comp_qFrobPow_coeff_zero_ne_zero {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    {f : E →ₗ[F] E} (hf : f ≠ 0) :
    ∃ r : ℕ, (qLinearizedFinEquiv F E hh).symm
      (f.comp (qFrobPowLinearEquiv F E r).toLinearMap) ⟨0, hh ▸ Module.finrank_pos⟩ ≠ 0 := by
  have : NeZero h := ⟨(hh ▸ Module.finrank_pos (R := F) (M := E)).ne'⟩
  have hc_ne : (qLinearizedFinEquiv F E hh).symm f ≠ 0 :=
    fun h0 ↦ hf ((map_eq_zero_iff _ (qLinearizedFinEquiv F E hh).symm.injective).mp h0)
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hc_ne
  refine ⟨((-r₀ : Fin h) : ℕ), ?_⟩
  rw [qLinearizedFinEquiv_symm_comp_qFrobPow_fin hh f (-r₀)]
  simpa using hr₀

end FrobeniusShift

end FiniteField
