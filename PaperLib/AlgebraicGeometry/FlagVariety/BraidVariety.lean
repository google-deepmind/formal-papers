module

public import PaperLib.GroupTheory.Perm.Bruhat
public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Braid Generator Matrices, Affine Braid Varieties, and Positive Distinguished Subexpressions

Elementary type-$A$ braid matrices, affine braid varieties, and right-to-left Positive
Distinguished Subexpressions (PDS) with Case A / Case B decomposition.

## References

* Soyeon Kim, *Cluster automorphism group of braid varieties*, arXiv:2505.14889 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace BraidVariety

open TauCeti TauCeti.BraidGroup

universe u

section BraidMatrices

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Elementary $n \times n$ braid matrix $B_i(z)$ for `i : Fin (n - 1)` and `z : R`. -/
def braidGeneratorMatrix (i : Fin (n - 1)) (z : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if r = strand i ∧ c = strand i then z else
    if r = strand i ∧ c = strandSucc i then -1 else if r = strandSucc i ∧ c = strand i then 1
    else if r = strandSucc i ∧ c = strandSucc i then 0 else if r = c then 1 else 0

theorem braidGeneratorMatrix_def (i : Fin (n - 1)) (z : R) : braidGeneratorMatrix i z =
    Matrix.of fun r c ↦ if r = strand i ∧ c = strand i then z else
      if r = strand i ∧ c = strandSucc i then -1 else if r = strandSucc i ∧ c = strand i then 1
      else if r = strandSucc i ∧ c = strandSucc i then 0 else if r = c then 1 else 0 := by rfl

@[simp] theorem braidGeneratorMatrix_apply_strand_strand (i : Fin (n - 1)) (z : R) :
    braidGeneratorMatrix i z (strand i) (strand i) = z := by simp [braidGeneratorMatrix]

@[simp] theorem braidGeneratorMatrix_apply_strand_strandSucc (i : Fin (n - 1)) (z : R) :
    braidGeneratorMatrix i z (strand i) (strandSucc i) = -1 := by
  simp [braidGeneratorMatrix, (strand_ne_strandSucc i).symm]

@[simp] theorem braidGeneratorMatrix_apply_strandSucc_strand (i : Fin (n - 1)) (z : R) :
    braidGeneratorMatrix i z (strandSucc i) (strand i) = 1 := by
  simp [braidGeneratorMatrix, (strand_ne_strandSucc i).symm]

@[simp] theorem braidGeneratorMatrix_apply_strandSucc_strandSucc (i : Fin (n - 1)) (z : R) :
    braidGeneratorMatrix i z (strandSucc i) (strandSucc i) = 0 := by
  simp [braidGeneratorMatrix, (strand_ne_strandSucc i).symm]

theorem braidGeneratorMatrix_apply_of_ne {i : Fin (n - 1)} (z : R) {r c : Fin n}
    (hr₁ : r ≠ strand i) (hr₂ : r ≠ strandSucc i) : braidGeneratorMatrix i z r c =
      if r = c then 1 else 0 := by simp [braidGeneratorMatrix, hr₁, hr₂]

@[simp] theorem map_braidGeneratorMatrix {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1))
    (z : R) : (braidGeneratorMatrix i z).map f = braidGeneratorMatrix i (f z) := by
  ext r c; simp only [Matrix.map_apply, braidGeneratorMatrix, Matrix.of_apply]; split_ifs <;> simp

private theorem braidGeneratorMatrix_eq_transvections (i : Fin (n - 1)) (z : R) :
    braidGeneratorMatrix i z = Matrix.transvection (strand i) (strandSucc i) (z - 1) *
      Matrix.transvection (strandSucc i) (strand i) 1 *
      Matrix.transvection (strand i) (strandSucc i) (-1) := by
  simp only [Matrix.transvection, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same]
  ext r c; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, braidGeneratorMatrix,
    Matrix.of_apply, eq_comm (a := strand i), eq_comm (a := strandSucc i)]
  by_cases hr1 : r = strand i <;> by_cases hr2 : r = strandSucc i <;>
    by_cases hc1 : c = strand i <;> by_cases hc2 : c = strandSucc i <;>
    simp_all [(strand_ne_strandSucc i).symm]; ring

/-- Every elementary braid matrix $B_i(z)$ has determinant $1$. -/
@[simp] theorem det_braidGeneratorMatrix (i : Fin (n - 1)) (z : R) :
    (braidGeneratorMatrix i z).det = 1 := by
  have hne := strand_ne_strandSucc i
  rw [braidGeneratorMatrix_eq_transvections, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transvection_of_ne _ _ hne, Matrix.det_transvection_of_ne _ _ hne.symm,
    Matrix.det_transvection_of_ne _ _ hne, one_mul, one_mul]

/-- Elementary braid matrix $B_i(z)$ as an element of $\mathrm{GL}_n(R)$. -/
def braidGeneratorGL (i : Fin (n - 1)) (z : R) : GL (Fin n) R :=
  let t (a b : Fin n) (hab : a ≠ b) (c : R) : GL (Fin n) R :=
    ⟨Matrix.transvection a b c, Matrix.transvection a b (-c),
      by rw [Matrix.transvection_mul_transvection_same a b hab]; simp,
      by rw [Matrix.transvection_mul_transvection_same a b hab]; simp⟩
  t (strand i) (strandSucc i) (strand_ne_strandSucc i) (z - 1) *
    t (strandSucc i) (strand i) (strand_ne_strandSucc i).symm 1 *
    t (strand i) (strandSucc i) (strand_ne_strandSucc i) (-1)

@[simp] theorem coe_braidGeneratorGL (i : Fin (n - 1)) (z : R) :
    (braidGeneratorGL i z : Matrix (Fin n) (Fin n) R) = braidGeneratorMatrix i z := by
  rw [braidGeneratorGL, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
  exact (braidGeneratorMatrix_eq_transvections i z).symm

@[simp] theorem map_braidGeneratorGL {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1))
    (z : R) : Matrix.GeneralLinearGroup.map f (braidGeneratorGL i z) =
      braidGeneratorGL i (f z) := by
  ext r c; simpa only [Matrix.GeneralLinearGroup.map_apply, coe_braidGeneratorGL, Matrix.map_apply]
    using congrArg (fun M : Matrix (Fin n) (Fin n) S ↦ M r c) (map_braidGeneratorMatrix f i z)

/-- Braid word matrix $B_\beta(z) = \prod_p B_{\beta_p}(z_p)$ over `R`. -/
def braidWordMatrix (β : List (Fin (n - 1))) (z : Fin β.length → R) : Matrix (Fin n) (Fin n) R :=
  (List.ofFn fun p : Fin β.length ↦ braidGeneratorMatrix β[p] (z p)).prod

theorem braidWordMatrix_def (β : List (Fin (n - 1))) (z : Fin β.length → R) :
    braidWordMatrix β z =
      (List.ofFn fun p : Fin β.length ↦ braidGeneratorMatrix β[p] (z p)).prod := by rfl

@[simp] theorem braidWordMatrix_nil (z : Fin ([] : List (Fin (n - 1))).length → R) :
    braidWordMatrix [] z = 1 := by simp [braidWordMatrix]

theorem braidWordMatrix_cons (i : Fin (n - 1)) (β : List (Fin (n - 1)))
    (z : Fin (i :: β).length → R) : braidWordMatrix (i :: β) z = braidGeneratorMatrix i
      (z ⟨0, Nat.succ_pos _⟩) * braidWordMatrix β (fun p ↦ z p.succ) := by
  simp [braidWordMatrix, List.ofFn_succ]

/-- Every braid word matrix $B_\beta(z)$ has determinant $1$. -/
@[simp] theorem det_braidWordMatrix (β : List (Fin (n - 1))) (z : Fin β.length → R) :
    (braidWordMatrix β z).det = 1 := by
  rw [braidWordMatrix, ← Matrix.coe_detMonoidHom, map_list_prod, List.map_ofFn]
  exact List.prod_eq_one fun _ h ↦ by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h; simp

/-- Braid word matrix $B_\beta(z)$ as an element of $\mathrm{GL}_n(R)$. -/
def braidWordGL (β : List (Fin (n - 1))) (z : Fin β.length → R) : GL (Fin n) R :=
  (List.ofFn fun p : Fin β.length ↦ braidGeneratorGL β[p] (z p)).prod

theorem braidWordGL_def (β : List (Fin (n - 1))) (z : Fin β.length → R) :
    braidWordGL β z = (List.ofFn fun p : Fin β.length ↦ braidGeneratorGL β[p] (z p)).prod := by rfl

@[simp] theorem coe_braidWordGL (β : List (Fin (n - 1))) (z : Fin β.length → R) :
    (braidWordGL β z : Matrix (Fin n) (Fin n) R) = braidWordMatrix β z := by
  rw [braidWordGL, braidWordMatrix, ← Units.coeHom_apply, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun _ ↦ coe_braidGeneratorGL _ _))

@[simp] theorem braidWordGL_nil (z : Fin ([] : List (Fin (n - 1))).length → R) :
    braidWordGL [] z = 1 := by simp [braidWordGL]

theorem braidWordGL_cons (i : Fin (n - 1)) (β : List (Fin (n - 1)))
    (z : Fin (i :: β).length → R) : braidWordGL (i :: β) z = braidGeneratorGL i
      (z ⟨0, Nat.succ_pos _⟩) * braidWordGL β (fun p ↦ z p.succ) := by
  simp [braidWordGL, List.ofFn_succ]

@[simp] theorem map_braidWordGL {S : Type*} [CommRing S] (f : R →+* S) (β : List (Fin (n - 1)))
    (z : Fin β.length → R) :
    Matrix.GeneralLinearGroup.map f (braidWordGL β z) = braidWordGL β (f ∘ z) := by
  rw [braidWordGL, braidWordGL, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun p ↦ map_braidGeneratorGL f β[p] (z p)))

end BraidMatrices

section BraidVarietyDef

/-- Reduced word predicate for `w : Equiv.Perm (Fin n)` in `TauCeti.permCoxeterSystem n`. -/
def IsReducedWordFor {n : ℕ} (σ : List (Fin (n - 1))) (w : Equiv.Perm (Fin n)) : Prop :=
  (permCoxeterSystem n).IsReduced σ ∧ (permCoxeterSystem n).wordProd σ = w

theorem isReducedWordFor_iff {n : ℕ} (σ : List (Fin (n - 1))) (w : Equiv.Perm (Fin n)) :
    IsReducedWordFor σ w ↔
      (permCoxeterSystem n).IsReduced σ ∧ (permCoxeterSystem n).wordProd σ = w := Iff.rfl

/-- Every permutation `w : Equiv.Perm (Fin n)` admits a reduced simple-transposition word. -/
theorem exists_reducedWordFor {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ∃ σ : List (Fin (n - 1)), IsReducedWordFor σ w := by
  obtain ⟨σ, hred, rfl⟩ := (permCoxeterSystem n).exists_isReduced w; exact ⟨σ, hred, rfl⟩

/-- Universal invertible matrix $w_0^{-1} B_{\beta \cdot \sigma}(z) \in \mathrm{GL}_n(R)$. -/
def braidVarietyMatrix (n : ℕ) {R : Type*} [CommRing R] (β σ : List (Fin (n - 1)))
    (z : Fin (β.length + σ.length) → R) : GL (Fin n) R :=
  (permutationGL (k := R) Fin.revPerm)⁻¹ *
    braidWordGL (β ++ σ) (z ∘ Fin.cast List.length_append)

theorem braidVarietyMatrix_def (n : ℕ) {R : Type*} [CommRing R] (β σ : List (Fin (n - 1)))
    (z : Fin (β.length + σ.length) → R) : braidVarietyMatrix n β σ z =
      (permutationGL (k := R) Fin.revPerm)⁻¹ *
        braidWordGL (β ++ σ) (z ∘ Fin.cast List.length_append) := by rfl

@[simp] theorem map_braidVarietyMatrix {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (β σ : List (Fin (n - 1))) (z : Fin (β.length + σ.length) → R) :
    Matrix.GeneralLinearGroup.map f (braidVarietyMatrix n β σ z) =
      braidVarietyMatrix n β σ (f ∘ z) := by
  simp only [braidVarietyMatrix, map_mul, map_inv, map_permutationGL, map_braidWordGL]; rfl

/-- Ideal of strictly lower entries $(r > c)$ of $w_0^{-1} B_{\beta \cdot \sigma}(X)$. -/
noncomputable def braidVarietyIdeal (k : Type*) [CommRing k] {n : ℕ} (β σ : List (Fin (n - 1))) :
    Ideal (MvPolynomial (Fin (β.length + σ.length)) k) :=
  Ideal.span { p | ∃ (r c : Fin n), c < r ∧
    p = (braidVarietyMatrix n β σ (MvPolynomial.X (R := k)) : Matrix (Fin n) (Fin n) _) r c }

theorem braidVarietyIdeal_def (k : Type*) [CommRing k] {n : ℕ} (β σ : List (Fin (n - 1))) :
    braidVarietyIdeal k β σ = Ideal.span { p | ∃ (r c : Fin n), c < r ∧
      p = (braidVarietyMatrix n β σ (MvPolynomial.X (R := k)) :
        Matrix (Fin n) (Fin n) _) r c } := by rfl

/-- Coordinate ring $k[z] / I_{\beta, \sigma}$ of the affine braid variety. -/
noncomputable abbrev braidVarietyCoordRing (k : Type*) [CommRing k] {n : ℕ}
    (β σ : List (Fin (n - 1))) :=
  MvPolynomial (Fin (β.length + σ.length)) k ⧸ braidVarietyIdeal k β σ

/-- Affine braid variety scheme $\mathrm{Spec}(k[z] / I_{\beta, \sigma})$. -/
noncomputable def braidVarietyScheme (k : Type u) [CommRing k] {n : ℕ} (β σ : List (Fin (n - 1))) :
    AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of (braidVarietyCoordRing k β σ)))

theorem braidVarietyScheme_def (k : Type u) [CommRing k] {n : ℕ} (β σ : List (Fin (n - 1))) :
    braidVarietyScheme k β σ = AlgebraicGeometry.Scheme.Spec.obj
      (Opposite.op (CommRingCat.of (braidVarietyCoordRing k β σ))) := by rfl

/-- $R$-valued points of the affine braid variety over a commutative $k$-algebra $R$. -/
def braidVarietyPoints (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (β σ : List (Fin (n - 1))) : Set (Fin (β.length + σ.length) → R) :=
  { z | (Matrix.GeneralLinearGroup.map (algebraMap k R)
        (permutationGL (k := k) Fin.revPerm))⁻¹ *
      braidWordGL (β ++ σ) (z ∘ Fin.cast List.length_append) ∈ upperTriangularGroup (Fin n) R }

@[simp] theorem mem_braidVarietyPoints_iff {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} {β σ : List (Fin (n - 1))} {z : Fin (β.length + σ.length) → R} :
    z ∈ braidVarietyPoints k R β σ ↔
      braidVarietyMatrix n β σ z ∈ upperTriangularGroup (Fin n) R := by
  simp only [braidVarietyPoints, Set.mem_ofPred_eq, map_permutationGL, braidVarietyMatrix]

/-- Characterization of $R$-points via vanishing on `braidVarietyIdeal`. -/
theorem mem_braidVarietyPoints_iff_eval_ideal {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] {n : ℕ} {β σ : List (Fin (n - 1))} {z : Fin (β.length + σ.length) → R} :
    z ∈ braidVarietyPoints k R β σ ↔ ∀ p ∈ braidVarietyIdeal k β σ, MvPolynomial.aeval z p = 0 := by
  rw [mem_braidVarietyPoints_iff, UpperTriangularGroup.mem_iff, braidVarietyIdeal_def]
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (β.length + σ.length)) k) :=
    (braidVarietyMatrix n β σ (MvPolynomial.X (R := k)) : GL (Fin n) _)
  rw [show (∀ p ∈ Ideal.span { p | ∃ (r c : Fin n), c < r ∧ p = M r c }, MvPolynomial.aeval z p = 0)
      ↔ ∀ r c, c < r → MvPolynomial.aeval z (M r c) = 0 from
    ⟨fun h r c hcr ↦ h _ (Ideal.subset_span ⟨r, c, hcr, rfl⟩), fun h p hp ↦
      RingHom.mem_ker.mp (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := k) z).toRingHom)
        |>.mpr (by rintro _ ⟨r, c, hcr, rfl⟩; exact RingHom.mem_ker.mpr (h r c hcr)) hp)⟩]
  refine forall_congr' fun r ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  have hm := map_braidVarietyMatrix (MvPolynomial.aeval (R := k) z).toRingHom β σ MvPolynomial.X
  rw [show ((MvPolynomial.aeval (R := k) z).toRingHom ∘ MvPolynomial.X) = z by ext p; simp] at hm
  have he := congrArg (fun g : GL (Fin n) R ↦ (g : Matrix (Fin n) (Fin n) R) r c) hm
  rw [Matrix.GeneralLinearGroup.map_apply] at he
  change _ ↔ (MvPolynomial.aeval (R := k) z).toRingHom (M r c) = 0; rw [he]

/-- Functor-of-points equivalence `braidVarietyPoints k R β σ ≃ (coordRing →ₐ[k] R)`. -/
noncomputable def braidVarietyPointsEquivAlgHom (k R : Type*) [CommRing k] [CommRing R]
    [Algebra k R] {n : ℕ} (β σ : List (Fin (n - 1))) :
    braidVarietyPoints k R β σ ≃ (braidVarietyCoordRing k β σ →ₐ[k] R) where
  toFun z := Ideal.Quotient.liftₐ (braidVarietyIdeal k β σ) (MvPolynomial.aeval z.val)
    (fun _ hp ↦ mem_braidVarietyPoints_iff_eval_ideal.mp z.property _ hp)
  invFun φ := ⟨fun p ↦ φ (Ideal.Quotient.mkₐ k _ (MvPolynomial.X p)),
    mem_braidVarietyPoints_iff_eval_ideal.mpr fun p hp ↦ by
      rw [show MvPolynomial.aeval (fun q ↦ φ (Ideal.Quotient.mkₐ k _ (MvPolynomial.X q))) =
          φ.comp (Ideal.Quotient.mkₐ k (braidVarietyIdeal k β σ)) by ext q; simp,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp,
        map_zero]⟩
  left_inv z := Subtype.ext <| funext fun p ↦ by
    dsimp only; rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]
  right_inv φ := Ideal.Quotient.algHom_ext k <| by rw [Ideal.Quotient.liftₐ_comp]; ext p; simp

@[simp] theorem braidVarietyPointsEquivAlgHom_apply_mk (k R : Type*) [CommRing k] [CommRing R]
    [Algebra k R] {n : ℕ} (β σ : List (Fin (n - 1))) (z : braidVarietyPoints k R β σ)
    (p : MvPolynomial (Fin (β.length + σ.length)) k) : braidVarietyPointsEquivAlgHom k R β σ z
      (Ideal.Quotient.mk _ p) = MvPolynomial.aeval z.val p := by rfl

@[simp] theorem braidVarietyPointsEquivAlgHom_symm_apply (k R : Type*) [CommRing k] [CommRing R]
    [Algebra k R] {n : ℕ} (β σ : List (Fin (n - 1))) (φ : braidVarietyCoordRing k β σ →ₐ[k] R)
    (p : Fin (β.length + σ.length)) : ((braidVarietyPointsEquivAlgHom k R β σ).symm φ).val p =
      φ (Ideal.Quotient.mk _ (MvPolynomial.X p)) := by rfl

end BraidVarietyDef

section PDS

variable {n : ℕ}

/-- Right-hand downward Demazure step along simple index `i : Fin (n - 1)`. -/
def demazureStepRight (v : Equiv.Perm (Fin n)) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  if v (strandSucc i) < v (strand i) then v * transposition i else v

theorem demazureStepRight_def (v : Equiv.Perm (Fin n)) (i : Fin (n - 1)) : demazureStepRight v i =
    if v (strandSucc i) < v (strand i) then v * transposition i else v := by rfl

/-- Coxeter-descent reformulation of `demazureStepRight`. -/
theorem demazureStepRight_eq_coxeter (v : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    [Decidable ((permCoxeterSystem n).IsRightDescent v i)] : demazureStepRight v i =
      if (permCoxeterSystem n).IsRightDescent v i then
        v * (permCoxeterSystem n).simple i else v := by
  simp only [demazureStepRight, isRightDescent_permCoxeterSystem_iff, permCoxeterSystem_simple]

@[simp] theorem demazureStepRight_of_isRightDescent {v : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsRightDescent v i) : demazureStepRight v i = v * transposition i :=
  by simp [demazureStepRight, isRightDescent_permCoxeterSystem_iff.mp h]

@[simp] theorem demazureStepRight_of_not_isRightDescent {v : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬ (permCoxeterSystem n).IsRightDescent v i) : demazureStepRight v i = v := by
  simp [demazureStepRight, isRightDescent_permCoxeterSystem_iff.not.mp h]

@[simp] theorem demazureStepRight_one (i : Fin (n - 1)) :
    demazureStepRight (1 : Equiv.Perm (Fin n)) i = 1 :=
  demazureStepRight_of_not_isRightDescent ((permCoxeterSystem n).not_isRightDescent_one i)

/-- Right-to-left PDS permutation sequence $(w_0, \dots, w_m)$ from $w_m = u$ along $\beta$. -/
def pdsPerms (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) : List (Equiv.Perm (Fin n)) :=
  β.scanr (fun i v ↦ demazureStepRight v i) u

theorem pdsPerms_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    pdsPerms u β = β.scanr (fun i v ↦ demazureStepRight v i) u := by rfl

@[simp] theorem length_pdsPerms (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    (pdsPerms u β).length = β.length + 1 := List.length_scanr

@[simp] theorem pdsPerms_nil (u : Equiv.Perm (Fin n)) : pdsPerms u [] = [u] := List.scanr_nil

@[simp] theorem pdsPerms_ne_nil (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    pdsPerms u β ≠ [] := List.scanr_ne_nil

/-- Final (leftmost) permutation $w_0$ of the right-to-left PDS sequence. -/
def pdsHead (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (pdsPerms u β).head!

theorem pdsHead_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    pdsHead u β = (pdsPerms u β).head! := by rfl

theorem pdsHead_eq_foldr (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    pdsHead u β = β.foldr (fun i v ↦ demazureStepRight v i) u := by
  have h := List.head?_scanr (f := fun i v ↦ demazureStepRight v i) (b := u) (l := β)
  rw [pdsHead, pdsPerms]; cases hs : β.scanr (fun i v ↦ demazureStepRight v i) u with
  | nil => exact absurd hs List.scanr_ne_nil | cons _ _ => rw [hs] at h; injection h

@[simp] theorem pdsHead_nil (u : Equiv.Perm (Fin n)) :
    pdsHead u [] = u := by simp [pdsHead_eq_foldr]

@[simp] theorem pdsHead_cons (u : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (β : List (Fin (n - 1))) :
    pdsHead u (i :: β) = demazureStepRight (pdsHead u β) i := by simp [pdsHead_eq_foldr]

@[simp] theorem pdsPerms_cons (u : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (β : List (Fin (n - 1))) :
    pdsPerms u (i :: β) = pdsHead u (i :: β) :: pdsPerms u β := by
  rw [pdsPerms, List.scanr_cons, ← pdsPerms, ← pdsHead_eq_foldr, pdsHead_cons]

@[simp] theorem getElem_pdsPerms_zero (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (h : 0 < (pdsPerms u β).length := by simp) : (pdsPerms u β)[0]'h = pdsHead u β := by
  simp only [pdsPerms, List.getElem_scanr_zero, pdsHead_eq_foldr]

@[simp] theorem getElem_pdsPerms_last (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (h : β.length < (pdsPerms u β).length := by simp) : (pdsPerms u β)[β.length]'h = u := by
  simp only [pdsPerms, List.getElem_scanr, List.drop_length, List.foldr_nil]

theorem getElem_pdsPerms (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (k : ℕ)
    (hk : k < (pdsPerms u β).length) : (pdsPerms u β)[k]'hk = pdsHead u (β.drop k) := by
  simp only [pdsPerms, List.getElem_scanr, pdsHead_eq_foldr]

theorem getElem_pdsPerms_succ (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (j : Fin β.length) :
    (pdsPerms u β)[j.val]'(by rw [length_pdsPerms]; omega) =
      demazureStepRight ((pdsPerms u β)[j.val + 1]'(by rw [length_pdsPerms]; omega)) β[j] := by
  rw [getElem_pdsPerms, getElem_pdsPerms, List.drop_eq_getElem_cons j.isLt, pdsHead_cons]; rfl

/-- `u` occurs as a subword of `β` iff the right-to-left PDS sequence reaches `1`. -/
def IsSubword (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) : Prop := pdsHead u β = 1

theorem isSubword_iff (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    IsSubword u β ↔ pdsHead u β = 1 := Iff.rfl

/-- Decidability of `IsSubword` from equality in `Equiv.Perm (Fin n)`. -/
instance instDecidableIsSubword (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    Decidable (IsSubword u β) := inferInstanceAs (Decidable (pdsHead u β = 1))

/-- Bridge predicate at position `p : Fin β.length`: `true` when $w_p = w_{p+1}$. -/
def isBridge (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (p : Fin β.length) : Bool :=
  decide ((pdsPerms u β)[p.val]'(by rw [length_pdsPerms]; omega) =
    (pdsPerms u β)[p.val + 1]'(by rw [length_pdsPerms]; omega))

theorem isBridge_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (p : Fin β.length) :
    isBridge u β p = decide ((pdsPerms u β)[p.val]'(by rw [length_pdsPerms]; omega) =
      (pdsPerms u β)[p.val + 1]'(by rw [length_pdsPerms]; omega)) := by rfl

theorem isBridge_iff_eq (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (p : Fin β.length) :
    isBridge u β p = true ↔ (pdsPerms u β)[p.val]'(by rw [length_pdsPerms]; omega) =
      (pdsPerms u β)[p.val + 1]'(by rw [length_pdsPerms]; omega) := by simp [isBridge]

/-- A position `p` is a bridge iff $\beta_p$ is not a right descent of $w_{p+1}$. -/
theorem isBridge_iff_not_isRightDescent (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) : isBridge u β p = true ↔ ¬ (permCoxeterSystem n).IsRightDescent
      ((pdsPerms u β)[p.val + 1]'(by rw [length_pdsPerms]; omega)) β[p] := by
  classical
  rw [isBridge_iff_eq, getElem_pdsPerms_succ]; set v := (pdsPerms u β)[p.val + 1]'_
  rw [demazureStepRight_eq_coxeter]; split_ifs with h
  · refine iff_of_false (fun heq ↦ ?_) (not_not.mpr h)
    have hl := congrArg (permCoxeterSystem n).length
      (by simpa [← mul_assoc] using congrArg (v⁻¹ * ·) heq)
    rw [← permCoxeterSystem_simple, (permCoxeterSystem n).length_simple,
      (permCoxeterSystem n).length_one] at hl; omega
  · exact iff_of_true rfl h

theorem isBridge_eq_false_iff_isRightDescent (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) : isBridge u β p = false ↔ (permCoxeterSystem n).IsRightDescent
      ((pdsPerms u β)[p.val + 1]'(by rw [length_pdsPerms]; omega)) β[p] := by
  rw [Bool.eq_false_iff, ne_eq, isBridge_iff_not_isRightDescent, not_not]

private theorem transposition_mul_cancel_left (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    transposition i * (transposition i * w) = w := by simp [← mul_assoc]

private theorem isLeftDescent_transposition (i : Fin (n - 1)) :
    (permCoxeterSystem n).IsLeftDescent (transposition i) i := by
  simp [(permCoxeterSystem n).isLeftDescent_iff, ← permCoxeterSystem_simple]

private theorem not_isLeftDescent_simple_mul {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hw : (permCoxeterSystem n).IsLeftDescent w i) :
    ¬ (permCoxeterSystem n).IsLeftDescent (transposition i * w) i := by
  simpa [permCoxeterSystem_simple] using
    (permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul.mp hw

private theorem not_isLeftDescent_pdsHead {v : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hv : ¬ (permCoxeterSystem n).IsLeftDescent v i) (γ : List (Fin (n - 1))) :
    ¬ (permCoxeterSystem n).IsLeftDescent (pdsHead v γ) i := by
  induction γ with | nil => simpa using hv | cons j γ ih =>
    rw [pdsHead_cons]; by_cases hj : (permCoxeterSystem n).IsRightDescent (pdsHead v γ) j
    · rw [demazureStepRight_of_isRightDescent hj]; intro hd
      have htri := (permCoxeterSystem n).length_mul_le ((permCoxeterSystem n).simple i *
        (pdsHead v γ * transposition j)) ((permCoxeterSystem n).simple j)
      have h1 := (permCoxeterSystem n).isLeftDescent_iff.mp hd
      have h2 := (permCoxeterSystem n).isRightDescent_iff.mp hj
      have h3 := (permCoxeterSystem n).not_isLeftDescent_iff.mp ih
      rw [(permCoxeterSystem n).length_simple] at htri
      simp only [permCoxeterSystem_simple, mul_assoc, transposition_mul_self,
        mul_one] at htri h1 h2 h3
      omega
    · rwa [demazureStepRight_of_not_isRightDescent hj]

private theorem demazureStepRight_simple_mul_cases {v : Equiv.Perm (Fin n)} {i j : Fin (n - 1)}
    (hv : ¬ (permCoxeterSystem n).IsLeftDescent v i) :
    demazureStepRight (transposition i * v) j = transposition i * demazureStepRight v j ∨
      demazureStepRight (transposition i * v) j = demazureStepRight v j := by
  have h2 := (permCoxeterSystem n).not_isLeftDescent_iff.mp hv
  by_cases hj : (permCoxeterSystem n).IsRightDescent v j
  · left; have h1 := (permCoxeterSystem n).isRightDescent_iff.mp hj
    have htri := (permCoxeterSystem n).length_mul_le ((permCoxeterSystem n).simple i)
      (v * (permCoxeterSystem n).simple j)
    have hstep := (permCoxeterSystem n).length_mul_simple (transposition i * v) j
    rw [(permCoxeterSystem n).length_simple, ← mul_assoc] at htri
    simp only [permCoxeterSystem_simple] at h1 h2 htri hstep
    rw [demazureStepRight_of_isRightDescent ((permCoxeterSystem n).isRightDescent_iff.mpr
      (by rw [permCoxeterSystem_simple]; omega)), demazureStepRight_of_isRightDescent hj,
      mul_assoc]
  · by_cases hd : (permCoxeterSystem n).IsRightDescent (transposition i * v) j
    · right; rw [demazureStepRight_of_isRightDescent hd, demazureStepRight_of_not_isRightDescent hj]
      have h1 := (permCoxeterSystem n).not_isRightDescent_iff.mp hj
      have h3 := (permCoxeterSystem n).isRightDescent_iff.mp hd
      simp only [permCoxeterSystem_simple] at h1 h2 h3
      have hcomm := (permCoxeterSystem n).simple_mul_eq_mul_simple_of_length_eq (i := i) (j := j)
        (w := v) (by simpa [permCoxeterSystem_simple] using by omega)
        (by simpa [permCoxeterSystem_simple] using h2.trans h1.symm)
      simp only [permCoxeterSystem_simple] at hcomm; simp [hcomm, mul_assoc]
    · left; simp [hd, hj]

private theorem pdsHead_simple_mul_dichotomy {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hw : ¬ (permCoxeterSystem n).IsLeftDescent w i) (γ : List (Fin (n - 1))) :
    pdsHead (transposition i * w) γ = transposition i * pdsHead w γ ∨
      pdsHead (transposition i * w) γ = pdsHead w γ := by
  induction γ with | nil => left; simp | cons j γ ih =>
    rw [pdsHead_cons, pdsHead_cons]; rcases ih with h | h
    · rw [h]; exact demazureStepRight_simple_mul_cases (not_isLeftDescent_pdsHead hw γ)
    · right; rw [h]

private theorem pdsHead_eq_transposition_props {u : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    {γ : List (Fin (n - 1))} (hhead : pdsHead u γ = transposition i) :
    (permCoxeterSystem n).IsLeftDescent u i ∧ IsSubword (transposition i * u) γ ∧ ∀ k : ℕ,
      pdsHead u (γ.drop k) = transposition i * pdsHead (transposition i * u) (γ.drop k) := by
  have hleft : (permCoxeterSystem n).IsLeftDescent u i := by
    by_contra hn; exact not_isLeftDescent_pdsHead hn γ (hhead ▸ isLeftDescent_transposition i)
  have hu' := not_isLeftDescent_simple_mul hleft
  have hdich : ∀ k, pdsHead u (γ.drop k) =
      transposition i * pdsHead (transposition i * u) (γ.drop k) := fun k ↦ by
    rcases pdsHead_simple_mul_dichotomy hu' (γ.drop k) with hg | hb
    · rwa [transposition_mul_cancel_left] at hg
    · exfalso; rw [transposition_mul_cancel_left] at hb
      have heq : pdsHead u γ = pdsHead (transposition i * u) γ := by
        rw [← List.take_append_drop k γ, pdsHead_eq_foldr, List.foldr_append, pdsHead_eq_foldr,
          List.foldr_append, ← pdsHead_eq_foldr u _, ← pdsHead_eq_foldr (transposition i * u) _, hb]
      exact not_isLeftDescent_pdsHead hu' γ (heq ▸ hhead ▸ isLeftDescent_transposition i)
  have hsub' : IsSubword (transposition i * u) γ := by
    have h0 := hdich 0; rw [List.drop_zero, hhead] at h0
    simpa [IsSubword, transposition_mul_cancel_left] using (congrArg (transposition i * ·) h0).symm
  exact ⟨hleft, hsub', hdich⟩

private theorem bruhatLE_of_bruhatLE_simple_mul_of_not_isLeftDescent
    {u w : Equiv.Perm (Fin n)} {i : Fin (n - 1)} (hu : ¬ (permCoxeterSystem n).IsLeftDescent u i)
    (hle : (permCoxeterSystem n).BruhatLE u ((permCoxeterSystem n).simple i * w)) :
    (permCoxeterSystem n).BruhatLE u w := by
  obtain ⟨α, hα, hαp⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [hαp, ← (permCoxeterSystem n).wordProd_cons] at hle
  obtain ⟨σ, hσ, hσp, hσl⟩ := hle.exists_sublist_wordProd_eq_length_eq (i :: α) rfl
  cases hσ with
  | cons _ hσα => rw [hαp, ← hσp]; exact (permCoxeterSystem n).bruhatLE_wordProd_of_sublist hα hσα
  | cons_cons _ hσα =>
    exfalso; rename_i σ'; have hle' := (permCoxeterSystem n).length_wordProd_le σ'
    rw [show (permCoxeterSystem n).wordProd σ' = (permCoxeterSystem n).simple i * u by
      rw [← hσp, (permCoxeterSystem n).wordProd_cons,
        (permCoxeterSystem n).simple_mul_simple_cancel_left],
      (permCoxeterSystem n).not_isLeftDescent_iff.mp hu] at hle'
    rw [List.length_cons] at hσl; omega

/-- Subword equivalence: `IsSubword u β` holds iff $u \le \delta(\beta)$ in Bruhat order. -/
theorem isSubword_iff_bruhatLE_demazureProd (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) :
    IsSubword u β ↔ (permCoxeterSystem n).BruhatLE u ((permCoxeterSystem n).demazureProd β) := by
  induction β generalizing u with | nil => simp [IsSubword] | cons i β ih =>
    constructor
    · intro hsub; rw [isSubword_iff, pdsHead_cons] at hsub
      by_cases hr : (permCoxeterSystem n).IsRightDescent (pdsHead u β) i
      · rw [demazureStepRight_of_isRightDescent hr] at hsub
        have hi : pdsHead u β = transposition i := by
          simpa [mul_assoc, transposition_mul_self] using congrArg (· * transposition i) hsub
        have hle := ((ih _).mp (pdsHead_eq_transposition_props hi).2.1).trans
          ((permCoxeterSystem n).bruhatLE_demazureProd_cons i β)
        simpa [permCoxeterSystem_simple, transposition_mul_cancel_left] using
          hle.simple_mul_of_isLeftDescent i
            ((permCoxeterSystem n).isLeftDescent_demazureProd_cons i β)
      · rw [demazureStepRight_of_not_isRightDescent hr] at hsub
        exact ((ih u).mp hsub).trans ((permCoxeterSystem n).bruhatLE_demazureProd_cons i β)
    · intro hle
      have hsn (w : Equiv.Perm (Fin n)) (hw : ¬ (permCoxeterSystem n).IsLeftDescent w i)
          (hwle : (permCoxeterSystem n).BruhatLE w ((permCoxeterSystem n).demazureProd (i :: β))) :
          IsSubword w β := (ih w).mpr <| by
        by_cases hd : (permCoxeterSystem n).IsLeftDescent ((permCoxeterSystem n).demazureProd β) i
        · rwa [(permCoxeterSystem n).demazureProd_cons_of_isLeftDescent hd] at hwle
        · rw [(permCoxeterSystem n).demazureProd_cons_of_not_isLeftDescent hd] at hwle
          exact bruhatLE_of_bruhatLE_simple_mul_of_not_isLeftDescent hw hwle
      by_cases hu : (permCoxeterSystem n).IsLeftDescent u i
      · have hu' := not_isLeftDescent_simple_mul hu
        have hsub' := hsn _ hu' <| by
          simpa [permCoxeterSystem_simple] using hle.simple_mul_of_isLeftDescent i
            ((permCoxeterSystem n).isLeftDescent_demazureProd_cons i β)
        rw [isSubword_iff] at hsub'
        have hr : (permCoxeterSystem n).IsRightDescent (transposition i) i := by
          simp [(permCoxeterSystem n).isRightDescent_iff, ← permCoxeterSystem_simple]
        rcases pdsHead_simple_mul_dichotomy hu' β with heq | heq <;>
          simp only [transposition_mul_cancel_left, hsub', mul_one] at heq
        · simp [isSubword_iff, heq, hr]
        · simp [isSubword_iff, heq]
      · rw [isSubword_iff, pdsHead_cons, hsn u hu hle, demazureStepRight_one]

/-- **Case B PDS Decomposition Theorem**. -/
theorem pds_caseB {u : Equiv.Perm (Fin n)} {i : Fin (n - 1)} {β' : List (Fin (n - 1))}
    (hsub : IsSubword u (i :: β')) (hb : isBridge u (i :: β') ⟨0, Nat.succ_pos _⟩ = true) :
    IsSubword u β' ∧ pdsPerms u (i :: β') = pdsHead u β' :: pdsPerms u β' ∧
      ∀ p : Fin β'.length, isBridge u (i :: β') p.succ = isBridge u β' p := by
  have heq := (isBridge_iff_eq u (i :: β') ⟨0, Nat.succ_pos _⟩).mp hb
  simp only [getElem_pdsPerms_zero, pdsPerms_cons, List.getElem_cons_succ] at heq
  have htail : IsSubword u β' := by rwa [isSubword_iff, ← heq]
  exact ⟨htail, by rw [pdsPerms_cons, hsub, htail], fun p ↦ by simp [isBridge, pdsPerms_cons]⟩

/-- **Case A PDS Decomposition Theorem**. -/
theorem pds_caseA {u : Equiv.Perm (Fin n)} {i : Fin (n - 1)} {β' : List (Fin (n - 1))}
    (hsub : IsSubword u (i :: β')) (hb : isBridge u (i :: β') ⟨0, Nat.succ_pos _⟩ = false) :
    pdsHead u β' = transposition i ∧ (permCoxeterSystem n).IsLeftDescent u i ∧
      IsSubword (transposition i * u) β' ∧
      (∀ k : Fin (β'.length + 1),
        (pdsPerms u (i :: β'))[k.val + 1]'(by rw [length_pdsPerms]; simp; omega) =
          transposition i *
            (pdsPerms (transposition i * u) β')[k.val]'(by rw [length_pdsPerms]; omega)) ∧
      (∀ p : Fin β'.length, isBridge u (i :: β') p.succ = isBridge (transposition i * u) β' p) := by
  have hr : (permCoxeterSystem n).IsRightDescent (pdsHead u β') i := by
    simpa [pdsPerms_cons] using
      (isBridge_eq_false_iff_isRightDescent u (i :: β') ⟨0, Nat.succ_pos _⟩).mp hb
  have hhead : pdsHead u β' = transposition i := by
    have h1 : pdsHead u β' * transposition i = 1 := by
      simpa [isSubword_iff, pdsHead_cons, demazureStepRight_of_isRightDescent hr] using hsub
    simpa [mul_assoc, transposition_mul_self] using congrArg (· * transposition i) h1
  obtain ⟨hleft, hsub', hdich⟩ := pdsHead_eq_transposition_props hhead
  have hsucc : ∀ k : Fin (β'.length + 1),
      (pdsPerms u (i :: β'))[k.val + 1]'(by rw [length_pdsPerms]; simp; omega) =
        transposition i *
          (pdsPerms (transposition i * u) β')[k.val]'(by rw [length_pdsPerms]; omega) := fun k ↦ by
    simpa only [pdsPerms_cons, List.getElem_cons_succ, getElem_pdsPerms] using hdich k.val
  refine ⟨hhead, hleft, hsub', hsucc, fun p ↦ Bool.eq_iff_iff.mpr ?_⟩
  simp only [isBridge_iff_eq, Fin.val_succ]
  rw [hsucc ⟨p.val, by omega⟩, hsucc ⟨p.val + 1, by omega⟩]; simp only [mul_right_inj]

/-- Step-down descent invariant along `IsSubword u β`. -/
theorem pds_step_invariant {u : Equiv.Perm (Fin n)} {β : List (Fin (n - 1))}
    (hsub : IsSubword u β) : (pdsPerms u β)[0]'(by rw [length_pdsPerms]; omega) = 1 ∧
      ∀ j : Fin β.length, (pdsPerms u β)[j.val]'(by rw [length_pdsPerms]; omega) =
        demazureStepRight ((pdsPerms u β)[j.val + 1]'(by rw [length_pdsPerms]; omega)) β[j] :=
  ⟨by simpa [isSubword_iff] using hsub, fun j ↦ getElem_pdsPerms_succ u β j⟩

end PDS

section Witnesses

/-- Concrete witness on $n = 2$ over $\mathbb{Q}$ for `u = 1`, `β = [0, 0]`, `σ = [0]`. -/
theorem braidVarietyPoints_finTwo_witness :
    IsReducedWordFor (n := 2) [0] (1⁻¹ * Fin.revPerm) ∧
      (![(1 : ℚ), 0, -1] : Fin 3 → ℚ) ∈ braidVarietyPoints ℚ ℚ (n := 2) [0, 0] [0] ∧
      (![(0 : ℚ), 0, 1] : Fin 3 → ℚ) ∉ braidVarietyPoints ℚ ℚ (n := 2) [0, 0] [0] := by
  let m2 (a b c d : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun r c' ↦ if r = 0 then (if c' = 0 then a else b) else (if c' = 0 then c else d)
  have hB (t : ℚ) : braidGeneratorMatrix (n := 2) 0 t = m2 t (-1) 1 0 := by
    have hs0 : strand (n := 2) 0 = 0 := Fin.ext (by simp)
    have hs1 : strandSucc (n := 2) 0 = 1 := Fin.ext (by simp)
    ext r c; fin_cases r <;> fin_cases c <;> simp [braidGeneratorMatrix, m2, hs0, hs1]
  have hP : ((permutationGL (k := ℚ) Fin.revPerm : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      m2 0 1 1 0 := by
    rw [permutationGL_coe]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, m2]
  have hPinv : (permutationGL (k := ℚ) (Fin.revPerm : Equiv.Perm (Fin 2)))⁻¹ =
      permutationGL (k := ℚ) (Fin.revPerm : Equiv.Perm (Fin 2)) := by
    rw [← map_inv, show (Fin.revPerm : Equiv.Perm (Fin 2))⁻¹ = Fin.revPerm by
      ext i; fin_cases i <;> simp]
  have hmat (z : Fin 3 → ℚ) : (braidVarietyMatrix 2 [0, 0] [0] z : Matrix (Fin 2) (Fin 2) ℚ) =
      m2 0 1 1 0 * (m2 (z 0) (-1) 1 0 * (m2 (z 1) (-1) 1 0 * m2 (z 2) (-1) 1 0)) := by
    simp only [braidVarietyMatrix, hPinv, Matrix.GeneralLinearGroup.coe_mul, hP, coe_braidWordGL,
      List.cons_append, List.nil_append, braidWordMatrix_cons, braidWordMatrix_nil, mul_one]
    simp [hB]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [CoxeterSystem.IsReduced, permCoxeterSystem_wordProd, List.map_singleton,
      List.prod_singleton, ← permCoxeterSystem_simple]
    simp [(permCoxeterSystem 2).length_simple (0 : Fin 1)]
  · rw [permCoxeterSystem_wordProd, List.map_singleton, List.prod_singleton]
    ext i; fin_cases i <;> simp [val_transposition_apply]
  · rw [mem_braidVarietyPoints_iff, UpperTriangularGroup.mem_iff, hmat]
    intro r c hcr; fin_cases r <;> fin_cases c <;> simp [m2, Matrix.mul_apply] at hcr ⊢
  · intro h; rw [mem_braidVarietyPoints_iff, UpperTriangularGroup.mem_iff] at h
    have h10 := h (i := 1) (j := 0) (by decide)
    rw [hmat] at h10; simp [m2, Matrix.mul_apply] at h10

/-- Concrete PDS witnesses in $\mathfrak{S}_4$: Case B on `u = s₂` and Case A on `u = s₂ s₁`. -/
theorem pds_finFour_witness :
    IsSubword (n := 4) (transposition 2) [2, 1, 0, 1, 2] ∧
      isBridge (n := 4) (transposition 2) [2, 1, 0, 1, 2] ⟨0, by decide⟩ = true ∧
      isBridge (n := 4) (transposition 2) [2, 1, 0, 1, 2] ⟨4, by decide⟩ = false ∧
      IsSubword (n := 4) (transposition 2 * transposition 1) [2, 1, 0, 1, 2] ∧
      isBridge (n := 4) (transposition 2 * transposition 1)
        [2, 1, 0, 1, 2] ⟨0, by decide⟩ = false := by
  have hd {v : Equiv.Perm (Fin 4)} {i : Fin 3} (h : (v (strandSucc i) : ℕ) < v (strand i)) :
      demazureStepRight v i = v * transposition i := by simp [demazureStepRight, Fin.lt_def.mpr h]
  have hb {v : Equiv.Perm (Fin 4)} {i : Fin 3} (h : (v (strand i) : ℕ) ≤ v (strandSucc i)) :
      demazureStepRight v i = v := by simp [demazureStepRight, not_lt.mpr (Fin.le_def.mpr h)]
  have s1 : demazureStepRight (n := 4) (transposition 2) 2 = 1 :=
    (hd (by simp)).trans (transposition_mul_self _)
  have s2 : demazureStepRight (n := 4) (transposition 2 * transposition 1) 2 =
      transposition 2 * transposition 1 := hb (by simp [val_transposition_apply])
  have s3 : demazureStepRight (n := 4) (transposition 2 * transposition 1) 1 = transposition 2 :=
    (hd (by simp [val_transposition_apply])).trans (mul_transposition_mul_self _ _)
  have s4 : demazureStepRight (n := 4) (transposition 2) 0 = transposition 2 :=
    hb (by simp [val_transposition_apply])
  have s5 : demazureStepRight (n := 4) (transposition 2) 1 = transposition 2 :=
    hb (by simp [val_transposition_apply])
  have h2ne : transposition (n := 4) 2 ≠ 1 := fun h ↦ by
    have := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ (strand 2) : ℕ)) h; simp at this
  refine ⟨by rw [isSubword_iff, pdsHead_eq_foldr]; simp [s1],
    by rw [isBridge_iff_eq]; simp [pdsPerms, List.scanr_cons, s1],
    by rw [Bool.eq_false_iff, ne_eq, isBridge_iff_eq]
       simp [pdsPerms, List.scanr_cons, s1, h2ne.symm],
    by rw [isSubword_iff, pdsHead_eq_foldr]; simp [s2, s3, s4, s5, s1],
    by rw [Bool.eq_false_iff, ne_eq, isBridge_iff_eq]
       simp [pdsPerms, List.scanr_cons, s2, s3, s4, s5, s1, h2ne.symm]⟩

end Witnesses

end BraidVariety

