module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsQuotient
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Algebra.Module.Torsion.Field

/-!
# Right Skew Derivations and Multi-Degree Grading on Nichols Algebras

This module develops two foundational tools for diagonal Nichols algebras `NicholsAlgebra q`
needed for Heckenberger's Weyl-groupoid reflection theorem:

1. **Right braided skew derivations** `r3Rsd q k` on `FreeAlgebra R I` and their
   descended counterparts `r3Nrsd q k` on `NicholsAlgebra q`, together with exact
   commutation `∂_k ∘ ∂_i^R = ∂_i^R ∘ ∂_k`, right-sided Woronowicz–Kharchenko radical maximality
   `nicholsRadical_maximal_right`, and injective subdiagram embeddings `nicholsSubmatrixHom`.
2. **Multi-degree `I →₀ ℕ` grading** `multiDegProj` on `FreeAlgebra R I`, multi-homogeneity of
   `nicholsRadical q`, descended projections `nicholsMultiDegProj`, multi-degree submodules
   `nicholsMultiDegSubmodule`, and finiteness of `nicholsSupport q` under `Module.Finite K`.
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace NicholsAlgebra

/-! ### 1. Right braided skew derivations and subdiagram embeddings -/

section RightSkewDerivations

variable {I R : Type*} [CommSemiring R]

/-- Upper-triangular `2 × 2` matrix algebra lift encoding the `k`-th right braided skew derivation
together with the identity and `rowTwist q k` on the diagonal. -/
@[no_expose] noncomputable def r3RsdLift (q : Matrix I I R) (k : I) :
    FreeAlgebra R I →ₐ[R] Matrix (Fin 2) (Fin 2) (FreeAlgebra R I) := by
  classical
  exact FreeAlgebra.lift R fun a ↦
    Matrix.of fun r s : Fin 2 ↦
      match r, s with
      | 0, 0 => FreeAlgebra.ι R a | 0, 1 => if a = k then 1 else 0
      | 1, 0 => 0 | 1, 1 => rowTwist q k (FreeAlgebra.ι R a)

/-- The `k`-th right braided skew derivation `∂_k^R` on `FreeAlgebra R I`, satisfying
`∂_k^R (u * v) = u * ∂_k^R v + ∂_k^R u * σ_k(v)`. -/
@[no_expose] noncomputable def r3Rsd (q : Matrix I I R) (k : I) :
    FreeAlgebra R I →ₗ[R] FreeAlgebra R I where
  toFun u := r3RsdLift q k u 0 1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private theorem r3_rsd_apply_eq_lift (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    r3Rsd q k u = r3RsdLift q k u 0 1 := rfl

private theorem r3_rsdLift_entries (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    r3RsdLift q k u 0 0 = u ∧
      r3RsdLift q k u 1 0 = 0 ∧ r3RsdLift q k u 1 1 = rowTwist q k u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal]
  | grade1 a => classical simp [r3RsdLift]
  | mul u v ihu ihv =>
    rcases ihu with ⟨hu00, hu10, hu11⟩; rcases ihv with ⟨hv00, hv10, hv11⟩
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨by rw [hu00, hv00, hv10, mul_zero, add_zero],
      by rw [hu10, zero_mul, hv10, mul_zero, add_zero],
      by rw [hu10, zero_mul, hu11, hv11, zero_add]⟩
  | add u v ihu ihv =>
    rcases ihu with ⟨hu00, hu10, hu11⟩; rcases ihv with ⟨hv00, hv10, hv11⟩
    simp [map_add, hu00, hu10, hu11, hv00, hv10, hv11]

@[simp, grind =] theorem r3_rsd_algebraMap (q : Matrix I I R) (k : I) (r : R) :
    r3Rsd q k (algebraMap R (FreeAlgebra R I) r) = 0 := by
  rw [r3_rsd_apply_eq_lift, AlgHom.commutes]
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal]

@[simp, grind =] theorem r3_rsd_one (q : Matrix I I R) (k : I) :
    r3Rsd q k 1 = 0 := by
  simpa using r3_rsd_algebraMap q k 1

@[simp, grind =] theorem r3_rsd_ι_self (q : Matrix I I R) (k : I) :
    r3Rsd q k (FreeAlgebra.ι R k) = 1 := by
  classical simp [r3_rsd_apply_eq_lift, r3RsdLift]

/-- `r3Rsd q k` vanishes on `FreeAlgebra.ι R a` whenever `a ≠ k`. -/
theorem r3_rsd_ι_of_ne (q : Matrix I I R) {k a : I} (h : a ≠ k) :
    r3Rsd q k (FreeAlgebra.ι R a) = 0 := by
  classical simp [r3_rsd_apply_eq_lift, r3RsdLift, h]

/-- Right braided Leibniz product rule for `r3Rsd q k`. -/
theorem r3_rsd_mul (q : Matrix I I R) (k : I) (u v : FreeAlgebra R I) :
    r3Rsd q k (u * v) =
      u * r3Rsd q k v + r3Rsd q k u * rowTwist q k v := by
  rcases r3_rsdLift_entries q k u with ⟨hu00, _, _⟩
  rcases r3_rsdLift_entries q k v with ⟨_, _, hv11⟩
  rw [r3_rsd_apply_eq_lift, r3_rsd_apply_eq_lift, r3_rsd_apply_eq_lift,
    map_mul, Matrix.mul_apply, Fin.sum_univ_two, hu00, hv11]

/-- Commutation `∂_k^R(σ_i(u)) = q_{i,k} • σ_i(∂_k^R(u))`. -/
theorem r3_rsd_rowTwist (q : Matrix I I R) (k i : I) (u : FreeAlgebra R I) :
    r3Rsd q k (rowTwist q i u) = q i k • rowTwist q i (r3Rsd q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical rw [rowTwist_ι, map_smul]
    by_cases hak : a = k
    · subst hak; simp
    · simp [r3_rsd_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [map_mul, r3_rsd_mul, ihu, ihv, r3_rsd_mul, map_add, map_mul, map_mul,
      rowTwist_comm, smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add, smul_add]

/-- Commutation `∂_k^R(τ_i(u)) = q_{k,i} • τ_i(∂_k^R(u))`. -/
theorem r3_rsd_colTwist (q : Matrix I I R) (k i : I) (u : FreeAlgebra R I) :
    r3Rsd q k (colTwist q i u) = q k i • colTwist q i (r3Rsd q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical rw [colTwist_ι, map_smul]
    by_cases hak : a = k
    · subst hak; simp
    · simp [r3_rsd_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [map_mul, r3_rsd_mul, ihu, ihv, r3_rsd_mul, map_add, map_mul, map_mul,
      ← rowTwist_colTwist_comm, smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add, smul_add]

/-- Exact commutation `∂_k ∘ ∂_i^R = ∂_i^R ∘ ∂_k` on `FreeAlgebra R I`. -/
theorem r3_sd_rsd_comm (q : Matrix I I R) (k i : I) (u : FreeAlgebra R I) :
    skewDeriv q k (r3Rsd q i u) = r3Rsd q i (skewDeriv q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical
    by_cases hai : a = i
    · subst hai
      by_cases hak : a = k
      · subst hak; simp
      · simp [skewDeriv_ι_of_ne q hak]
    · by_cases hak : a = k
      · subst hak; simp [r3_rsd_ι_of_ne q hai]
      · simp [r3_rsd_ι_of_ne q hai, skewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [r3_rsd_mul, map_add, skewDeriv_mul, skewDeriv_mul, ihu, ihv,
      skewDeriv_rowTwist, skewDeriv_mul, map_add, r3_rsd_mul, r3_rsd_mul,
      r3_rsd_colTwist, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    abel
  | add u v ihu ihv => rw [map_add, map_add, map_add, map_add, ihu, ihv]

/-- Left and right skew derivations have identical augmentation evaluations on `FreeAlgebra R I`. -/
theorem algebraMapInv_rightSkewDeriv_eq (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (r3Rsd q k u) =
      FreeAlgebra.algebraMapInv (skewDeriv q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical
    by_cases hak : a = k
    · subst hak; simp
    · simp [r3_rsd_ι_of_ne q hak, skewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [r3_rsd_mul, skewDeriv_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      algebraMapInv_rowTwist, algebraMapInv_colTwist, ihu, ihv, add_comm]
  | add u v ihu ihv => rw [map_add, map_add, map_add, map_add, ihu, ihv]

/-- Iterated right skew derivation `∂_w^R` for `w = [k_1, ..., k_m]`, defined covariantly as
`∂_{k_1}^R ∘ ⋯ ∘ ∂_{k_m}^R`. -/
noncomputable def r3IterRSD (q : Matrix I I R) :
    List I → (FreeAlgebra R I →ₗ[R] FreeAlgebra R I)
  | [] => LinearMap.id
  | k :: w => (r3Rsd q k).comp (r3IterRSD q w)

theorem iteratedRightSkewDeriv_def (q : Matrix I I R) (w : List I) :
    r3IterRSD q w =
      match w with
      | [] => LinearMap.id
      | k :: rest => (r3Rsd q k).comp (r3IterRSD q rest) := by
  cases w <;> rfl

@[simp, grind =] theorem iteratedRightSkewDeriv_nil (q : Matrix I I R) :
    r3IterRSD q [] = LinearMap.id := rfl

@[simp, grind =] theorem iteratedRightSkewDeriv_cons_apply (q : Matrix I I R) (k : I) (w : List I)
    (u : FreeAlgebra R I) :
    r3IterRSD q (k :: w) u = r3Rsd q k (r3IterRSD q w u) := rfl

theorem iteratedRightSkewDeriv_append (q : Matrix I I R) (v w : List I) :
    r3IterRSD q (v ++ w) =
      (r3IterRSD q v).comp (r3IterRSD q w) := by
  induction v with
  | nil => ext u; simp
  | cons k v ih => ext u; simp [ih]

theorem iteratedSkewDeriv_rightSkewDeriv_comm (q : Matrix I I R) (w : List I) (i : I)
    (u : FreeAlgebra R I) :
    iteratedSkewDeriv q w (r3Rsd q i u) =
      r3Rsd q i (iteratedSkewDeriv q w u) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [iteratedSkewDeriv_cons_apply, iteratedSkewDeriv_cons_apply, ih,
      r3_sd_rsd_comm]

/-- Counit pairing identity `ε(∂_w u) = ε(∂_{w.reverse}^R u)`. -/
theorem algebraMapInv_iteratedSkewDeriv_eq_right (q : Matrix I I R) (w : List I)
    (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w u) =
      FreeAlgebra.algebraMapInv (r3IterRSD q w.reverse u) := by
  induction w generalizing u with
  | nil => simp
  | cons k w ih =>
    rw [iteratedSkewDeriv_cons_apply, ← algebraMapInv_rightSkewDeriv_eq,
      ← iteratedSkewDeriv_rightSkewDeriv_comm, ih, List.reverse_cons,
      iteratedRightSkewDeriv_append, LinearMap.comp_apply]
    rfl

@[simp, grind =] theorem r3_rsd_ι_pow_self_succ (q : Matrix I I R) (i : I) (n : ℕ) :
    r3Rsd q i (FreeAlgebra.ι R i ^ (n + 1)) =
      QAnalogue.qInt (q i i) (n + 1) • (FreeAlgebra.ι R i ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (FreeAlgebra.ι R i) (n + 1), r3_rsd_mul, ih, r3_rsd_ι_self,
      one_mul, rowTwist_ι_pow, Algebra.mul_smul_comm, ← pow_succ', ← add_smul,
      ← QAnalogue.qInt_succ]

end RightSkewDerivations

section NicholsRightSkewDerivations

variable {I R : Type*} [CommRing R]

/-- `r3Rsd q i` preserves `nicholsRadical q`. -/
theorem r3_rsd_mem_rad {q : Matrix I I R} (i : I) {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) : r3Rsd q i u ∈ nicholsRadical q := by
  intro w
  rw [iteratedSkewDeriv_rightSkewDeriv_comm, algebraMapInv_rightSkewDeriv_eq]
  exact hu (i :: w)

/-- Right-sided universal maximality of `nicholsRadical q`: any submodule inside `ker(ε)` stable
under every `r3Rsd q k` is contained in `nicholsRadical q`. -/
theorem nicholsRadical_maximal_right {q : Matrix I I R} (J : Submodule R (FreeAlgebra R I))
    (haug : ∀ u ∈ J, FreeAlgebra.algebraMapInv u = 0)
    (hderiv : ∀ k : I, ∀ u ∈ J, r3Rsd q k u ∈ J) :
    J ≤ nicholsRadical q := by
  have hiter : ∀ (w : List I) {u : FreeAlgebra R I}, u ∈ J → r3IterRSD q w u ∈ J := by
    intro w
    induction w with
    | nil => intro u hu; exact hu
    | cons k w ih => intro u hu; exact hderiv k _ (ih hu)
  intro u hu w
  rw [algebraMapInv_iteratedSkewDeriv_eq_right]
  exact haug _ (hiter w.reverse hu)

/-- Descended `k`-th right braided skew derivation `∂_k^R` on `NicholsAlgebra q`. -/
noncomputable def r3Nrsd (q : Matrix I I R) (k : I) :
    NicholsAlgebra q →ₗ[R] NicholsAlgebra q where
  toFun := QuotientAddGroup.lift (nicholsIdeal q).toAddSubgroup
    ((mk q).toLinearMap.comp (r3Rsd q k)).toAddMonoidHom fun _ hu ↦
      mk_eq_zero_iff.mpr (r3_rsd_mem_rad k hu)
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨u, rfl⟩ := mk_surjective q x
    change mk q (r3Rsd q k (r • u)) = r • mk q (r3Rsd q k u)
    rw [map_smul, map_smul]

@[simp, grind =] theorem r3_nrsd_mk (q : Matrix I I R) (k : I)
    (u : FreeAlgebra R I) :
    r3Nrsd q k (mk q u) = mk q (r3Rsd q k u) := rfl

@[simp, grind =] theorem r3_nrsd_algebraMap (q : Matrix I I R) (k : I) (r : R) :
    r3Nrsd q k (algebraMap R (NicholsAlgebra q) r) = 0 := by
  rw [← (mk q).commutes r, r3_nrsd_mk, r3_rsd_algebraMap, map_zero]

@[simp, grind =] theorem r3_nrsd_one (q : Matrix I I R) (k : I) :
    r3Nrsd q k 1 = 0 := by
  simpa using r3_nrsd_algebraMap q k 1

@[simp, grind =] theorem r3_nrsd_ι_self (q : Matrix I I R) (k : I) :
    r3Nrsd q k (ι q k) = 1 := by
  rw [ι_def, r3_nrsd_mk, r3_rsd_ι_self, map_one]

theorem r3_nrsd_ι_of_ne (q : Matrix I I R) {k a : I} (h : a ≠ k) :
    r3Nrsd q k (ι q a) = 0 := by
  rw [ι_def, r3_nrsd_mk, r3_rsd_ι_of_ne q h, map_zero]

theorem r3_nrsd_mul (q : Matrix I I R) (k : I) (x y : NicholsAlgebra q) :
    r3Nrsd q k (x * y) =
      x * r3Nrsd q k y + r3Nrsd q k x * nicholsRowTwist q k y := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rcases mk_surjective q y with ⟨v, rfl⟩
  rw [← map_mul, r3_nrsd_mk, r3_rsd_mul, map_add, map_mul, map_mul,
    r3_nrsd_mk, r3_nrsd_mk, nicholsRowTwist_mk]

theorem r3_nrsd_rowTwist (q : Matrix I I R) (k i : I) (x : NicholsAlgebra q) :
    r3Nrsd q k (nicholsRowTwist q i x) =
      q i k • nicholsRowTwist q i (r3Nrsd q k x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsRowTwist_mk, r3_nrsd_mk, r3_rsd_rowTwist, map_smul,
    ← nicholsRowTwist_mk, ← r3_nrsd_mk]

theorem r3_nrsd_colTwist (q : Matrix I I R) (k i : I) (x : NicholsAlgebra q) :
    r3Nrsd q k (nicholsColTwist q i x) =
      q k i • nicholsColTwist q i (r3Nrsd q k x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsColTwist_mk, r3_nrsd_mk, r3_rsd_colTwist, map_smul,
    ← nicholsColTwist_mk, ← r3_nrsd_mk]

theorem nicholsSkewDeriv_rightSkewDeriv_comm (q : Matrix I I R) (k i : I) (x : NicholsAlgebra q) :
    nicholsSkewDeriv q k (r3Nrsd q i x) =
      r3Nrsd q i (nicholsSkewDeriv q k x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [r3_nrsd_mk, nicholsSkewDeriv_mk, r3_sd_rsd_comm,
    ← r3_nrsd_mk, ← nicholsSkewDeriv_mk]

@[simp, grind =] theorem r3_nrsd_ι_pow_self_succ (q : Matrix I I R) (i : I) (n : ℕ) :
    r3Nrsd q i (ι q i ^ (n + 1)) =
      QAnalogue.qInt (q i i) (n + 1) • (ι q i ^ n) := by
  rw [ι_def, ← map_pow, r3_nrsd_mk, r3_rsd_ι_pow_self_succ, map_smul,
    map_pow]

end NicholsRightSkewDerivations

/-- Canonical `R`-algebra lift of an index map `emb : J → I` between free algebras. -/
noncomputable def freeSubmatrixHom (R : Type*) [CommSemiring R] {I J : Type*} (emb : J → I) :
    FreeAlgebra R J →ₐ[R] FreeAlgebra R I :=
  FreeAlgebra.lift R fun j ↦ FreeAlgebra.ι R (emb j)

section NicholsSubmatrix

variable {I R : Type*} [CommRing R]

@[simp] theorem freeSubmatrixHom_ι {J : Type*} (emb : J → I) (j : J) :
    freeSubmatrixHom R emb (FreeAlgebra.ι R j) = FreeAlgebra.ι R (emb j) := by
  simp [freeSubmatrixHom]

theorem algebraMapInv_freeSubmatrixHom {J : Type*} (emb : J → I) (u : FreeAlgebra R J) :
    FreeAlgebra.algebraMapInv (freeSubmatrixHom R emb u) = FreeAlgebra.algebraMapInv u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j => simp
  | mul u v ihu ihv => rw [map_mul, map_mul, map_mul, ihu, ihv]
  | add u v ihu ihv => rw [map_add, map_add, map_add, ihu, ihv]

theorem colTwist_freeSubmatrixHom {J : Type*} (q : Matrix I I R) (emb : J → I) (k : J)
    (u : FreeAlgebra R J) :
    colTwist q (emb k) (freeSubmatrixHom R emb u) =
      freeSubmatrixHom R emb (colTwist (q.submatrix emb emb) k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j => simp [colTwist_ι]
  | mul u v ihu ihv => rw [map_mul, map_mul, map_mul, map_mul, ihu, ihv]
  | add u v ihu ihv => rw [map_add, map_add, map_add, map_add, ihu, ihv]

theorem skewDeriv_freeSubmatrixHom_emb {J : Type*} (q : Matrix I I R) {emb : J → I}
    (hemb : Function.Injective emb) (k : J) (u : FreeAlgebra R J) :
    skewDeriv q (emb k) (freeSubmatrixHom R emb u) =
      freeSubmatrixHom R emb (skewDeriv (q.submatrix emb emb) k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j =>
    classical
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [skewDeriv_ι_of_ne _ hjk, skewDeriv_ι_of_ne _ (fun h ↦ hjk (hemb h))]
  | mul u v ihu ihv =>
    rw [map_mul, skewDeriv_mul, skewDeriv_mul, map_add, map_mul, map_mul, ihu, ihv,
      colTwist_freeSubmatrixHom]
  | add u v ihu ihv => rw [map_add, map_add, map_add, map_add, ihu, ihv]

theorem skewDeriv_freeSubmatrixHom_not_mem {J : Type*} (q : Matrix I I R) {emb : J → I}
    {a : I} (ha : ∀ j : J, emb j ≠ a) (u : FreeAlgebra R J) :
    skewDeriv q a (freeSubmatrixHom R emb u) = 0 := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j => simp [skewDeriv_ι_of_ne q (ha j)]
  | mul u v ihu ihv => rw [map_mul, skewDeriv_mul, ihu, ihv, zero_mul, mul_zero, add_zero]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, add_zero]

theorem freeSubmatrixHom_mem_nicholsRadical_iff {J : Type*} (q : Matrix I I R) {emb : J → I}
    (hemb : Function.Injective emb) (u : FreeAlgebra R J) :
    freeSubmatrixHom R emb u ∈ nicholsRadical q ↔ u ∈ nicholsRadical (q.submatrix emb emb) := by
  constructor
  · intro hu w
    have hiter : ∀ (l : List J) (x : FreeAlgebra R J),
        iteratedSkewDeriv q (l.map emb) (freeSubmatrixHom R emb x) =
          freeSubmatrixHom R emb (iteratedSkewDeriv (q.submatrix emb emb) l x) := by
      intro l
      induction l with
      | nil => intro x; rfl
      | cons k l ih =>
        intro x
        rw [List.map_cons, iteratedSkewDeriv_cons_apply, ih, skewDeriv_freeSubmatrixHom_emb q hemb,
          iteratedSkewDeriv_cons_apply]
    have h1 := hu (w.map emb)
    rwa [hiter w u, algebraMapInv_freeSubmatrixHom] at h1
  · intro hu w
    induction w using List.reverseRecOn generalizing u with
    | nil =>
      have h := hu []
      simp only [iteratedSkewDeriv_nil, LinearMap.id_apply] at h ⊢
      rwa [algebraMapInv_freeSubmatrixHom]
    | append_singleton w' b ih =>
      rw [iteratedSkewDeriv_concat_apply]
      classical
      by_cases hb : ∃ j, emb j = b
      · rcases hb with ⟨j, rfl⟩
        rw [skewDeriv_freeSubmatrixHom_emb q hemb]
        exact ih _ (skewDeriv_mem_nicholsRadical j hu)
      · push Not at hb
        rw [skewDeriv_freeSubmatrixHom_not_mem q hb, map_zero, map_zero]

/-- Injective `R`-algebra embedding of the Nichols algebra of an induced submatrix. -/
noncomputable def nicholsSubmatrixHom {J : Type*} (q : Matrix I I R) {emb : J → I}
    (hemb : Function.Injective emb) :
    NicholsAlgebra (q.submatrix emb emb) →ₐ[R] NicholsAlgebra q :=
  lift (q.submatrix emb emb) ((mk q).comp (freeSubmatrixHom R emb)) fun u hu ↦ by
    change mk q (freeSubmatrixHom R emb u) = 0
    rw [mk_eq_zero_iff, freeSubmatrixHom_mem_nicholsRadical_iff q hemb]
    exact hu

theorem nicholsSubmatrixHom_injective {J : Type*} (q : Matrix I I R) {emb : J → I}
    (hemb : Function.Injective emb) : Function.Injective (nicholsSubmatrixHom q hemb) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases mk_surjective (q.submatrix emb emb) x with ⟨u, rfl⟩
  change mk q (freeSubmatrixHom R emb u) = 0 at hx
  rw [mk_eq_zero_iff, freeSubmatrixHom_mem_nicholsRadical_iff q hemb] at hx
  exact mk_eq_zero_iff.mpr hx

private theorem finite_of_injective_alg {K A B : Type*} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (hfin : Module.Finite K B) (f : A →ₗ[K] B) (hf : Function.Injective f) :
    Module.Finite K A := by
  have _ : Module.Finite K B := hfin
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact Module.Finite.of_surjective r (Function.LeftInverse.surjective (LinearMap.congr_fun hr))

/-- Finite-dimensionality of `NicholsAlgebra q` passes to every induced submatrix. -/
theorem finite_nicholsAlgebra_submatrix {K J : Type*} [Field K] (q : Matrix I I K)
    {emb : J → I} (hemb : Function.Injective emb)
    (hfin : Module.Finite K (NicholsAlgebra q)) :
    Module.Finite K (NicholsAlgebra (q.submatrix emb emb)) :=
  finite_of_injective_alg hfin (nicholsSubmatrixHom q hemb).toLinearMap
    (nicholsSubmatrixHom_injective q hemb)

end NicholsSubmatrix

/-! ### 2. Multi-degree `I →₀ ℕ` grading and bicharacter -/

section MultiDegreeGrading

variable {I R : Type*} [CommSemiring R]

/-- Multi-degree `I →₀ ℕ` of a word `w : FreeMonoid I`, counting occurrences of each letter. -/
noncomputable def wordMultiDeg (w : FreeMonoid I) : I →₀ ℕ :=
  (w.toList.map fun a ↦ Finsupp.single a 1).sum

theorem wordMultiDeg_def (w : FreeMonoid I) :
    wordMultiDeg w = (w.toList.map fun a ↦ Finsupp.single a 1).sum := rfl

@[simp] theorem wordMultiDeg_one : wordMultiDeg (1 : FreeMonoid I) = 0 := rfl

@[simp] theorem wordMultiDeg_of (a : I) : wordMultiDeg (FreeMonoid.of a) = Finsupp.single a 1 := by
  simp [wordMultiDeg]

@[simp] theorem wordMultiDeg_mul (w₁ w₂ : FreeMonoid I) :
    wordMultiDeg (w₁ * w₂) = wordMultiDeg w₁ + wordMultiDeg w₂ := by
  simp [wordMultiDeg, List.map_append, List.sum_append]

theorem wordMultiDeg_ofList (l : List I) :
    wordMultiDeg (FreeMonoid.ofList l) = (l.map fun a ↦ Finsupp.single a 1).sum := rfl

@[simp] theorem wordMultiDeg_ofList_nil :
    wordMultiDeg (FreeMonoid.ofList ([] : List I)) = 0 := rfl

theorem wordMultiDeg_ofList_cons (a : I) (l : List I) :
    wordMultiDeg (FreeMonoid.ofList (a :: l)) =
      Finsupp.single a 1 + wordMultiDeg (FreeMonoid.ofList l) := by
  simp [wordMultiDeg]

private lemma basisFreeMonoid_ofList_cons (a : I) (l : List I) :
    FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList (a :: l)) =
      FreeAlgebra.ι R a * FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l) := by
  simp [TauCeti.basisFreeMonoid_apply]

/-- Multiplicative bicharacter `χ_q(d₁, d₂) = ∏_{a, b} q_{a, b}^{d₁(a) d₂(b)}` on `I →₀ ℕ`. -/
noncomputable def bichar (q : Matrix I I R) (d₁ d₂ : I →₀ ℕ) : R :=
  d₁.prod fun a m ↦ (d₂.prod fun b n ↦ q a b ^ n) ^ m

theorem bichar_def (q : Matrix I I R) (d₁ d₂ : I →₀ ℕ) :
    bichar q d₁ d₂ = d₁.prod fun a m ↦ (d₂.prod fun b n ↦ q a b ^ n) ^ m := rfl

@[simp] theorem bichar_zero_left (q : Matrix I I R) (d₂ : I →₀ ℕ) : bichar q 0 d₂ = 1 := by
  simp [bichar]

@[simp] theorem bichar_zero_right (q : Matrix I I R) (d₁ : I →₀ ℕ) : bichar q d₁ 0 = 1 := by
  simp [bichar, Finsupp.prod]

@[simp] theorem bichar_single_left (q : Matrix I I R) (a : I) (m : ℕ) (d₂ : I →₀ ℕ) :
    bichar q (Finsupp.single a m) d₂ = (d₂.prod fun b n ↦ q a b ^ n) ^ m := by
  unfold bichar
  exact Finsupp.prod_single_index (pow_zero _)

@[simp] theorem bichar_single_right (q : Matrix I I R) (d₁ : I →₀ ℕ) (b : I) (n : ℕ) :
    bichar q d₁ (Finsupp.single b n) = d₁.prod fun a m ↦ (q a b ^ n) ^ m := by
  simp only [bichar]
  refine Finsupp.prod_congr fun a _ ↦ ?_
  have h : (Finsupp.single b n).prod (fun b' n' ↦ q a b' ^ n') = q a b ^ n :=
    Finsupp.prod_single_index (pow_zero _)
  rw [h]

theorem bichar_single_single (q : Matrix I I R) (a b : I) :
    bichar q (Finsupp.single a 1) (Finsupp.single b 1) = q a b := by
  simp

theorem bichar_add_left (q : Matrix I I R) (d₁ d₁' d₂ : I →₀ ℕ) :
    bichar q (d₁ + d₁') d₂ = bichar q d₁ d₂ * bichar q d₁' d₂ := by
  unfold bichar
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

theorem bichar_add_right (q : Matrix I I R) (d₁ d₂ d₂' : I →₀ ℕ) :
    bichar q d₁ (d₂ + d₂') = bichar q d₁ d₂ * bichar q d₁ d₂' := by
  simp only [bichar]
  rw [← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun a _ ↦ ?_
  have h : (d₂ + d₂').prod (fun b n ↦ q a b ^ n) =
      (d₂.prod fun b n ↦ q a b ^ n) * (d₂'.prod fun b n ↦ q a b ^ n) :=
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  rw [h, mul_pow]

theorem bichar_smul_left (q : Matrix I I R) (n : ℕ) (d₁ d₂ : I →₀ ℕ) :
    bichar q (n • d₁) d₂ = bichar q d₁ d₂ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, bichar_add_left, ih, pow_succ]

theorem bichar_smul_right (q : Matrix I I R) (d₁ : I →₀ ℕ) (n : ℕ) (d₂ : I →₀ ℕ) :
    bichar q d₁ (n • d₂) = bichar q d₁ d₂ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, bichar_add_right, ih, pow_succ]

theorem rowTwist_basisFreeMonoid (q : Matrix I I R) (i : I) (w : FreeMonoid I) :
    rowTwist q i (FreeAlgebra.basisFreeMonoid R I w) =
      bichar q (Finsupp.single i 1) (wordMultiDeg w) • FreeAlgebra.basisFreeMonoid R I w := by
  rcases w with ⟨l⟩
  induction l with
  | nil => simp [TauCeti.basisFreeMonoid_apply, wordMultiDeg]
  | cons a l ih =>
    rw [basisFreeMonoid_ofList_cons, map_mul, rowTwist_ι, ih, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, wordMultiDeg_ofList_cons, bichar_add_right,
      bichar_single_single, mul_comm]

theorem colTwist_basisFreeMonoid (q : Matrix I I R) (k : I) (w : FreeMonoid I) :
    colTwist q k (FreeAlgebra.basisFreeMonoid R I w) =
      bichar q (wordMultiDeg w) (Finsupp.single k 1) • FreeAlgebra.basisFreeMonoid R I w := by
  rcases w with ⟨l⟩
  induction l with
  | nil => simp [TauCeti.basisFreeMonoid_apply, wordMultiDeg]
  | cons a l ih =>
    rw [basisFreeMonoid_ofList_cons, map_mul, colTwist_ι, ih, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, wordMultiDeg_ofList_cons, bichar_add_left,
      bichar_single_single, mul_comm]

end MultiDegreeGrading

/-- Projection of `FreeAlgebra R I` onto the multi-degree `d : I →₀ ℕ` component. -/
noncomputable def multiDegProj (R I : Type*) [CommSemiring R] (d : I →₀ ℕ) :
    FreeAlgebra R I →ₗ[R] FreeAlgebra R I := by
  classical
  exact (FreeAlgebra.basisFreeMonoid R I).constr R fun w ↦
    if wordMultiDeg w = d then FreeAlgebra.basisFreeMonoid R I w else 0

theorem multiDegProj_basisFreeMonoid_of_eq (R I : Type*) [CommSemiring R] {d : I →₀ ℕ}
    {w : FreeMonoid I} (hw : wordMultiDeg w = d) :
    multiDegProj R I d (FreeAlgebra.basisFreeMonoid R I w) = FreeAlgebra.basisFreeMonoid R I w := by
  rw [multiDegProj, Module.Basis.constr_basis]
  simp only [hw, ↓reduceIte]

theorem multiDegProj_basisFreeMonoid_of_ne (R I : Type*) [CommSemiring R] {d : I →₀ ℕ}
    {w : FreeMonoid I} (hw : wordMultiDeg w ≠ d) :
    multiDegProj R I d (FreeAlgebra.basisFreeMonoid R I w) = 0 := by
  rw [multiDegProj, Module.Basis.constr_basis]
  simp only [hw, ↓reduceIte]

theorem multiDegProj_idempotent (R I : Type*) [CommSemiring R] (d : I →₀ ℕ)
    (u : FreeAlgebra R I) :
    multiDegProj R I d (multiDegProj R I d u) = multiDegProj R I d u := by
  classical
  refine LinearMap.congr_fun
    (f := (multiDegProj R I d).comp (multiDegProj R I d))
    (g := multiDegProj R I d)
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply]
  by_cases hw : wordMultiDeg w = d
  · rw [multiDegProj_basisFreeMonoid_of_eq R I hw, multiDegProj_basisFreeMonoid_of_eq R I hw]
  · rw [multiDegProj_basisFreeMonoid_of_ne R I hw, map_zero]

theorem multiDegProj_comp_of_ne (R I : Type*) [CommSemiring R] {d₁ d₂ : I →₀ ℕ}
    (hne : d₁ ≠ d₂) (u : FreeAlgebra R I) :
    multiDegProj R I d₁ (multiDegProj R I d₂ u) = 0 := by
  classical
  refine LinearMap.congr_fun
    (f := (multiDegProj R I d₁).comp (multiDegProj R I d₂)) (g := 0)
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases hw : wordMultiDeg w = d₂
  · rw [multiDegProj_basisFreeMonoid_of_eq R I hw,
      multiDegProj_basisFreeMonoid_of_ne R I (hw.symm ▸ Ne.symm hne)]
  · rw [multiDegProj_basisFreeMonoid_of_ne R I hw, map_zero]

/-- Every element of `FreeAlgebra R I` is a finite sum of its multi-degree projections. -/
theorem sum_multiDegProj_eq (R I : Type*) [CommSemiring R] (u : FreeAlgebra R I) :
    ∃ s : Finset (I →₀ ℕ), ∑ d ∈ s, multiDegProj R I d u = u := by
  classical
  let repr := (FreeAlgebra.basisFreeMonoid R I).repr u
  refine ⟨repr.support.image wordMultiDeg, ?_⟩
  have hsum : ∑ w ∈ repr.support, repr w • FreeAlgebra.basisFreeMonoid R I w = u := by
    have h := (FreeAlgebra.basisFreeMonoid R I).linearCombination_repr u
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
  conv_lhs => rw [← hsum]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  rw [← hsum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.sum_eq_single (wordMultiDeg w)]
  · rw [multiDegProj_basisFreeMonoid_of_eq R I rfl]
  · intro d _ hd; rw [multiDegProj_basisFreeMonoid_of_ne R I (Ne.symm hd), smul_zero]
  · intro hnot; exact absurd (Finset.mem_image_of_mem wordMultiDeg hw) hnot

theorem algebraMapInv_multiDegProj_zero (R I : Type*) [CommSemiring R] (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (multiDegProj R I 0 u) = FreeAlgebra.algebraMapInv u := by
  classical
  refine LinearMap.congr_fun
    (f := FreeAlgebra.algebraMapInv.toLinearMap.comp (multiDegProj R I 0))
    (g := FreeAlgebra.algebraMapInv.toLinearMap)
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rcases hwl : w.toList with _ | ⟨a, l⟩
  · have hw1 : w = 1 := by rw [← FreeMonoid.ofList_toList w, hwl]; rfl
    subst hw1
    rw [multiDegProj_basisFreeMonoid_of_eq R I wordMultiDeg_one]
  · have hdeg_ne : wordMultiDeg w ≠ 0 := by
      intro h0
      have := congrArg (fun f : I →₀ ℕ ↦ f a) h0
      rw [wordMultiDeg, hwl, List.map_cons, List.sum_cons, add_apply,
        Finsupp.single_eq_same] at this
      simp only [zero_apply] at this
      omega
    have haug0 : FreeAlgebra.algebraMapInv (FreeAlgebra.basisFreeMonoid R I w) = 0 := by
      rw [TauCeti.basisFreeMonoid_apply, hwl]
      simp [FreeAlgebra.algebraMapInv]
    rw [multiDegProj_basisFreeMonoid_of_ne R I hdeg_ne, map_zero, haug0]

theorem algebraMapInv_multiDegProj_of_ne_zero (R I : Type*) [CommSemiring R] {d : I →₀ ℕ}
    (hd : d ≠ 0) (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (multiDegProj R I d u) = 0 := by
  classical
  refine LinearMap.congr_fun
    (f := FreeAlgebra.algebraMapInv.toLinearMap.comp (multiDegProj R I d)) (g := 0)
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply]
  rcases hwl : w.toList with _ | ⟨a, l⟩
  · have hw1 : w = 1 := by rw [← FreeMonoid.ofList_toList w, hwl]; rfl
    subst hw1
    rw [multiDegProj_basisFreeMonoid_of_ne R I (by simpa using Ne.symm hd), map_zero]
  · have haug0 : FreeAlgebra.algebraMapInv (FreeAlgebra.basisFreeMonoid R I w) = 0 := by
      rw [TauCeti.basisFreeMonoid_apply, hwl]
      simp [FreeAlgebra.algebraMapInv]
    by_cases hw : wordMultiDeg w = d
    · rw [multiDegProj_basisFreeMonoid_of_eq R I hw, haug0]
    · rw [multiDegProj_basisFreeMonoid_of_ne R I hw, map_zero]

section MultiDegreeGradingSkew

variable {I R : Type*} [CommSemiring R]

private theorem wordMultiDeg_delete_add (l : List I) (r : Fin l.length) :
    wordMultiDeg (FreeMonoid.ofList (l.take r ++ l.drop (r + 1))) + Finsupp.single l[r] 1 =
      wordMultiDeg (FreeMonoid.ofList l) := by
  have hsplit : l = l.take r ++ l[r] :: l.drop (r + 1) := by
    have := List.take_append_drop r l
    rw [List.drop_eq_getElem_cons r.isLt] at this
    exact this.symm
  conv_rhs => rw [hsplit]
  simp only [wordMultiDeg_ofList, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  abel

/-- `skewDeriv q k` shifts `multiDegProj` down by `Finsupp.single k 1`. -/
theorem multiDegProj_skewDeriv (q : Matrix I I R) (k : I) (d : I →₀ ℕ) (u : FreeAlgebra R I) :
    multiDegProj R I d (skewDeriv q k u) =
      skewDeriv q k (multiDegProj R I (d + Finsupp.single k 1) u) := by
  classical
  refine LinearMap.congr_fun
    (f := (multiDegProj R I d).comp (skewDeriv q k))
    (g := (skewDeriv q k).comp (multiDegProj R I (d + Finsupp.single k 1)))
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply]
  by_cases hw : wordMultiDeg w = d + Finsupp.single k 1
  · rw [multiDegProj_basisFreeMonoid_of_eq R I hw, skewDeriv_basisFreeMonoid, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · rw [map_smul, multiDegProj_basisFreeMonoid_of_eq R I]
      have hdel := wordMultiDeg_delete_add w.toList r
      rw [hr, FreeMonoid.ofList_toList] at hdel
      exact add_right_cancel (hdel.trans hw)
    · simp
  · rw [multiDegProj_basisFreeMonoid_of_ne R I hw, map_zero, skewDeriv_basisFreeMonoid, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hr
    · rw [map_smul, multiDegProj_basisFreeMonoid_of_ne R I, smul_zero]
      intro hdel_eq
      apply hw
      have hdel := wordMultiDeg_delete_add w.toList r
      rw [hr, FreeMonoid.ofList_toList] at hdel
      rw [← hdel, hdel_eq]
    · simp

end MultiDegreeGradingSkew

private lemma multiDegProj_mul_basis (R I : Type*) [CommSemiring R] (w₁ w₂ : FreeMonoid I) :
    FreeAlgebra.basisFreeMonoid R I w₁ * FreeAlgebra.basisFreeMonoid R I w₂ =
      FreeAlgebra.basisFreeMonoid R I (w₁ * w₂) := by
  simp [TauCeti.basisFreeMonoid_apply, List.map_append, List.prod_append]

/-- Multi-degree `d` submodule of `FreeAlgebra R I`. -/
noncomputable def multiDegSubmodule (R I : Type*) [CommSemiring R] (d : I →₀ ℕ) :
    Submodule R (FreeAlgebra R I) :=
  LinearMap.range (multiDegProj R I d)

theorem mem_multiDegSubmodule_iff (R I : Type*) [CommSemiring R] {d : I →₀ ℕ}
    {u : FreeAlgebra R I} :
    u ∈ multiDegSubmodule R I d ↔ multiDegProj R I d u = u := by
  constructor
  · rintro ⟨v, rfl⟩; exact multiDegProj_idempotent R I d v
  · intro h; exact ⟨u, h⟩

theorem multiDegProj_mem_multiDegSubmodule (R I : Type*) [CommSemiring R] (d : I →₀ ℕ)
    (u : FreeAlgebra R I) : multiDegProj R I d u ∈ multiDegSubmodule R I d :=
  ⟨u, rfl⟩

theorem basisFreeMonoid_mem_multiDegSubmodule (R I : Type*) [CommSemiring R] {w : FreeMonoid I}
    {d : I →₀ ℕ} (hw : wordMultiDeg w = d) :
    FreeAlgebra.basisFreeMonoid R I w ∈ multiDegSubmodule R I d := by
  rw [mem_multiDegSubmodule_iff]
  exact multiDegProj_basisFreeMonoid_of_eq R I hw

theorem multiDegSubmodule_mul (R I : Type*) [CommSemiring R] {d₁ d₂ : I →₀ ℕ}
    {u v : FreeAlgebra R I} (hu : u ∈ multiDegSubmodule R I d₁)
    (hv : v ∈ multiDegSubmodule R I d₂) :
    u * v ∈ multiDegSubmodule R I (d₁ + d₂) := by
  classical
  rw [mem_multiDegSubmodule_iff] at hu hv
  rw [← hu, ← hv, mem_multiDegSubmodule_iff]
  refine LinearMap.congr_fun
    (f := (multiDegProj R I (d₁ + d₂)).comp
      ((LinearMap.mulLeft R (multiDegProj R I d₁ u)).comp (multiDegProj R I d₂)))
    (g := (LinearMap.mulLeft R (multiDegProj R I d₁ u)).comp (multiDegProj R I d₂)) ?_ v
  refine (FreeAlgebra.basisFreeMonoid R I).ext fun w₂ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  by_cases hw₂ : wordMultiDeg w₂ = d₂
  · rw [multiDegProj_basisFreeMonoid_of_eq R I hw₂]
    refine LinearMap.congr_fun
      (f := (multiDegProj R I (d₁ + d₂)).comp
        ((LinearMap.mulRight R (FreeAlgebra.basisFreeMonoid R I w₂)).comp (multiDegProj R I d₁)))
      (g := (LinearMap.mulRight R (FreeAlgebra.basisFreeMonoid R I w₂)).comp (multiDegProj R I d₁))
      ((FreeAlgebra.basisFreeMonoid R I).ext fun w₁ ↦ ?_) u
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    by_cases hw₁ : wordMultiDeg w₁ = d₁
    · rw [multiDegProj_basisFreeMonoid_of_eq R I hw₁, multiDegProj_mul_basis,
        multiDegProj_basisFreeMonoid_of_eq R I (by rw [wordMultiDeg_mul, hw₁, hw₂])]
    · rw [multiDegProj_basisFreeMonoid_of_ne R I hw₁, zero_mul, map_zero]
  · rw [multiDegProj_basisFreeMonoid_of_ne R I hw₂, mul_zero, map_zero]

section MultiDegreeGradingOps

variable {I R : Type*} [CommSemiring R]

theorem rowTwist_of_mem_multiDeg (q : Matrix I I R) (i : I) {d : I →₀ ℕ} {u : FreeAlgebra R I}
    (hu : u ∈ multiDegSubmodule R I d) :
    rowTwist q i u = bichar q (Finsupp.single i 1) d • u := by
  classical
  rw [mem_multiDegSubmodule_iff] at hu
  rw [← hu]
  refine LinearMap.congr_fun
    (f := (rowTwist q i).toLinearMap.comp (multiDegProj R I d))
    (g := bichar q (Finsupp.single i 1) d • multiDegProj R I d)
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
  by_cases hw : wordMultiDeg w = d
  · rw [multiDegProj_basisFreeMonoid_of_eq R I hw, rowTwist_basisFreeMonoid, hw]
  · rw [multiDegProj_basisFreeMonoid_of_ne R I hw, map_zero, smul_zero]

theorem colTwist_of_mem_multiDeg (q : Matrix I I R) (k : I) {d : I →₀ ℕ} {u : FreeAlgebra R I}
    (hu : u ∈ multiDegSubmodule R I d) :
    colTwist q k u = bichar q d (Finsupp.single k 1) • u := by
  classical
  rw [mem_multiDegSubmodule_iff] at hu
  rw [← hu]
  refine LinearMap.congr_fun
    (f := (colTwist q k).toLinearMap.comp (multiDegProj R I d))
    (g := bichar q d (Finsupp.single k 1) • multiDegProj R I d)
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
  by_cases hw : wordMultiDeg w = d
  · rw [multiDegProj_basisFreeMonoid_of_eq R I hw, colTwist_basisFreeMonoid, hw]
  · rw [multiDegProj_basisFreeMonoid_of_ne R I hw, map_zero, smul_zero]

private theorem exists_sub_single_of_ne_zero {d : I →₀ ℕ} {k : I} (hk : d k ≠ 0) :
    ∃ d' : I →₀ ℕ, d' + Finsupp.single k 1 = d := by
  classical
  refine ⟨d - Finsupp.single k 1, ?_⟩
  ext b
  by_cases hbk : b = k
  · subst hbk; simp; omega
  · simp [Ne.symm hbk]

theorem multiDegProj_rightSkewDeriv (q : Matrix I I R) (k : I) (d : I →₀ ℕ)
    (u : FreeAlgebra R I) :
    multiDegProj R I d (r3Rsd q k u) =
      r3Rsd q k (multiDegProj R I (d + Finsupp.single k 1) u) := by
  classical
  refine LinearMap.congr_fun
    (f := (multiDegProj R I d).comp (r3Rsd q k))
    (g := (r3Rsd q k).comp (multiDegProj R I (d + Finsupp.single k 1)))
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply]
  have hmem : ∀ w' : FreeMonoid I,
      (∀ d' : I →₀ ℕ, d' + Finsupp.single k 1 = wordMultiDeg w' →
        r3Rsd q k (FreeAlgebra.basisFreeMonoid R I w') ∈ multiDegSubmodule R I d') ∧
      (wordMultiDeg w' k = 0 → r3Rsd q k (FreeAlgebra.basisFreeMonoid R I w') = 0) := by
    intro w'
    rcases w' with ⟨l⟩
    induction l with
    | nil =>
      constructor
      · intro d' h'
        have := congrArg (fun f : I →₀ ℕ ↦ f k) h'
        simp [wordMultiDeg] at this
      · intro _; simp [TauCeti.basisFreeMonoid_apply]
    | cons a l ih =>
      have hι : FreeAlgebra.ι R a ∈ multiDegSubmodule R I (Finsupp.single a 1) := by
        have := basisFreeMonoid_mem_multiDegSubmodule R I (w := FreeMonoid.of a) (wordMultiDeg_of a)
        simpa [TauCeti.basisFreeMonoid_apply] using this
      have hbw : FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l) ∈
          multiDegSubmodule R I (wordMultiDeg (FreeMonoid.ofList l)) :=
        basisFreeMonoid_mem_multiDegSubmodule R I rfl
      constructor
      · intro d' h'
        rw [basisFreeMonoid_ofList_cons, r3_rsd_mul, rowTwist_of_mem_multiDeg q k hbw]
        by_cases hak : a = k
        · subst hak
          rw [r3_rsd_ι_self, one_mul]
          have hdw : d' = wordMultiDeg (FreeMonoid.ofList l) := by
            rw [wordMultiDeg_ofList_cons, add_comm] at h'
            exact add_left_cancel h'
          have h2 : bichar q (Finsupp.single a 1) (wordMultiDeg (FreeMonoid.ofList l)) •
              FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l) ∈
                multiDegSubmodule R I d' := by
            rw [hdw]; exact Submodule.smul_mem _ _ hbw
          by_cases hwk : wordMultiDeg (FreeMonoid.ofList l) a = 0
          · rw [ih.2 hwk, mul_zero, zero_add]; exact h2
          · obtain ⟨d'', hd''⟩ := exists_sub_single_of_ne_zero hwk
            have h1 : FreeAlgebra.ι R a *
                r3Rsd q a (FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l)) ∈
                multiDegSubmodule R I d' := by
              rw [hdw, ← hd'', add_comm]
              exact multiDegSubmodule_mul R I hι (ih.1 d'' hd'')
            exact add_mem h1 h2
        · rw [r3_rsd_ι_of_ne q hak, zero_mul, add_zero]
          have hwk : wordMultiDeg (FreeMonoid.ofList l) k ≠ 0 := by
            have := congrArg (fun f : I →₀ ℕ ↦ f k) h'
            rw [wordMultiDeg_ofList_cons] at this
            simp [hak] at this
            omega
          obtain ⟨d'', hd''⟩ := exists_sub_single_of_ne_zero hwk
          have hd'_eq : Finsupp.single a 1 + d'' = d' := by
            apply add_right_cancel (b := Finsupp.single k 1)
            rw [add_assoc, hd'', ← wordMultiDeg_ofList_cons, h']
          rw [← hd'_eq]
          exact multiDegSubmodule_mul R I hι (ih.1 d'' hd'')
      · intro h0
        rw [wordMultiDeg_ofList_cons, add_apply] at h0
        have hak : a ≠ k := by
          intro h; subst h; simp at h0
        have hwk : wordMultiDeg (FreeMonoid.ofList l) k = 0 := by omega
        rw [basisFreeMonoid_ofList_cons, r3_rsd_mul, ih.2 hwk,
          r3_rsd_ι_of_ne q hak, mul_zero, zero_mul, add_zero]
  by_cases hw : wordMultiDeg w = d + Finsupp.single k 1
  · rw [multiDegProj_basisFreeMonoid_of_eq R I hw]
    exact (mem_multiDegSubmodule_iff R I).mp ((hmem w).1 d hw.symm)
  · rw [multiDegProj_basisFreeMonoid_of_ne R I hw, map_zero]
    by_cases hwk : wordMultiDeg w k = 0
    · rw [(hmem w).2 hwk, map_zero]
    · obtain ⟨d', hd'⟩ := exists_sub_single_of_ne_zero hwk
      have hdd' : d ≠ d' := fun h ↦ hw (h ▸ hd'.symm)
      have hmem' := (mem_multiDegSubmodule_iff R I).mp ((hmem w).1 d' hd')
      rw [← hmem', multiDegProj_comp_of_ne R I hdd']

end MultiDegreeGradingOps

section NicholsMultiDegree

variable {I R : Type*} [CommRing R]

/-- `nicholsRadical q` is multi-homogeneous: every `multiDegProj R I d` preserves it. -/
theorem multiDegProj_mem_nicholsRadical {q : Matrix I I R} (d : I →₀ ℕ) {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) : multiDegProj R I d u ∈ nicholsRadical q := by
  classical
  have hiter : ∀ (w : List I) (d' : I →₀ ℕ) (x : FreeAlgebra R I),
      multiDegProj R I d' (iteratedSkewDeriv q w x) =
        iteratedSkewDeriv q w (multiDegProj R I (d' + wordMultiDeg (FreeMonoid.ofList w)) x) := by
    intro w
    induction w with
    | nil => intro d' x; simp [wordMultiDeg]
    | cons k w ih =>
      intro d' x
      rw [iteratedSkewDeriv_cons_apply, multiDegProj_skewDeriv, ih, iteratedSkewDeriv_cons_apply]
      congr 2
      simp only [wordMultiDeg_def, List.map_cons, List.sum_cons]
      abel_nf
  intro w
  by_cases hsub : ∃ d' : I →₀ ℕ, d' + wordMultiDeg (FreeMonoid.ofList w) = d
  · rcases hsub with ⟨d', hd'⟩
    rw [← hd', ← hiter w d' u]
    by_cases hd0 : d' = 0
    · subst hd0; rw [algebraMapInv_multiDegProj_zero]; exact hu w
    · exact algebraMapInv_multiDegProj_of_ne_zero R I hd0 _
  · have h0 : multiDegProj R I 0 (iteratedSkewDeriv q w (multiDegProj R I d u)) = 0 := by
      rw [hiter w 0, zero_add]
      have hne : wordMultiDeg (FreeMonoid.ofList w) ≠ d := fun h ↦ hsub ⟨0, by simpa using h⟩
      rw [multiDegProj_comp_of_ne R I hne, map_zero]
    rw [← algebraMapInv_multiDegProj_zero, h0, map_zero]

/-- Descended multi-degree `d : I →₀ ℕ` projection on `NicholsAlgebra q`. -/
noncomputable def nicholsMultiDegProj (q : Matrix I I R) (d : I →₀ ℕ) :
    NicholsAlgebra q →ₗ[R] NicholsAlgebra q where
  toFun := QuotientAddGroup.lift (nicholsIdeal q).toAddSubgroup
    ((mk q).toLinearMap.comp (multiDegProj R I d)).toAddMonoidHom fun _ hu ↦
      mk_eq_zero_iff.mpr (multiDegProj_mem_nicholsRadical d hu)
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨u, rfl⟩ := mk_surjective q x
    change mk q (multiDegProj R I d (r • u)) = r • mk q (multiDegProj R I d u)
    rw [map_smul, map_smul]

@[simp] theorem nicholsMultiDegProj_mk (q : Matrix I I R) (d : I →₀ ℕ) (u : FreeAlgebra R I) :
    nicholsMultiDegProj q d (mk q u) = mk q (multiDegProj R I d u) := rfl

theorem nicholsMultiDegProj_idempotent (q : Matrix I I R) (d : I →₀ ℕ) (x : NicholsAlgebra q) :
    nicholsMultiDegProj q d (nicholsMultiDegProj q d x) = nicholsMultiDegProj q d x := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsMultiDegProj_mk, nicholsMultiDegProj_mk, multiDegProj_idempotent]

theorem nicholsMultiDegProj_comp_of_ne (q : Matrix I I R) {d₁ d₂ : I →₀ ℕ} (hne : d₁ ≠ d₂)
    (x : NicholsAlgebra q) :
    nicholsMultiDegProj q d₁ (nicholsMultiDegProj q d₂ x) = 0 := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsMultiDegProj_mk, nicholsMultiDegProj_mk, multiDegProj_comp_of_ne R I hne, map_zero]

theorem sum_nicholsMultiDegProj_eq (q : Matrix I I R) (x : NicholsAlgebra q) :
    ∃ s : Finset (I →₀ ℕ), ∑ d ∈ s, nicholsMultiDegProj q d x = x := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rcases sum_multiDegProj_eq R I u with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  simp only [nicholsMultiDegProj_mk, ← map_sum, hs]

/-- Multi-degree `d : I →₀ ℕ` submodule of `NicholsAlgebra q`. -/
noncomputable def nicholsMultiDegSubmodule (q : Matrix I I R) (d : I →₀ ℕ) :
    Submodule R (NicholsAlgebra q) :=
  LinearMap.range (nicholsMultiDegProj q d)

theorem mem_nicholsMultiDegSubmodule_iff (q : Matrix I I R) {d : I →₀ ℕ} {x : NicholsAlgebra q} :
    x ∈ nicholsMultiDegSubmodule q d ↔ nicholsMultiDegProj q d x = x := by
  constructor
  · rintro ⟨y, rfl⟩; exact nicholsMultiDegProj_idempotent q d y
  · intro h; exact ⟨x, h⟩

theorem mk_mem_nicholsMultiDegSubmodule (q : Matrix I I R) {d : I →₀ ℕ} {u : FreeAlgebra R I}
    (hu : u ∈ multiDegSubmodule R I d) : mk q u ∈ nicholsMultiDegSubmodule q d := by
  rw [mem_nicholsMultiDegSubmodule_iff, nicholsMultiDegProj_mk,
    (mem_multiDegSubmodule_iff R I).mp hu]

theorem one_mem_nicholsMultiDegSubmodule_zero (q : Matrix I I R) :
    (1 : NicholsAlgebra q) ∈ nicholsMultiDegSubmodule q 0 := by
  have h1 : (1 : FreeAlgebra R I) ∈ multiDegSubmodule R I 0 := by
    simpa [TauCeti.basisFreeMonoid_apply] using
      basisFreeMonoid_mem_multiDegSubmodule R I (w := 1) wordMultiDeg_one
  simpa using mk_mem_nicholsMultiDegSubmodule q h1

theorem ι_mem_nicholsMultiDegSubmodule (q : Matrix I I R) (i : I) :
    ι q i ∈ nicholsMultiDegSubmodule q (Finsupp.single i 1) := by
  have h1 : FreeAlgebra.ι R i ∈ multiDegSubmodule R I (Finsupp.single i 1) := by
    simpa [TauCeti.basisFreeMonoid_apply] using
      basisFreeMonoid_mem_multiDegSubmodule R I (w := FreeMonoid.of i) (wordMultiDeg_of i)
  exact mk_mem_nicholsMultiDegSubmodule q h1

theorem nicholsMultiDegSubmodule_mul (q : Matrix I I R) {d₁ d₂ : I →₀ ℕ} {x y : NicholsAlgebra q}
    (hx : x ∈ nicholsMultiDegSubmodule q d₁) (hy : y ∈ nicholsMultiDegSubmodule q d₂) :
    x * y ∈ nicholsMultiDegSubmodule q (d₁ + d₂) := by
  rcases hx with ⟨x', rfl⟩; rcases hy with ⟨y', rfl⟩
  rcases mk_surjective q x' with ⟨u, rfl⟩; rcases mk_surjective q y' with ⟨v, rfl⟩
  rw [nicholsMultiDegProj_mk, nicholsMultiDegProj_mk, ← map_mul]
  exact mk_mem_nicholsMultiDegSubmodule q
    (multiDegSubmodule_mul R I (multiDegProj_mem_multiDegSubmodule R I d₁ u)
      (multiDegProj_mem_multiDegSubmodule R I d₂ v))

theorem nicholsRowTwist_of_mem_multiDeg (q : Matrix I I R) (i : I) {d : I →₀ ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsMultiDegSubmodule q d) :
    nicholsRowTwist q i x = bichar q (Finsupp.single i 1) d • x := by
  rcases hx with ⟨x', rfl⟩; rcases mk_surjective q x' with ⟨u, rfl⟩
  rw [nicholsMultiDegProj_mk, nicholsRowTwist_mk,
    rowTwist_of_mem_multiDeg q i (multiDegProj_mem_multiDegSubmodule R I d u), map_smul]

theorem nicholsColTwist_of_mem_multiDeg (q : Matrix I I R) (k : I) {d : I →₀ ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsMultiDegSubmodule q d) :
    nicholsColTwist q k x = bichar q d (Finsupp.single k 1) • x := by
  rcases hx with ⟨x', rfl⟩; rcases mk_surjective q x' with ⟨u, rfl⟩
  rw [nicholsMultiDegProj_mk, nicholsColTwist_mk,
    colTwist_of_mem_multiDeg q k (multiDegProj_mem_multiDegSubmodule R I d u), map_smul]

theorem nicholsMultiDegProj_skewDeriv (q : Matrix I I R) (k : I) (d : I →₀ ℕ)
    (x : NicholsAlgebra q) :
    nicholsMultiDegProj q d (nicholsSkewDeriv q k x) =
      nicholsSkewDeriv q k (nicholsMultiDegProj q (d + Finsupp.single k 1) x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsSkewDeriv_mk, nicholsMultiDegProj_mk, multiDegProj_skewDeriv,
    ← nicholsSkewDeriv_mk, ← nicholsMultiDegProj_mk]

theorem nicholsMultiDegProj_rightSkewDeriv (q : Matrix I I R) (k : I) (d : I →₀ ℕ)
    (x : NicholsAlgebra q) :
    nicholsMultiDegProj q d (r3Nrsd q k x) =
      r3Nrsd q k (nicholsMultiDegProj q (d + Finsupp.single k 1) x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [r3_nrsd_mk, nicholsMultiDegProj_mk, multiDegProj_rightSkewDeriv,
    ← r3_nrsd_mk, ← nicholsMultiDegProj_mk]

theorem counit_nicholsMultiDegProj_zero (q : Matrix I I R) (x : NicholsAlgebra q) :
    counit q (nicholsMultiDegProj q 0 x) = counit q x := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsMultiDegProj_mk, counit_mk, counit_mk, algebraMapInv_multiDegProj_zero]

theorem counit_nicholsMultiDegProj_of_ne_zero (q : Matrix I I R) {d : I →₀ ℕ} (hd : d ≠ 0)
    (x : NicholsAlgebra q) : counit q (nicholsMultiDegProj q d x) = 0 := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsMultiDegProj_mk, counit_mk, algebraMapInv_multiDegProj_of_ne_zero R I hd]

theorem nicholsMultiDegSubmodule_zero_eq_span_one (q : Matrix I I R) {x : NicholsAlgebra q}
    (hx : x ∈ nicholsMultiDegSubmodule q 0) :
    x = algebraMap R (NicholsAlgebra q) (counit q x) := by
  rcases hx with ⟨x', rfl⟩; rcases mk_surjective q x' with ⟨u, rfl⟩
  rw [nicholsMultiDegProj_mk, counit_mk, algebraMapInv_multiDegProj_zero, ← (mk q).commutes]
  congr 1
  refine LinearMap.congr_fun
    (f := multiDegProj R I 0)
    (g := (Algebra.linearMap R (FreeAlgebra R I)).comp FreeAlgebra.algebraMapInv.toLinearMap)
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply]
  rcases hwl : w.toList with _ | ⟨a, l⟩
  · have hw1 : w = 1 := by rw [← FreeMonoid.ofList_toList w, hwl]; rfl
    subst hw1
    rw [multiDegProj_basisFreeMonoid_of_eq R I wordMultiDeg_one]
    simp [TauCeti.basisFreeMonoid_apply]
  · have hdeg_ne : wordMultiDeg w ≠ 0 := by
      intro h0
      have := congrArg (fun f : I →₀ ℕ ↦ f a) h0
      rw [wordMultiDeg, hwl, List.map_cons, List.sum_cons, add_apply,
        Finsupp.single_eq_same] at this
      simp only [zero_apply] at this
      omega
    have haug0 : FreeAlgebra.algebraMapInv (FreeAlgebra.basisFreeMonoid R I w) = 0 := by
      rw [TauCeti.basisFreeMonoid_apply, hwl]
      simp [FreeAlgebra.algebraMapInv]
    rw [multiDegProj_basisFreeMonoid_of_ne R I hdeg_ne, haug0, map_zero]

/-- Multi-degree support of `NicholsAlgebra q`: the set of `d : I →₀ ℕ` with nonzero component. -/
def nicholsSupport (q : Matrix I I R) : Set (I →₀ ℕ) :=
  { d : I →₀ ℕ | nicholsMultiDegSubmodule q d ≠ ⊥ }

theorem mem_nicholsSupport_iff (q : Matrix I I R) (d : I →₀ ℕ) :
    d ∈ nicholsSupport q ↔ ∃ x ∈ nicholsMultiDegSubmodule q d, x ≠ 0 := by
  simp [nicholsSupport, Submodule.ne_bot_iff]

theorem zero_mem_nicholsSupport [Nontrivial R] (q : Matrix I I R) :
    (0 : I →₀ ℕ) ∈ nicholsSupport q := by
  rw [mem_nicholsSupport_iff]
  refine ⟨1, one_mem_nicholsMultiDegSubmodule_zero q, ?_⟩
  intro h1
  have := congrArg (counit q) h1
  simp at this

theorem single_mem_nicholsSupport [Nontrivial R] (q : Matrix I I R) (i : I) :
    Finsupp.single i 1 ∈ nicholsSupport q := by
  rw [mem_nicholsSupport_iff]
  exact ⟨ι q i, ι_mem_nicholsMultiDegSubmodule q i, (linearIndependent_ι q).ne_zero i⟩

/-- Any choice of nonzero vectors from distinct multi-degree components is linearly independent. -/
theorem linearIndependent_of_mem_nicholsMultiDeg {K : Type*} [Field K] (q : Matrix I I K)
    {S : Type*} {deg : S → I →₀ ℕ} (hdeg : Function.Injective deg) {v : S → NicholsAlgebra q}
    (hmem : ∀ s, v s ∈ nicholsMultiDegSubmodule q (deg s)) (hne : ∀ s, v s ≠ 0) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff_injective_finsuppLinearCombination]
  intro c₁ c₂ hsum
  have hproj_eval : ∀ (c : S →₀ K) (s : S),
      nicholsMultiDegProj q (deg s) (Finsupp.linearCombination K v c) = c s • v s := by
    intro c s
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    have hterm : ∀ s' ∈ c.support, nicholsMultiDegProj q (deg s) (c s' • v s') =
        if s' = s then c s • v s else 0 := by
      intro s' _
      rw [map_smul, ← (mem_nicholsMultiDegSubmodule_iff q).mp (hmem s')]
      by_cases hss : s' = s
      · subst hss
        rw [nicholsMultiDegProj_idempotent, (mem_nicholsMultiDegSubmodule_iff q).mp (hmem s')]
        simp only [↓reduceIte]
      · have hne_deg : deg s ≠ deg s' := fun h ↦ hss (hdeg h).symm
        rw [nicholsMultiDegProj_comp_of_ne q hne_deg, smul_zero]
        simp only [hss, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support s]
    by_cases hs : s ∈ c.support
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte, Finsupp.notMem_support_iff.mp hs, zero_smul]
  ext s
  have hEq : c₁ s • v s = c₂ s • v s := by
    rw [← hproj_eval c₁ s, ← hproj_eval c₂ s, hsum]
  have hsub : (c₁ s - c₂ s) • v s = 0 := by
    rw [Algebra.smul_def, map_sub, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def, hEq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hne s))

/-- Finite-dimensionality of `NicholsAlgebra q` implies finiteness of its multi-degree support. -/
theorem nicholsSupport_finite {K : Type*} [Field K] (q : Matrix I I K)
    (hfin : Module.Finite K (NicholsAlgebra q)) : (nicholsSupport q).Finite := by
  classical
  have hv : ∀ d : nicholsSupport q, ∃ x : NicholsAlgebra q,
      x ∈ nicholsMultiDegSubmodule q d.val ∧ x ≠ 0 :=
    fun d ↦ (mem_nicholsSupport_iff q d.val).mp d.property
  choose v hv_mem hv_ne using hv
  have hli : LinearIndependent K v :=
    linearIndependent_of_mem_nicholsMultiDeg q Subtype.val_injective hv_mem hv_ne
  exact Set.finite_coe_iff.mp (Cardinal.mk_lt_aleph0_iff.mp hli.lt_aleph0_of_finite)

end NicholsMultiDegree

end NicholsAlgebra
