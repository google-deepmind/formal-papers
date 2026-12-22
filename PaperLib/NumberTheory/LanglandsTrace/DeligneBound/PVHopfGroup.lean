module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.AffineHopfGroup
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.PicardVessiotGalois

import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Hopf Algebra Structure on the Picard–Vessiot Algebra

This file endows the Picard–Vessiot Hopf algebra `pvHopfAlg D A` with its canonical commutative
Hopf algebra (`AffineGroupAlg`) structure and proves that its group of `K`-points is canonically
isomorphic to the differential Galois group `PVGal D A`.

## Main results

1. `Dwork.pvHopfZ`, `Dwork.pvHopfZInv`, `Dwork.pvHopfAlg_adjoin_Z`: the fundamental matrix
   generators `Z = (Φ⁻¹ ⊗ 1)(1 ⊗ Φ)` and `Z⁻¹` of `pvHopfAlg D A`.
2. `Dwork.pvHopfCounit`, `Dwork.pvHopfAntipode`, `Dwork.pvHopfComul`, `Dwork.pvAffineGroupAlg`:
   the `AffineGroupAlg K (pvHopfAlg D A)` structure.
3. `Dwork.pvGalEquivAffinePt`: group isomorphism
   `PVGal D A ≃* AffineGroupPt (pvAffineGroupAlg D hconst A)`.
-/

public section

open scoped TensorProduct

namespace Dwork

section PVHopfStructure

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private lemma algHom_eq_of_adjoin_eq_top {A B : Type*} [CommRing A] [Semiring B]
    [Algebra K A] [Algebra K B] {s : Set A} (hs : Algebra.adjoin K s = ⊤)
    {f g : A →ₐ[K] B} (hfg : ∀ x ∈ s, f x = g x) : f = g := by
  ext a
  have ha : a ∈ Algebra.adjoin K s := hs.symm ▸ trivial
  exact Algebra.adjoin_induction hfg (fun c => by rw [f.commutes, g.commutes])
    (fun _ _ _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun _ _ _ _ hx hy => by rw [map_mul, map_mul, hx, hy]) ha

/-- Matrix entries `Z_{ij} = ∑_k Φ⁻¹_{ik} ⊗_L Φ_{kj}` generating `pvHopfAlg D A`. -/
noncomputable def pvHopfZ {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) : pvHopfAlg D A :=
  ⟨∑ k : Fin n, pvFundMatInv D A i k ⊗ₜ[L] pvFundMat D A k j, by
    rw [mem_pvHopfAlg, map_sum]
    have hterm : ∀ k : Fin n,
        pvTensorDeriv D A (pvFundMatInv D A i k ⊗ₜ[L] pvFundMat D A k j) =
        (-(∑ r : Fin n, (pvFundMatInv D A i r * algebraMap L (PVRing D A) (A r k)) ⊗ₜ[L]
            pvFundMat D A k j)) +
        ∑ r : Fin n, (pvFundMatInv D A i k * algebraMap L (PVRing D A) (A k r)) ⊗ₜ[L]
            pvFundMat D A r j := fun k => by
      rw [pvTensorDeriv_tmul, pvFundMatInv_deriv, pvFundMat_deriv, TensorProduct.neg_tmul,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_comm (pvFundMatInv _ _ _ _)]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_comm]
    exact neg_add_cancel _⟩

/-- Inverse matrix entries `ZInv_{ij} = ∑_k Φ_{kj} ⊗_L Φ⁻¹_{ik}` in `pvHopfAlg D A`. -/
noncomputable def pvHopfZInv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) : pvHopfAlg D A :=
  ⟨∑ k : Fin n, pvFundMat D A k j ⊗ₜ[L] pvFundMatInv D A i k, by
    rw [mem_pvHopfAlg, map_sum]
    have hterm : ∀ k : Fin n,
        pvTensorDeriv D A (pvFundMat D A k j ⊗ₜ[L] pvFundMatInv D A i k) =
        (∑ r : Fin n, (algebraMap L (PVRing D A) (A k r) * pvFundMat D A r j) ⊗ₜ[L]
            pvFundMatInv D A i k) +
        -(∑ r : Fin n, (algebraMap L (PVRing D A) (A r k) * pvFundMat D A k j) ⊗ₜ[L]
            pvFundMatInv D A i r) := fun k => by
      rw [pvTensorDeriv_tmul, pvFundMat_deriv, pvFundMatInv_deriv, TensorProduct.sum_tmul,
        TensorProduct.tmul_neg, TensorProduct.tmul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm (pvFundMatInv _ _ _ _), ← Algebra.smul_def, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    conv_rhs => rw [← add_neg_cancel (∑ k : Fin n, ∑ r : Fin n,
      (algebraMap L (PVRing D A) (A k r) * pvFundMat D A r j) ⊗ₜ[L] pvFundMatInv D A i k)]
    congr 1; congr 1; exact Finset.sum_comm⟩

@[simp]
lemma pvHopfZ_coe {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    (pvHopfZ D A i j).val = ∑ k : Fin n, pvFundMatInv D A i k ⊗ₜ[L] pvFundMat D A k j := by rfl

@[simp]
lemma pvHopfZInv_coe {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    (pvHopfZInv D A i j).val = ∑ k : Fin n, pvFundMat D A k j ⊗ₜ[L] pvFundMatInv D A i k := by rfl

lemma pvHopfZ_mul_inv_and_inv_mul {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    (∑ k : Fin n, pvHopfZ D A i k * pvHopfZInv D A k j =
      (1 : Matrix (Fin n) (Fin n) (pvHopfAlg D A)) i j) ∧
    (∑ k : Fin n, pvHopfZInv D A i k * pvHopfZ D A k j =
      (1 : Matrix (Fin n) (Fin n) (pvHopfAlg D A)) i j) := by
  let R := PVRing D A
  let Φ₁ : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
    (pvFundMat D A).map
      (Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := R) (B := R)).toRingHom
  let Φ₁i : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
    (pvFundMatInv D A).map
      (Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := R) (B := R)).toRingHom
  let Φ₂ : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
    (pvFundMat D A).map
      (Algebra.TensorProduct.includeRight (R := L) (A := R) (B := R)).toRingHom
  let Φ₂i : Matrix (Fin n) (Fin n) (R ⊗[L] R) :=
    (pvFundMatInv D A).map
      (Algebra.TensorProduct.includeRight (R := L) (A := R) (B := R)).toRingHom
  have hZ : Matrix.of (fun a b => (pvHopfZ D A a b).val) = Φ₁i * Φ₂ := by
    ext a b; simp [Φ₁i, Φ₂, Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul]
  have hZi : Matrix.of (fun a b => (pvHopfZInv D A a b).val) = Φ₂i * Φ₁ := by
    ext a b; simp [Φ₂i, Φ₁, Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul]
  have h1a : Φ₁ * Φ₁i = 1 := by
    rw [← Matrix.map_mul, pvFundMat_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have h1b : Φ₁i * Φ₁ = 1 := by
    rw [← Matrix.map_mul, pvFundMatInv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2a : Φ₂ * Φ₂i = 1 := by
    rw [← Matrix.map_mul, pvFundMat_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2b : Φ₂i * Φ₂ = 1 := by
    rw [← Matrix.map_mul, pvFundMatInv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hp1 : Matrix.of (fun a b => (pvHopfZ D A a b).val) *
      Matrix.of (fun a b => (pvHopfZInv D A a b).val) = 1 := by
    rw [hZ, hZi, Matrix.mul_assoc, ← Matrix.mul_assoc Φ₂, h2a, Matrix.one_mul, h1b]
  have hp2 : Matrix.of (fun a b => (pvHopfZInv D A a b).val) *
      Matrix.of (fun a b => (pvHopfZ D A a b).val) = 1 := by
    rw [hZi, hZ, Matrix.mul_assoc, ← Matrix.mul_assoc Φ₁, h1a, Matrix.one_mul, h2b]
  constructor
  · apply Subtype.ext
    change (pvHopfAlg D A).val (∑ k : Fin n, pvHopfZ D A i k * pvHopfZInv D A k j) = _
    rw [map_sum]
    simp only [map_mul, Subalgebra.coe_val]
    have h := congrFun (congrFun hp1 i) j
    simp only [Matrix.mul_apply, Matrix.of_apply] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  · apply Subtype.ext
    change (pvHopfAlg D A).val (∑ k : Fin n, pvHopfZInv D A i k * pvHopfZ D A k j) = _
    rw [map_sum]
    simp only [map_mul, Subalgebra.coe_val]
    have h := congrFun (congrFun hp2 i) j
    simp only [Matrix.mul_apply, Matrix.of_apply] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]

private lemma pvTorsorEquiv_fundMat [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    pvTorsorEquiv D hconst A (∑ k : Fin n, pvFundMat D A i k ⊗ₜ[K] pvHopfZ D A k j) =
      (1 : PVRing D A) ⊗ₜ[L] pvFundMat D A i j := by
  rw [map_sum]
  have hterm : ∀ k : Fin n,
      pvTorsorEquiv D hconst A (pvFundMat D A i k ⊗ₜ[K] pvHopfZ D A k j) =
      ∑ m : Fin n, (pvFundMat D A i k * pvFundMatInv D A k m) ⊗ₜ[L] pvFundMat D A m j := fun k => by
    rw [pvTorsorEquiv_tmul, pvHopfZ_coe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm]
  have hinner : ∀ m : Fin n,
      ∑ k : Fin n, (pvFundMat D A i k * pvFundMatInv D A k m) ⊗ₜ[L] pvFundMat D A m j =
        ((1 : Matrix (Fin n) (Fin n) (PVRing D A)) i m) ⊗ₜ[L] pvFundMat D A m j := fun m => by
    rw [← TensorProduct.sum_tmul]
    congr 1
    have h := congrFun (congrFun (pvFundMat_mul_inv D A) i) m
    rwa [Matrix.mul_apply] at h
  rw [Finset.sum_congr rfl fun m _ => hinner m,
    Finset.sum_eq_single i
      (fun m _ hmi => by rw [Matrix.one_apply_ne (Ne.symm hmi), TensorProduct.zero_tmul])
      (fun h => absurd (Finset.mem_univ i) h), Matrix.one_apply_eq]

private lemma pvTorsorEquiv_detInv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    pvTorsorEquiv D hconst A
        (pvDetInv D A ⊗ₜ[K] (Matrix.of fun i j => pvHopfZInv D A i j).det) =
      (1 : PVRing D A) ⊗ₜ[L] pvDetInv D A := by
  let R := PVRing D A
  let H := pvHopfAlg D A
  let eT := pvTorsorEquiv D hconst A
  let Zmat : Matrix (Fin n) (Fin n) H := Matrix.of fun i j => pvHopfZ D A i j
  let ZImat : Matrix (Fin n) (Fin n) H := Matrix.of fun i j => pvHopfZInv D A i j
  have hZZI : Zmat * ZImat = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    exact (pvHopfZ_mul_inv_and_inv_mul D A i j).1
  have hΦZ : eT ((pvFundMat D A).det ⊗ₜ[K] Zmat.det) = (1 : R) ⊗ₜ[L] (pvFundMat D A).det := by
    let M1 : Matrix (Fin n) (Fin n) (R ⊗[K] H) :=
      (pvFundMat D A).map
        (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := R) (B := H)).toRingHom
    let M2 : Matrix (Fin n) (Fin n) (R ⊗[K] H) :=
      Zmat.map (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := H)).toRingHom
    have hM1d : M1.det = (pvFundMat D A).det ⊗ₜ[K] (1 : H) :=
      ((Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := R) (B := H)).toRingHom.map_det
        (pvFundMat D A)).symm
    have hM2d : M2.det = (1 : R) ⊗ₜ[K] Zmat.det :=
      ((Algebra.TensorProduct.includeRight (R := K) (A := R) (B := H)).toRingHom.map_det Zmat).symm
    have hprod : (M1 * M2).det = (pvFundMat D A).det ⊗ₜ[K] Zmat.det := by
      rw [Matrix.det_mul, hM1d, hM2d, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← hprod]
    change eT.toRingHom (M1 * M2).det = _
    rw [RingHom.map_det]
    have hmap : eT.toRingHom.mapMatrix (M1 * M2) =
        (Algebra.TensorProduct.includeRight
          (R := L) (A := R) (B := R)).toRingHom.mapMatrix (pvFundMat D A) := by
      ext i j
      change eT (∑ k : Fin n,
          (pvFundMat D A i k ⊗ₜ[K] (1 : H)) * ((1 : R) ⊗ₜ[K] pvHopfZ D A k j)) =
        (1 : R) ⊗ₜ[L] pvFundMat D A i j
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact pvTorsorEquiv_fundMat D hconst A i j
    rw [hmap, ← RingHom.map_det]; rfl
  have hmul : ((1 : R) ⊗ₜ[L] (pvFundMat D A).det) * eT (pvDetInv D A ⊗ₜ[K] ZImat.det) = 1 := by
    rw [← hΦZ, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, pvFundMat_det_mul,
      ← Matrix.det_mul, hZZI, Matrix.det_one, ← Algebra.TensorProduct.one_def, map_one]
  have hmul2 : ((1 : R) ⊗ₜ[L] pvDetInv D A) * ((1 : R) ⊗ₜ[L] (pvFundMat D A).det) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, pvFundMat_det_mul,
      Algebra.TensorProduct.one_def]
  calc eT (pvDetInv D A ⊗ₜ[K] ZImat.det)
      = 1 * eT (pvDetInv D A ⊗ₜ[K] ZImat.det) := (one_mul _).symm
    _ = (((1 : R) ⊗ₜ[L] pvDetInv D A) * ((1 : R) ⊗ₜ[L] (pvFundMat D A).det)) *
          eT (pvDetInv D A ⊗ₜ[K] ZImat.det) := by rw [hmul2]
    _ = ((1 : R) ⊗ₜ[L] pvDetInv D A) *
          (((1 : R) ⊗ₜ[L] (pvFundMat D A).det) * eT (pvDetInv D A ⊗ₜ[K] ZImat.det)) :=
        mul_assoc _ _ _
    _ = (1 : R) ⊗ₜ[L] pvDetInv D A := by rw [hmul, mul_one]

private lemma exists_linearMap_one_eq_one {A : Type*} [Ring A] [Nontrivial A] [Algebra K A] :
    ∃ φ : A →ₗ[K] K, φ 1 = 1 := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  have hne : b.repr (1 : A) ≠ 0 := fun h0 =>
    one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  exact ⟨(b.repr 1 i)⁻¹ • b.coord i, by simp [inv_mul_cancel₀ hi]⟩

private lemma tensor_adjoin_ev_mem {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (B₀ : Subalgebra K B) (φ : A →ₗ[K] K)
    (ev : A ⊗[K] B →ₗ[K] B) (hev : ∀ (a : A) (b : B), ev (a ⊗ₜ[K] b) = φ a • b)
    {u : A ⊗[K] B}
    (hu : u ∈ Algebra.adjoin K
      (Set.range (fun a : A => a ⊗ₜ[K] (1 : B)) ∪
        Set.range (fun b : B₀ => (1 : A) ⊗ₜ[K] b.val))) :
    ev u ∈ B₀ := by
  let P : Submodule K (A ⊗[K] B) :=
    Submodule.span K {t | ∃ (a : A) (b : B), b ∈ B₀ ∧ t = a ⊗ₜ[K] b}
  have hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
    intro x hx
    refine Submodule.span_induction ?_ (fun _ _ => by rw [zero_mul]; exact P.zero_mem)
      (fun _ _ _ _ h1 h2 y hy => by rw [add_mul]; exact P.add_mem (h1 y hy) (h2 y hy))
      (fun c _ _ h1 y hy => by rw [smul_mul_assoc]; exact P.smul_mem c (h1 y hy)) hx
    rintro _ ⟨a₁, b₁, hb₁, rfl⟩ y hy
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact P.zero_mem)
      (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact P.add_mem h1 h2)
      (fun c _ _ h1 => by rw [mul_smul_comm]; exact P.smul_mem c h1) hy
    rintro _ ⟨a₂, b₂, hb₂, rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact Submodule.subset_span ⟨a₁ * a₂, b₁ * b₂, B₀.mul_mem hb₁ hb₂, rfl⟩
  have huP : u ∈ P := Algebra.adjoin_induction
    (by rintro _ (⟨a, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩)
        · exact Submodule.subset_span ⟨a, 1, B₀.one_mem, rfl⟩
        · exact Submodule.subset_span ⟨1, b, hb, rfl⟩)
    (fun c => Submodule.subset_span ⟨algebraMap K A c, 1, B₀.one_mem, rfl⟩)
    (fun _ _ _ _ hx hy => P.add_mem hx hy)
    (fun _ _ _ _ hx hy => hmul _ hx _ hy) hu
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact B₀.zero_mem)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact B₀.add_mem hx hy)
    (fun c _ _ hx => by rw [map_smul]; exact B₀.smul_mem hx c) huP
  rintro _ ⟨a, b, hb, rfl⟩
  rw [hev a b]
  exact B₀.smul_mem hb (φ a)

private lemma pvHopfAlg_adjoin_U_top [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    let H₀ : Subalgebra K (pvHopfAlg D A) :=
      Algebra.adjoin K
        (Set.range (fun p : Fin n × Fin n => pvHopfZ D A p.1 p.2) ∪
          Set.range (fun p : Fin n × Fin n => pvHopfZInv D A p.1 p.2))
    Algebra.adjoin K
      (Set.range (fun r : PVRing D A => r ⊗ₜ[K] (1 : pvHopfAlg D A)) ∪
        Set.range (fun h : H₀ => (1 : PVRing D A) ⊗ₜ[K] h.val)) = ⊤ := by
  intro H₀
  let R := PVRing D A
  let H := pvHopfAlg D A
  let eT := pvTorsorEquiv D hconst A
  let U : Subalgebra K (R ⊗[K] H) :=
    Algebra.adjoin K
      (Set.range (fun r : R => r ⊗ₜ[K] (1 : H)) ∪
        Set.range (fun h : H₀ => (1 : R) ⊗ₜ[K] h.val))
  have htmulU : ∀ (r : R) (h : H), h ∈ H₀ → r ⊗ₜ[K] h ∈ U := fun r h hh => by
    have h1 : r ⊗ₜ[K] (1 : H) ∈ U := Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩)
    have h2 : (1 : R) ⊗ₜ[K] h ∈ U := Algebra.subset_adjoin (Or.inr ⟨⟨h, hh⟩, rfl⟩)
    have heq : r ⊗ₜ[K] h = (r ⊗ₜ[K] (1 : H)) * ((1 : R) ⊗ₜ[K] h) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [heq]; exact U.mul_mem h1 h2
  let S_im : Subalgebra L (R ⊗[L] R) :=
    { carrier := {z | eT.symm z ∈ U}
      mul_mem' := fun hx hy => by
        change eT.symm (_ * _) ∈ U; rw [map_mul]; exact U.mul_mem hx hy
      one_mem' := by change eT.symm 1 ∈ U; rw [map_one]; exact U.one_mem
      add_mem' := fun hx hy => by
        change eT.symm (_ + _) ∈ U; rw [map_add]; exact U.add_mem hx hy
      zero_mem' := by change eT.symm 0 ∈ U; rw [map_zero]; exact U.zero_mem
      algebraMap_mem' := fun l => by
        have heq : algebraMap L (R ⊗[L] R) l = eT (algebraMap L R l ⊗ₜ[K] (1 : H)) := by
          rw [pvTorsorEquiv_tmul, Subalgebra.coe_one, mul_one]; rfl
        change eT.symm (algebraMap L (R ⊗[L] R) l) ∈ U
        rw [heq, AlgEquiv.symm_apply_apply]
        exact htmulU _ 1 H₀.one_mem }
  have hleft : ∀ r : R, r ⊗ₜ[L] (1 : R) ∈ S_im := fun r => by
    have heq : r ⊗ₜ[L] (1 : R) = eT (r ⊗ₜ[K] (1 : H)) := by
      rw [pvTorsorEquiv_tmul, Subalgebra.coe_one, mul_one]
    change eT.symm (r ⊗ₜ[L] (1 : R)) ∈ U
    rw [heq, AlgEquiv.symm_apply_apply]; exact htmulU r 1 H₀.one_mem
  have hright : ∀ r : R, (1 : R) ⊗ₜ[L] r ∈ S_im := fun r => by
    let T : Subalgebra L R := S_im.comap Algebra.TensorProduct.includeRight
    suffices hT : T = ⊤ by
      have : r ∈ T := hT.symm ▸ trivial; exact this
    rw [eq_top_iff, ← pvRing_adjoin_generators D A, Algebra.adjoin_le_iff]
    rintro _ (⟨⟨i, j⟩, rfl⟩ | rfl)
    · change eT.symm ((1 : R) ⊗ₜ[L] pvFundMat D A i j) ∈ U
      rw [← pvTorsorEquiv_fundMat D hconst A i j, AlgEquiv.symm_apply_apply]
      exact U.sum_mem fun k _ => htmulU _ _ (Algebra.subset_adjoin (Or.inl ⟨(k, j), rfl⟩))
    · change eT.symm ((1 : R) ⊗ₜ[L] pvDetInv D A) ∈ U
      rw [← pvTorsorEquiv_detInv D hconst A, AlgEquiv.symm_apply_apply]
      apply htmulU
      rw [Matrix.det_apply]
      refine H₀.sum_mem fun σ _ => ?_
      rw [Units.smul_def]
      exact zsmul_mem (H₀.prod_mem fun i _ => Algebra.subset_adjoin (Or.inr ⟨(σ i, i), rfl⟩)) _
  have hSim_all : ∀ z : R ⊗[L] R, z ∈ S_im := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have : a ⊗ₜ[L] b = (a ⊗ₜ[L] (1 : R)) * ((1 : R) ⊗ₜ[L] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [this]; exact S_im.mul_mem (hleft a) (hright b)
    | add x y hx hy => exact S_im.add_mem hx hy
  rw [eq_top_iff]; intro u _
  have hu : eT u ∈ S_im := hSim_all (eT u)
  change eT.symm (eT u) ∈ U at hu
  rwa [AlgEquiv.symm_apply_apply] at hu

/-- The matrix entries `pvHopfZ` and `pvHopfZInv` generate `pvHopfAlg D A` as a `K`-algebra. -/
theorem pvHopfAlg_adjoin_Z [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    Algebra.adjoin K
      (Set.range (fun p : Fin n × Fin n => pvHopfZ D A p.1 p.2) ∪
        Set.range (fun p : Fin n × Fin n => pvHopfZInv D A p.1 p.2)) = ⊤ := by
  let H₀ : Subalgebra K (pvHopfAlg D A) :=
    Algebra.adjoin K
      (Set.range (fun p : Fin n × Fin n => pvHopfZ D A p.1 p.2) ∪
        Set.range (fun p : Fin n × Fin n => pvHopfZInv D A p.1 p.2))
  have hU_top := pvHopfAlg_adjoin_U_top D hconst A
  obtain ⟨φ, hφ1⟩ := exists_linearMap_one_eq_one (K := K) (A := PVRing D A)
  let ev : PVRing D A ⊗[K] pvHopfAlg D A →ₗ[K] pvHopfAlg D A :=
    (TensorProduct.lid K (pvHopfAlg D A)).toLinearMap.comp (LinearMap.rTensor (pvHopfAlg D A) φ)
  have hev : ∀ (r : PVRing D A) (h : pvHopfAlg D A), ev (r ⊗ₜ[K] h) = φ r • h := fun _ _ => rfl
  rw [eq_top_iff]; intro h _
  have h1 : (1 : PVRing D A) ⊗ₜ[K] h ∈ Algebra.adjoin K
      (Set.range (fun r : PVRing D A => r ⊗ₜ[K] (1 : pvHopfAlg D A)) ∪
        Set.range (fun x : H₀ => (1 : PVRing D A) ⊗ₜ[K] x.val)) := hU_top.symm ▸ trivial
  have hmem : ev ((1 : PVRing D A) ⊗ₜ[K] h) ∈ H₀ := tensor_adjoin_ev_mem H₀ φ ev hev h1
  rw [hev 1 h, hφ1, one_smul] at hmem
  exact hmem

private lemma pvHopfAlg_lmul_const [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (h : pvHopfAlg D A) :
    Algebra.TensorProduct.lmul' L (S := PVRing D A) h.val ∈
      Set.range (algebraMap K (PVRing D A)) := by
  apply const_eq_K_pvRing D hconst A
  have hcomm : ∀ z : PVRing D A ⊗[L] PVRing D A,
      pvDeriv D A (Algebra.TensorProduct.lmul' L (S := PVRing D A) z) =
        Algebra.TensorProduct.lmul' L (S := PVRing D A) (pvTensorDeriv D A z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.lmul'_apply_tmul, pvTensorDeriv_tmul, map_add,
        (pvDeriv D A).leibniz, smul_eq_mul, add_comm, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hcomm, (mem_pvHopfAlg D A).mp h.property, map_zero]

/-- Counit `pvHopfAlg D A →ₐ[K] K` given by multiplication `R ⊗_L R → R` into `K ⊂ R`. -/
noncomputable def pvHopfCounit [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    pvHopfAlg D A →ₐ[K] K where
  toFun h := (pvHopfAlg_lmul_const D hconst A h).choose
  map_one' := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvHopfAlg_lmul_const D hconst A 1).choose_spec, map_one]; exact map_one _)
  map_mul' x y := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvHopfAlg_lmul_const D hconst A (x * y)).choose_spec, map_mul,
      (pvHopfAlg_lmul_const D hconst A x).choose_spec,
      (pvHopfAlg_lmul_const D hconst A y).choose_spec]
    exact map_mul (Algebra.TensorProduct.lmul' L (S := PVRing D A)) x.val y.val)
  map_zero' := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvHopfAlg_lmul_const D hconst A 0).choose_spec, map_zero]; exact map_zero _)
  map_add' x y := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvHopfAlg_lmul_const D hconst A (x + y)).choose_spec, map_add,
      (pvHopfAlg_lmul_const D hconst A x).choose_spec,
      (pvHopfAlg_lmul_const D hconst A y).choose_spec]
    exact map_add (Algebra.TensorProduct.lmul' L (S := PVRing D A)) x.val y.val)
  commutes' c := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvHopfAlg_lmul_const D hconst A (algebraMap K _ c)).choose_spec]
    change Algebra.TensorProduct.lmul' L (S := PVRing D A)
      (algebraMap L (PVRing D A ⊗[L] PVRing D A) (algebraMap K L c)) = algebraMap K (PVRing D A) c
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply K L (PVRing D A)])

lemma pvHopfCounit_spec [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (h : pvHopfAlg D A) :
    algebraMap K (PVRing D A) (pvHopfCounit D hconst A h) =
      Algebra.TensorProduct.lmul' L (S := PVRing D A) h.val :=
  (pvHopfAlg_lmul_const D hconst A h).choose_spec

@[simp]
lemma pvHopfCounit_Z [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    pvHopfCounit D hconst A (pvHopfZ D A i j) = (1 : Matrix (Fin n) (Fin n) K) i j := by
  apply RingHom.injective (algebraMap K (PVRing D A))
  rw [pvHopfCounit_spec, pvHopfZ_coe, map_sum]
  have h := congrFun (congrFun (pvFundMatInv_mul D A) i) j
  rw [Matrix.mul_apply] at h
  have hsum : ∑ k : Fin n, Algebra.TensorProduct.lmul' L (S := PVRing D A)
      (pvFundMatInv D A i k ⊗ₜ[L] pvFundMat D A k j) =
      (1 : Matrix (Fin n) (Fin n) (PVRing D A)) i j := by
    simpa [Algebra.TensorProduct.lmul'_apply_tmul] using h
  rw [hsum]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

@[simp]
lemma pvHopfCounit_ZInv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    pvHopfCounit D hconst A (pvHopfZInv D A i j) = (1 : Matrix (Fin n) (Fin n) K) i j := by
  apply RingHom.injective (algebraMap K (PVRing D A))
  rw [pvHopfCounit_spec, pvHopfZInv_coe, map_sum]
  have h := congrFun (congrFun (pvFundMatInv_mul D A) i) j
  rw [Matrix.mul_apply] at h
  have hsum : ∑ k : Fin n, Algebra.TensorProduct.lmul' L (S := PVRing D A)
      (pvFundMat D A k j ⊗ₜ[L] pvFundMatInv D A i k) =
      (1 : Matrix (Fin n) (Fin n) (PVRing D A)) i j := by
    simpa [Algebra.TensorProduct.lmul'_apply_tmul, mul_comm] using h
  rw [hsum]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

/-- Antipode `pvHopfAlg D A →ₐ[K] pvHopfAlg D A` given by swapping the two factors of `R ⊗_L R`. -/
noncomputable def pvHopfAntipode {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    pvHopfAlg D A →ₐ[K] pvHopfAlg D A where
  toFun h := ⟨Algebra.TensorProduct.comm L (PVRing D A) (PVRing D A) h.val, by
    rw [mem_pvHopfAlg]
    have hcomm : ∀ z : PVRing D A ⊗[L] PVRing D A,
        pvTensorDeriv D A (Algebra.TensorProduct.comm L (PVRing D A) (PVRing D A) z) =
          Algebra.TensorProduct.comm L (PVRing D A) (PVRing D A) (pvTensorDeriv D A z) :=
      fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [Algebra.TensorProduct.comm_tmul, pvTensorDeriv_tmul, map_add, add_comm]
        | add x y hx hy => simp only [map_add, hx, hy]
    rw [hcomm, (mem_pvHopfAlg D A).mp h.property, map_zero]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  commutes' c := Subtype.ext (by
    change Algebra.TensorProduct.comm L (PVRing D A) (PVRing D A)
      (algebraMap K (PVRing D A ⊗[L] PVRing D A) c) = algebraMap K _ c
    rw [IsScalarTower.algebraMap_apply K L (PVRing D A ⊗[L] PVRing D A), AlgEquiv.commutes])

@[simp]
lemma pvHopfAntipode_Z {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    pvHopfAntipode D A (pvHopfZ D A i j) = pvHopfZInv D A i j := by
  apply Subtype.ext
  change Algebra.TensorProduct.comm L (PVRing D A) (PVRing D A)
    (∑ k : Fin n, pvFundMatInv D A i k ⊗ₜ[L] pvFundMat D A k j) =
    ∑ k : Fin n, pvFundMat D A k j ⊗ₜ[L] pvFundMatInv D A i k
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

@[simp]
lemma pvHopfAntipode_ZInv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    pvHopfAntipode D A (pvHopfZInv D A i j) = pvHopfZ D A i j := by
  apply Subtype.ext
  change Algebra.TensorProduct.comm L (PVRing D A) (PVRing D A)
    (∑ k : Fin n, pvFundMat D A k j ⊗ₜ[L] pvFundMatInv D A i k) =
    ∑ k : Fin n, pvFundMatInv D A i k ⊗ₜ[L] pvFundMat D A k j
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

private noncomputable def pvEmbed12 {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    PVRing D A ⊗[L] PVRing D A →ₐ[L] PVRing D A ⊗[L] (PVRing D A ⊗[L] PVRing D A) :=
  Algebra.TensorProduct.map (AlgHom.id L (PVRing D A))
    (Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := PVRing D A) (B := PVRing D A))

private noncomputable def pvEmbed23 {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    PVRing D A ⊗[L] PVRing D A →ₐ[L] PVRing D A ⊗[L] (PVRing D A ⊗[L] PVRing D A) :=
  Algebra.TensorProduct.includeRight (R := L) (A := PVRing D A) (B := PVRing D A ⊗[L] PVRing D A)

private noncomputable def pvEmbed13 {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    PVRing D A ⊗[L] PVRing D A →ₐ[L] PVRing D A ⊗[L] (PVRing D A ⊗[L] PVRing D A) :=
  Algebra.TensorProduct.map (AlgHom.id L (PVRing D A))
    (Algebra.TensorProduct.includeRight (R := L) (A := PVRing D A) (B := PVRing D A))

private noncomputable def pvTripleEmbed {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) :
    pvHopfAlg D A ⊗[K] pvHopfAlg D A →ₐ[K]
      PVRing D A ⊗[L] (PVRing D A ⊗[L] PVRing D A) :=
  Algebra.TensorProduct.lift
    (((pvEmbed12 D A).restrictScalars K).comp (pvHopfAlg D A).val)
    (((pvEmbed23 D A).restrictScalars K).comp (pvHopfAlg D A).val)
    (fun _ _ => Commute.all _ _)

private noncomputable def tripleEmbedStep2 {R H : Type*} [CommRing R] [AddCommGroup H]
    [Algebra L R] [Algebra K R] [IsScalarTower K L R] [Module K H]
    (eTL : R ⊗[K] H ≃ₗ[L] R ⊗[L] R) :
    R ⊗[L] (R ⊗[K] H) →ₗ[K] (R ⊗[K] H) ⊗[K] H :=
  let pairA : R → (R ⊗[K] H →ₗ[K] (R ⊗[K] H) ⊗[K] H) := fun a =>
    (LinearMap.rTensor H (eTL.symm.toLinearMap.restrictScalars K)).comp
      (TensorProduct.lift
        (LinearMap.mk₂ K (fun (b : R) (h : H) => (a ⊗ₜ[L] b) ⊗ₜ[K] h)
          (fun _ _ _ => by rw [TensorProduct.tmul_add, TensorProduct.add_tmul])
          (fun c b h => by rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul'])
          (fun _ _ _ => by rw [TensorProduct.tmul_add])
          (fun _ _ _ => by rw [TensorProduct.tmul_smul])))
  have hpairA : ∀ (a b : R) (h : H),
      pairA a (b ⊗ₜ[K] h) = eTL.symm (a ⊗ₜ[L] b) ⊗ₜ[K] h := fun _ _ _ => rfl
  (TensorProduct.lift
    (LinearMap.mk₂ L (fun (a : R) (u : R ⊗[K] H) => pairA a u)
      (fun a₁ a₂ u => by
        induction u using TensorProduct.inductionOn with
        | tmul b h => rw [hpairA, hpairA, hpairA, TensorProduct.add_tmul,
            map_add, TensorProduct.add_tmul]
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel)
      (fun l a u => by
        induction u using TensorProduct.inductionOn with
        | tmul b h =>
          rw [hpairA, hpairA, ← TensorProduct.smul_tmul', eTL.symm.map_smul,
            TensorProduct.smul_tmul']
        | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy])
      (fun a u₁ u₂ => map_add (pairA a) u₁ u₂)
      (fun l a u => by
        induction u using TensorProduct.inductionOn with
        | tmul b h =>
          change pairA a ((l • b) ⊗ₜ[K] h) = l • pairA a (b ⊗ₜ[K] h)
          rw [hpairA, hpairA, TensorProduct.tmul_smul, eTL.symm.map_smul,
            TensorProduct.smul_tmul']
        | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]))).restrictScalars K

private lemma tripleEmbedStep2_tmul {R H : Type*} [CommRing R] [AddCommGroup H]
    [Algebra L R] [Algebra K R] [IsScalarTower K L R] [Module K H]
    (eTL : R ⊗[K] H ≃ₗ[L] R ⊗[L] R) (a b : R) (h : H) :
    tripleEmbedStep2 eTL (a ⊗ₜ[L] (b ⊗ₜ[K] h)) = eTL.symm (a ⊗ₜ[L] b) ⊗ₜ[K] h := rfl

private lemma tripleEmbed_step12_tmul {R H : Type*} [CommRing R] [AddCommGroup H]
    [Algebra L R] [Algebra K R] [IsScalarTower K L R] [Module K H]
    (eTL : R ⊗[K] H ≃ₗ[L] R ⊗[L] R) (a b : R) (h : H) :
    tripleEmbedStep2 eTL (LinearMap.lTensor R eTL.symm.toLinearMap (a ⊗ₜ[L] eTL (b ⊗ₜ[K] h))) =
      eTL.symm (a ⊗ₜ[L] b) ⊗ₜ[K] h := by
  rw [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, eTL.symm_apply_apply]
  exact tripleEmbedStep2_tmul eTL a b h

private lemma tripleEmbed_injective_of_torsor {R H : Type*} [CommRing R] [Nontrivial R]
    [CommRing H] [Algebra L R] [Algebra K R] [IsScalarTower K L R] [Algebra K H]
    (ι : H →ₐ[K] R ⊗[L] R) (eT : R ⊗[K] H ≃ₐ[K] R ⊗[L] R)
    (heT : ∀ (r : R) (h : H), eT (r ⊗ₜ[K] h) = (r ⊗ₜ[L] (1 : R)) * ι h) :
    Function.Injective
      (Algebra.TensorProduct.lift
        (((Algebra.TensorProduct.map (AlgHom.id L R)
            (Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := R) (B := R))).restrictScalars
              K).comp ι)
        (((Algebra.TensorProduct.includeRight
            (R := L) (A := R) (B := R ⊗[L] R)).restrictScalars K).comp ι)
        (fun _ _ => Commute.all _ _)) := by
  let emb12 : R ⊗[L] R →ₐ[L] R ⊗[L] (R ⊗[L] R) :=
    Algebra.TensorProduct.map (AlgHom.id L R)
      (Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := R) (B := R))
  let emb23 : R ⊗[L] R →ₐ[L] R ⊗[L] (R ⊗[L] R) :=
    Algebra.TensorProduct.includeRight (R := L) (A := R) (B := R ⊗[L] R)
  let eTLHom : R ⊗[K] H →ₗ[L] R ⊗[L] R :=
    { toFun := eT
      map_add' := map_add eT
      map_smul' := fun l u => by
        induction u using TensorProduct.inductionOn with
        | tmul r h =>
          change eT ((l • r) ⊗ₜ[K] h) = l • eT (r ⊗ₜ[K] h)
          rw [heT, heT, ← TensorProduct.smul_tmul', smul_mul_assoc]
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  let eTL : R ⊗[K] H ≃ₗ[L] R ⊗[L] R := LinearEquiv.ofBijective eTLHom eT.bijective
  let step1 : R ⊗[L] (R ⊗[L] R) →ₗ[L] R ⊗[L] (R ⊗[K] H) := LinearMap.lTensor R eTL.symm.toLinearMap
  let step2 : R ⊗[L] (R ⊗[K] H) →ₗ[K] (R ⊗[K] H) ⊗[K] H := tripleEmbedStep2 eTL
  obtain ⟨φ, hφ1⟩ := exists_linearMap_one_eq_one (K := K) (A := R)
  let ev1 : R ⊗[K] H →ₗ[K] H := (TensorProduct.lid K H).toLinearMap.comp (LinearMap.rTensor H φ)
  let ret : R ⊗[L] (R ⊗[L] R) →ₗ[K] H ⊗[K] H :=
    (LinearMap.rTensor H ev1).comp (step2.comp (step1.restrictScalars K))
  have hret : ∀ t : H ⊗[K] H,
      ret (Algebra.TensorProduct.lift
        ((emb12.restrictScalars K).comp ι) ((emb23.restrictScalars K).comp ι)
        (fun _ _ => Commute.all _ _) t) = t := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      have hu : ∀ u : R ⊗[L] R,
          step2 (step1 (emb12 u * emb23 (ι h₂))) = eTL.symm u ⊗ₜ[K] h₂ := fun u => by
        induction u using TensorProduct.inductionOn with
        | tmul a b =>
          have hprod : emb12 (a ⊗ₜ[L] b) * emb23 (ι h₂) = a ⊗ₜ[L] eTL (b ⊗ₜ[K] h₂) := by
            have heTL : eTL (b ⊗ₜ[K] h₂) = (b ⊗ₜ[L] (1 : R)) * ι h₂ := heT b h₂
            rw [heTL]
            change (a ⊗ₜ[L] (b ⊗ₜ[L] (1 : R))) * ((1 : R) ⊗ₜ[L] ι h₂) =
              a ⊗ₜ[L] ((b ⊗ₜ[L] (1 : R)) * ι h₂)
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          rw [hprod]
          exact tripleEmbed_step12_tmul eTL a b h₂
        | add x y hx hy =>
          rw [map_add, add_mul, map_add, map_add, hx, hy, map_add, TensorProduct.add_tmul]
      change LinearMap.rTensor H ev1
        (step2 (step1 (emb12 (ι h₁) * emb23 (ι h₂)))) = h₁ ⊗ₜ[K] h₂
      rw [hu (ι h₁)]
      have hh₁ : eTL.symm (ι h₁) = (1 : R) ⊗ₜ[K] h₁ := eTL.injective (by
        rw [eTL.apply_symm_apply]
        change ι h₁ = eT ((1 : R) ⊗ₜ[K] h₁)
        rw [heT, ← Algebra.TensorProduct.one_def, one_mul])
      rw [hh₁, LinearMap.rTensor_tmul]
      simp [ev1, hφ1]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact Function.LeftInverse.injective hret

private lemma pvTripleEmbed_injective [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    Function.Injective (pvTripleEmbed D A) :=
  tripleEmbed_injective_of_torsor (pvHopfAlg D A).val (pvTorsorEquiv D hconst A)
    (pvTorsorEquiv_tmul D hconst A)

private lemma pvTripleEmbed_Z {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    pvTripleEmbed D A (∑ k : Fin n, pvHopfZ D A i k ⊗ₜ[K] pvHopfZ D A k j) =
      pvEmbed13 D A (pvHopfZ D A i j).val := by
  rw [map_sum]
  have hterm : ∀ k : Fin n,
      pvTripleEmbed D A (pvHopfZ D A i k ⊗ₜ[K] pvHopfZ D A k j) =
      ∑ r : Fin n, ∑ s : Fin n,
        pvFundMatInv D A i r ⊗ₜ[L]
          ((pvFundMat D A r k * pvFundMatInv D A k s) ⊗ₜ[L] pvFundMat D A s j) := fun k => by
    change pvEmbed12 D A (pvHopfZ D A i k).val * pvEmbed23 D A (pvHopfZ D A k j).val = _
    simp only [pvHopfZ_coe, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    change (pvFundMatInv D A i r ⊗ₜ[L] (pvFundMat D A r k ⊗ₜ[L] (1 : PVRing D A))) *
      ((1 : PVRing D A) ⊗ₜ[L] (pvFundMatInv D A k s ⊗ₜ[L] pvFundMat D A s j)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm]
  have hr : ∀ r : Fin n,
      ∑ k : Fin n, ∑ s : Fin n,
        pvFundMatInv D A i r ⊗ₜ[L]
          ((pvFundMat D A r k * pvFundMatInv D A k s) ⊗ₜ[L] pvFundMat D A s j) =
      pvFundMatInv D A i r ⊗ₜ[L] ((1 : PVRing D A) ⊗ₜ[L] pvFundMat D A r j) := fun r => by
    rw [Finset.sum_comm]
    have hs : ∀ s : Fin n,
        ∑ k : Fin n, pvFundMatInv D A i r ⊗ₜ[L]
          ((pvFundMat D A r k * pvFundMatInv D A k s) ⊗ₜ[L] pvFundMat D A s j) =
        pvFundMatInv D A i r ⊗ₜ[L]
          (((1 : Matrix (Fin n) (Fin n) (PVRing D A)) r s) ⊗ₜ[L] pvFundMat D A s j) := fun s => by
      rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
      congr 2
      have h := congrFun (congrFun (pvFundMat_mul_inv D A) r) s
      rwa [Matrix.mul_apply] at h
    rw [Finset.sum_congr rfl fun s _ => hs s,
      Finset.sum_eq_single r
        (fun s _ hsr => by
          rw [Matrix.one_apply_ne (Ne.symm hsr), TensorProduct.zero_tmul, TensorProduct.tmul_zero])
        (fun h => absurd (Finset.mem_univ r) h), Matrix.one_apply_eq]
  rw [Finset.sum_congr rfl fun r _ => hr r, pvHopfZ_coe, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

private lemma pvTripleEmbed_ZInv {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    pvTripleEmbed D A (∑ k : Fin n, pvHopfZInv D A k j ⊗ₜ[K] pvHopfZInv D A i k) =
      pvEmbed13 D A (pvHopfZInv D A i j).val := by
  rw [map_sum]
  have hterm : ∀ k : Fin n,
      pvTripleEmbed D A (pvHopfZInv D A k j ⊗ₜ[K] pvHopfZInv D A i k) =
      ∑ r : Fin n, ∑ s : Fin n,
        pvFundMat D A r j ⊗ₜ[L]
          ((pvFundMatInv D A k r * pvFundMat D A s k) ⊗ₜ[L] pvFundMatInv D A i s) := fun k => by
    change pvEmbed12 D A (pvHopfZInv D A k j).val * pvEmbed23 D A (pvHopfZInv D A i k).val = _
    simp only [pvHopfZInv_coe, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    change (pvFundMat D A r j ⊗ₜ[L] (pvFundMatInv D A k r ⊗ₜ[L] (1 : PVRing D A))) *
      ((1 : PVRing D A) ⊗ₜ[L] (pvFundMat D A s k ⊗ₜ[L] pvFundMatInv D A i s)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm]
  have hr : ∀ r : Fin n,
      ∑ k : Fin n, ∑ s : Fin n,
        pvFundMat D A r j ⊗ₜ[L]
          ((pvFundMatInv D A k r * pvFundMat D A s k) ⊗ₜ[L] pvFundMatInv D A i s) =
      pvFundMat D A r j ⊗ₜ[L] ((1 : PVRing D A) ⊗ₜ[L] pvFundMatInv D A i r) := fun r => by
    rw [Finset.sum_comm]
    have hs : ∀ s : Fin n,
        ∑ k : Fin n, pvFundMat D A r j ⊗ₜ[L]
          ((pvFundMatInv D A k r * pvFundMat D A s k) ⊗ₜ[L] pvFundMatInv D A i s) =
        pvFundMat D A r j ⊗ₜ[L]
          (((1 : Matrix (Fin n) (Fin n) (PVRing D A)) s r) ⊗ₜ[L] pvFundMatInv D A i s) :=
      fun s => by
        rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
        congr 2
        have h := congrFun (congrFun (pvFundMat_mul_inv D A) s) r
        rw [Matrix.mul_apply] at h
        simpa [mul_comm] using h
    rw [Finset.sum_congr rfl fun s _ => hs s,
      Finset.sum_eq_single r
        (fun s _ hsr => by
          rw [Matrix.one_apply_ne hsr, TensorProduct.zero_tmul, TensorProduct.tmul_zero])
        (fun h => absurd (Finset.mem_univ r) h), Matrix.one_apply_eq]
  rw [Finset.sum_congr rfl fun r _ => hr r, pvHopfZInv_coe, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

private lemma pvHopfComul_exists [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (h : pvHopfAlg D A) :
    ∃ t : pvHopfAlg D A ⊗[K] pvHopfAlg D A, pvTripleEmbed D A t = pvEmbed13 D A h.val := by
  let S₀ : Subalgebra K (pvHopfAlg D A) :=
    { carrier := {x | ∃ t, pvTripleEmbed D A t = pvEmbed13 D A x.val}
      mul_mem' := by
        rintro _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        exact ⟨t₁ * t₂, by rw [map_mul, ht₁, ht₂, ← map_mul]; rfl⟩
      one_mem' := ⟨1, by rw [map_one]; exact (map_one _).symm⟩
      add_mem' := by
        rintro _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        exact ⟨t₁ + t₂, by rw [map_add, ht₁, ht₂, ← map_add]; rfl⟩
      zero_mem' := ⟨0, by rw [map_zero]; exact (map_zero _).symm⟩
      algebraMap_mem' := fun c => ⟨algebraMap K _ c, by
        rw [AlgHom.commutes]
        change algebraMap K (PVRing D A ⊗[L] (PVRing D A ⊗[L] PVRing D A)) c =
          pvEmbed13 D A (algebraMap K (PVRing D A ⊗[L] PVRing D A) c)
        rw [IsScalarTower.algebraMap_apply K L (PVRing D A ⊗[L] PVRing D A),
          AlgHom.commutes, ← IsScalarTower.algebraMap_apply K L]⟩ }
  suffices htop : S₀ = ⊤ by
    have : h ∈ S₀ := htop.symm ▸ trivial; exact this
  rw [eq_top_iff, ← pvHopfAlg_adjoin_Z D hconst A, Algebra.adjoin_le_iff]
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · exact ⟨∑ k : Fin n, pvHopfZ D A i k ⊗ₜ[K] pvHopfZ D A k j, pvTripleEmbed_Z D A i j⟩
  · exact ⟨∑ k : Fin n, pvHopfZInv D A k j ⊗ₜ[K] pvHopfZInv D A i k, pvTripleEmbed_ZInv D A i j⟩

/-- Comultiplication `pvHopfAlg D A →ₐ[K] pvHopfAlg D A ⊗[K] pvHopfAlg D A`. -/
noncomputable def pvHopfComul [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    pvHopfAlg D A →ₐ[K] pvHopfAlg D A ⊗[K] pvHopfAlg D A where
  toFun h := (pvHopfComul_exists D hconst A h).choose
  map_one' := pvTripleEmbed_injective D hconst A (by
    rw [(pvHopfComul_exists D hconst A 1).choose_spec, map_one]; exact map_one _)
  map_mul' x y := pvTripleEmbed_injective D hconst A (by
    rw [(pvHopfComul_exists D hconst A (x * y)).choose_spec, map_mul,
      (pvHopfComul_exists D hconst A x).choose_spec,
      (pvHopfComul_exists D hconst A y).choose_spec]
    exact map_mul (pvEmbed13 D A) x.val y.val)
  map_zero' := pvTripleEmbed_injective D hconst A (by
    rw [(pvHopfComul_exists D hconst A 0).choose_spec, map_zero]; exact map_zero _)
  map_add' x y := pvTripleEmbed_injective D hconst A (by
    rw [(pvHopfComul_exists D hconst A (x + y)).choose_spec, map_add,
      (pvHopfComul_exists D hconst A x).choose_spec,
      (pvHopfComul_exists D hconst A y).choose_spec]
    exact map_add (pvEmbed13 D A) x.val y.val)
  commutes' c := pvTripleEmbed_injective D hconst A (by
    rw [(pvHopfComul_exists D hconst A (algebraMap K _ c)).choose_spec, AlgHom.commutes]
    change pvEmbed13 D A (algebraMap K (PVRing D A ⊗[L] PVRing D A) c) =
      algebraMap K (PVRing D A ⊗[L] (PVRing D A ⊗[L] PVRing D A)) c
    rw [IsScalarTower.algebraMap_apply K L (PVRing D A ⊗[L] PVRing D A),
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply K L])

@[simp]
lemma pvHopfComul_Z [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    pvHopfComul D hconst A (pvHopfZ D A i j) =
      ∑ k : Fin n, pvHopfZ D A i k ⊗ₜ[K] pvHopfZ D A k j :=
  pvTripleEmbed_injective D hconst A
    ((pvHopfComul_exists D hconst A (pvHopfZ D A i j)).choose_spec.trans
      (pvTripleEmbed_Z D A i j).symm)

@[simp]
lemma pvHopfComul_ZInv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    pvHopfComul D hconst A (pvHopfZInv D A i j) =
      ∑ k : Fin n, pvHopfZInv D A k j ⊗ₜ[K] pvHopfZInv D A i k :=
  pvTripleEmbed_injective D hconst A
    ((pvHopfComul_exists D hconst A (pvHopfZInv D A i j)).choose_spec.trans
      (pvTripleEmbed_ZInv D A i j).symm)

private lemma pvHopf_coassoc [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (h : pvHopfAlg D A) :
    (Algebra.TensorProduct.map (pvHopfComul D hconst A) (AlgHom.id K (pvHopfAlg D A)))
        (pvHopfComul D hconst A h) =
      (Algebra.TensorProduct.assoc K K K (pvHopfAlg D A) (pvHopfAlg D A) (pvHopfAlg D A)).symm
        ((Algebra.TensorProduct.map (AlgHom.id K (pvHopfAlg D A)) (pvHopfComul D hconst A))
          (pvHopfComul D hconst A h)) := by
  let lhs : pvHopfAlg D A →ₐ[K] (pvHopfAlg D A ⊗[K] pvHopfAlg D A) ⊗[K] pvHopfAlg D A :=
    (Algebra.TensorProduct.map (pvHopfComul D hconst A) (AlgHom.id K (pvHopfAlg D A))).comp
      (pvHopfComul D hconst A)
  let rhs : pvHopfAlg D A →ₐ[K] (pvHopfAlg D A ⊗[K] pvHopfAlg D A) ⊗[K] pvHopfAlg D A :=
    (Algebra.TensorProduct.assoc K K K (pvHopfAlg D A) (pvHopfAlg D A)
      (pvHopfAlg D A)).symm.toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id K (pvHopfAlg D A)) (pvHopfComul D hconst A)).comp
        (pvHopfComul D hconst A))
  suffices lhs = rhs from AlgHom.congr_fun this h
  refine algHom_eq_of_adjoin_eq_top (pvHopfAlg_adjoin_Z D hconst A) (f := lhs) (g := rhs) ?_
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · simp only [lhs, rhs, AlgHom.comp_apply, pvHopfComul_Z, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_symm_tmul]
    exact Finset.sum_comm
  · simp only [lhs, rhs, AlgHom.comp_apply, pvHopfComul_ZInv, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_symm_tmul]
    exact Finset.sum_comm

private lemma pvHopf_counit_left [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (h : pvHopfAlg D A) :
    Algebra.TensorProduct.lid K (pvHopfAlg D A)
        (Algebra.TensorProduct.map (pvHopfCounit D hconst A) (AlgHom.id K (pvHopfAlg D A))
          (pvHopfComul D hconst A h)) = h := by
  let lhs : pvHopfAlg D A →ₐ[K] pvHopfAlg D A :=
    (Algebra.TensorProduct.lid K (pvHopfAlg D A)).toAlgHom.comp
      ((Algebra.TensorProduct.map (pvHopfCounit D hconst A) (AlgHom.id K (pvHopfAlg D A))).comp
        (pvHopfComul D hconst A))
  suffices lhs = AlgHom.id K (pvHopfAlg D A) from AlgHom.congr_fun this h
  apply algHom_eq_of_adjoin_eq_top (pvHopfAlg_adjoin_Z D hconst A)
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · simp only [lhs, AlgHom.comp_apply, pvHopfComul_Z, map_sum, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_id, id_eq, pvHopfCounit_Z, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.lid_tmul, Matrix.one_apply]
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [Ne.symm hki])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  · simp only [lhs, AlgHom.comp_apply, pvHopfComul_ZInv, map_sum, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_id, id_eq, pvHopfCounit_ZInv, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.lid_tmul, Matrix.one_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [hkj])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp

private lemma pvHopf_counit_right [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (h : pvHopfAlg D A) :
    Algebra.TensorProduct.rid K K (pvHopfAlg D A)
        (Algebra.TensorProduct.map (AlgHom.id K (pvHopfAlg D A)) (pvHopfCounit D hconst A)
          (pvHopfComul D hconst A h)) = h := by
  let lhs : pvHopfAlg D A →ₐ[K] pvHopfAlg D A :=
    (Algebra.TensorProduct.rid K K (pvHopfAlg D A)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id K (pvHopfAlg D A)) (pvHopfCounit D hconst A)).comp
        (pvHopfComul D hconst A))
  suffices lhs = AlgHom.id K (pvHopfAlg D A) from AlgHom.congr_fun this h
  apply algHom_eq_of_adjoin_eq_top (pvHopfAlg_adjoin_Z D hconst A)
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · simp only [lhs, AlgHom.comp_apply, pvHopfComul_Z, map_sum, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_id, id_eq, pvHopfCounit_Z, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.rid_tmul, Matrix.one_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [hkj])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  · simp only [lhs, AlgHom.comp_apply, pvHopfComul_ZInv, map_sum, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_id, id_eq, pvHopfCounit_ZInv, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.rid_tmul, Matrix.one_apply]
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [Ne.symm hki])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp

private lemma pvHopf_antipode_left [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (h : pvHopfAlg D A) :
    Algebra.TensorProduct.lmul' K (S := pvHopfAlg D A)
        (Algebra.TensorProduct.map (pvHopfAntipode D A) (AlgHom.id K (pvHopfAlg D A))
          (pvHopfComul D hconst A h)) =
      algebraMap K (pvHopfAlg D A) (pvHopfCounit D hconst A h) := by
  let lhs : pvHopfAlg D A →ₐ[K] pvHopfAlg D A :=
    (Algebra.TensorProduct.lmul' K (S := pvHopfAlg D A)).comp
      ((Algebra.TensorProduct.map (pvHopfAntipode D A) (AlgHom.id K (pvHopfAlg D A))).comp
        (pvHopfComul D hconst A))
  let rhs : pvHopfAlg D A →ₐ[K] pvHopfAlg D A :=
    (Algebra.ofId K (pvHopfAlg D A)).comp (pvHopfCounit D hconst A)
  suffices lhs = rhs from AlgHom.congr_fun this h
  apply algHom_eq_of_adjoin_eq_top (pvHopfAlg_adjoin_Z D hconst A)
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · simp only [lhs, rhs, AlgHom.comp_apply, pvHopfComul_Z, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, pvHopfAntipode_Z,
      Algebra.TensorProduct.lmul'_apply_tmul, pvHopfCounit_Z, Algebra.ofId_apply,
      Algebra.algebraMap_eq_smul_one]
    rw [(pvHopfZ_mul_inv_and_inv_mul D A i j).2]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  · simp only [lhs, rhs, AlgHom.comp_apply, pvHopfComul_ZInv, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, pvHopfAntipode_ZInv,
      Algebra.TensorProduct.lmul'_apply_tmul, pvHopfCounit_ZInv, Algebra.ofId_apply,
      Algebra.algebraMap_eq_smul_one]
    have hcomm : ∑ k : Fin n, pvHopfZ D A k j * pvHopfZInv D A i k =
        ∑ k : Fin n, pvHopfZInv D A i k * pvHopfZ D A k j :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, (pvHopfZ_mul_inv_and_inv_mul D A i j).2]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]

private lemma pvHopf_antipode_right [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (h : pvHopfAlg D A) :
    Algebra.TensorProduct.lmul' K (S := pvHopfAlg D A)
        (Algebra.TensorProduct.map (AlgHom.id K (pvHopfAlg D A)) (pvHopfAntipode D A)
          (pvHopfComul D hconst A h)) =
      algebraMap K (pvHopfAlg D A) (pvHopfCounit D hconst A h) := by
  let lhs : pvHopfAlg D A →ₐ[K] pvHopfAlg D A :=
    (Algebra.TensorProduct.lmul' K (S := pvHopfAlg D A)).comp
      ((Algebra.TensorProduct.map (AlgHom.id K (pvHopfAlg D A)) (pvHopfAntipode D A)).comp
        (pvHopfComul D hconst A))
  let rhs : pvHopfAlg D A →ₐ[K] pvHopfAlg D A :=
    (Algebra.ofId K (pvHopfAlg D A)).comp (pvHopfCounit D hconst A)
  suffices lhs = rhs from AlgHom.congr_fun this h
  apply algHom_eq_of_adjoin_eq_top (pvHopfAlg_adjoin_Z D hconst A)
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · simp only [lhs, rhs, AlgHom.comp_apply, pvHopfComul_Z, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, pvHopfAntipode_Z,
      Algebra.TensorProduct.lmul'_apply_tmul, pvHopfCounit_Z, Algebra.ofId_apply,
      Algebra.algebraMap_eq_smul_one]
    rw [(pvHopfZ_mul_inv_and_inv_mul D A i j).1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  · simp only [lhs, rhs, AlgHom.comp_apply, pvHopfComul_ZInv, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, pvHopfAntipode_ZInv,
      Algebra.TensorProduct.lmul'_apply_tmul, pvHopfCounit_ZInv, Algebra.ofId_apply,
      Algebra.algebraMap_eq_smul_one]
    have hcomm : ∑ k : Fin n, pvHopfZInv D A k j * pvHopfZ D A i k =
        ∑ k : Fin n, pvHopfZ D A i k * pvHopfZInv D A k j :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, (pvHopfZ_mul_inv_and_inv_mul D A i j).1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]

/-- The canonical commutative Hopf algebra (`AffineGroupAlg`) structure on `pvHopfAlg D A`. -/
noncomputable def pvAffineGroupAlg [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    AffineGroupAlg K (pvHopfAlg D A) where
  comul := pvHopfComul D hconst A
  counit := pvHopfCounit D hconst A
  antipode := pvHopfAntipode D A
  coassoc := pvHopf_coassoc D hconst A
  counit_left := pvHopf_counit_left D hconst A
  counit_right := pvHopf_counit_right D hconst A
  antipode_left := pvHopf_antipode_left D hconst A
  antipode_right := pvHopf_antipode_right D hconst A

@[simp]
lemma pvAffineGroupAlg_comul [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    (pvAffineGroupAlg D hconst A).comul = pvHopfComul D hconst A := by rfl

@[simp]
lemma pvAffineGroupAlg_counit [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    (pvAffineGroupAlg D hconst A).counit = pvHopfCounit D hconst A := by rfl

@[simp]
lemma pvAffineGroupAlg_antipode [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    (pvAffineGroupAlg D hconst A).antipode = pvHopfAntipode D A := by rfl

end PVHopfStructure

section PVGalAffineEquiv

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private lemma pvGal_mul_const [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) (h : pvHopfAlg D A) :
    Algebra.TensorProduct.lift (AlgHom.id L (PVRing D A)) σ.toAlgEquiv.toAlgHom
      (fun _ _ => Commute.all _ _) h.val ∈ Set.range (algebraMap K (PVRing D A)) := by
  apply const_eq_K_pvRing D hconst A
  let f := Algebra.TensorProduct.lift (AlgHom.id L (PVRing D A)) σ.toAlgEquiv.toAlgHom
    (fun _ _ => Commute.all _ _)
  have hcomm : ∀ z : PVRing D A ⊗[L] PVRing D A,
      pvDeriv D A (f z) = f (pvTensorDeriv D A z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [f, Algebra.TensorProduct.lift_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
        pvTensorDeriv_tmul, map_add, (pvDeriv D A).leibniz, σ.comm_deriv, smul_eq_mul,
        mul_comm, add_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hcomm, (mem_pvHopfAlg D A).mp h.property, map_zero]

private noncomputable def pvGalToAlgHom [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) : pvHopfAlg D A →ₐ[K] K where
  toFun h := (pvGal_mul_const D hconst A σ h).choose
  map_one' := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvGal_mul_const D hconst A σ 1).choose_spec, map_one]; exact map_one _)
  map_mul' x y := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvGal_mul_const D hconst A σ (x * y)).choose_spec, map_mul,
      (pvGal_mul_const D hconst A σ x).choose_spec,
      (pvGal_mul_const D hconst A σ y).choose_spec]
    exact map_mul _ x.val y.val)
  map_zero' := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvGal_mul_const D hconst A σ 0).choose_spec, map_zero]; exact map_zero _)
  map_add' x y := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvGal_mul_const D hconst A σ (x + y)).choose_spec, map_add,
      (pvGal_mul_const D hconst A σ x).choose_spec,
      (pvGal_mul_const D hconst A σ y).choose_spec]
    exact map_add _ x.val y.val)
  commutes' c := RingHom.injective (algebraMap K (PVRing D A)) (by
    rw [(pvGal_mul_const D hconst A σ (algebraMap K _ c)).choose_spec]
    change Algebra.TensorProduct.lift (AlgHom.id L (PVRing D A)) σ.toAlgEquiv.toAlgHom
      (fun _ _ => Commute.all _ _)
      (algebraMap L (PVRing D A ⊗[L] PVRing D A) (algebraMap K L c)) = algebraMap K (PVRing D A) c
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply K L (PVRing D A)])

private lemma pvGalToAlgHom_Z [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) (i j : Fin n) :
    pvGalToAlgHom D hconst A σ (pvHopfZ D A i j) = (pvGalToGL D hconst A σ).val i j := by
  apply RingHom.injective (algebraMap K (PVRing D A))
  change algebraMap K (PVRing D A) (pvGal_mul_const D hconst A σ (pvHopfZ D A i j)).choose = _
  rw [(pvGal_mul_const D hconst A σ (pvHopfZ D A i j)).choose_spec, pvHopfZ_coe, map_sum]
  have h1 : ∑ k : Fin n, pvFundMatInv D A i k * σ.toAlgEquiv (pvFundMat D A k j) =
      algebraMap K (PVRing D A) ((pvGalToGL D hconst A σ).val i j) := by
    simp_rw [pvGalToGL_spec D hconst A σ, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hinner : ∀ m : Fin n,
        ∑ k : Fin n, pvFundMatInv D A i k * pvFundMat D A k m *
            algebraMap K (PVRing D A) ((pvGalToGL D hconst A σ).val m j) =
        ((1 : Matrix (Fin n) (Fin n) (PVRing D A)) i m) *
            algebraMap K (PVRing D A) ((pvGalToGL D hconst A σ).val m j) := fun m => by
      rw [← Finset.sum_mul]
      congr 1
      have h := congrFun (congrFun (pvFundMatInv_mul D A) i) m
      rwa [Matrix.mul_apply] at h
    rw [Finset.sum_congr rfl fun m _ => hinner m,
      Finset.sum_eq_single i (fun m _ hmi => by simp [Matrix.one_apply_ne (Ne.symm hmi)])
        (fun h => absurd (Finset.mem_univ i) h), Matrix.one_apply_eq, one_mul]
  simpa [Algebra.TensorProduct.lift_tmul] using h1

private lemma pvGalToAlgHom_ZInv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) (i j : Fin n) :
    pvGalToAlgHom D hconst A σ (pvHopfZInv D A i j) = (pvGalToGL D hconst A σ⁻¹).val i j := by
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun a b => pvGalToAlgHom D hconst A σ (pvHopfZInv D A a b)
  let C : Matrix (Fin n) (Fin n) K := (pvGalToGL D hconst A σ).val
  let Cinv : Matrix (Fin n) (Fin n) K := (pvGalToGL D hconst A σ⁻¹).val
  have hMC : M * C = 1 := by
    ext a b
    have h := congrArg (pvGalToAlgHom D hconst A σ) (pvHopfZ_mul_inv_and_inv_mul D A a b).2
    simp only [map_sum, map_mul, pvGalToAlgHom_Z] at h
    rw [Matrix.mul_apply]
    change ∑ k : Fin n, pvGalToAlgHom D hconst A σ (pvHopfZInv D A a k) *
        (pvGalToGL D hconst A σ).val k b = _
    rw [h]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  have hCCinv : C * Cinv = 1 := by
    have h := congrArg Units.val (map_mul (pvGalToGL D hconst A) σ σ⁻¹)
    rw [mul_inv_cancel, map_one] at h
    exact h.symm
  have hMeq : M = Cinv := by
    calc M = M * 1 := (Matrix.mul_one M).symm
      _ = M * (C * Cinv) := by rw [hCCinv]
      _ = (M * C) * Cinv := (Matrix.mul_assoc M C Cinv).symm
      _ = Cinv := by rw [hMC, Matrix.one_mul]
  exact congrFun (congrFun hMeq i) j

private noncomputable def pvAffinePtToEnd [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (χ : pvHopfAlg D A →ₐ[K] K) : PVRing D A →ₐ[L] PVRing D A :=
  let eT := pvTorsorEquiv D hconst A
  let incR : PVRing D A →ₐ[K] PVRing D A ⊗[L] PVRing D A :=
    (Algebra.TensorProduct.includeRight
      (R := L) (A := PVRing D A) (B := PVRing D A)).restrictScalars K
  let fK : PVRing D A →ₐ[K] PVRing D A :=
    ((Algebra.TensorProduct.rid K K (PVRing D A)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K (PVRing D A)) χ)).comp
        (eT.symm.toAlgHom.comp incR)
  { toRingHom := fK.toRingHom
    commutes' := fun l => by
      have h1 : (1 : PVRing D A) ⊗ₜ[L] algebraMap L (PVRing D A) l =
          eT (algebraMap L (PVRing D A) l ⊗ₜ[K] 1) := by
        rw [pvTorsorEquiv_tmul, Subalgebra.coe_one, mul_one,
          ← mul_one (algebraMap L (PVRing D A) l), ← Algebra.smul_def, TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]
      change ((Algebra.TensorProduct.rid K K (PVRing D A)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K (PVRing D A)) χ))
          (eT.symm ((1 : PVRing D A) ⊗ₜ[L] algebraMap L (PVRing D A) l)) =
        algebraMap L (PVRing D A) l
      rw [h1, AlgEquiv.symm_apply_apply]; simp }

private lemma pvAffinePtToEnd_fundMat [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (χ : pvHopfAlg D A →ₐ[K] K) (i j : Fin n) :
    pvAffinePtToEnd D hconst A χ (pvFundMat D A i j) =
      ∑ k : Fin n, pvFundMat D A i k * algebraMap K (PVRing D A) (χ (pvHopfZ D A k j)) := by
  let eT := pvTorsorEquiv D hconst A
  change ((Algebra.TensorProduct.rid K K (PVRing D A)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K (PVRing D A)) χ))
      (eT.symm ((1 : PVRing D A) ⊗ₜ[L] pvFundMat D A i j)) = _
  rw [← pvTorsorEquiv_fundMat D hconst A i j, AlgEquiv.symm_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
    AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]

private lemma pvAffinePtToEnd_comp_eq_id [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (ψ₁ ψ₂ : pvHopfAlg D A →ₐ[K] K)
    (hinv : ∀ i j, ∑ k : Fin n, ψ₁ (pvHopfZ D A i k) * ψ₂ (pvHopfZ D A k j) =
      (1 : Matrix (Fin n) (Fin n) K) i j) :
    (pvAffinePtToEnd D hconst A ψ₁).comp (pvAffinePtToEnd D hconst A ψ₂) =
      AlgHom.id L (PVRing D A) := by
  have hmat : ∀ i j : Fin n,
      ((pvAffinePtToEnd D hconst A ψ₁).comp (pvAffinePtToEnd D hconst A ψ₂))
        (pvFundMat D A i j) = pvFundMat D A i j := fun i j => by
    simp only [AlgHom.comp_apply, pvAffinePtToEnd_fundMat D hconst A ψ₂, map_sum, map_mul]
    have hfix : ∀ c : K,
        pvAffinePtToEnd D hconst A ψ₁ (algebraMap K (PVRing D A) c) =
          algebraMap K (PVRing D A) c := fun c => by
      rw [IsScalarTower.algebraMap_apply K L (PVRing D A), (pvAffinePtToEnd D hconst A ψ₁).commutes]
    simp_rw [hfix, pvAffinePtToEnd_fundMat D hconst A ψ₁, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hinner : ∀ m : Fin n,
        ∑ k : Fin n, pvFundMat D A i m *
            (algebraMap K (PVRing D A) (ψ₁ (pvHopfZ D A m k)) *
              algebraMap K (PVRing D A) (ψ₂ (pvHopfZ D A k j))) =
          pvFundMat D A i m * algebraMap K (PVRing D A) ((1 : Matrix (Fin n) (Fin n) K) m j) :=
      fun m => by
        rw [← Finset.mul_sum, ← hinv m j, map_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => (map_mul _ _ _).symm
    simp_rw [hinner, Matrix.one_apply]
    rw [Finset.sum_eq_single j (fun m _ hmj => by simp [hmj])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  have hdet : ((pvAffinePtToEnd D hconst A ψ₁).comp (pvAffinePtToEnd D hconst A ψ₂))
      (pvDetInv D A) = pvDetInv D A := by
    let f := (pvAffinePtToEnd D hconst A ψ₁).comp (pvAffinePtToEnd D hconst A ψ₂)
    have hfd : f (pvFundMat D A).det = (pvFundMat D A).det := by
      change f.toRingHom (pvFundMat D A).det = _
      rw [RingHom.map_det]
      congr 1; ext i j; exact hmat i j
    have h1 : (pvFundMat D A).det * f (pvDetInv D A) = 1 := by
      rw [← hfd, ← map_mul, pvFundMat_det_mul, map_one]
    calc f (pvDetInv D A) = 1 * f (pvDetInv D A) := (one_mul _).symm
      _ = (pvDetInv D A * (pvFundMat D A).det) * f (pvDetInv D A) := by
          rw [mul_comm (pvDetInv D A), pvFundMat_det_mul]
      _ = pvDetInv D A * ((pvFundMat D A).det * f (pvDetInv D A)) := mul_assoc _ _ _
      _ = pvDetInv D A := by rw [h1, mul_one]
  ext r
  have hr : r ∈ Algebra.adjoin L (Set.range (fun p : Fin n × Fin n => pvFundMat D A p.1 p.2) ∪
      {pvDetInv D A}) := (pvRing_adjoin_generators D A).symm ▸ trivial
  exact Algebra.adjoin_induction
    (by
      rintro _ (⟨⟨i, j⟩, rfl⟩ | rfl)
      · exact hmat i j
      · exact hdet)
    (fun l => by simp [AlgHom.commutes])
    (fun _ _ _ _ hx hy => by simp [map_add, hx, hy])
    (fun _ _ _ _ hx hy => by simp [map_mul, hx, hy]) hr

private noncomputable def pvAffinePtToGal [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (g : AffineGroupPt (pvAffineGroupAlg D hconst A)) : PVGal D A :=
  let χ := g.toAlgHom
  let χinv := g⁻¹.toAlgHom
  have hχinv_Z : ∀ a b : Fin n, χinv (pvHopfZ D A a b) = χ (pvHopfZInv D A a b) := fun a b => by
    have hinv : χinv (pvHopfZ D A a b) =
        χ ((pvAffineGroupAlg D hconst A).antipode (pvHopfZ D A a b)) := rfl
    rw [hinv]
    change χ (pvHopfAntipode D A (pvHopfZ D A a b)) = _
    rw [pvHopfAntipode_Z]
  have h1 : ∀ i j, ∑ k : Fin n, χ (pvHopfZ D A i k) * χinv (pvHopfZ D A k j) =
      (1 : Matrix (Fin n) (Fin n) K) i j := fun i j => by
    have h := congrArg χ (pvHopfZ_mul_inv_and_inv_mul D A i j).1
    simp only [map_sum, map_mul] at h
    simp_rw [hχinv_Z]; rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have h2 : ∀ i j, ∑ k : Fin n, χinv (pvHopfZ D A i k) * χ (pvHopfZ D A k j) =
      (1 : Matrix (Fin n) (Fin n) K) i j := fun i j => by
    have h := congrArg χ (pvHopfZ_mul_inv_and_inv_mul D A i j).2
    simp only [map_sum, map_mul] at h
    simp_rw [hχinv_Z]; rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  { toAlgEquiv := AlgEquiv.ofAlgHom (pvAffinePtToEnd D hconst A χ)
      (pvAffinePtToEnd D hconst A χinv)
      (pvAffinePtToEnd_comp_eq_id D hconst A χ χinv h1)
      (pvAffinePtToEnd_comp_eq_id D hconst A χinv χ h2)
    comm_deriv' := fun r => by
      let eT := pvTorsorEquiv D hconst A
      let ev : PVRing D A ⊗[K] pvHopfAlg D A →ₐ[K] PVRing D A :=
        (Algebra.TensorProduct.rid K K (PVRing D A)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id K (PVRing D A)) χ)
      have hcomm_eT : ∀ t : PVRing D A ⊗[K] pvHopfAlg D A,
          pvDeriv D A (ev t) = ev (eT.symm (pvTensorDeriv D A (eT t))) := fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul a h =>
          have hdt : pvTensorDeriv D A (eT (a ⊗ₜ[K] h)) = eT (pvDeriv D A a ⊗ₜ[K] h) := by
            rw [pvTorsorEquiv_tmul, pvTorsorEquiv_tmul, (pvTensorDeriv D A).leibniz,
              (mem_pvHopfAlg D A).mp h.property, smul_zero, zero_add, pvTensorDeriv_tmul,
              (pvDeriv D A).map_one_eq_zero, TensorProduct.tmul_zero, add_zero, smul_eq_mul,
              mul_comm]
          rw [hdt, AlgEquiv.symm_apply_apply]
          simp [ev, Algebra.smul_def, (pvDeriv D A).leibniz, (pvDeriv D A).map_algebraMap]
        | add x y hx hy => simp only [map_add, hx, hy]
      change pvDeriv D A (ev (eT.symm ((1 : PVRing D A) ⊗ₜ[L] r))) =
        ev (eT.symm ((1 : PVRing D A) ⊗ₜ[L] pvDeriv D A r))
      rw [hcomm_eT, AlgEquiv.apply_symm_apply, pvTensorDeriv_tmul,
        (pvDeriv D A).map_one_eq_zero, TensorProduct.zero_tmul, zero_add] }

/-- Group isomorphism `PVGal D A ≃* AffineGroupPt (pvAffineGroupAlg D hconst A)`. -/
noncomputable def pvGalEquivAffinePt [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    PVGal D A ≃* AffineGroupPt (pvAffineGroupAlg D hconst A) where
  toFun σ := ⟨pvGalToAlgHom D hconst A σ⟩
  invFun g := pvAffinePtToGal D hconst A g
  left_inv σ := by
    apply pvGalToGL_injective D hconst A
    apply Units.ext; ext i j
    apply RingHom.injective (algebraMap K (PVRing D A))
    have hmul : pvFundMat D A *
        (pvGalToGL D hconst A (pvAffinePtToGal D hconst A ⟨pvGalToAlgHom D hconst A σ⟩)).val.map
          (algebraMap K (PVRing D A)) =
        pvFundMat D A * (pvGalToGL D hconst A σ).val.map (algebraMap K (PVRing D A)) := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.map_apply]
      rw [← pvGalToGL_spec D hconst A, ← pvGalToGL_spec D hconst A]
      change pvAffinePtToEnd D hconst A (pvGalToAlgHom D hconst A σ) (pvFundMat D A r s) = _
      rw [pvAffinePtToEnd_fundMat]
      simp_rw [pvGalToAlgHom_Z, ← pvGalToGL_spec D hconst A σ]
    have h := congrArg (pvFundMatInv D A * ·) hmul
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pvFundMatInv_mul, Matrix.one_mul,
      Matrix.one_mul] at h
    exact congrFun (congrFun h i) j
  right_inv g := by
    apply AffineGroupPt.ext
    apply algHom_eq_of_adjoin_eq_top (pvHopfAlg_adjoin_Z D hconst A)
    have hZ : ∀ i j : Fin n,
        pvGalToAlgHom D hconst A (pvAffinePtToGal D hconst A g) (pvHopfZ D A i j) =
          g.toAlgHom (pvHopfZ D A i j) := fun i j => by
      rw [pvGalToAlgHom_Z]
      apply RingHom.injective (algebraMap K (PVRing D A))
      have hmul : pvFundMat D A *
          (pvGalToGL D hconst A (pvAffinePtToGal D hconst A g)).val.map (algebraMap K
              (PVRing D A)) =
          pvFundMat D A * (Matrix.of fun a b => g.toAlgHom (pvHopfZ D A a b)).map
            (algebraMap K (PVRing D A)) := by
        ext r s
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
        rw [← pvGalToGL_spec D hconst A]
        exact pvAffinePtToEnd_fundMat D hconst A g.toAlgHom r s
      have h := congrArg (pvFundMatInv D A * ·) hmul
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pvFundMatInv_mul, Matrix.one_mul,
        Matrix.one_mul] at h
      exact congrFun (congrFun h i) j
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact hZ i j
    · let M₁ : Matrix (Fin n) (Fin n) K := Matrix.of fun a b =>
        pvGalToAlgHom D hconst A (pvAffinePtToGal D hconst A g) (pvHopfZInv D A a b)
      let M₂ : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => g.toAlgHom (pvHopfZInv D A a b)
      let C : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => g.toAlgHom (pvHopfZ D A a b)
      have h1 : M₁ * C = 1 := by
        ext a b
        have h := congrArg (pvGalToAlgHom D hconst A (pvAffinePtToGal D hconst A g))
          (pvHopfZ_mul_inv_and_inv_mul D A a b).2
        simp only [map_sum, map_mul, hZ] at h
        rw [Matrix.mul_apply]
        simp only [M₁, C, Matrix.of_apply]
        rw [h]
        by_cases hab : a = b
        · subst hab; simp
        · simp [Matrix.one_apply_ne hab]
      have h2 : C * M₂ = 1 := by
        ext a b
        have h := congrArg g.toAlgHom (pvHopfZ_mul_inv_and_inv_mul D A a b).1
        simp only [map_sum, map_mul] at h
        rw [Matrix.mul_apply]
        simp only [C, M₂, Matrix.of_apply]
        rw [h]
        by_cases hab : a = b
        · subst hab; simp
        · simp [Matrix.one_apply_ne hab]
      have heq : M₁ = M₂ := by
        calc M₁ = M₁ * 1 := (Matrix.mul_one _).symm
          _ = M₁ * (C * M₂) := by rw [h2]
          _ = (M₁ * C) * M₂ := (Matrix.mul_assoc _ _ _).symm
          _ = M₂ := by rw [h1, Matrix.one_mul]
      exact congrFun (congrFun heq i) j
  map_mul' σ τ := by
    apply AffineGroupPt.ext
    apply algHom_eq_of_adjoin_eq_top (pvHopfAlg_adjoin_Z D hconst A)
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · change pvGalToAlgHom D hconst A (σ * τ) (pvHopfZ D A i j) =
        (pvAffineGroupAlg D hconst A).conv (pvGalToAlgHom D hconst A σ)
          (pvGalToAlgHom D hconst A τ) (pvHopfZ D A i j)
      rw [pvGalToAlgHom_Z, map_mul]
      change ((pvGalToGL D hconst A σ).val * (pvGalToGL D hconst A τ).val) i j =
        (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map (pvGalToAlgHom D hconst A σ) (pvGalToAlgHom D hconst A τ)
            (pvHopfComul D hconst A (pvHopfZ D A i j)))
      rw [pvHopfComul_Z, map_sum, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        pvGalToAlgHom_Z]
    · change pvGalToAlgHom D hconst A (σ * τ) (pvHopfZInv D A i j) =
        (pvAffineGroupAlg D hconst A).conv (pvGalToAlgHom D hconst A σ)
          (pvGalToAlgHom D hconst A τ) (pvHopfZInv D A i j)
      rw [pvGalToAlgHom_ZInv, mul_inv_rev, map_mul]
      change ((pvGalToGL D hconst A τ⁻¹).val * (pvGalToGL D hconst A σ⁻¹).val) i j =
        (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map (pvGalToAlgHom D hconst A σ) (pvGalToAlgHom D hconst A τ)
            (pvHopfComul D hconst A (pvHopfZInv D A i j)))
      rw [pvHopfComul_ZInv, map_sum, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        pvGalToAlgHom_ZInv, mul_comm]

@[simp]
lemma pvGalEquivAffinePt_Z [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) (i j : Fin n) :
    (pvGalEquivAffinePt D hconst A σ).toAlgHom (pvHopfZ D A i j) =
      (pvGalToGL D hconst A σ).val i j :=
  pvGalToAlgHom_Z D hconst A σ i j

end PVGalAffineEquiv

end Dwork
