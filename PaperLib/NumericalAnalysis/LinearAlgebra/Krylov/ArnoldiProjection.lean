module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Krylov Grade and Minimal-Norm Arnoldi Projections

The Krylov grade $d(f, v) = \dim_K \mathcal{K}(f, v)$ of a vector $v$ with respect to an
endomorphism $f$, its characterization via monic annihilating polynomials and linear independence
of Krylov iterates, and the $s$-step Arnoldi orthogonal residual
$w \in A^s v + \mathcal{K}_s(A, v)$ with $w \perp \mathcal{K}_s(A, v)$, together with its monic
polynomial optimality and unitary equivariance.

## Main declarations

- `Module.End.krylovGrade`, `Module.End.krylovGrade_def`, `Module.End.krylovGrade_zero`,
  `Module.End.krylovGrade_eq_zero_iff`, `Module.End.krylovGrade_pos_iff`,
  `Module.End.krylovGrade_le_finrank`, `Module.End.krylovGrade_le_natDegree_minpoly`,
  `Module.End.krylovSubspace_eq_krylovSubmodule_of_krylovGrade_le`,
  `Module.End.pow_apply_mem_krylovSubspace_iff_krylovGrade_le`,
  `Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le`,
  `Module.End.linearIndependent_pow_apply_of_le_krylovGrade`, `Module.End.krylovGrade_conj`.
- `Matrix.arnoldiProj`, `Matrix.arnoldiProj_def`, `Matrix.arnoldiProj_zero_steps`,
  `Matrix.arnoldiProj_zero_right`, `Matrix.arnoldiProj_sub_pow_mem_krylovSubspace`,
  `Matrix.arnoldiProj_orthog_krylovSubspace`, `Matrix.eq_arnoldiProj_iff`,
  `Matrix.norm_arnoldiProj_sq_add_sq_eq`, `Matrix.norm_arnoldiProj_le_norm_aeval_monic`,
  `Matrix.exists_monic_aeval_eq_arnoldiProj`, `Matrix.norm_arnoldiProj_eq_sInf_monic`,
  `Matrix.arnoldiProj_eq_zero_iff`, `Matrix.existsUnique_monic_aeval_eq_arnoldiProj`,
  `Matrix.arnoldiProj_one_eq_sub_rayleigh`, `Matrix.arnoldiProj_conj_unitary`.

## References

* Vance Faber, Jörg Liesen, Petr Tichý, *On the Forsythe conjecture*, arXiv:2209.14579 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial

private lemma degree_sub_lt_of_monic {R : Type*} [Ring R] [Nontrivial R]
    {p q : R[X]} {s : ℕ} (hp : p.Monic) (hq : q.Monic)
    (hdp : p.natDegree = s) (hdq : q.natDegree = s) :
    (p - q).degree < (s : WithBot ℕ) := by
  have h1 : p.degree = (s : WithBot ℕ) := by rw [degree_eq_natDegree hp.ne_zero, hdp]
  have h2 : q.degree = (s : WithBot ℕ) := by rw [degree_eq_natDegree hq.ne_zero, hdq]
  rw [← h1]
  refine degree_sub_lt_left (by rw [h1, h2]) hp.ne_zero ?_
  rw [hp.leadingCoeff, hq.leadingCoeff]

private lemma natDegree_X_pow_add_lt {R : Type*} [Ring R] [Nontrivial R]
    {q : R[X]} {s : ℕ} (hq : q.degree < s) :
    (X ^ s + q).natDegree = s := by
  have hmon : (X ^ s + q).Monic := monic_X_pow_add hq
  have hdeg : (X ^ s + q).degree = (s : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt]
    · exact degree_X_pow s
    · rw [degree_X_pow]; exact hq
  exact WithBot.coe_injective ((degree_eq_natDegree hmon.ne_zero).symm.trans hdeg)

namespace Module.End

section Grade
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Krylov grade $d(f, v) = \dim_K \mathcal{K}(f, v)$ of a vector $v$ with respect to an
endomorphism $f \in \mathrm{End}_K(V)$. -/
noncomputable def krylovGrade (f : End K V) (v : V) : ℕ :=
  Module.finrank K (f.krylovSubmodule v)

/-- Definitional expansion of `Module.End.krylovGrade`. -/
theorem krylovGrade_def (f : End K V) (v : V) :
    f.krylovGrade v = Module.finrank K (f.krylovSubmodule v) := by rfl

/-- The Krylov grade of the zero vector is `0`. -/
@[simp, grind =] theorem krylovGrade_zero (f : End K V) : f.krylovGrade 0 = 0 := by
  rw [krylovGrade_def, krylovSubmodule_zero_right, finrank_bot]

/-- In a finite-dimensional space, the Krylov grade of $v$ is bounded by $\dim_K V$. -/
theorem krylovGrade_le_finrank [FiniteDimensional K V] (f : End K V) (v : V) :
    f.krylovGrade v ≤ Module.finrank K V :=
  Submodule.finrank_le (f.krylovSubmodule v)

/-- In a finite-dimensional space, $d(f, v) = 0$ if and only if $v = 0$. -/
@[simp, grind =] theorem krylovGrade_eq_zero_iff [FiniteDimensional K V] (f : End K V) (v : V) :
    f.krylovGrade v = 0 ↔ v = 0 := by
  rw [krylovGrade_def, Submodule.finrank_eq_zero]
  exact ⟨fun h ↦ by simpa [h] using f.mem_krylovSubmodule_self v, fun h ↦ by simp [h]⟩

/-- In a finite-dimensional space, $0 < d(f, v)$ if and only if $v \neq 0$. -/
theorem krylovGrade_pos_iff [FiniteDimensional K V] (f : End K V) (v : V) :
    0 < f.krylovGrade v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, krylovGrade_eq_zero_iff]

/-- The Krylov grade of $v$ is bounded by the degree of the minimal polynomial of $f$. -/
theorem krylovGrade_le_natDegree_minpoly [FiniteDimensional K V] (f : End K V) (v : V) :
    f.krylovGrade v ≤ (minpoly K f).natDegree := by
  classical
  have hspan : f.krylovSubmodule v =
      Submodule.span K (Set.range fun j : Fin (minpoly K f).natDegree ↦ (f ^ (j : ℕ)) v) :=
    Module.End.krylovSubmodule_eq_span_fin_of_aeval_eq_zero
      (minpoly.monic (LinearMap.isIntegral f)) (by rw [minpoly.aeval]; simp)
  rw [krylovGrade_def, hspan]
  exact (finrank_range_le_card _).trans (Fintype.card_fin _).le

/-- When $d(f, v) \le k$, the $k$-th Krylov subspace coincides with $\mathcal{K}(f, v)$. -/
theorem krylovSubspace_eq_krylovSubmodule_of_krylovGrade_le [FiniteDimensional K V]
    (f : End K V) (v : V) {k : ℕ} (hk : f.krylovGrade v ≤ k) :
    f.krylovSubspace v k = f.krylovSubmodule v := by
  refine le_antisymm
    ((le_iSup (fun m ↦ f.krylovSubspace v m) k).trans_eq
      (f.iSup_krylovSubspace_eq_krylovSubmodule v)) ?_
  rw [← f.krylovSubspace_finrank_eq_krylovSubmodule v]
  exact f.krylovSubspace_mono v hk

/-- $f^k(v) \in \mathcal{K}_k(f, v)$ if and only if $d(f, v) \le k$. -/
theorem pow_apply_mem_krylovSubspace_iff_krylovGrade_le [FiniteDimensional K V]
    (f : End K V) (v : V) (k : ℕ) :
    (f ^ k) v ∈ f.krylovSubspace v k ↔ f.krylovGrade v ≤ k := by
  classical
  constructor
  · intro hmem
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero, krylovSubspace_zero, Submodule.mem_bot] at hmem
      have hv0 : v = 0 := hmem
      simp [hv0]
    · have hmap : (f.krylovSubspace v k).map f ≤ f.krylovSubspace v k := by
        rw [krylovSubspace_def, Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        dsimp only
        rw [← mul_apply_eq_comp, ← pow_succ', ← krylovSubspace_def]
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hlt | heq
        · exact f.pow_apply_mem_krylovSubspace v hlt
        · exact heq ▸ hmem
      have hsucc : f.krylovSubspace v (k + 1) = f.krylovSubspace v k :=
        (Module.End.krylovSubspace_succ_eq_self_iff hk_pos).mpr hmap
      have heq : f.krylovSubmodule v = f.krylovSubspace v k := by
        refine le_antisymm ?_
          ((le_iSup (fun m ↦ f.krylovSubspace v m) k).trans_eq
            (f.iSup_krylovSubspace_eq_krylovSubmodule v))
        rw [← f.iSup_krylovSubspace_eq_krylovSubmodule v]
        refine iSup_le fun m ↦ ?_
        rcases le_total m k with hmk | hkm
        · exact f.krylovSubspace_mono v hmk
        · exact (Module.End.krylovSubspace_eq_of_succ_eq hsucc hkm).le
      have hspan : f.krylovSubspace v k =
          Submodule.span K (Set.range fun j : Fin k ↦ (f ^ (j : ℕ)) v) := by
        rw [krylovSubspace_def]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
        exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j.val, j.isLt, hx⟩⟩
      rw [krylovGrade_def, heq, hspan]
      exact (finrank_range_le_card _).trans (Fintype.card_fin _).le
  · intro hk
    rw [krylovSubspace_eq_krylovSubmodule_of_krylovGrade_le f v hk]
    exact f.pow_apply_mem_krylovSubmodule v k

/-- There exists a monic polynomial $p \in K[X]$ of degree $k$ with $p(f)v = 0$ if and only if
$d(f, v) \le k$. -/
theorem exists_monic_aeval_eq_zero_iff_krylovGrade_le [FiniteDimensional K V]
    (f : End K V) (v : V) (k : ℕ) :
    (∃ p : K[X], p.Monic ∧ p.natDegree = k ∧ aeval f p v = 0) ↔ f.krylovGrade v ≤ k := by
  rw [← pow_apply_mem_krylovSubspace_iff_krylovGrade_le,
    Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  constructor
  · rintro ⟨p, hmon, hdeg, hpv⟩
    refine ⟨X ^ k - p, Polynomial.mem_degreeLT.mpr
      (degree_sub_lt_of_monic (monic_X_pow k) hmon (natDegree_X_pow k) hdeg), ?_⟩
    simp only [map_sub, map_pow, aeval_X, LinearMap.sub_apply, hpv, sub_zero]
  · rintro ⟨q, hq, hqv⟩
    have hq_deg : q.degree < k := Polynomial.mem_degreeLT.mp hq
    refine ⟨X ^ k - q, monic_X_pow_sub hq_deg, ?_, ?_⟩
    · rw [sub_eq_add_neg]
      exact natDegree_X_pow_add_lt (R := K) (by rw [degree_neg]; exact hq_deg)
    · simp only [map_sub, map_pow, aeval_X, LinearMap.sub_apply, hqv, sub_self]

/-- For $k \le d(f, v)$, the first $k$ Krylov vectors $v, fv, \dots, f^{k-1}v$ are linearly
independent over $K$. -/
theorem linearIndependent_pow_apply_of_le_krylovGrade [FiniteDimensional K V]
    (f : End K V) (v : V) {k : ℕ} (hk : k ≤ f.krylovGrade v) :
    LinearIndependent K (fun j : Fin k ↦ (f ^ (j : ℕ)) v) := by
  induction k with
  | zero => exact linearIndependent_empty_type
  | succ k ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    have hlast : c (Fin.last k) = 0 := by
      by_contra hne
      have hpow_mem : (f ^ k) v ∈ f.krylovSubspace v k := by
        have heq : (f ^ k) v =
            (c (Fin.last k))⁻¹ • (-∑ i : Fin k, c i.castSucc • (f ^ (i : ℕ)) v) := by
          have h1 : c (Fin.last k) • (f ^ k) v =
              -∑ i : Fin k, c i.castSucc • (f ^ (i : ℕ)) v := eq_neg_of_add_eq_zero_right hc
          rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [heq]
        refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_))
        exact Submodule.smul_mem _ _ (f.pow_apply_mem_krylovSubspace v i.isLt)
      have hle : f.krylovGrade v ≤ k :=
        (pow_apply_mem_krylovSubspace_iff_krylovGrade_le f v k).mp hpow_mem
      omega
    have hcast : ∀ i : Fin k, c i.castSucc = 0 := by
      have hc' : ∑ i : Fin k, c i.castSucc • (f ^ (i : ℕ)) v = 0 := by
        simpa [hlast] using hc
      exact Fintype.linearIndependent_iff.mp (ih (Nat.le_of_succ_le hk)) _ hc'
    intro j
    refine Fin.lastCases hlast (fun i ↦ hcast i) j

/-- Krylov grade is invariant under linear equivalence conjugation. -/
theorem krylovGrade_conj {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (f : End K V) (v : V) :
    (e.conj f).krylovGrade (e v) = f.krylovGrade v := by
  rw [krylovGrade_def, krylovGrade_def, ← f.map_krylovSubmodule_conj e v]
  exact LinearEquiv.finrank_map_eq e (f.krylovSubmodule v)

end Grade

end Module.End

namespace Matrix

open scoped InnerProductSpace

section ArnoldiProjection
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The $s$-step Arnoldi orthogonal projection residual of $v$ with respect to $A$: the unique
vector $w \in A^s v + \mathcal{K}_s(A, v)$ orthogonal to $\mathcal{K}_s(A, v)$. -/
noncomputable def arnoldiProj (A : Matrix I I 𝕜) (s : ℕ) (v : EuclideanSpace 𝕜 I) :
    EuclideanSpace 𝕜 I :=
  ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v -
    (Module.End.krylovSubspace A.toEuclideanLin v s).starProjection
      (((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v)

/-- Definitional expansion of `Matrix.arnoldiProj`. -/
theorem arnoldiProj_def (A : Matrix I I 𝕜) (s : ℕ) (v : EuclideanSpace 𝕜 I) :
    A.arnoldiProj s v =
      ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v -
        (Module.End.krylovSubspace A.toEuclideanLin v s).starProjection
          (((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v) := by rfl

/-- The `0`-step Arnoldi projection of $v$ is $v$ itself. -/
@[simp, grind =] theorem arnoldiProj_zero_steps (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    A.arnoldiProj 0 v = v := by
  simp [arnoldiProj_def]

/-- The Arnoldi projection of the zero vector is `0`. -/
@[simp, grind =] theorem arnoldiProj_zero_right (A : Matrix I I 𝕜) (s : ℕ) :
    A.arnoldiProj s 0 = 0 := by
  simp [arnoldiProj_def]

/-- `A.arnoldiProj s v - A^s v` lies in $\mathcal{K}_s(A, v)$. -/
theorem arnoldiProj_sub_pow_mem_krylovSubspace (A : Matrix I I 𝕜) (s : ℕ)
    (v : EuclideanSpace 𝕜 I) :
    A.arnoldiProj s v - ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v ∈
      Module.End.krylovSubspace A.toEuclideanLin v s := by
  rw [arnoldiProj_def, sub_sub_cancel_left]
  exact Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)

/-- `A.arnoldiProj s v` is orthogonal to $\mathcal{K}_s(A, v)$. -/
theorem arnoldiProj_orthog_krylovSubspace (A : Matrix I I 𝕜) (s : ℕ)
    (v : EuclideanSpace 𝕜 I) {u : EuclideanSpace 𝕜 I}
    (hu : u ∈ Module.End.krylovSubspace A.toEuclideanLin v s) :
    ⟪A.arnoldiProj s v, u⟫_𝕜 = 0 :=
  Submodule.starProjection_inner_eq_zero _ u hu

/-- Characterization of `A.arnoldiProj s v` by affine subspace membership and orthogonality. -/
theorem eq_arnoldiProj_iff (A : Matrix I I 𝕜) (s : ℕ) (v w : EuclideanSpace 𝕜 I) :
    w = A.arnoldiProj s v ↔
      (w - ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v ∈
          Module.End.krylovSubspace A.toEuclideanLin v s ∧
        ∀ u ∈ Module.End.krylovSubspace A.toEuclideanLin v s, ⟪w, u⟫_𝕜 = 0) := by
  constructor
  · rintro rfl
    exact ⟨arnoldiProj_sub_pow_mem_krylovSubspace A s v,
      fun u hu ↦ arnoldiProj_orthog_krylovSubspace A s v hu⟩
  · rintro ⟨hmem, horth⟩
    set K := Module.End.krylovSubspace A.toEuclideanLin v s
    set d := w - A.arnoldiProj s v
    have hd_mem : d ∈ K := by
      have heq : d = (w - ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v) -
          (A.arnoldiProj s v - ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v) := by
        simp only [d, sub_sub_sub_cancel_right]
      rw [heq]
      exact Submodule.sub_mem K hmem (arnoldiProj_sub_pow_mem_krylovSubspace A s v)
    have hd_inner : ⟪d, d⟫_𝕜 = 0 := by
      rw [inner_sub_left, horth d hd_mem, arnoldiProj_orthog_krylovSubspace A s v hd_mem, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hd_inner)

/-- Pythagoras decomposition on $A^s v + \mathcal{K}_s(A, v)$. -/
theorem norm_arnoldiProj_sq_add_sq_eq (A : Matrix I I 𝕜) (s : ℕ) (v : EuclideanSpace 𝕜 I)
    {z : EuclideanSpace 𝕜 I} (hz : z ∈ Module.End.krylovSubspace A.toEuclideanLin v s) :
    ‖((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v + z‖ ^ 2 =
      ‖A.arnoldiProj s v‖ ^ 2 +
        ‖((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v + z -
          A.arnoldiProj s v‖ ^ 2 := by
  set K := Module.End.krylovSubspace A.toEuclideanLin v s
  set rem := ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v + z - A.arnoldiProj s v
  have hrem_mem : rem ∈ K := by
    have heq : rem = z - (A.arnoldiProj s v -
        ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v) := by
      ext i; simp [rem]; ring
    rw [heq]
    exact Submodule.sub_mem K hz (arnoldiProj_sub_pow_mem_krylovSubspace A s v)
  have horth : ⟪A.arnoldiProj s v, rem⟫_𝕜 = 0 := arnoldiProj_orthog_krylovSubspace A s v hrem_mem
  have hsum : ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v + z =
      A.arnoldiProj s v + rem := by simp [rem]
  rw [hsum, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- For every monic polynomial $p \in \mathbb{k}[X]$ of degree $s$,
$\|w\| \le \|p(A)v\|$. -/
theorem norm_arnoldiProj_le_norm_aeval_monic (A : Matrix I I 𝕜) {s : ℕ}
    (v : EuclideanSpace 𝕜 I) {p : 𝕜[X]} (hmon : p.Monic) (hdeg : p.natDegree = s) :
    ‖A.arnoldiProj s v‖ ≤ ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v‖ := by
  have hz_mem : (aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) (p - X ^ s)) v ∈
      Module.End.krylovSubspace A.toEuclideanLin v s :=
    Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr
      ⟨p - X ^ s, Polynomial.mem_degreeLT.mpr
        (degree_sub_lt_of_monic hmon (monic_X_pow s) hdeg (natDegree_X_pow s)), rfl⟩
  have hp_eq : (aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v =
      ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) v +
        (aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) (p - X ^ s)) v := by
    simp [map_sub, map_pow, aeval_X]
  have hpyth := norm_arnoldiProj_sq_add_sq_eq A s v hz_mem
  rw [← hp_eq] at hpyth
  have hsq : ‖A.arnoldiProj s v‖ ^ 2 ≤
      ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v‖ ^ 2 := by
    linarith [sq_nonneg ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v -
      A.arnoldiProj s v‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- There exists a monic polynomial $p \in \mathbb{k}[X]$ of degree $s$ realizing
$w = p(A)v$. -/
theorem exists_monic_aeval_eq_arnoldiProj (A : Matrix I I 𝕜) (s : ℕ)
    (v : EuclideanSpace 𝕜 I) :
    ∃ p : 𝕜[X], p.Monic ∧ p.natDegree = s ∧
      (aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v = A.arnoldiProj s v := by
  rcases Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp
    (arnoldiProj_sub_pow_mem_krylovSubspace A s v) with ⟨q, hq, hqv⟩
  have hq_deg : q.degree < s := Polynomial.mem_degreeLT.mp hq
  refine ⟨X ^ s + q, monic_X_pow_add hq_deg, natDegree_X_pow_add_lt (R := 𝕜) hq_deg, ?_⟩
  simp only [map_add, map_pow, aeval_X, LinearMap.add_apply, hqv, add_sub_cancel]

/-- Minimal-norm monic polynomial characterization:
$\|w\| = \inf \{\|p(A)v\| \mid p \in \mathbb{k}[X]\text{ monic of degree }s\}$. -/
theorem norm_arnoldiProj_eq_sInf_monic (A : Matrix I I 𝕜) (s : ℕ)
    (v : EuclideanSpace 𝕜 I) :
    ‖A.arnoldiProj s v‖ =
      sInf ((fun p : 𝕜[X] ↦
        ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v‖) ''
          {p : 𝕜[X] | p.Monic ∧ p.natDegree = s}) := by
  rcases exists_monic_aeval_eq_arnoldiProj A s v with ⟨p₀, hp₀_mon, hp₀_deg, hp₀_eq⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p₀) v‖,
      ⟨p₀, ⟨hp₀_mon, hp₀_deg⟩, rfl⟩⟩ ?_
    rintro _ ⟨p, ⟨hmon, hdeg⟩, rfl⟩
    exact norm_arnoldiProj_le_norm_aeval_monic A v hmon hdeg
  · rw [← hp₀_eq]
    exact csInf_le ⟨0, by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg _⟩
      ⟨p₀, ⟨hp₀_mon, hp₀_deg⟩, rfl⟩

/-- The $s$-step Arnoldi residual vanishes if and only if $d(A, v) \le s$. -/
theorem arnoldiProj_eq_zero_iff (A : Matrix I I 𝕜) (s : ℕ) (v : EuclideanSpace 𝕜 I) :
    A.arnoldiProj s v = 0 ↔
      Module.End.krylovGrade (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) v ≤ s := by
  constructor
  · intro h0
    have hmem := arnoldiProj_sub_pow_mem_krylovSubspace A s v
    rw [h0, zero_sub, Submodule.neg_mem_iff] at hmem
    exact (Module.End.pow_apply_mem_krylovSubspace_iff_krylovGrade_le
      (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) v s).mp hmem
  · intro hle
    symm
    rw [eq_arnoldiProj_iff]
    refine ⟨?_, fun u _ ↦ inner_zero_left u⟩
    rw [zero_sub, Submodule.neg_mem_iff]
    exact (Module.End.pow_apply_mem_krylovSubspace_iff_krylovGrade_le
      (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) v s).mpr hle

/-- When $s \le d(A, v)$, the monic polynomial $P_s(z; v)$ of degree $s$ with $P_s(A; v)v = w$
is uniquely determined. -/
theorem existsUnique_monic_aeval_eq_arnoldiProj (A : Matrix I I 𝕜) {s : ℕ}
    (v : EuclideanSpace 𝕜 I)
    (hs : s ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) v) :
    ∃! p : 𝕜[X], p.Monic ∧ p.natDegree = s ∧
      (aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v = A.arnoldiProj s v := by
  rcases exists_monic_aeval_eq_arnoldiProj A s v with ⟨p₀, hp₀_mon, hp₀_deg, hp₀_eq⟩
  refine ⟨p₀, ⟨hp₀_mon, hp₀_deg, hp₀_eq⟩, ?_⟩
  rintro p ⟨hp_mon, hp_deg, hp_eq⟩
  by_contra hne
  have hsub_ne : p - p₀ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p - p₀).degree < (s : WithBot ℕ) :=
    degree_sub_lt_of_monic hp_mon hp₀_mon hp_deg hp₀_deg
  have hsub_natDeg_lt : (p - p₀).natDegree < s :=
    (natDegree_lt_iff_degree_lt hsub_ne).mpr hsub_deg
  let r : 𝕜[X] := (p - p₀) * C (p - p₀).leadingCoeff⁻¹
  have hr_mon : r.Monic := monic_mul_leadingCoeff_inv hsub_ne
  have hr_deg : r.natDegree = (p - p₀).natDegree := natDegree_mul_leadingCoeff_inv _ hsub_ne
  have hrv : (aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) r) v = 0 := by
    simp [r, map_mul, map_sub, hp_eq, hp₀_eq]
  have hle : Module.End.krylovGrade
      (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) v ≤ (p - p₀).natDegree :=
    (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le
      (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) v (p - p₀).natDegree).mp
      ⟨r, hr_mon, hr_deg, hrv⟩
  omega

/-- For $s = 1$ and $v \neq 0$, the Arnoldi projection is $(A - \rho I)v$ with Rayleigh quotient
$\rho = \langle v, A v \rangle / \langle v, v \rangle$ (with inner product conjugate-linear in
the first argument). -/
theorem arnoldiProj_one_eq_sub_rayleigh (A : Matrix I I 𝕜) {v : EuclideanSpace 𝕜 I} (hv : v ≠ 0) :
    A.arnoldiProj 1 v =
      A.toEuclideanLin v - (⟪v, A.toEuclideanLin v⟫_𝕜 / ⟪v, v⟫_𝕜) • v := by
  symm
  rw [eq_arnoldiProj_iff]
  refine ⟨?_, ?_⟩
  · rw [pow_one, Module.End.krylovSubspace_one, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  · intro u hu
    rw [Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_smul_right, inner_sub_left, inner_smul_left, map_div₀,
      inner_self_eq_norm_sq_to_K, map_pow, RCLike.conj_ofReal]
    have hvv : (‖v‖ : 𝕜) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
    rw [div_mul_cancel₀ _ hvv, inner_conj_symm, sub_self, mul_zero]

/-- Unitary equivariance of `Matrix.arnoldiProj`. -/
theorem arnoldiProj_conj_unitary (A : Matrix I I 𝕜) (U : Matrix.unitaryGroup I 𝕜) (s : ℕ)
    (v : EuclideanSpace 𝕜 I) :
    (U : Matrix I I 𝕜).toEuclideanLin (A.arnoldiProj s v) =
      ((U : Matrix I I 𝕜) * A * star (U : Matrix I I 𝕜)).arnoldiProj s
        ((U : Matrix I I 𝕜).toEuclideanLin v) := by
  set Um : Matrix I I 𝕜 := U.val
  have hU_star : Um * star Um = 1 := Unitary.coe_mul_star_self U
  have hstar_U : star Um * Um = 1 := Unitary.coe_star_mul_self U
  have hU_inner : ∀ x y : EuclideanSpace 𝕜 I,
      ⟪Um.toEuclideanLin x, Um.toEuclideanLin y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    conv_rhs => rw [dotProduct_comm]
    dsimp only [toEuclideanLin, toLpLin_apply]
    rw [dotProduct_mulVec, star_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hstar_U,
      vecMul_one]
  have hU_conj_pow : ∀ j : ℕ,
      (((Um * A * star Um).toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ j)
        (Um.toEuclideanLin v) =
      Um.toEuclideanLin (((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ j) v) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      ext i
      dsimp only [toEuclideanLin, toLpLin_apply]
      rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, hstar_U, mul_one]
  rw [eq_arnoldiProj_iff]
  refine ⟨?_, ?_⟩
  · rw [hU_conj_pow s, ← map_sub]
    have hmem := arnoldiProj_sub_pow_mem_krylovSubspace A s v
    rw [Module.End.krylovSubspace_def] at hmem ⊢
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hmem
    rcases hx with ⟨j, hj, rfl⟩
    rw [← hU_conj_pow j]
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  · intro u hu
    have hstar_u_mem : (star Um).toEuclideanLin u ∈
        Module.End.krylovSubspace A.toEuclideanLin v s := by
      rw [Module.End.krylovSubspace_def] at hu ⊢
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hu
      rcases hx with ⟨j, hj, rfl⟩
      dsimp only
      rw [hU_conj_pow j]
      have hcancel : (star Um).toEuclideanLin
          (Um.toEuclideanLin (((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ j) v)) =
          ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ j) v := by
        ext i
        dsimp only [toEuclideanLin, toLpLin_apply]
        rw [mulVec_mulVec, hstar_U, one_mulVec]
      rw [hcancel]
      exact Submodule.subset_span ⟨j, hj, rfl⟩
    have hu_eq : u = Um.toEuclideanLin ((star Um).toEuclideanLin u) := by
      ext i
      dsimp only [toEuclideanLin, toLpLin_apply]
      rw [mulVec_mulVec, hU_star, one_mulVec]
    rw [hu_eq, hU_inner]
    exact arnoldiProj_orthog_krylovSubspace A s v hstar_u_mem

end ArnoldiProjection

end Matrix
