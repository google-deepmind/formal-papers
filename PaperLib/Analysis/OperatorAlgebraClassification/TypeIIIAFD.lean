/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIIApproximation
public import PaperLib.Analysis.OperatorAlgebraClassification.FiberDisintegration

import PaperLib.Analysis.OperatorAlgebraClassification.AFDStructure
import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteBridge
import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteHaagerup
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIIProjection
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Type III Injective Projection-Central / Factor Algebras are AFD

This module proves `isAFD_of_isInjective_isProjectionCentral_noTracialCorner` and
`isAFD_of_isInjective_isFactor_noTracialCorner`: every injective von Neumann algebra with
`NoTracialCorner` on a separable Hilbert space that is projection-central (or a factor) is AFD.
-/

@[expose] public section

open Filter Topology TauCeti TopologicalSpace
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace VonNeumannAlgebra

section TypeIIIAFD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def matUnit' {k : ℕ} (i j : Fin k) : CStarMatrix (Fin k) (Fin k) ℂ :=
  CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ))

private lemma matUnit'_star {k : ℕ} (i j : Fin k) : star (matUnit' i j) = matUnit' j i := by
  ext a b; dsimp [matUnit']
  simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
  by_cases ha : a = j <;> by_cases hb : b = i <;> simp [ha, hb, and_comm]

private lemma matUnit'_mul {k : ℕ} (i j p q : Fin k) :
    matUnit' i j * matUnit' p q = if j = p then matUnit' i q else 0 := by
  ext a b; dsimp [matUnit']
  simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
  split_ifs with hjp
  · subst hjp; rw [Finset.sum_eq_single j]
    · by_cases hai : i = a <;> by_cases hbq : q = b <;> simp [hai, hbq]
    · intro r _ hr; simp [hr.symm]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · simp only [CStarMatrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrj : j = r
    · subst hrj; simp [Ne.symm hjp]
    · simp [hrj]

private lemma matUnit'_sum {k : ℕ} : ∑ i : Fin k, matUnit' i i = 1 := by
  ext a b
  simp only [CStarMatrix.sum_apply, CStarMatrix.one_apply, matUnit', CStarMatrix.ofMatrix_apply,
    Matrix.single_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hai : i = a
      · subst hai; simp [hab]
      · simp [hai]

private lemma cstarMatrix_eq_sum_matUnit' {k : ℕ} (X : CStarMatrix (Fin k) (Fin k) ℂ) :
    X = ∑ i : Fin k, ∑ j : Fin k, X i j • matUnit' i j := by
  ext a b
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, matUnit',
    CStarMatrix.ofMatrix_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro ha; exact absurd (Finset.mem_univ _) ha

private lemma cstarMatrix_rankOne_nonneg {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {q : ℕ} (v : Fin q → A) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun α β : Fin q ↦ star (v α) * v β) := by
  by_cases hq : q = 0
  · subst hq
    have h0 : CStarMatrix.ofMatrix (Matrix.of fun α β : Fin 0 ↦ star (v α) * v β) = 0 :=
      CStarMatrix.ext fun α _ ↦ Fin.elim0 α
    rw [h0]
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    let z0 : Fin q := ⟨0, hq_pos⟩
    let V : CStarMatrix (Fin q) (Fin q) A :=
      CStarMatrix.ofMatrix (Matrix.of fun γ α : Fin q ↦ if γ = z0 then v α else 0)
    have hEq :
        CStarMatrix.ofMatrix (Matrix.of fun α β : Fin q ↦ star (v α) * v β) = star V * V := by
      ext α β
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
        CStarMatrix.star_apply, V]
      rw [Finset.sum_eq_single z0]
      · simp
      · intro γ _ hγ; simp [hγ]
      · intro hz; exact absurd (Finset.mem_univ _) hz
    rw [hEq]
    exact star_mul_self_nonneg V

private structure MatrixUnits (M : VonNeumannAlgebra H) where
  d : ℕ
  hd : 0 < d
  e : Fin d → Fin d → M
  he_mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0
  he_star : ∀ i j, star (e i j) = e j i
  he_sum : ∑ i, e i i = 1

private noncomputable def MatrixUnits.subalg {M : VonNeumannAlgebra H} (mu : MatrixUnits M) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  toSubalgebra :=
    { carrier := (Submodule.span ℂ
        (Set.range fun p : Fin mu.d × Fin mu.d ↦ (mu.e p.1 p.2).val) : Set (H →L[ℂ] H))
      mul_mem' := fun {x y} hx hy ↦ by
        rw [SetLike.mem_coe] at hx hy ⊢
        induction hx using Submodule.span_induction with
        | mem _ h =>
            rcases h with ⟨⟨i, j⟩, rfl⟩
            induction hy using Submodule.span_induction with
            | mem _ h' =>
                rcases h' with ⟨⟨k, l⟩, rfl⟩
                change (mu.e i j * mu.e k l).val ∈ _
                rw [mu.he_mul]
                split_ifs
                · exact Submodule.subset_span ⟨(i, l), rfl⟩
                · exact Submodule.zero_mem _
            | zero => rw [mul_zero]; exact Submodule.zero_mem _
            | add _ _ _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
            | smul c _ _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1
        | zero => rw [zero_mul]; exact Submodule.zero_mem _
        | add _ _ _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
        | smul c _ _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1
      one_mem' := by
        rw [SetLike.mem_coe]
        have h1 : (1 : H →L[ℂ] H) = ∑ i : Fin mu.d, (mu.e i i).val := by
          have := congrArg Subtype.val mu.he_sum
          simpa using this.symm
        rw [h1]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨(i, i), rfl⟩
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun c ↦ by
        rw [SetLike.mem_coe, Algebra.algebraMap_eq_smul_one]
        have h1 : (1 : H →L[ℂ] H) = ∑ i : Fin mu.d, (mu.e i i).val := by
          have := congrArg Subtype.val mu.he_sum
          simpa using this.symm
        rw [h1]
        exact Submodule.smul_mem _ c
          (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨(i, i), rfl⟩) }
  star_mem' := fun {x} hx ↦ by
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem _ h =>
        rcases h with ⟨⟨i, j⟩, rfl⟩
        change (star (mu.e i j)).val ∈ _
        rw [mu.he_star]
        exact Submodule.subset_span ⟨(j, i), rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [star_add]; exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => rw [star_smul]; exact Submodule.smul_mem _ (star c) h1

private lemma MatrixUnits.finiteDimensional_subalg {M : VonNeumannAlgebra H}
    (mu : MatrixUnits M) : FiniteDimensional ℂ mu.subalg := by
  let S := Submodule.span ℂ (Set.range fun p : Fin mu.d × Fin mu.d ↦ (mu.e p.1 p.2).val)
  have _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let e : S ≃ₗ[ℂ] mu.subalg :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finiteDimensional

private lemma MatrixUnits.subalg_le_M {M : VonNeumannAlgebra H} (mu : MatrixUnits M) :
    mu.subalg ≤ M.toStarSubalgebra := by
  intro x hx
  change x ∈
    Submodule.span ℂ (Set.range fun p : Fin mu.d × Fin mu.d ↦ (mu.e p.1 p.2).val) at hx
  induction hx using Submodule.span_induction with
  | mem _ h => rcases h with ⟨⟨i, j⟩, rfl⟩; exact (mu.e i j).property
  | zero => exact M.zero_mem
  | add _ _ _ _ h1 h2 => exact M.add_mem h1 h2
  | smul c _ _ h1 => exact M.smul_mem h1 c

private def initMatrixUnits (M : VonNeumannAlgebra H) : MatrixUnits M where
  d := 1
  hd := Nat.one_pos
  e _ _ := 1
  he_mul i j k l := by
    have : j = k := Subsingleton.elim j k
    simp [this]
  he_star _ _ := by simp
  he_sum := by simp

private lemma e0_mul_aux {M : VonNeumannAlgebra H} (mu : M.MatrixUnits)
    (z0 : Fin mu.d) {k : ℕ} (φ : Fin k → Fin k → M)
    (hφ_mul : ∀ a₁ b₁ a₂ b₂,
      φ a₁ b₁ * φ a₂ b₂ = if b₁ = a₂ then φ a₁ b₂ else 0)
    (hφ_p : ∀ a b, φ a b * mu.e z0 z0 = φ a b)
    (i₁ : Fin mu.d) (a₁ : Fin k) (j₁ : Fin mu.d) (b₁ : Fin k)
    (i₂ : Fin mu.d) (a₂ : Fin k) (j₂ : Fin mu.d) (b₂ : Fin k) :
    (mu.e i₁ z0 * φ a₁ b₁ * mu.e z0 j₁) *
      (mu.e i₂ z0 * φ a₂ b₂ * mu.e z0 j₂) =
      if j₁ = i₂ ∧ b₁ = a₂ then
        mu.e i₁ z0 * φ a₁ b₂ * mu.e z0 j₂
      else 0 := by
  have hassoc : (mu.e i₁ z0 * φ a₁ b₁ * mu.e z0 j₁) *
      (mu.e i₂ z0 * φ a₂ b₂ * mu.e z0 j₂) =
      mu.e i₁ z0 * (φ a₁ b₁ * (mu.e z0 j₁ * mu.e i₂ z0) * φ a₂ b₂) *
        mu.e z0 j₂ := by simp only [mul_assoc]
  rw [hassoc, mu.he_mul]
  by_cases hj : j₁ = i₂
  · subst hj
    have hite1 : (if j₁ = j₁ then mu.e z0 z0 else 0) = mu.e z0 z0 := by simp
    rw [hite1, hφ_p a₁ b₁, hφ_mul]
    by_cases hb : b₁ = a₂
    · subst hb; simp
    · simp [hb]
  · have hite2 : (if j₁ = i₂ then mu.e z0 z0 else 0) = 0 := by simp [hj]
    have hite3 : (if j₁ = i₂ ∧ b₁ = a₂ then
        mu.e i₁ z0 * φ a₁ b₂ * mu.e z0 j₂ else 0) = 0 := by simp [hj]
    rw [hite2, hite3]; simp only [mul_zero, zero_mul]

private lemma liftMatrixUnits {M : VonNeumannAlgebra H} (mu : M.MatrixUnits)
    (z0 : Fin mu.d) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Mp : VonNeumannAlgebra K} (ι : Mp →⋆ₙₐ[ℂ] M) (hι1 : ι 1 = mu.e z0 z0)
    {k : ℕ} (hk : 0 < k) (θ : CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] Mp) :
    ∃ mu' : M.MatrixUnits, mu.subalg ≤ mu'.subalg ∧
      ∀ i j : Fin mu.d, ∀ a b : Fin k,
        (mu.e i z0 * ι (θ (matUnit' a b)) * mu.e z0 j).val ∈ mu'.subalg := by
  let eIdx : Fin mu.d × Fin k ≃ Fin (mu.d * k) := finProdFinEquiv
  let d' := mu.d * k
  have hd' : 0 < d' := Nat.mul_pos mu.hd hk
  let ψ : Fin k → Fin k → M := fun a b ↦ ι (θ (matUnit' a b))
  have hψ_mul : ∀ a₁ b₁ a₂ b₂, ψ a₁ b₁ * ψ a₂ b₂ =
      if b₁ = a₂ then ψ a₁ b₂ else 0 := fun a₁ b₁ a₂ b₂ ↦ by
    dsimp only [ψ]
    rw [← map_mul ι, ← map_mul θ, matUnit'_mul]
    split_ifs with h
    · rfl
    · rw [map_zero θ, map_zero ι]
  have hψ_star : ∀ a b, star (ψ a b) = ψ b a := fun a b ↦
    (map_star ι (θ (matUnit' a b))).symm.trans
      (congrArg ι ((map_star θ (matUnit' a b)).symm.trans (congrArg θ (matUnit'_star a b))))
  have hψ_p : ∀ a b, ψ a b * mu.e z0 z0 = ψ a b := fun a b ↦
    (congrArg (ψ a b * ·) hι1.symm).trans
      ((map_mul ι (θ (matUnit' a b)) 1).symm.trans (by rw [mul_one]))
  let e0 : Fin mu.d → Fin k → Fin mu.d → Fin k → M := fun i a j b ↦
    mu.e i z0 * ψ a b * mu.e z0 j
  let e' : Fin d' → Fin d' → M := fun α β ↦
    let p₁ := eIdx.symm α
    let p₂ := eIdx.symm β
    e0 p₁.1 p₁.2 p₂.1 p₂.2
  have he0_mul : ∀ i₁ a₁ j₁ b₁ i₂ a₂ j₂ b₂,
      e0 i₁ a₁ j₁ b₁ * e0 i₂ a₂ j₂ b₂ =
        if j₁ = i₂ ∧ b₁ = a₂ then e0 i₁ a₁ j₂ b₂ else 0 :=
    e0_mul_aux mu z0 ψ hψ_mul hψ_p
  have he'_mul : ∀ α β γ δ, e' α β * e' γ δ = if β = γ then e' α δ else 0 := by
    intro α β γ δ
    dsimp only [e']
    rw [he0_mul]
    have hiff : ((eIdx.symm β).1 = (eIdx.symm γ).1 ∧
        (eIdx.symm β).2 = (eIdx.symm γ).2) ↔ β = γ :=
      ⟨fun ⟨h1, h2⟩ ↦ eIdx.symm.injective (Prod.ext h1 h2),
        fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
    by_cases hbg : β = γ
    · have hbg' := hiff.mpr hbg
      simp [hbg]
    · have hbg' : ¬ ((eIdx.symm β).1 = (eIdx.symm γ).1 ∧
          (eIdx.symm β).2 = (eIdx.symm γ).2) := fun h ↦ hbg (hiff.mp h)
      simp [hbg, hbg']
  have he'_star : ∀ α β, star (e' α β) = e' β α := fun α β ↦ by
    dsimp only [e', e0]
    rw [star_mul, star_mul, mu.he_star, mu.he_star, hψ_star, mul_assoc]
  have hrow_sum : ∀ i j : Fin mu.d, ∑ a : Fin k, e0 i a j a = mu.e i j := fun i j ↦ by
    dsimp only [e0, ψ]
    have hsum1 : ∑ a : Fin k, mu.e i z0 * ι (θ (matUnit' a a)) * mu.e z0 j =
        mu.e i z0 * ι (θ (∑ a : Fin k, matUnit' a a)) * mu.e z0 j := by
      simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hsum1, matUnit'_sum, map_one θ, hι1, mu.he_mul]
    simp [mu.he_mul]
  have he'_sum : ∑ α : Fin d', e' α α = 1 := by
    have hsum_eq : ∑ α : Fin d', e' α α =
        ∑ q : Fin mu.d × Fin k, e0 q.1 q.2 q.1 q.2 :=
      Fintype.sum_equiv eIdx.symm _ _ fun _ ↦ rfl
    rw [hsum_eq, Fintype.sum_prod_type]
    simp_rw [hrow_sum, mu.he_sum]
  let mu' : M.MatrixUnits :=
    { d := d'
      hd := hd'
      e := e'
      he_mul := he'_mul
      he_star := he'_star
      he_sum := he'_sum }
  have hsub_le : mu.subalg ≤ mu'.subalg := by
    intro x hx
    change x ∈
      Submodule.span ℂ (Set.range fun q : Fin mu.d × Fin mu.d ↦ (mu.e q.1 q.2).val) at hx
    change x ∈ Submodule.span ℂ (Set.range fun q : Fin d' × Fin d' ↦ (e' q.1 q.2).val)
    induction hx using Submodule.span_induction with
    | mem _ h =>
        rcases h with ⟨⟨i, j⟩, rfl⟩
        have he_sum_ij : (mu.e i j).val = ∑ a : Fin k, (e' (eIdx (i, a)) (eIdx (j, a))).val := by
          rw [← hrow_sum i j]; push_cast
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [e']; simp
        change (mu.e i j).val ∈ _
        rw [he_sum_ij]
        exact Submodule.sum_mem _ fun a _ ↦
          Submodule.subset_span ⟨(eIdx (i, a), eIdx (j, a)), rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => exact Submodule.smul_mem _ c h1
  refine ⟨mu', hsub_le, fun i j a b ↦ ?_⟩
  exact Submodule.subset_span ⟨(eIdx (i, a), eIdx (j, b)), by simp [mu', e', e0, ψ]⟩

private noncomputable def liftLin {M : VonNeumannAlgebra H} (mu : M.MatrixUnits)
    (z0 : Fin mu.d) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Mp : VonNeumannAlgebra K} (ι : Mp →⋆ₙₐ[ℂ] M)
    (c : Fin mu.d → Fin mu.d → M → Mp)
    (hc_add : ∀ i j x y, c i j (x + y) = c i j x + c i j y)
    (hc_smul : ∀ i j (s : ℂ) x, c i j (s • x) = s • c i j x)
    (θφ : Mp →CP Mp) : M →ₗ[ℂ] M where
  toFun x := ∑ i : Fin mu.d, ∑ j : Fin mu.d, mu.e i z0 * ι (θφ (c i j x)) * mu.e z0 j
  map_add' x y := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc_add i j x y, map_add, map_add, mul_add, add_mul]
  map_smul' s x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc_smul i j s x, map_smul, map_smul, mul_smul_comm, smul_mul_assoc]

private noncomputable def liftCP {M : VonNeumannAlgebra H} (mu : M.MatrixUnits) (z0 : Fin mu.d)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Mp : VonNeumannAlgebra K} (ι : Mp →⋆ₙₐ[ℂ] M) (hι_inj : Function.Injective ι)
    (c : Fin mu.d → Fin mu.d → M → Mp)
    (hc_add : ∀ i j x y, c i j (x + y) = c i j x + c i j y)
    (hc_smul : ∀ i j (s : ℂ) x, c i j (s • x) = s • c i j x)
    (hc_lift : ∀ i j x, ι (c i j x) = mu.e z0 i * x * mu.e j z0)
    (θφ : Mp →CP Mp) : M →CP M where
  toLinearMap := liftLin mu z0 ι c hc_add hc_smul θφ
  map_cstarMatrix_nonneg' := fun q X hX ↦ by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
    let idxQD : Fin q × Fin mu.d ≃ Fin (q * mu.d) := finProdFinEquiv
    let W : CStarMatrix (Fin (q * mu.d)) (Fin (q * mu.d)) Mp :=
      CStarMatrix.ofMatrix (Matrix.of fun u v : Fin (q * mu.d) ↦
        let u' := idxQD.symm u
        let v' := idxQD.symm v
        c u'.2 v'.2 (B u'.1 v'.1))
    let Y : CStarMatrix (Fin (q * mu.d)) (Fin (q * mu.d)) Mp := star W * W
    have hY_nn : 0 ≤ Y := star_mul_self_nonneg W
    have hY_entry : ∀ α β : Fin q, ∀ i j : Fin mu.d,
        Y (idxQD (α, i)) (idxQD (β, j)) = c i j (X α β) := fun α β i j ↦ by
      apply hι_inj
      rw [hc_lift]
      have hX_entry : X α β = ∑ γ : Fin q, star (B γ α) * B γ β := by
        have := congrArg (fun Z : CStarMatrix (Fin q) (Fin q) M ↦ Z α β) hB
        simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using this
      have hY_sum : Y (idxQD (α, i)) (idxQD (β, j)) =
          ∑ γ : Fin q, ∑ r : Fin mu.d, star (c r i (B γ α)) * c r j (B γ β) := by
        dsimp only [Y]
        rw [CStarMatrix.mul_apply]
        have heq_f : ∑ v : Fin (q * mu.d),
            (star W) (idxQD (α, i)) v * W v (idxQD (β, j)) =
            ∑ p' : Fin q × Fin mu.d,
              (star W) (idxQD (α, i)) (idxQD p') * W (idxQD p') (idxQD (β, j)) := by
          refine (Fintype.sum_equiv idxQD _ _ fun _ ↦ rfl).symm
        rw [heq_f, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [CStarMatrix.star_apply, W, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          Equiv.symm_apply_apply]
      rw [hY_sum, map_sum]
      simp_rw [map_sum, map_mul, map_star, hc_lift]
      have hc_star : ∀ (r i : Fin mu.d) (y : M),
          star (mu.e z0 r * y * mu.e i z0) = mu.e z0 i * star y * mu.e r z0 := fun r i y ↦ by
        rw [star_mul, star_mul, mu.he_star, mu.he_star, mul_assoc]
      have hterm_inner : ∀ γ : Fin q,
          (∑ r : Fin mu.d,
            star (mu.e z0 r * B γ α * mu.e i z0) * (mu.e z0 r * B γ β * mu.e j z0)) =
          mu.e z0 i * (star (B γ α) * B γ β) * mu.e j z0 := fun γ ↦ by
        have hmid : ∀ r : Fin mu.d,
            star (mu.e z0 r * B γ α * mu.e i z0) * (mu.e z0 r * B γ β * mu.e j z0) =
              mu.e z0 i * star (B γ α) * mu.e r r * B γ β * mu.e j z0 := fun r ↦ by
          rw [hc_star]
          calc (mu.e z0 i * star (B γ α) * mu.e r z0) * (mu.e z0 r * B γ β * mu.e j z0)
              = mu.e z0 i * star (B γ α) * (mu.e r z0 * mu.e z0 r) * B γ β * mu.e j z0 := by
                  simp only [mul_assoc]
            _ = mu.e z0 i * star (B γ α) * mu.e r r * B γ β * mu.e j z0 := by
                  rw [mu.he_mul]; simp
        simp_rw [hmid, ← Finset.sum_mul, ← Finset.mul_sum, mu.he_sum, mul_one, mul_assoc]
      simp_rw [hterm_inner]
      rw [hX_entry, Finset.mul_sum, Finset.sum_mul]
    have hθφY_nn : 0 ≤ Y.map θφ := θφ.map_cstarMatrix_nonneg Y hY_nn
    obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hθφY_nn
    have hΦ_eq : X.map (liftLin mu z0 ι c hc_add hc_smul θφ) =
        ∑ w : Fin (q * mu.d),
          CStarMatrix.ofMatrix (Matrix.of fun α β : Fin q ↦
            star (∑ i : Fin mu.d, ι (U w (idxQD (α, i))) * mu.e z0 i) *
              (∑ j : Fin mu.d, ι (U w (idxQD (β, j))) * mu.e z0 j)) := by
      refine CStarMatrix.ext fun α β ↦ ?_
      rw [CStarMatrix.sum_apply, CStarMatrix.map_apply]
      change (∑ i : Fin mu.d, ∑ j : Fin mu.d,
          mu.e i z0 * ι (θφ (c i j (X α β))) * mu.e z0 j) = _
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      have hU_entry : ∀ i j : Fin mu.d,
          θφ (c i j (X α β)) =
            ∑ w : Fin (q * mu.d),
              star (U w (idxQD (α, i))) * U w (idxQD (β, j)) := fun i j ↦ by
        have h1 := congrArg (fun Z : CStarMatrix (Fin (q * mu.d)) (Fin (q * mu.d)) Mp ↦
          Z (idxQD (α, i)) (idxQD (β, j))) hU
        simpa [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
          hY_entry α β i j] using h1
      have hterm : ∀ i j : Fin mu.d,
          mu.e i z0 * ι (θφ (c i j (X α β))) * mu.e z0 j =
            ∑ w : Fin (q * mu.d),
              star (ι (U w (idxQD (α, i))) * mu.e z0 i) *
                (ι (U w (idxQD (β, j))) * mu.e z0 j) := fun i j ↦ by
        rw [hU_entry i j, map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_mul, map_star, star_mul, mu.he_star]
        simp only [mul_assoc]
      simp_rw [hterm]
      have hswap :
          (∑ i : Fin mu.d, ∑ j : Fin mu.d, ∑ w : Fin (q * mu.d),
            star (ι (U w (idxQD (α, i))) * mu.e z0 i) *
              (ι (U w (idxQD (β, j))) * mu.e z0 j)) =
            ∑ i : Fin mu.d, ∑ w : Fin (q * mu.d), ∑ j : Fin mu.d,
              star (ι (U w (idxQD (α, i))) * mu.e z0 i) *
                (ι (U w (idxQD (β, j))) * mu.e z0 j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [LinearMap.toFun_eq_coe, hΦ_eq]
    exact Finset.sum_nonneg fun w _ ↦
      cstarMatrix_rankOne_nonneg
        (fun α ↦ ∑ i : Fin mu.d, ι (U w (idxQD (α, i))) * mu.e z0 i)

private lemma val_finset_sum {M : VonNeumannAlgebra H} {ι : Type*} (s : Finset ι) (f : ι → M) :
    (∑ i ∈ s, f i : M).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma liftCP_apply {M : VonNeumannAlgebra H} (mu : M.MatrixUnits) (z0 : Fin mu.d)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Mp : VonNeumannAlgebra K} (ι : Mp →⋆ₙₐ[ℂ] M) (hι_inj : Function.Injective ι)
    (c : Fin mu.d → Fin mu.d → M → Mp)
    (hc_add : ∀ i j x y, c i j (x + y) = c i j x + c i j y)
    (hc_smul : ∀ i j (s : ℂ) x, c i j (s • x) = s • c i j x)
    (hc_lift : ∀ i j x, ι (c i j x) = mu.e z0 i * x * mu.e j z0)
    (θφ : Mp →CP Mp) (x : M) :
    liftCP mu z0 ι hι_inj c hc_add hc_smul hc_lift θφ x =
      ∑ i : Fin mu.d, ∑ j : Fin mu.d, mu.e i z0 * ι (θφ (c i j x)) * mu.e z0 j := rfl

private noncomputable def cornerCompress {M : VonNeumannAlgebra H} (mu : M.MatrixUnits)
    (z0 : Fin mu.d) (hp' : IsStarProjection (mu.e z0 z0).val)
    (i j : Fin mu.d) (x : M) :
    cornerVonNeumannAlgebra M (mu.e z0 z0).property hp' :=
  ⟨compressOp (mu.e z0 z0).val (mu.e z0 i * x * mu.e j z0).val,
    compressOp_mem_cornerVonNeumannAlgebra (mu.e z0 z0).property hp'
      (M.mul_mem (M.mul_mem (mu.e z0 i).property x.property) (mu.e j z0).property)⟩

private lemma cornerCompress_lift {M : VonNeumannAlgebra H} (mu : M.MatrixUnits)
    (z0 : Fin mu.d) (hp' : IsStarProjection (mu.e z0 z0).val)
    (i j : Fin mu.d) (x : M) :
    cornerEmbed M (mu.e z0 z0).property hp' (cornerCompress mu z0 hp' i j x) =
      mu.e z0 i * x * mu.e j z0 := Subtype.ext <| by
  change liftCornerOp (mu.e z0 z0).val
      (compressOp (mu.e z0 z0).val (mu.e z0 i * x * mu.e j z0).val) = _
  rw [liftCornerOp_compressOp hp']
  have hl : mu.e z0 z0 * (mu.e z0 i * x * mu.e j z0) = mu.e z0 i * x * mu.e j z0 := by
    simp only [← mul_assoc, mu.he_mul, ↓reduceIte]
  have hr : (mu.e z0 i * x * mu.e j z0) * mu.e z0 z0 = mu.e z0 i * x * mu.e j z0 := by
    simp only [mul_assoc, mu.he_mul, ↓reduceIte]
  exact congrArg Subtype.val (by
    calc mu.e z0 z0 * (mu.e z0 i * x * mu.e j z0) * mu.e z0 z0
        = (mu.e z0 i * x * mu.e j z0) * mu.e z0 z0 := by rw [hl]
      _ = mu.e z0 i * x * mu.e j z0 := hr)

private lemma cornerCompress_add {M : VonNeumannAlgebra H} (mu : M.MatrixUnits)
    (z0 : Fin mu.d) (hp' : IsStarProjection (mu.e z0 z0).val)
    (i j : Fin mu.d) (x y : M) :
    cornerCompress mu z0 hp' i j (x + y) =
      cornerCompress mu z0 hp' i j x + cornerCompress mu z0 hp' i j y :=
  cornerEmbed_injective M (mu.e z0 z0).property hp' <| by
    rw [map_add, cornerCompress_lift, cornerCompress_lift, cornerCompress_lift,
      mul_add, add_mul]

private lemma cornerCompress_smul {M : VonNeumannAlgebra H} (mu : M.MatrixUnits)
    (z0 : Fin mu.d) (hp' : IsStarProjection (mu.e z0 z0).val)
    (i j : Fin mu.d) (s : ℂ) (x : M) :
    cornerCompress mu z0 hp' i j (s • x) =
      s • cornerCompress mu z0 hp' i j x :=
  cornerEmbed_injective M (mu.e z0 z0).property hp' <| by
    rw [map_smul, cornerCompress_lift, cornerCompress_lift,
      mul_smul_comm, smul_mul_assoc]

private lemma cornerCompress_one {M : VonNeumannAlgebra H} (mu : M.MatrixUnits)
    (z0 : Fin mu.d) (hp' : IsStarProjection (mu.e z0 z0).val)
    (i j : Fin mu.d) :
    cornerCompress mu z0 hp' i j 1 = if i = j then 1 else 0 := by
  apply cornerEmbed_injective M (mu.e z0 z0).property hp'
  rw [cornerCompress_lift, mul_one, mu.he_mul]
  split_ifs with hij
  · subst hij
    exact Subtype.ext (by
      change (mu.e z0 z0).val = liftCornerOp (mu.e z0 z0).val 1
      rw [liftCornerOp_one hp'])
  · exact (map_zero (cornerEmbed M (mu.e z0 z0).property hp')).symm

private lemma liftCP_mem_subalg {M : VonNeumannAlgebra H} (mu : M.MatrixUnits) (z0 : Fin mu.d)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Mp : VonNeumannAlgebra K} (ι : Mp →⋆ₙₐ[ℂ] M) {k : ℕ}
    (θ : CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] Mp) (mu' : M.MatrixUnits)
    (hmu'_mem : ∀ i j : Fin mu.d, ∀ a b : Fin k,
      (mu.e i z0 * ι (θ (matUnit' a b)) * mu.e z0 j).val ∈ mu'.subalg)
    (Z : Fin mu.d → Fin mu.d → CStarMatrix (Fin k) (Fin k) ℂ) :
    (∑ i : Fin mu.d, ∑ j : Fin mu.d, mu.e i z0 * ι (θ (Z i j)) * mu.e z0 j).val ∈
      mu'.subalg := by
  have hθ_sum : ∀ W : CStarMatrix (Fin k) (Fin k) ℂ,
      θ W = ∑ a' : Fin k, ∑ b' : Fin k, W a' b' • θ (matUnit' a' b') := fun W ↦ by
    conv_lhs => rw [cstarMatrix_eq_sum_matUnit' W]
    simp only [map_sum, map_smul]
  rw [val_finset_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [val_finset_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hM : mu.e i z0 * ι (θ (Z i j)) * mu.e z0 j =
      ∑ a' : Fin k, ∑ b' : Fin k,
        (Z i j) a' b' • (mu.e i z0 * ι (θ (matUnit' a' b')) * mu.e z0 j) := by
    rw [hθ_sum (Z i j), map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [map_smul, mul_smul_comm, smul_mul_assoc]
  rw [hM, val_finset_sum]
  refine Submodule.sum_mem _ fun a' _ ↦ ?_
  rw [val_finset_sum]
  refine Submodule.sum_mem _ fun b' _ ↦ Submodule.smul_mem _ _ (hmu'_mem i j a' b')

private lemma step_diff_inner {M : VonNeumannAlgebra H} (mu : M.MatrixUnits) (z0 : Fin mu.d)
    (hp' : IsStarProjection (mu.e z0 z0).val)
    (u : ℕ → H) (ξ : Fin mu.d → ℕ → cornerSubspace (mu.e z0 z0).val)
    (hinner_decomp : ∀ (i j : Fin mu.d)
      (y : cornerVonNeumannAlgebra M (mu.e z0 z0).property hp') (r s : ℕ),
      ⟪u r, (mu.e i z0 * cornerEmbed M (mu.e z0 z0).property hp' y * mu.e z0 j).val (u s)⟫_ℂ =
        ⟪ξ i r, y.val (ξ j s)⟫_ℂ)
    (x am : M)
    (y₁ y₂ y₃ : Fin mu.d → Fin mu.d → cornerVonNeumannAlgebra M (mu.e z0 z0).property hp')
    (hx_eq : x = ∑ i : Fin mu.d, ∑ j : Fin mu.d,
      mu.e i z0 * cornerEmbed M (mu.e z0 z0).property hp' (y₁ i j) * mu.e z0 j)
    (ham_eq : am = ∑ i : Fin mu.d, ∑ j : Fin mu.d,
      mu.e i z0 * cornerEmbed M (mu.e z0 z0).property hp' (y₃ i j) * mu.e z0 j)
    (r s : ℕ) :
    ⟪u r, (x.val - am.val) (u s)⟫_ℂ =
      ∑ i : Fin mu.d, ∑ j : Fin mu.d,
        (⟪ξ i r, ((y₁ i j : cornerSubspace (mu.e z0 z0).val →L[ℂ]
              cornerSubspace (mu.e z0 z0).val) -
            (y₂ i j : cornerSubspace (mu.e z0 z0).val →L[ℂ]
              cornerSubspace (mu.e z0 z0).val)) (ξ j s)⟫_ℂ +
          ⟪ξ i r, ((y₂ i j : cornerSubspace (mu.e z0 z0).val →L[ℂ]
              cornerSubspace (mu.e z0 z0).val) -
            (y₃ i j : cornerSubspace (mu.e z0 z0).val →L[ℂ]
              cornerSubspace (mu.e z0 z0).val)) (ξ j s)⟫_ℂ) := by
  have hx_val : x.val = ∑ i : Fin mu.d, ∑ j : Fin mu.d,
      (mu.e i z0 * cornerEmbed M (mu.e z0 z0).property hp' (y₁ i j) * mu.e z0 j).val := by
    rw [hx_eq, val_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ val_finset_sum _ _
  have ham_val : am.val = ∑ i : Fin mu.d, ∑ j : Fin mu.d,
      (mu.e i z0 * cornerEmbed M (mu.e z0 z0).property hp' (y₃ i j) * mu.e z0 j).val := by
    rw [ham_eq, val_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ val_finset_sum _ _
  rw [sub_apply, inner_sub_right, hx_val, ham_val]
  simp_rw [sum_apply, inner_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hinner_decomp i j (y₁ i j) r s, hinner_decomp i j (y₃ i j) r s]
  simp only [sub_apply, inner_sub_right]
  ring

private lemma inner_lpIncl_ampliation_zero {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (T : K →L[ℂ] K) (u v : K) :
    ⟪lpIncl 0 u, lp.ampliation ℕ 2 T (lpIncl 0 v)⟫_ℂ = ⟪u, T v⟫_ℂ := by
  rw [inner_lpIncl_left, lp.ampliation_apply_apply, lpIncl_apply, lp.single_apply,
    Pi.single_eq_same]

private lemma step_matrixUnits [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hM : M.IsInjective) (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    (mu : MatrixUnits M) (a : ℕ → M) (u : ℕ → H) (n : ℕ) :
    ∃ mu' : MatrixUnits M, mu.subalg ≤ mu'.subalg ∧
      ∀ m ≤ n, ∃ x : M, x.val ∈ mu'.subalg ∧ ‖x‖ ≤ ‖a m‖ ∧
        ∀ r ≤ n, ∀ s ≤ n,
          ‖⟪u r, (x.val - (a m).val) (u s)⟫_ℂ‖ < (n + 1 : ℝ)⁻¹ := by
  classical
  let z0 : Fin mu.d := ⟨0, mu.hd⟩
  let p : M := mu.e z0 z0
  have hp : IsStarProjection p :=
    ⟨by change p * p = p; simpa [p] using mu.he_mul z0 z0 z0 z0, mu.he_star z0 z0⟩
  have hp' : IsStarProjection p.val := isStarProjection_coe hp
  have hp0 : p ≠ 0 := fun hpz ↦ by
    have hall : ∀ i : Fin mu.d, mu.e i i = 0 := fun i ↦ by
      calc mu.e i i = mu.e i z0 * p * mu.e z0 i := by
            simp [p, mu.he_mul]
        _ = 0 := by rw [hpz, mul_zero, zero_mul]
    have h10 : (1 : M) = 0 := by rw [← mu.he_sum]; simp [hall]
    exact hPC.one_ne_zero h10
  let Mp := cornerVonNeumannAlgebra M p.property hp'
  let _ : SeparableSpace (cornerSubspace p.val) := separableSpace_cornerSubspace p.val
  have hMp_inj : Mp.IsInjective := hM.cornerVonNeumannAlgebra p.property hp'
  have hMp_pc : StarProjection.IsProjectionCentral Mp :=
    isProjectionCentral_cornerVonNeumannAlgebra hPC hp hp0
  have hMp_nt : NoTracialCorner Mp := noTracialCorner_corner hnt hp
  let ι := cornerEmbed M p.property hp'
  let c := cornerCompress mu z0 hp'
  have hc_lift := cornerCompress_lift mu z0 hp'
  have hc_one := cornerCompress_one mu z0 hp'
  let ξ (i : Fin mu.d) (r : ℕ) : cornerSubspace p.val :=
    ⟨(mu.e z0 i).val (u r), by
      rw [mem_cornerSubspace_iff]
      change (p * mu.e z0 i).val (u r) = (mu.e z0 i).val (u r)
      have hmul : p * mu.e z0 i = mu.e z0 i := by simp [p, mu.he_mul]
      rw [hmul]⟩
  have hinner_decomp (i j : Fin mu.d) (y : Mp) (r s : ℕ) :
      ⟪u r, (mu.e i z0 * ι y * mu.e z0 j).val (u s)⟫_ℂ = ⟪ξ i r, y.val (ξ j s)⟫_ℂ := by
    have h1 : ((mu.e i z0 * ι y * mu.e z0 j).val (u s)) =
        (mu.e i z0).val ((ι y).val ((ξ j s).val)) := rfl
    rw [h1]
    have hadj : ContinuousLinearMap.adjoint (mu.e i z0).val = (mu.e z0 i).val := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact congrArg Subtype.val (mu.he_star i z0)
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
    have h2 : (ι y).val (ξ j s).val = (y.val (ξ j s)).val := by
      change liftCornerOp p.val y.val (ξ j s).val = _
      rw [liftCornerOp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [h2]; rfl
  let F_mp : Finset Mp :=
    ((Finset.range (n + 1)).product (Finset.univ.product Finset.univ)).image
      fun t ↦ c t.2.1 t.2.2 (a t.1)
  let G_mp : Finset (Hlp (cornerSubspace p.val) × Hlp (cornerSubspace p.val)) :=
    (((Finset.range (n + 1)).product (Finset.range (n + 1))).product
      (Finset.univ.product Finset.univ)).image
      fun t ↦ (lpIncl 0 (ξ t.2.2 t.1.2), lpIncl 0 (ξ t.2.1 t.1.1))
  let ε₀ : ℝ := (n + 1 : ℝ)⁻¹ / (2 * ((mu.d : ℝ) ^ 2))
  have hd_pos_real : (0 : ℝ) < mu.d := Nat.cast_pos.mpr mu.hd
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨k, φ, ψ, hφc, hψc, hφ1, hψ1, hcp⟩ :=
    (isInjective_iff_hasUltraweakCPAP Mp).mp hMp_inj F_mp G_mp hε₀_pos
  let V_mp : Finset (cornerSubspace p.val × cornerSubspace p.val) :=
    (((Finset.range (n + 1)).product (Finset.range (n + 1))).product
      (Finset.univ.product Finset.univ)).image
      fun t ↦ (ξ t.2.1 t.1.1, ξ t.2.2 t.1.2)
  obtain ⟨θ, hθ_approx⟩ :=
    exists_starAlgHom_approx_ucp hMp_pc hMp_nt ψ hψ1 (F_mp.image φ) V_mp hε₀_pos
  have hk_pos : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0
    have hsub : (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 :=
      CStarMatrix.ext fun a _ ↦ Fin.elim0 a
    have h10 : (1 : Mp) = 0 := by rw [← map_one θ, hsub, map_zero]
    exact hMp_pc.one_ne_zero h10
  obtain ⟨mu', hsub_le, hmu'_mem⟩ :=
    liftMatrixUnits mu z0 ι (Subtype.ext (liftCornerOp_one hp')) hk_pos θ
  let θφ : Mp →CP Mp :=
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom θ.toNonUnitalStarAlgHom) φ
  let Φ : M →CP M :=
    liftCP mu z0 ι (cornerEmbed_injective M p.property hp') c
      (cornerCompress_add mu z0 hp') (cornerCompress_smul mu z0 hp') hc_lift θφ
  have hΦ_one : Φ 1 = 1 := by
    rw [liftCP_apply]
    have hθφ1 : θφ 1 = 1 := by
      change θ (φ 1) = 1; rw [hφ1, map_one θ]
    have hterm : ∀ i j : Fin mu.d,
        mu.e i z0 * ι (θφ (c i j 1)) * mu.e z0 j =
          if i = j then mu.e i i else 0 := fun i j ↦ by
      dsimp only [c]
      rw [hc_one i j]
      split_ifs with hij
      · subst hij
        rw [hθφ1, show ι 1 = p from Subtype.ext (liftCornerOp_one hp')]
        simp [p, mu.he_mul]
      · simp
    simp_rw [hterm]
    simp [mu.he_sum]
  have hΦc : Φ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hΦ_one]
    change ‖(1 : H →L[ℂ] H)‖ ≤ 1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  refine ⟨mu', hsub_le, fun m hm ↦ ?_⟩
  let x : M := Φ (a m)
  have hx_eq : x =
      ∑ i : Fin mu.d, ∑ j : Fin mu.d, mu.e i z0 * ι (θ (φ (c i j (a m)))) * mu.e z0 j :=
    liftCP_apply mu z0 ι (cornerEmbed_injective M p.property hp') c
      (cornerCompress_add mu z0 hp') (cornerCompress_smul mu z0 hp') hc_lift θφ (a m)
  have hx_mem : x.val ∈ mu'.subalg := by
    rw [hx_eq]
    exact liftCP_mem_subalg mu z0 ι θ mu' hmu'_mem (fun i j ↦ φ (c i j (a m)))
  have hx_norm : ‖x‖ ≤ ‖a m‖ := hΦc (a m)
  refine ⟨x, hx_mem, hx_norm, fun r hr s hs ↦ ?_⟩
  have ham_eq : a m =
      ∑ i : Fin mu.d, ∑ j : Fin mu.d, mu.e i z0 * ι (c i j (a m)) * mu.e z0 j := by
    have h1 : a m = ∑ i : Fin mu.d, ∑ j : Fin mu.d, mu.e i i * a m * mu.e j j := by
      simp_rw [← Finset.mul_sum, mu.he_sum, mul_one, ← Finset.sum_mul, mu.he_sum, one_mul]
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc_lift]
    calc mu.e i i * a m * mu.e j j
        = (mu.e i z0 * mu.e z0 i) * a m * (mu.e j z0 * mu.e z0 j) := by simp [mu.he_mul]
      _ = mu.e i z0 * (mu.e z0 i * a m * mu.e j z0) * mu.e z0 j := by simp only [mul_assoc]
  rw [step_diff_inner mu z0 hp' u ξ hinner_decomp x (a m)
    (fun i j ↦ θ (φ (c i j (a m))))
    (fun i j ↦ ψ (φ (c i j (a m))))
    (fun i j ↦ c i j (a m))
    hx_eq ham_eq r s]
  have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  have hr_mem : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
  have hs_mem : s ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
  have hterm_lt : ∀ i j : Fin mu.d,
      ‖⟪ξ i r, ((θ (φ (c i j (a m))) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val) -
          (ψ (φ (c i j (a m))) :
            cornerSubspace p.val →L[ℂ] cornerSubspace p.val)) (ξ j s)⟫_ℂ +
        ⟪ξ i r, ((ψ (φ (c i j (a m))) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val) -
          (c i j (a m) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val)) (ξ j s)⟫_ℂ‖ <
        2 * ε₀ := fun i j ↦ by
    have hc_mem : c i j (a m) ∈ F_mp := Finset.mem_image.mpr
      ⟨(m, i, j), Finset.mem_product.mpr ⟨hm_mem, Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, rfl⟩
    have hV_mem : (ξ i r, ξ j s) ∈ V_mp := Finset.mem_image.mpr
      ⟨((r, s), (i, j)), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hr_mem, hs_mem⟩,
         Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, rfl⟩
    have hG_mem : (lpIncl 0 (ξ j s), lpIncl 0 (ξ i r)) ∈ G_mp := Finset.mem_image.mpr
      ⟨((r, s), (i, j)), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hr_mem, hs_mem⟩,
         Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, rfl⟩
    have h1 := hθ_approx (φ (c i j (a m))) (Finset.mem_image.mpr ⟨_, hc_mem, rfl⟩)
      (ξ i r, ξ j s) hV_mem
    have h2_raw := hcp (c i j (a m)) hc_mem (lpIncl 0 (ξ j s), lpIncl 0 (ξ i r)) hG_mem
    have heq := inner_lpIncl_ampliation_zero
      ((ψ (φ (c i j (a m))) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val) -
        (c i j (a m) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val))
      (ξ i r) (ξ j s)
    have h2 :
        ‖⟪ξ i r, ((ψ (φ (c i j (a m))) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val) -
          (c i j (a m) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val)) (ξ j s)⟫_ℂ‖ <
          ε₀ := by
      rw [← heq]; exact h2_raw
    exact (norm_add_le _ _).trans_lt (by linarith)
  calc ‖∑ i : Fin mu.d, ∑ j : Fin mu.d,
          (⟪ξ i r, ((θ (φ (c i j (a m))) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val) -
              (ψ (φ (c i j (a m))) :
                cornerSubspace p.val →L[ℂ] cornerSubspace p.val)) (ξ j s)⟫_ℂ +
            ⟪ξ i r, ((ψ (φ (c i j (a m))) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val) -
              (c i j (a m) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val)) (ξ j s)⟫_ℂ)‖
      ≤ ∑ i : Fin mu.d, ∑ j : Fin mu.d,
          ‖⟪ξ i r, ((θ (φ (c i j (a m))) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val) -
              (ψ (φ (c i j (a m))) :
                cornerSubspace p.val →L[ℂ] cornerSubspace p.val)) (ξ j s)⟫_ℂ +
            ⟪ξ i r, ((ψ (φ (c i j (a m))) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val) -
              (c i j (a m) : cornerSubspace p.val →L[ℂ] cornerSubspace p.val)) (ξ j s)⟫_ℂ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ < ∑ _i : Fin mu.d, ∑ _j : Fin mu.d, (2 * ε₀) := by
        have hne_d : (Finset.univ : Finset (Fin mu.d)).Nonempty := ⟨z0, Finset.mem_univ _⟩
        exact Finset.sum_lt_sum_of_nonempty hne_d fun i _ ↦
          Finset.sum_lt_sum_of_nonempty hne_d fun j _ ↦ hterm_lt i j
    _ = ((mu.d : ℝ) ^ 2) * (2 * ε₀) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ = (n + 1 : ℝ)⁻¹ := by dsimp [ε₀]; field_simp

/-- Every injective projection-central concrete von Neumann algebra with `NoTracialCorner`
on a separable complex Hilbert space is AFD. -/
theorem isAFD_of_isInjective_isProjectionCentral_noTracialCorner [SeparableSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M) : M.IsAFD := by
  classical
  let _ : Nonempty H := ⟨0⟩
  let sk := mkCountableSkeleton M
  let a : ℕ → M := fun m ↦ ⟨sk.a₀ m, sk.ha₀_mem m⟩
  let u : ℕ → H := TopologicalSpace.denseSeq H
  have hstep : ∀ (n : ℕ) (mu : MatrixUnits M),
      ∃ mu' : MatrixUnits M, mu.subalg ≤ mu'.subalg ∧
        ∀ m ≤ n, ∃ x : M, x.val ∈ mu'.subalg ∧ ‖x‖ ≤ ‖a m‖ ∧
          ∀ r ≤ n, ∀ s ≤ n,
            ‖⟪u r, (x.val - (a m).val) (u s)⟫_ℂ‖ < (n + 1 : ℝ)⁻¹ :=
    fun n mu ↦ step_matrixUnits hM hPC hnt mu a u n
  let seq : ℕ → MatrixUnits M :=
    Nat.rec (initMatrixUnits M) fun n mu ↦ (hstep n mu).choose
  have hseq_step : ∀ n : ℕ, (seq n).subalg ≤ (seq (n + 1)).subalg :=
    fun n ↦ (hstep n (seq n)).choose_spec.1
  have hseq_mono : Monotone fun n ↦ (seq n).subalg :=
    monotone_nat_of_le_succ hseq_step
  have hseq_fin : ∀ n : ℕ, FiniteDimensional ℂ ((seq n).subalg) :=
    fun n ↦ (seq n).finiteDimensional_subalg
  refine ⟨fun n ↦ (seq n).subalg, hseq_mono, hseq_fin, SetLike.coe_injective ?_⟩
  let F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H) := fun n ↦ (seq n).subalg
  change (adjoin (⋃ n, (F n : Set (H →L[ℂ] H))) : Set (H →L[ℂ] H)) =
    (M : Set (H →L[ℂ] H))
  rw [coe_adjoin_iUnion_starSubalgebra]
  apply le_antisymm
  · have hsub : (⋃ n, (F n : Set (H →L[ℂ] H))) ⊆ (M : Set (H →L[ℂ] H)) :=
      Set.iUnion_subset fun n ↦ (seq n).subalg_le_M
    calc (⋃ n, (F n : Set (H →L[ℂ] H))).centralizer.centralizer
        ⊆ (M : Set (H →L[ℂ] H)).centralizer.centralizer :=
          Set.centralizer_subset (Set.centralizer_subset hsub)
      _ = (M : Set (H →L[ℂ] H)) := M.centralizer_centralizer
  · intro y hy T hT
    have hcomm_a : ∀ m : ℕ, T * (a m).val = (a m).val * T := fun m ↦ by
      have happ : ∀ n ≥ m, ∃ x : M, x.val ∈ (seq (n + 1)).subalg ∧ ‖x‖ ≤ ‖a m‖ ∧
          ∀ r ≤ n, ∀ s ≤ n,
            ‖⟪u r, (x.val - (a m).val) (u s)⟫_ℂ‖ < (n + 1 : ℝ)⁻¹ :=
        fun n hn ↦ (hstep n (seq n)).choose_spec.2 m hn
      choose xn hxn_mem hxn_norm hxn_inner using happ
      have hcomm_xn : ∀ n (hn : m ≤ n), T * (xn n hn).val = (xn n hn).val * T := fun n hn ↦
        (hT (xn n hn).val (Set.mem_iUnion.mpr ⟨n + 1, hxn_mem n hn⟩)).symm
      have hinner_lim : ∀ v w : H,
          Tendsto (fun n : ℕ ↦ ⟪v, ((xn (m + n) (by omega)).val - (a m).val) w⟫_ℂ)
            atTop (𝓝 0) := fun v w ↦ by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let M_bd : ℝ := ‖a m‖ + 1
        have hM_pos : 0 < M_bd := by positivity
        let δ : ℝ := min 1 (ε / (6 * M_bd * (‖v‖ + ‖w‖ + 2)))
        have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
        have hdense := TopologicalSpace.denseRange_denseSeq H
        obtain ⟨_, ⟨r, rfl⟩, hr⟩ := Metric.mem_closure_iff.mp
          (hdense.closure_range ▸ Set.mem_univ v) δ hδ_pos
        obtain ⟨_, ⟨s, rfl⟩, hs⟩ := Metric.mem_closure_iff.mp
          (hdense.closure_range ▸ Set.mem_univ w) δ hδ_pos
        obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
        refine ⟨max r s + K0 + 1, fun n hn ↦ ?_⟩
        let N := m + n
        have hmN : m ≤ N := by omega
        have hrN : r ≤ N := by omega
        have hsN : s ≤ N := by omega
        let X : H →L[ℂ] H := (xn N hmN).val
        have hXa : ‖X - (a m).val‖ ≤ 2 * M_bd := by
          have h1 : ‖X‖ ≤ M_bd := (hxn_norm N hmN).trans (by dsimp [M_bd]; linarith)
          have h2 : ‖(a m).val‖ ≤ M_bd := by dsimp [M_bd]; linarith
          exact (norm_sub_le _ _).trans (by linarith)
        have hd_r : ‖v - u r‖ < δ := by simpa [dist_eq_norm, u] using hr
        have hd_s : ‖w - u s‖ < δ := by simpa [dist_eq_norm, u] using hs
        have hur_bd : ‖u r‖ ≤ ‖v‖ + 1 := by
          have htri : ‖u r‖ ≤ ‖v - u r‖ + ‖v‖ := by
            calc ‖u r‖ = ‖v - (v - u r)‖ := by rw [sub_sub_cancel]
              _ ≤ ‖v - u r‖ + ‖v‖ := by rw [add_comm]; exact norm_sub_le v (v - u r)
          linarith [hd_r.le, min_le_left 1 (ε / (6 * M_bd * (‖v‖ + ‖w‖ + 2)))]
        have ht1 : ‖⟪v - u r, (X - (a m).val) w⟫_ℂ‖ ≤ δ * (2 * M_bd * ‖w‖) := by
          have h := norm_inner_le_norm (𝕜 := ℂ) (v - u r) ((X - (a m).val) w)
          have hXw : ‖(X - (a m).val) w‖ ≤ 2 * M_bd * ‖w‖ :=
            ((X - (a m).val).le_opNorm w).trans (mul_le_mul_of_nonneg_right hXa (norm_nonneg w))
          exact h.trans (mul_le_mul hd_r.le hXw (norm_nonneg _) hδ_pos.le)
        have ht2 :
            ‖⟪u r, (X - (a m).val) (w - u s)⟫_ℂ‖ ≤ (‖v‖ + 1) * (2 * M_bd * δ) := by
          have h := norm_inner_le_norm (𝕜 := ℂ) (u r) ((X - (a m).val) (w - u s))
          have hXs : ‖(X - (a m).val) (w - u s)‖ ≤ 2 * M_bd * δ :=
            ((X - (a m).val).le_opNorm _).trans
              (mul_le_mul hXa hd_s.le (norm_nonneg _) (by positivity))
          exact h.trans (mul_le_mul hur_bd hXs (norm_nonneg _) (by positivity))
        have ht3 : ‖⟪u r, (X - (a m).val) (u s)⟫_ℂ‖ < ε / 3 := by
          have hraw := hxn_inner N hmN r hrN s hsN
          have hinv : (N + 1 : ℝ)⁻¹ < ε / 3 := by
            have hle : (K0 + 1 : ℝ) ≤ (N + 1 : ℝ) := by
              exact_mod_cast (by omega : K0 + 1 ≤ N + 1)
            exact (inv_anti₀ (by positivity) hle).trans_lt (by simpa [one_div] using hK0)
          exact hraw.trans hinv
        have hsplit : ⟪v, (X - (a m).val) w⟫_ℂ =
            ⟪v - u r, (X - (a m).val) w⟫_ℂ + ⟪u r, (X - (a m).val) (w - u s)⟫_ℂ +
              ⟪u r, (X - (a m).val) (u s)⟫_ℂ := by
          simp only [inner_sub_left, map_sub, inner_sub_right]; ring
        have hδ_le : δ ≤ ε / (6 * M_bd * (‖v‖ + ‖w‖ + 2)) := min_le_right _ _
        have h1_lt : δ * (2 * M_bd * ‖w‖) ≤ ε / 3 := by
          have hvw : 2 * M_bd * ‖w‖ ≤ 2 * M_bd * (‖v‖ + ‖w‖ + 2) := by
            gcongr; linarith [norm_nonneg v]
          calc δ * (2 * M_bd * ‖w‖)
              ≤ (ε / (6 * M_bd * (‖v‖ + ‖w‖ + 2))) *
                  (2 * M_bd * (‖v‖ + ‖w‖ + 2)) :=
                mul_le_mul hδ_le hvw (by positivity) (by positivity)
            _ = ε / 3 := by field_simp; norm_num
        have h2_lt : (‖v‖ + 1) * (2 * M_bd * δ) ≤ ε / 3 := by
          have hvw : (‖v‖ + 1) * (2 * M_bd) ≤ 2 * M_bd * (‖v‖ + ‖w‖ + 2) := by
            nlinarith [norm_nonneg w]
          calc (‖v‖ + 1) * (2 * M_bd * δ)
              = ((‖v‖ + 1) * (2 * M_bd)) * δ := by ring
            _ ≤ (2 * M_bd * (‖v‖ + ‖w‖ + 2)) *
                  (ε / (6 * M_bd * (‖v‖ + ‖w‖ + 2))) :=
                mul_le_mul hvw hδ_le hδ_pos.le (by positivity)
            _ = ε / 3 := by field_simp; norm_num
        rw [dist_zero_right]
        change ‖⟪v, (X - (a m).val) w⟫_ℂ‖ < ε
        rw [hsplit]
        calc ‖⟪v - u r, (X - (a m).val) w⟫_ℂ + ⟪u r, (X - (a m).val) (w - u s)⟫_ℂ +
                ⟪u r, (X - (a m).val) (u s)⟫_ℂ‖
            ≤ ‖⟪v - u r, (X - (a m).val) w⟫_ℂ‖ +
                ‖⟪u r, (X - (a m).val) (w - u s)⟫_ℂ‖ +
                ‖⟪u r, (X - (a m).val) (u s)⟫_ℂ‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ < ε / 3 + ε / 3 + ε / 3 := by linarith
          _ = ε := by ring
      refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
      have ht_L : Tendsto (fun n : ℕ ↦ ⟪v, (T * (xn (m + n) (by omega)).val) w⟫_ℂ)
          atTop (𝓝 ⟪v, (T * (a m).val) w⟫_ℂ) := by
        have h0 := hinner_lim (ContinuousLinearMap.adjoint T v) w
        have h1 : Tendsto (fun n : ℕ ↦
            ⟪ContinuousLinearMap.adjoint T v,
              ((xn (m + n) (by omega)).val - (a m).val) w⟫_ℂ + ⟪v, (T * (a m).val) w⟫_ℂ)
            atTop (𝓝 (0 + ⟪v, (T * (a m).val) w⟫_ℂ)) := h0.add tendsto_const_nhds
        rw [zero_add] at h1
        refine h1.congr fun n ↦ ?_
        simp only [sub_apply, inner_sub_right, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left]
        ring
      have ht_R : Tendsto (fun n : ℕ ↦ ⟪v, ((xn (m + n) (by omega)).val * T) w⟫_ℂ)
          atTop (𝓝 ⟪v, ((a m).val * T) w⟫_ℂ) := by
        have h0 := hinner_lim v (T w)
        have h1 : Tendsto (fun n : ℕ ↦
            ⟪v, ((xn (m + n) (by omega)).val - (a m).val) (T w)⟫_ℂ + ⟪v, ((a m).val * T) w⟫_ℂ)
            atTop (𝓝 (0 + ⟪v, ((a m).val * T) w⟫_ℂ)) := h0.add tendsto_const_nhds
        rw [zero_add] at h1
        refine h1.congr fun n ↦ ?_
        simp only [sub_apply, inner_sub_right, mul_apply_eq_comp]
        ring
      have ht_eq : (fun n : ℕ ↦ ⟪v, (T * (xn (m + n) (by omega)).val) w⟫_ℂ) =
          (fun n : ℕ ↦ ⟪v, ((xn (m + n) (by omega)).val * T) w⟫_ℂ) := by
        funext n; rw [hcomm_xn (m + n) (by omega)]
      rw [ht_eq] at ht_L
      exact tendsto_nhds_unique ht_L ht_R
    have hcomm_ball :
        ∀ z : H →L[ℂ] H, z ∈ M → ‖z‖ ≤ 1 → T * z = z * T := fun z hz hz1 ↦ by
      obtain ⟨idx, -, hlim⟩ := sk.ha₀_dense z hz hz1
      refine ContinuousLinearMap.ext fun w ↦ ?_
      have hL : Tendsto (fun k ↦ T (sk.a₀ (idx k) w)) atTop (𝓝 (T (z w))) :=
        (T.continuous.tendsto (z w)).comp (hlim w)
      have hR : Tendsto (fun k ↦ sk.a₀ (idx k) (T w)) atTop (𝓝 (z (T w))) := hlim (T w)
      have heq : (fun k ↦ T (sk.a₀ (idx k) w)) = (fun k ↦ sk.a₀ (idx k) (T w)) := by
        funext k
        exact congrArg (fun S : H →L[ℂ] H ↦ S w) (hcomm_a (idx k))
      rw [heq] at hL
      exact tendsto_nhds_unique hL hR
    let c : ℝ := ‖y‖ + 1
    have hc_pos : 0 < c := by positivity
    let y0 : H →L[ℂ] H := (c⁻¹ : ℂ) • y
    have hy0_mem : y0 ∈ M := M.smul_mem hy _
    have hy0_norm : ‖y0‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        inv_mul_le_iff₀ hc_pos, mul_one]
      dsimp [c]; linarith
    have hcomm_y0 : T * y0 = y0 * T := hcomm_ball y0 hy0_mem hy0_norm
    have hy_eq : y = (c : ℂ) • y0 := by
      dsimp [y0]
      rw [← Complex.coe_smul, ← Complex.ofReal_inv, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
    rw [hy_eq, mul_smul_comm, smul_mul_assoc, hcomm_y0]

private lemma isProjectionCentral_of_isFactor_aux [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) : StarProjection.IsProjectionCentral M
      := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  rw [StarProjection.isProjectionCentral_iff]
  refine ⟨fun h10 ↦ hv ?_, fun z hz ↦ ?_⟩
  · have hval : (1 : H →L[ℂ] H) = 0 := congrArg Subtype.val h10
    simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) hval
  · have hz_center : z.val ∈ M.center :=
      mem_center_iff.mpr ⟨z.property, mem_commutant_iff.mpr fun x hx ↦
        congrArg Subtype.val (hz.mul_comm ⟨x, hx⟩)⟩
    rw [isFactor_iff.mp hM, mem_bot] at hz_center
    obtain ⟨c, hc⟩ := hz_center
    have hidem : (c * c) • v = c • v := by
      have hsq : z.val * z.val = z.val := congrArg Subtype.val hz.isStarProjection.isIdempotentElem
      rw [← hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul,
        smul_smul] at hsq
      simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) hsq
    have hc_mul : c * c = c := smul_left_injective ℂ hv hidem
    have hfact : c * (c - 1) = 0 := by linear_combination hc_mul
    rcases mul_eq_zero.mp hfact with rfl | hc1
    · left; exact Subtype.ext (by rw [← hc, map_zero]; rfl)
    · have hc_eq : c = 1 := sub_eq_zero.mp hc1
      subst hc_eq
      right; exact Subtype.ext (by rw [← hc, map_one]; rfl)

/-- Every injective factor with `NoTracialCorner` on a separable complex Hilbert space is AFD. -/
theorem isAFD_of_isInjective_isFactor_noTracialCorner [SeparableSpace H]
    {M :
      VonNeumannAlgebra
      H} (hM : M.IsInjective) (hfac : M.IsFactor)
    (hnt : NoTracialCorner M) : M.IsAFD := by
  by_cases hH : Subsingleton H
  · exact IsAFD.of_subsingleton M
  · rw [not_subsingleton_iff_nontrivial] at hH
    exact isAFD_of_isInjective_isProjectionCentral_noTracialCorner hM
      (isProjectionCentral_of_isFactor_aux hfac) hnt

end TypeIIIAFD

end VonNeumannAlgebra

