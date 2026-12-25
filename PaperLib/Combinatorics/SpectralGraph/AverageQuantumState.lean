/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.AverageMixing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Cartesian-Product Quantum Walks and Average Quantum States

This module develops Cartesian-product factorization for continuous-time quantum walks and
instantaneous mixing matrices on finite simple graphs `G □ H` (Christandl et al.), together with
the canonical carrier `SimpleGraph.avgQuantumState` and its ancillary tensor extension
`SimpleGraph.kroneckerAvgQuantumState` for average quantum states under Borel measures on `ℝ`.

## Main declarations

- **Cartesian products (`G □ H`)**: `SimpleGraph.quantumWalk_boxProd`,
  `SimpleGraph.quantumWalk_boxProd_apply`, `SimpleGraph.mixingMatrix_boxProd`,
  `SimpleGraph.mixingMatrix_boxProd_apply`, `SimpleGraph.trace_mixingMatrix_boxProd`.
- **Average quantum states**: `SimpleGraph.avgQuantumState`, `SimpleGraph.avgQuantumState_def`,
  `SimpleGraph.avgQuantumState_add`, `SimpleGraph.avgQuantumState_smul`,
  `SimpleGraph.avgQuantumState_apply_eq_integral`, `SimpleGraph.avgQuantumState_dirac`,
  `SimpleGraph.kroneckerAvgQuantumState`, `SimpleGraph.kroneckerAvgQuantumState_def`,
  `SimpleGraph.kroneckerAvgQuantumState_kronecker`,
  `SimpleGraph.kroneckerAvgQuantumState_apply_eq_integral`.

## References

* Pedro Baptista, Gabriel Coutinho, Vitor Marques, *Unexpected Averages of Mixing Matrices*,
  arXiv:2308.16378 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Matrix
open MeasureTheory

namespace SimpleGraph

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α E μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Cartesian Box Products of Quantum Walks and Mixing Matrices -/

section BoxProductMixing

private lemma sum_kronecker_left {R l m n p ι : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset ι) (A : ι → Matrix l m R) (B : Matrix n p R) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha, Matrix.add_kronecker, ih]

private lemma sum_kronecker_right {R l m n p ι : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset ι) (A : Matrix l m R) (B : ι → Matrix n p R) :
    A ⊗ₖ (∑ j ∈ s, B j) = ∑ j ∈ s, A ⊗ₖ B j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => simp_rw [Finset.sum_insert hb, Matrix.kronecker_add, ih]

private lemma kroneckerSum_eq_add {R V W : Type*} [CommRing R] [DecidableEq V] [DecidableEq W]
    (A : Matrix V V R) (B : Matrix W W R) :
    Matrix.kroneckerSum A B = A ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerSum_apply, Matrix.one_apply]

private lemma exp_sum_orthogonal_idempotents
    {I ι : Type*} [Fintype I] [DecidableEq I] [DecidableEq ι]
    (S : Finset ι) (P : ι → Matrix I I ℂ) (c : ι → ℂ)
    (hsum : ∑ s ∈ S, P s = 1)
    (hmul : ∀ s₁ ∈ S, ∀ s₂ ∈ S, P s₁ * P s₂ = if s₁ = s₂ then P s₁ else 0) :
    NormedSpace.exp (∑ s ∈ S, c s • P s) = ∑ s ∈ S, Complex.exp (c s) • P s := by
  have hpow : ∀ k : ℕ, (∑ s ∈ S, c s • P s) ^ k = ∑ s ∈ S, c s ^ k • P s := by
    intro k
    induction k with
    | zero => simpa using hsum.symm
    | succ k ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
      rw [Finset.mul_sum]
      calc ∑ s₂ ∈ S, (c s₁ ^ k • P s₁) * (c s₂ • P s₂)
          = ∑ s₂ ∈ S, if s₁ = s₂ then c s₁ ^ (k + 1) • P s₁ else 0 := by
              refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
              rw [smul_mul_smul_comm, hmul s₁ hs₁ s₂ hs₂]
              split_ifs with h
              · subst h; rw [pow_succ]
              · rw [smul_zero]
        _ = c s₁ ^ (k + 1) • P s₁ := by simp [Finset.sum_ite_eq, hs₁]
  rw [NormedSpace.exp_eq_tsum_rat]
  have hterm : ∀ k : ℕ, (k.factorial : ℚ)⁻¹ • (∑ s ∈ S, c s • P s) ^ k =
      ∑ s ∈ S, ((k.factorial : ℚ)⁻¹ • c s ^ k) • P s := fun k ↦ by
    rw [hpow k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_assoc]
  simp_rw [hterm]
  refine (hasSum_sum fun s _ ↦ ?_).tsum_eq
  have hexp : HasSum
      (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • c s ^ k) (Complex.exp (c s)) := by
    simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (c s)
  exact hexp.smul_const (P s)

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private lemma sum_spectralProj_map_ofReal {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] :
    ∑ θ ∈ G.spectrumMultiset.toFinset, (G.spectralProj θ).map Complex.ofRealHom = 1 := by
  have h1 := G.sum_spectralProj_eq_one
  rw [← G.spectrumMultiset_def] at h1
  ext u v
  have huv := congrArg (fun M : Matrix U U ℝ ↦ M u v) h1
  rw [Matrix.sum_apply, Matrix.one_apply] at huv
  simp only [Matrix.sum_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    ← Complex.ofReal_sum, huv, Matrix.one_apply]
  split_ifs <;> simp

/-- The continuous-time quantum walk on the Cartesian box product `G □ H` factors as the
Kronecker tensor product `G.quantumWalk t ⊗ₖ H.quantumWalk t`. -/
theorem quantumWalk_boxProd (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t : ℝ) :
    (G □ H).quantumWalk t = G.quantumWalk t ⊗ₖ H.quantumWalk t := by
  classical
  let E : ℝ → Matrix V V ℂ := fun θ ↦ (G.spectralProj θ).map Complex.ofRealHom
  let F : ℝ → Matrix W W ℂ := fun η ↦ (H.spectralProj η).map Complex.ofRealHom
  let P : ℝ × ℝ → Matrix (V × W) (V × W) ℂ := fun p ↦ E p.1 ⊗ₖ F p.2
  let S : Finset (ℝ × ℝ) := G.spectrumMultiset.toFinset ×ˢ H.spectrumMultiset.toFinset
  have hsumE : ∑ θ ∈ G.spectrumMultiset.toFinset, E θ = 1 := G.sum_spectralProj_map_ofReal
  have hsumF : ∑ η ∈ H.spectrumMultiset.toFinset, F η = 1 := H.sum_spectralProj_map_ofReal
  have hsumP : ∑ p ∈ S, P p = 1 := by
    rw [Finset.sum_product]
    dsimp [P]
    simp_rw [← sum_kronecker_right, ← sum_kronecker_left, hsumE, hsumF,
      Matrix.one_kronecker_one]
  have hmulE (θ₁ θ₂ : ℝ) : E θ₁ * E θ₂ = if θ₁ = θ₂ then E θ₁ else 0 := by
    rw [← Matrix.map_mul, G.spectralProj_mul_spectralProj]
    split_ifs <;> simp [E]
  have hmulF (η₁ η₂ : ℝ) : F η₁ * F η₂ = if η₁ = η₂ then F η₁ else 0 := by
    rw [← Matrix.map_mul, H.spectralProj_mul_spectralProj]
    split_ifs <;> simp [F]
  have hmulP : ∀ p₁ ∈ S, ∀ p₂ ∈ S, P p₁ * P p₂ = if p₁ = p₂ then P p₁ else 0 := by
    intro p₁ _ p₂ _
    dsimp [P]
    rw [← Matrix.mul_kronecker_mul, hmulE p₁.1 p₂.1, hmulF p₁.2 p₂.2]
    rcases eq_or_ne p₁.1 p₂.1 with h1 | h1 <;> rcases eq_or_ne p₁.2 p₂.2 with h2 | h2
    · have hp : p₁ = p₂ := Prod.ext h1 h2
      simp [hp]
    · have hp : p₁ ≠ p₂ := fun h ↦ h2 (congrArg Prod.snd h)
      simp [h2, hp]
    · have hp : p₁ ≠ p₂ := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, hp]
    · have hp : p₁ ≠ p₂ := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, hp]
  have hadjG : G.adjMatrix ℂ = ∑ θ ∈ G.spectrumMultiset.toFinset, (θ : ℂ) • E θ := by
    have hA := congrArg (fun M : Matrix V V ℝ ↦ M.map Complex.ofRealHom)
      G.sum_smul_spectralProj_eq_adjMatrix
    rw [← G.spectrumMultiset_def] at hA
    ext u v
    simpa [E, Complex.ofRealHom_eq_coe, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      adjMatrix_apply] using congrArg (fun M : Matrix V V ℂ ↦ M u v) hA.symm
  have hadjH : H.adjMatrix ℂ = ∑ η ∈ H.spectrumMultiset.toFinset, (η : ℂ) • F η := by
    have hB := congrArg (fun M : Matrix W W ℝ ↦ M.map Complex.ofRealHom)
      H.sum_smul_spectralProj_eq_adjMatrix
    rw [← H.spectrumMultiset_def] at hB
    ext u v
    simpa [F, Complex.ofRealHom_eq_coe, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      adjMatrix_apply] using congrArg (fun M : Matrix W W ℂ ↦ M u v) hB.symm
  let c : ℝ × ℝ → ℂ := fun p ↦ Complex.I * (t : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ))
  have hadjGH : (Complex.I * (t : ℂ)) • (G □ H).adjMatrix ℂ = ∑ p ∈ S, c p • P p := by
    rw [adjMatrix_boxProd, hadjG, hadjH, ← hsumE, ← hsumF]
    simp_rw [sum_kronecker_left, sum_kronecker_right, Matrix.smul_kronecker,
      Matrix.kronecker_smul]
    rw [← Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [smul_add, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    simp only [P, c, Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
    ring
  rw [(G □ H).quantumWalk_def, hadjGH, exp_sum_orthogonal_idempotents S P c hsumP hmulP,
    G.quantumWalk_eq_sum_spectralProj t, H.quantumWalk_eq_sum_spectralProj t,
    Finset.sum_product]
  simp_rw [sum_kronecker_left, sum_kronecker_right, Matrix.smul_kronecker,
    Matrix.kronecker_smul]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
  dsimp [E, F, P, c]
  rw [smul_smul, ← Complex.exp_add, mul_add]

/-- Entrywise factorization of `(G □ H).quantumWalk t`. -/
@[simp, grind =]
theorem quantumWalk_boxProd_apply (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t : ℝ) (u₁ v₁ : V) (u₂ v₂ : W) :
    (G □ H).quantumWalk t (u₁, u₂) (v₁, v₂) =
      G.quantumWalk t u₁ v₁ * H.quantumWalk t u₂ v₂ := by
  rw [quantumWalk_boxProd, Matrix.kronecker_apply]

/-- The instantaneous mixing matrix of `G □ H` factors as `M^G(t) ⊗ₖ M^H(t)`. -/
theorem mixingMatrix_boxProd (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t : ℝ) :
    (G □ H).mixingMatrix t = G.mixingMatrix t ⊗ₖ H.mixingMatrix t := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp [mixingMatrix_apply, Complex.normSq_mul]

/-- Entrywise factorization of `(G □ H).mixingMatrix t`. -/
@[grind =]
theorem mixingMatrix_boxProd_apply (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t : ℝ) (u₁ v₁ : V) (u₂ v₂ : W) :
    (G □ H).mixingMatrix t (u₁, u₂) (v₁, v₂) =
      G.mixingMatrix t u₁ v₁ * H.mixingMatrix t u₂ v₂ := by
  rw [mixingMatrix_boxProd, Matrix.kronecker_apply]

/-- Trace multiplicativity for instantaneous mixing matrices of Cartesian products:
`tr(M^{G □ H}(t)) = tr(M^G(t)) * tr(M^H(t))`. -/
theorem trace_mixingMatrix_boxProd (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t : ℝ) :
    ((G □ H).mixingMatrix t).trace =
      (G.mixingMatrix t).trace * (H.mixingMatrix t).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, mixingMatrix_boxProd_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

end BoxProductMixing

/-! ### 2. Average Quantum States and Ancillary Tensor Extensions -/

section AverageStates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The average quantum state `Ψ_μ(D) = ∑_{θ₁, θ₂} φ_μ(θ₁ - θ₂) E_{θ₁} D E_{θ₂}` under `μ`. -/
noncomputable def avgQuantumState (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) (D : Matrix V V ℂ) : Matrix V V ℂ :=
  ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
    charFun μ (θ₁ - θ₂) •
      ((G.spectralProj θ₁).map Complex.ofRealHom * D *
        (G.spectralProj θ₂).map Complex.ofRealHom)

/-- Definitional expansion of `SimpleGraph.avgQuantumState`. -/
theorem avgQuantumState_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) (D : Matrix V V ℂ) :
    G.avgQuantumState μ D =
      ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
        charFun μ (θ₁ - θ₂) •
          ((G.spectralProj θ₁).map Complex.ofRealHom * D *
            (G.spectralProj θ₂).map Complex.ofRealHom) := rfl

/-- Additivity of `G.avgQuantumState μ` in `D`. -/
theorem avgQuantumState_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) (D₁ D₂ : Matrix V V ℂ) :
    G.avgQuantumState μ (D₁ + D₂) = G.avgQuantumState μ D₁ + G.avgQuantumState μ D₂ := by
  simp only [avgQuantumState_def, mul_add, add_mul, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `G.avgQuantumState μ` in `D`. -/
theorem avgQuantumState_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) (c : ℂ) (D : Matrix V V ℂ) :
    G.avgQuantumState μ (c • D) = c • G.avgQuantumState μ D := by
  simp only [avgQuantumState_def, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun θ₂ _ ↦ smul_comm _ _ _

/-- Entrywise Bochner integral representation:
`G.avgQuantumState μ D u v = ∫ t, (G.quantumWalk t * D * G.quantumWalk (-t)) u v ∂μ`. -/
theorem avgQuantumState_apply_eq_integral (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (D : Matrix V V ℂ) (u v : V) :
    G.avgQuantumState μ D u v =
      ∫ t : ℝ, (G.quantumWalk t * D * G.quantumWalk (-t)) u v ∂μ := by
  let E : ℝ → Matrix V V ℂ := fun θ ↦ (G.spectralProj θ).map Complex.ofRealHom
  let M : ℝ → ℝ → Matrix V V ℂ := fun θ₁ θ₂ ↦ E θ₁ * D * E θ₂
  have hwalk (t : ℝ) :
      (G.quantumWalk t * D * G.quantumWalk (-t)) u v =
        ∑ p ∈ G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset,
          M p.1 p.2 u v * Complex.exp (((p.1 - p.2 : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
    rw [G.quantumWalk_eq_sum_spectralProj t, G.quantumWalk_eq_sum_spectralProj (-t)]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply, Finset.sum_product]
    refine Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_congr rfl fun θ₂ _ ↦ ?_
    have hexp : Complex.I * ((-t : ℝ) : ℂ) * (θ₂ : ℂ) + Complex.I * (t : ℂ) * (θ₁ : ℂ) =
        (((θ₁ - θ₂ : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
      push_cast; ring
    have hsmul : (Complex.exp (Complex.I * (t : ℂ) * (θ₁ : ℂ)) • E θ₁) * D *
        (Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (θ₂ : ℂ)) • E θ₂) =
        Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * (t : ℂ) * Complex.I) • M θ₁ θ₂ := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.exp_add, hexp]
    rw [hsmul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hint (p : ℝ × ℝ) :
      Integrable (fun t : ℝ ↦
        M p.1 p.2 u v * Complex.exp (((p.1 - p.2 : ℝ) : ℂ) * (t : ℂ) * Complex.I)) μ := by
    refine (Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun t ↦ ?_)).const_mul _
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  simp_rw [hwalk]
  rw [integral_finset_sum' (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset)
    (fun p (t : ℝ) ↦ M p.1 p.2 u v * Complex.exp (((p.1 - p.2 : ℝ) : ℂ) * (t : ℂ) * Complex.I))
    fun p _ ↦ hint p]
  simp_rw [integral_const_mul, ← charFun_apply_real, avgQuantumState_def]
  rw [Finset.sum_product]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (M _ _ u v)]
  rfl

/-- At a Dirac measure `Measure.dirac t`, `G.avgQuantumState (Measure.dirac t) D` equals
`G.quantumWalk t * D * G.quantumWalk (-t)`. -/
@[simp, grind =]
theorem avgQuantumState_dirac (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℝ) (D : Matrix V V ℂ) :
    G.avgQuantumState (Measure.dirac t) D =
      G.quantumWalk t * D * G.quantumWalk (-t) := by
  ext u v
  rw [G.avgQuantumState_apply_eq_integral (Measure.dirac t) D u v]
  refine integral_dirac' _ t (Continuous.stronglyMeasurable ?_)
  have hwalk_cont : Continuous (fun s : ℝ ↦ G.quantumWalk s) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ G.quantumWalk_continuous i j
  have hconj_cont : Continuous (fun s : ℝ ↦ G.quantumWalk (-s)) :=
    hwalk_cont.comp continuous_neg
  exact continuous_apply_apply u v |>.comp ((hwalk_cont.mul continuous_const).mul hconj_cont)

/-- Ancillary-system tensor extension `(id_W ⊗ Ψ_μ)(X)` for the average quantum state map `Ψ_μ`.
-/
noncomputable def kroneckerAvgQuantumState (W : Type*) [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ)
    (X : Matrix (W × V) (W × V) ℂ) : Matrix (W × V) (W × V) ℂ :=
  ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
    charFun μ (θ₁ - θ₂) •
      (((1 : Matrix W W ℂ) ⊗ₖ (G.spectralProj θ₁).map Complex.ofRealHom) * X *
        ((1 : Matrix W W ℂ) ⊗ₖ (G.spectralProj θ₂).map Complex.ofRealHom))

/-- Definitional expansion of `SimpleGraph.kroneckerAvgQuantumState`. -/
theorem kroneckerAvgQuantumState_def (W : Type*) [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ)
    (X : Matrix (W × V) (W × V) ℂ) :
    G.kroneckerAvgQuantumState W μ X =
      ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
        charFun μ (θ₁ - θ₂) •
          (((1 : Matrix W W ℂ) ⊗ₖ (G.spectralProj θ₁).map Complex.ofRealHom) * X *
            ((1 : Matrix W W ℂ) ⊗ₖ (G.spectralProj θ₂).map Complex.ofRealHom)) := rfl

/-- Action of `id_W ⊗ Ψ_μ` on product matrices `A ⊗ₖ D`. -/
theorem kroneckerAvgQuantumState_kronecker (W : Type*) [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ)
    (A : Matrix W W ℂ) (D : Matrix V V ℂ) :
    G.kroneckerAvgQuantumState W μ (A ⊗ₖ D) = A ⊗ₖ G.avgQuantumState μ D := by
  simp only [kroneckerAvgQuantumState_def, avgQuantumState_def]
  simp_rw [sum_kronecker_right, Matrix.kronecker_smul]
  refine Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_congr rfl fun θ₂ _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

/-- Entrywise Bochner integral representation of the ancillary extension
`G.kroneckerAvgQuantumState W μ X` under `(1 ⊗ₖ G.quantumWalk t) * X * (1 ⊗ₖ G.quantumWalk (-t))`.
-/
theorem kroneckerAvgQuantumState_apply_eq_integral (W : Type*) [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (X : Matrix (W × V) (W × V) ℂ) (p q : W × V) :
    G.kroneckerAvgQuantumState W μ X p q =
      ∫ t : ℝ,
        (((1 : Matrix W W ℂ) ⊗ₖ G.quantumWalk t) * X *
          ((1 : Matrix W W ℂ) ⊗ₖ G.quantumWalk (-t))) p q ∂μ := by
  let U : ℝ → Matrix (W × V) (W × V) ℂ := fun t ↦ (1 : Matrix W W ℂ) ⊗ₖ G.quantumWalk t
  let E : ℝ → Matrix (W × V) (W × V) ℂ :=
    fun θ ↦ (1 : Matrix W W ℂ) ⊗ₖ (G.spectralProj θ).map Complex.ofRealHom
  let M : ℝ → ℝ → Matrix (W × V) (W × V) ℂ := fun θ₁ θ₂ ↦ E θ₁ * X * E θ₂
  have hU_sum (t : ℝ) : U t = ∑ θ ∈ G.spectrumMultiset.toFinset,
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) • E θ := by
    dsimp [U, E]
    rw [G.quantumWalk_eq_sum_spectralProj t, sum_kronecker_right]
    exact Finset.sum_congr rfl fun θ _ ↦ Matrix.kronecker_smul _ _ _
  have hwalk (t : ℝ) :
      (U t * X * U (-t)) p q =
        ∑ r ∈ G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset,
          M r.1 r.2 p q * Complex.exp (((r.1 - r.2 : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
    rw [hU_sum t, hU_sum (-t)]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply, Finset.sum_product]
    refine Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_congr rfl fun θ₂ _ ↦ ?_
    have hexp : Complex.I * ((-t : ℝ) : ℂ) * (θ₂ : ℂ) + Complex.I * (t : ℂ) * (θ₁ : ℂ) =
        (((θ₁ - θ₂ : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
      push_cast; ring
    have hsmul : (Complex.exp (Complex.I * (t : ℂ) * (θ₁ : ℂ)) • E θ₁) * X *
        (Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (θ₂ : ℂ)) • E θ₂) =
        Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * (t : ℂ) * Complex.I) • M θ₁ θ₂ := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.exp_add, hexp]
    rw [hsmul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hint (r : ℝ × ℝ) :
      Integrable (fun t : ℝ ↦
        M r.1 r.2 p q * Complex.exp (((r.1 - r.2 : ℝ) : ℂ) * (t : ℂ) * Complex.I)) μ := by
    refine (Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun t ↦ ?_)).const_mul _
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  change _ = ∫ t : ℝ, (U t * X * U (-t)) p q ∂μ
  simp_rw [hwalk]
  rw [integral_finset_sum' (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset)
    (fun r (t : ℝ) ↦ M r.1 r.2 p q * Complex.exp (((r.1 - r.2 : ℝ) : ℂ) * (t : ℂ) * Complex.I))
    fun r _ ↦ hint r]
  simp_rw [integral_const_mul, ← charFun_apply_real, kroneckerAvgQuantumState_def]
  rw [Finset.sum_product]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (M _ _ p q)]
  rfl

end AverageStates

end SimpleGraph
