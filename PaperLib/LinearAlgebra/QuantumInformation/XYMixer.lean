module

public import PaperLib.LinearAlgebra.QuantumInformation.ProductOneHot
public import PaperLib.Combinatorics.SimpleGraph.CompleteGraphMatching
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Basic

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Two-Qubit XY Exchange Hamiltonians, Complete-Graph XY Mixers, and Trotterized Product Mixers

Continuous-time and Trotterized XY exchange mixers on `QubitSpace n` and `QubitSpace (m * n)`:
1. Two-qubit XY exchange (`xyExchangeOp`), graph XY Hamiltonians (`xyGraphHamiltonian`), and
   complete-graph generators (`completeXYHamiltonian`, `normalizedCompleteXYHamiltonian`), with
   Hermiticity, `fixedWeightSubspace n k` invariance, one-hot matrix elements, and exact spectrum.
2. Continuous-time evolution (`unitaryEvolutionOp`) and the complete-graph XY block mixer
   (`completeXYBlockMixer`), with group law, unitarity, submodule invariance, and eigenphases.
3. Multi-register product mixers (`completeXYProductMixer`), single-edge XY rotations
   (`xyEdgeUnitary`), matching-layered Trotter mixers (`completeXYTrotterBlockMixer`,
   `completeXYTrotterProductMixer`), and the general one-hot column $\ell^1$ lower bound
   (`one_le_sum_norm_inner_qubitOneHotKet`), with witnesses on `QubitSpace 4` and `QubitSpace 3`.

## Main declarations

- `QuantumInformation.xyExchangeOp`, `QuantumInformation.xyGraphHamiltonian`,
  `QuantumInformation.completeXYHamiltonian`, `QuantumInformation.normalizedCompleteXYHamiltonian`,
  `QuantumInformation.normalizedCompleteXYHamiltonian_uniformOneHotState`,
  `QuantumInformation.normalizedCompleteXYHamiltonian_oneHotDev`.
- `QuantumInformation.unitaryEvolutionOp`, `QuantumInformation.inner_unitaryEvolutionOp`,
  `QuantumInformation.unitaryEvolutionOp_mapsTo_submodule`,
  `QuantumInformation.unitaryEvolutionOp_eigenvector`, `QuantumInformation.completeXYBlockMixer`.
- `QuantumInformation.completeXYProductMixer`,
  `QuantumInformation.inner_productOneHotKet_completeXYProductMixer_eq_prod`,
  `QuantumInformation.xyEdgeUnitary`, `QuantumInformation.completeXYTrotterBlockMixer`,
  `QuantumInformation.completeXYTrotterProductMixer`,
  `QuantumInformation.one_le_sum_norm_inner_qubitOneHotKet`,
  `QuantumInformation.tendsto_completeXYTrotterBlockMixer`,
  `QuantumInformation.tendsto_inner_qubitOneHotKet_completeXYTrotterBlockMixer`.

## References

* Chinonso Onah, Stuart Hadfield, Kristel Michielsen, *Separating Geometry From Interference in
  Constrained Quantum Optimization*, arXiv:2607.13630 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace
open SimpleGraph

namespace QuantumInformation

section XYExchangeAndGraphHamiltonians

private lemma norm_of_inner_eq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ[ℂ] H} (hT : ∀ ψ φ, ⟪T ψ, T φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (ψ : H) : ‖T ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hT ψ ψ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

private lemma isSymmetric_comp_of_comm {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : A ∘ₗ B = B ∘ₗ A) : (A ∘ₗ B).IsSymmetric := fun ψ φ ↦ by
  rw [LinearMap.comp_apply, hA, hB, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply]

private lemma isSymmetric_sum_finset {H ι : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (T : ι → H →ₗ[ℂ] H)
    (hT : ∀ i ∈ s, (T i).IsSymmetric) : (∑ i ∈ s, T i).IsSymmetric := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact LinearMap.IsSymmetric.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

private lemma isSymmetric_ofReal_smul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ℝ) {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) :
    (((c : ℝ) : ℂ) • T).IsSymmetric := fun ψ φ ↦ by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hT ψ φ]

/-- The two-qubit XY exchange operator $X_u X_v + Y_u Y_v$ acting on `QubitSpace n`. -/
noncomputable def xyExchangeOp {n : ℕ} (u v : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  pauliXOp u ∘ₗ pauliXOp v + pauliYOp u ∘ₗ pauliYOp v

/-- Definitional expansion of `xyExchangeOp`. -/
lemma xyExchangeOp_def {n : ℕ} (u v : Fin n) :
    xyExchangeOp u v = pauliXOp u ∘ₗ pauliXOp v + pauliYOp u ∘ₗ pauliYOp v := by rfl

/-- Evaluation of `xyExchangeOp u v` on a state vector $\psi$. -/
@[simp, grind =] lemma xyExchangeOp_apply {n : ℕ} (u v : Fin n) (ψ : QubitSpace n) :
    xyExchangeOp u v ψ = pauliXOp u (pauliXOp v ψ) + pauliYOp u (pauliYOp v ψ) := by rfl

/-- Site-exchange symmetry of `xyExchangeOp`: `xyExchangeOp u v = xyExchangeOp v u`. -/
lemma xyExchangeOp_comm {n : ℕ} (u v : Fin n) : xyExchangeOp u v = xyExchangeOp v u := by
  rw [xyExchangeOp_def, xyExchangeOp_def, sub_eq_zero.mp (commutatorOp_pauliXOp u v),
    sub_eq_zero.mp (commutatorOp_pauliYOp u v)]

/-- Every two-qubit XY exchange operator `xyExchangeOp u v` is symmetric (Hermitian). -/
lemma isSymmetric_xyExchangeOp {n : ℕ} (u v : Fin n) : (xyExchangeOp u v).IsSymmetric :=
  (isSymmetric_comp_of_comm (isSymmetric_pauliXOp u) (isSymmetric_pauliXOp v)
    (sub_eq_zero.mp (commutatorOp_pauliXOp u v))).add
    (isSymmetric_comp_of_comm (isSymmetric_pauliYOp u) (isSymmetric_pauliYOp v)
      (sub_eq_zero.mp (commutatorOp_pauliYOp u v)))

private lemma xyExchangeOp_ket_aux {n : ℕ} {u v : Fin n} (huv : u ≠ v) (x : Fin n → Bool) :
    xyExchangeOp u v (ket x) =
      ((1 - bitSpin (x v) * bitSpin (x u) : ℝ) : ℂ) • ket (bitFlip u (bitFlip v x)) := by
  rw [xyExchangeOp_apply, pauliXOp_ket, pauliXOp_ket, pauliYOp_ket, map_smul, pauliYOp_ket,
    bitFlip_ne x huv, smul_smul]
  nth_rw 1 [← one_smul ℂ (ket (bitFlip u (bitFlip v x)))]; rw [← add_smul]; congr 1; push_cast
  calc (1 : ℂ) + Complex.I * (bitSpin (x v) : ℂ) * (Complex.I * (bitSpin (x u) : ℂ))
      = 1 + (Complex.I * Complex.I) * ((bitSpin (x v) : ℂ) * (bitSpin (x u) : ℂ)) := by ring
    _ = 1 - (bitSpin (x v) : ℂ) * (bitSpin (x u) : ℂ) := by rw [Complex.I_mul_I]; ring

/-- On distinct sites $u \ne v$, `xyExchangeOp u v` annihilates $|x\rangle$ when $x_u = x_v$. -/
lemma xyExchangeOp_ket_of_eq {n : ℕ} {u v : Fin n} (huv : u ≠ v) {x : Fin n → Bool}
    (hx : x u = x v) : xyExchangeOp u v (ket x) = 0 := by
  rw [xyExchangeOp_ket_aux huv x, hx, bitSpin_mul_self, sub_self, Complex.ofReal_zero, zero_smul]

/-- When $x_u \ne x_v$, `xyExchangeOp u v` swaps bits $u, v$ of $|x\rangle$ and scales by $2$. -/
lemma xyExchangeOp_ket_of_ne {n : ℕ} {u v : Fin n} {x : Fin n → Bool} (hx : x u ≠ x v) :
    xyExchangeOp u v (ket x) = (2 : ℂ) • ket (bitFlip u (bitFlip v x)) := by
  rw [xyExchangeOp_ket_aux (fun h : u = v ↦ hx (h ▸ rfl)) x]
  cases hu : x u <;> cases hv : x v <;> simp_all [bitSpin_true, bitSpin_false] <;> norm_num

/-- For $u \ne v$, `xyExchangeOp u v` maps $|e_u\rangle$ to $2 |e_v\rangle$. -/
lemma xyExchangeOp_qubitOneHotKet_left {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    xyExchangeOp u v (qubitOneHotKet u) = (2 : ℂ) • qubitOneHotKet v := by
  rw [qubitOneHotKet_def, xyExchangeOp_ket_of_ne (fun h ↦ by simp [huv.symm] at h),
    qubitOneHotKet_def]
  congr 2; ext q; by_cases hqu : q = u <;> by_cases hqv : q = v
  · exact absurd (hqu.symm.trans hqv) huv
  · simp [hqu, bitFlip_ne _ huv, huv]
  · simp [hqv, bitFlip_ne _ huv.symm, huv.symm]
  · simp [bitFlip_ne _ hqu, bitFlip_ne _ hqv, hqu, hqv]

/-- For $u \ne v$, `xyExchangeOp u v` maps $|e_v\rangle$ to $2 |e_u\rangle$. -/
lemma xyExchangeOp_qubitOneHotKet_right {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    xyExchangeOp u v (qubitOneHotKet v) = (2 : ℂ) • qubitOneHotKet u := by
  rw [xyExchangeOp_comm, xyExchangeOp_qubitOneHotKet_left huv.symm]

/-- For $u \ne v$ and $q \notin \{u, v\}$, `xyExchangeOp u v` annihilates $|e_q\rangle$. -/
lemma xyExchangeOp_qubitOneHotKet_of_ne {n : ℕ} {u v q : Fin n} (huv : u ≠ v) (hqu : q ≠ u)
    (hqv : q ≠ v) : xyExchangeOp u v (qubitOneHotKet q) = 0 := by
  rw [qubitOneHotKet_def, xyExchangeOp_ket_of_eq huv (by simp [hqu.symm, hqv.symm])]

/-- Every two-qubit XY exchange operator `xyExchangeOp u v` preserves `fixedWeightSubspace n k`. -/
lemma xyExchangeOp_mapsTo_fixedWeightSubspace {n : ℕ} (u v : Fin n) (k : ℕ) :
    Set.MapsTo (xyExchangeOp u v) (fixedWeightSubspace n k) (fixedWeightSubspace n k) := by
  intro ψ hψ; rw [eq_sum_ket_of_mem_fixedWeightSubspace hψ, map_sum]
  refine Submodule.sum_mem _ fun ⟨x, hx⟩ _ ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
  by_cases huv : u = v
  · subst huv
    have hsame : xyExchangeOp u u (ket x) = (2 : ℂ) • ket x := by
      rw [xyExchangeOp_apply, pauliXOp_ket, pauliXOp_ket, bitFlip_bitFlip, pauliYOp_ket,
        map_smul, pauliYOp_ket, bitFlip_same, bitFlip_bitFlip, smul_smul]
      nth_rw 1 [← one_smul ℂ (ket x)]; rw [← add_smul]; congr 1; cases x u <;> simp <;> norm_num
    rw [hsame]; exact Submodule.smul_mem _ _ ((ket_mem_fixedWeightSubspace_iff n k x).mpr hx)
  · by_cases hbit : x u = x v
    · rw [xyExchangeOp_ket_of_eq huv hbit]; exact Submodule.zero_mem _
    · rw [xyExchangeOp_ket_of_ne hbit]; exact Submodule.smul_mem _ _
        ((ket_mem_fixedWeightSubspace_iff n k _).mpr (by rw [qubitBitWeight_bitFlip_of_ne hbit,
          hx]))

/-- The XY Hamiltonian $H_{XY}(G) = \sum_{\{u, v\} \in E(G)} (X_u X_v + Y_u Y_v)$ of $G$. -/
noncomputable def xyGraphHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ e ∈ @SimpleGraph.edgeFinset (Fin n) G (Fintype.ofFinite _),
    Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e

/-- Definitional expansion of `xyGraphHamiltonian` over `G.edgeFinset`. -/
lemma xyGraphHamiltonian_def {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    xyGraphHamiltonian G = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e := by
  dsimp only [xyGraphHamiltonian]; congr 1; ext e; simp

/-- Every graph XY Hamiltonian `xyGraphHamiltonian G` is symmetric (Hermitian). -/
lemma isSymmetric_xyGraphHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (xyGraphHamiltonian G).IsSymmetric := by
  classical
  rw [xyGraphHamiltonian_def G]; refine isSymmetric_sum_finset G.edgeFinset _ fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => exact isSymmetric_xyExchangeOp u v

/-- Every graph XY Hamiltonian `xyGraphHamiltonian G` preserves `fixedWeightSubspace n k`. -/
lemma xyGraphHamiltonian_mapsTo_fixedWeightSubspace {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    Set.MapsTo (xyGraphHamiltonian G) (fixedWeightSubspace n k) (fixedWeightSubspace n k) := by
  classical
  intro ψ hψ; rw [xyGraphHamiltonian_def G, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => exact xyExchangeOp_mapsTo_fixedWeightSubspace u v k hψ

private lemma inner_qubitOneHotKet_xyExchangeOp_of_adj {n : ℕ} {u v r q : Fin n} (huv : u ≠ v) :
    ⟪qubitOneHotKet r, xyExchangeOp u v (qubitOneHotKet q)⟫_ℂ = if s(u, v) =
      s(r, q) then 2 else 0 := by
  by_cases hqu : q = u
  · subst q; rw [xyExchangeOp_qubitOneHotKet_left huv, inner_smul_right, inner_qubitOneHotKet]
    have h : (s(u, v) = s(r, u)) ↔ r = v :=
      ⟨fun e ↦ (Sym2.eq_iff.mp e).elim (fun h ↦ absurd h.2.symm huv) (·.2.symm),
        fun e ↦ by simp [e, Sym2.eq_swap]⟩
    simp [h]
  · by_cases hqv : q = v
    · subst q; rw [xyExchangeOp_qubitOneHotKet_right huv, inner_smul_right, inner_qubitOneHotKet]
      have h : (s(u, v) = s(r, v)) ↔ r = u :=
        ⟨fun e ↦ (Sym2.eq_iff.mp e).elim (·.1.symm) (fun h ↦ absurd h.1 huv), fun e ↦ by simp [e]⟩
      simp [h]
    · rw [xyExchangeOp_qubitOneHotKet_of_ne huv hqu hqv, inner_zero_right]
      exact (ite_eq_right_iff.mpr fun e ↦
        ((Sym2.eq_iff.mp e).elim (fun h ↦ hqv h.2.symm) (fun h ↦ hqu h.1.symm)).elim).symm

/-- Along an adjacent edge $G.\mathrm{Adj}\ r\ q$, $\langle e_r, H_{XY}(G) e_q \rangle = 2$. -/
theorem inner_qubitOneHotKet_xyGraphHamiltonian_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    {r q : Fin n} (hadj : G.Adj r q) : ⟪qubitOneHotKet r,
      xyGraphHamiltonian G (qubitOneHotKet q)⟫_ℂ = 2 := by
  classical
  rw [xyGraphHamiltonian_def G, LinearMap.sum_apply, inner_sum, Finset.sum_eq_single s(r, q)]
  · rw [Sym2.lift_mk, inner_qubitOneHotKet_xyExchangeOp_of_adj (G.ne_of_adj hadj)]; simp
  · intro e he hne
    induction e using Sym2.ind with | _ u v =>
      rw [Sym2.lift_mk,
        inner_qubitOneHotKet_xyExchangeOp_of_adj (G.ne_of_adj (G.mem_edgeFinset.mp he)),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · exact fun hnot ↦ absurd (G.mem_edgeFinset.mpr hadj) hnot

/-- For non-adjacent $\neg G.\mathrm{Adj}\ r\ q$, $\langle e_r, H_{XY}(G) e_q \rangle = 0$. -/
theorem inner_qubitOneHotKet_xyGraphHamiltonian_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n))
    {r q : Fin n} (hadj : ¬ G.Adj r q) :
    ⟪qubitOneHotKet r, xyGraphHamiltonian G (qubitOneHotKet q)⟫_ℂ = 0 := by
  classical
  rw [xyGraphHamiltonian_def G, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    have hne : s(u, v) ≠ s(r, q) := fun h ↦ hadj <| by
      have hmem : s(u, v) ∈ G.edgeSet := G.mem_edgeFinset.mp he
      rwa [h, SimpleGraph.mem_edgeSet] at hmem
    rw [Sym2.lift_mk,
      inner_qubitOneHotKet_xyExchangeOp_of_adj (G.ne_of_adj (G.mem_edgeFinset.mp he)),
      ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- One-hot matrix elements of `xyGraphHamiltonian G`: $2$ if $G.\mathrm{Adj}\ r\ q$, else $0$. -/
theorem inner_qubitOneHotKet_xyGraphHamiltonian {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r q : Fin n) :
    ⟪qubitOneHotKet r, xyGraphHamiltonian G (qubitOneHotKet q)⟫_ℂ = if G.Adj r q then 2 else 0 := by
  split_ifs with hadj
  · exact inner_qubitOneHotKet_xyGraphHamiltonian_of_adj G hadj
  · exact inner_qubitOneHotKet_xyGraphHamiltonian_of_not_adj G hadj

/-- The complete-graph XY Hamiltonian $H_{XY}(K_n)$ on `QubitSpace n`. -/
noncomputable def completeXYHamiltonian (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  xyGraphHamiltonian (⊤ : SimpleGraph (Fin n))

/-- Definitional expansion of `completeXYHamiltonian`. -/
lemma completeXYHamiltonian_def (n : ℕ) :
    completeXYHamiltonian n = xyGraphHamiltonian (⊤ : SimpleGraph (Fin n)) := by rfl

/-- `completeXYHamiltonian n` is symmetric (Hermitian). -/
lemma isSymmetric_completeXYHamiltonian (n : ℕ) : (completeXYHamiltonian n).IsSymmetric :=
  isSymmetric_xyGraphHamiltonian (⊤ : SimpleGraph (Fin n))

/-- `completeXYHamiltonian n` preserves `fixedWeightSubspace n k`. -/
lemma completeXYHamiltonian_mapsTo_fixedWeightSubspace (n k : ℕ) :
    Set.MapsTo (completeXYHamiltonian n) (fixedWeightSubspace n k) (fixedWeightSubspace n k) :=
  xyGraphHamiltonian_mapsTo_fixedWeightSubspace (⊤ : SimpleGraph (Fin n)) k

/-- The normalized complete-graph XY Hamiltonian $\frac{1}{n - 1} H_{XY}(K_n)$ on `QubitSpace n`. -/
noncomputable def normalizedCompleteXYHamiltonian (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ((1 / ((n : ℝ) - 1) : ℝ) : ℂ) • completeXYHamiltonian n

/-- Definitional expansion of `normalizedCompleteXYHamiltonian`. -/
lemma normalizedCompleteXYHamiltonian_def (n : ℕ) : normalizedCompleteXYHamiltonian n =
    ((1 / ((n : ℝ) - 1) : ℝ) : ℂ) • completeXYHamiltonian n := by rfl

/-- `normalizedCompleteXYHamiltonian n` is symmetric (Hermitian). -/
lemma isSymmetric_normalizedCompleteXYHamiltonian (n : ℕ) :
    (normalizedCompleteXYHamiltonian n).IsSymmetric :=
  isSymmetric_ofReal_smul _ (isSymmetric_completeXYHamiltonian n)

/-- `normalizedCompleteXYHamiltonian n` preserves `fixedWeightSubspace n k`. -/
lemma normalizedCompleteXYHamiltonian_mapsTo_fixedWeightSubspace (n k : ℕ) :
    Set.MapsTo (normalizedCompleteXYHamiltonian n)
      (fixedWeightSubspace n k) (fixedWeightSubspace n k) := fun _ hψ ↦ by
  rw [normalizedCompleteXYHamiltonian_def, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (completeXYHamiltonian_mapsTo_fixedWeightSubspace n k hψ)

/-- Action of `normalizedCompleteXYHamiltonian n` on $|e_q\rangle$:
$\frac{2}{n - 1} \sum_{r \ne q} |e_r\rangle$. -/
theorem normalizedCompleteXYHamiltonian_qubitOneHotKet {n : ℕ} (q : Fin n) :
    normalizedCompleteXYHamiltonian n (qubitOneHotKet q) =
      ((2 / ((n : ℝ) - 1) : ℝ) : ℂ) • ∑ r : Fin n, if r ≠ q then qubitOneHotKet r else 0 := by
  have hexp := eq_sum_qubitOneHotKet_of_mem
    (completeXYHamiltonian_mapsTo_fixedWeightSubspace n 1
      (qubitOneHotKet_mem_fixedWeightSubspace q))
  have hcomp : completeXYHamiltonian n (qubitOneHotKet q) =
      (2 : ℂ) • ∑ r : Fin n, if r ≠ q then qubitOneHotKet r else 0 := by
    rw [hexp, Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcoeff : (completeXYHamiltonian n (qubitOneHotKet q)).ofLp (oneHotBits n r) =
        if r ≠ q then (2 : ℂ) else 0 := by
      rw [← inner_ket_left, ← qubitOneHotKet_def, completeXYHamiltonian_def]
      simpa using inner_qubitOneHotKet_xyGraphHamiltonian (⊤ : SimpleGraph (Fin n)) r q
    rw [hcoeff]; split_ifs <;> simp
  rw [normalizedCompleteXYHamiltonian_def, LinearMap.smul_apply, hcomp, smul_smul]
  congr 1; push_cast; ring

private lemma sum_ite_ne_eq_sum_erase {n : ℕ} (q : Fin n) (f : Fin n → QubitSpace n) :
    (∑ r : Fin n, if q ≠ r then f r else 0) = ∑ r ∈ Finset.univ.erase q, f r := by
  rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext r; simp [ne_comm]) fun _ _ ↦ rfl

/-- For $2 \le n$, `uniformOneHotState n` has `normalizedCompleteXYHamiltonian n`-eigenvalue $2$. -/
theorem normalizedCompleteXYHamiltonian_uniformOneHotState {n : ℕ} (hn : 2 ≤ n) :
    normalizedCompleteXYHamiltonian n (uniformOneHotState n) = (2 : ℂ) • uniformOneHotState n := by
  rw [uniformOneHotState_def, map_smul, map_sum]
  simp_rw [normalizedCompleteXYHamiltonian_qubitOneHotKet]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ r : Fin n,
      (∑ q : Fin n, if r ≠ q then qubitOneHotKet r else 0) =
        (((n : ℝ) - 1 : ℝ) : ℂ) • qubitOneHotKet r := by
    intro r
    rw [sum_ite_ne_eq_sum_erase r, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← Complex.ofReal_natCast,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simp_rw [hinner, ← Finset.smul_sum]; rw [smul_smul, smul_smul, smul_smul]; congr 1
  have hn_ne : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn_c : (n : ℂ) - 1 ≠ 0 := by exact_mod_cast hn_ne
  push_cast; field_simp

/-- For $2 \le n$, $|e_q\rangle - \frac{1}{\sqrt{n}} |W_n\rangle$ has eigenvalue
$-\frac{2}{n - 1}$. -/
theorem normalizedCompleteXYHamiltonian_oneHotDev {n : ℕ} (hn : 2 ≤ n) (q : Fin n) :
    normalizedCompleteXYHamiltonian n
        (qubitOneHotKet q - ((1 / Real.sqrt n : ℝ) : ℂ) • uniformOneHotState n) =
      ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ) •
        (qubitOneHotKet q - ((1 / Real.sqrt n : ℝ) : ℂ) • uniformOneHotState n) := by
  have hn_real2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hn1_ne : ((n : ℂ) - 1) ≠ 0 := by exact_mod_cast (by linarith : (n : ℝ) - 1 ≠ 0)
  have hW : ((1 / Real.sqrt n : ℝ) : ℂ) • uniformOneHotState n =
      ((1 / (n : ℝ) : ℝ) : ℂ) • ∑ r : Fin n, qubitOneHotKet r := by
    rw [uniformOneHotState_def, smul_smul, ← Complex.ofReal_mul]
    congr 2; rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
  have hsum_split : (∑ r : Fin n, if r ≠ q then qubitOneHotKet r else 0) =
      (∑ r : Fin n, qubitOneHotKet r) - qubitOneHotKet q := by
    have h0 : (∑ r : Fin n, if r ≠ q then qubitOneHotKet r else 0) =
        ∑ r : Fin n, if q ≠ r then qubitOneHotKet r else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [ne_comm]
    rw [h0, sum_ite_ne_eq_sum_erase q, eq_sub_iff_add_eq, add_comm,
      Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  rw [map_sub, map_smul, normalizedCompleteXYHamiltonian_qubitOneHotKet q,
    normalizedCompleteXYHamiltonian_uniformOneHotState hn, hsum_split, smul_sub,
    smul_comm ((1 / Real.sqrt n : ℝ) : ℂ) (2 : ℂ), hW, smul_smul]
  have hcoeff1 : ((2 / ((n : ℝ) - 1) : ℝ) : ℂ) - ((2 : ℂ) * ((1 / (n : ℝ) : ℝ) : ℂ)) =
      ((2 / (n * ((n : ℝ) - 1)) : ℝ) : ℂ) := by push_cast; field_simp; ring
  have hcoeff2 : ((2 / (n * ((n : ℝ) - 1)) : ℝ) : ℂ) =
      ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ) * -((1 / (n : ℝ) : ℝ) : ℂ) := by push_cast; field_simp
  rw [sub_right_comm, ← sub_smul, hcoeff1, hcoeff2, mul_smul]; module

end XYExchangeAndGraphHamiltonians

section UnitaryEvolutionAndCompleteXYMixer

private lemma mem_expSeries_eball {𝕂 A : Type*} [NontriviallyNormedField 𝕂]
    [NormedRing A] [NormedAlgebra 𝕂 A] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂] (x : A) :
    x ∈ Metric.eball (0 : A) (NormedSpace.expSeries 𝕂 A).radius := by
  rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _

private lemma exp_add_smul {n : ℕ} (H : QubitSpace n →ₗ[ℂ] QubitSpace n) (c₁ c₂ : ℂ) :
    NormedSpace.exp ((c₁ + c₂) • H.toContinuousLinearMap) =
      NormedSpace.exp (c₁ • H.toContinuousLinearMap) *
        NormedSpace.exp (c₂ • H.toContinuousLinearMap) := by
  have hcomm : Commute (c₁ • H.toContinuousLinearMap) (c₂ • H.toContinuousLinearMap) :=
    ((Commute.refl H.toContinuousLinearMap).smul_left _).smul_right _
  rw [add_smul, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
    (mem_expSeries_eball _) (mem_expSeries_eball _)]

private lemma continuousLinearMap_pow_apply {n : ℕ} (H : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (c : ℂ) (k : ℕ) (ψ : QubitSpace n) :
    ((c • H.toContinuousLinearMap) ^ k) ψ = c ^ k • (H ^ k) ψ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, smul_apply, LinearMap.coe_toContinuousLinearMap', ih,
      map_smul, smul_smul, ← pow_succ']
    congr 1; rw [pow_succ', mul_apply_eq_comp]

private lemma hasSum_exp_smul_apply {n : ℕ} (H : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (c : ℂ) (ψ : QubitSpace n) :
    HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ * c ^ k) • (H ^ k) ψ)
      ((NormedSpace.exp (c • H.toContinuousLinearMap)) ψ) := by
  have hexp := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ)
    (c • H.toContinuousLinearMap) (mem_expSeries_eball _)
  have happly : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ •
        ((c • H.toContinuousLinearMap) ^ k)) ψ)
      ((NormedSpace.exp (c • H.toContinuousLinearMap)) ψ) :=
    hexp.map (ContinuousLinearMap.apply ℂ (QubitSpace n) ψ)
      (ContinuousLinearMap.apply ℂ (QubitSpace n) ψ).continuous
  exact happly.congr_fun fun k ↦ by rw [smul_apply, continuousLinearMap_pow_apply, smul_smul]

private lemma isSymmetric_pow {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) (k : ℕ) : (T ^ k).IsSymmetric := by
  induction k with
  | zero => exact fun _ _ ↦ rfl
  | succ k ih =>
    intro ψ φ; nth_rw 1 [pow_succ']; nth_rw 1 [pow_succ]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hT, ih]

/-- Continuous-time Schrödinger evolution $U_H(t) = \exp(-i t H)$ on `QubitSpace n`. -/
noncomputable def unitaryEvolutionOp {n : ℕ} (H : QubitSpace n →ₗ[ℂ] QubitSpace n) (t : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.toContinuousLinearMap)).toLinearMap

/-- Definitional expansion of `unitaryEvolutionOp`. -/
lemma unitaryEvolutionOp_def {n : ℕ} (H : QubitSpace n →ₗ[ℂ] QubitSpace n) (t : ℝ) :
    unitaryEvolutionOp H t =
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.toContinuousLinearMap)).toLinearMap := by rfl

/-- At $t = 0$, `unitaryEvolutionOp H 0` is the identity operator. -/
@[simp] lemma unitaryEvolutionOp_zero {n : ℕ} (H : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    unitaryEvolutionOp H 0 = LinearMap.id := by
  rw [unitaryEvolutionOp_def, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero]; rfl

/-- One-parameter group law $U_H(t_1 + t_2) = U_H(t_1) \circ U_H(t_2)$. -/
lemma unitaryEvolutionOp_add {n : ℕ} (H : QubitSpace n →ₗ[ℂ] QubitSpace n) (t₁ t₂ : ℝ) :
    unitaryEvolutionOp H (t₁ + t₂) = unitaryEvolutionOp H t₁ ∘ₗ unitaryEvolutionOp H t₂ := by
  rw [unitaryEvolutionOp_def, unitaryEvolutionOp_def, unitaryEvolutionOp_def, Complex.ofReal_add,
    mul_add, exp_add_smul]; ext ψ; rfl

/-- For any symmetric Hamiltonian $H$, `unitaryEvolutionOp H t` preserves inner products. -/
theorem inner_unitaryEvolutionOp {n : ℕ} {H : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hH : H.IsSymmetric) (t : ℝ) (ψ φ : QubitSpace n) :
    ⟪unitaryEvolutionOp H t ψ, unitaryEvolutionOp H t φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  let c : ℂ := -Complex.I * (t : ℂ)
  have hadj : ∀ u v : QubitSpace n,
      ⟪(NormedSpace.exp (c • H.toContinuousLinearMap)) u, v⟫_ℂ =
        ⟪u, (NormedSpace.exp ((-c) • H.toContinuousLinearMap)) v⟫_ℂ := by
    intro u v
    let fL : QubitSpace n →+ ℂ :=
      { toFun := fun w ↦ ⟪w, v⟫_ℂ, map_zero' := inner_zero_left v,
        map_add' := fun w₁ w₂ ↦ inner_add_left w₁ w₂ v }
    have h1 := (hasSum_exp_smul_apply H c u).map fL (continuous_id.inner continuous_const)
    have h2 := (hasSum_exp_smul_apply H (-c) v).map (innerSL ℂ u) (innerSL ℂ u).continuous
    refine h1.unique (h2.congr_fun fun k ↦ ?_)
    change ⟪((Nat.factorial k : ℂ)⁻¹ * c ^ k) • (H ^ k) u, v⟫_ℂ =
      ⟪u, (((Nat.factorial k : ℂ)⁻¹ * (-c) ^ k) • (H ^ k) v)⟫_ℂ
    rw [inner_smul_right, inner_smul_left]
    have hconj : starRingEnd ℂ ((Nat.factorial k : ℂ)⁻¹ * c ^ k) =
        (Nat.factorial k : ℂ)⁻¹ * (-c) ^ k := by
      rw [map_mul, map_inv₀, map_natCast, map_pow]; congr 2; simp [c]
    rw [hconj, isSymmetric_pow hH k u v]
  change ⟪(NormedSpace.exp (c • H.toContinuousLinearMap)) ψ,
    (NormedSpace.exp (c • H.toContinuousLinearMap)) φ⟫_ℂ = ⟪ψ, φ⟫_ℂ
  rw [hadj ψ, ← mul_apply_eq_comp, ← exp_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  rfl

/-- For any symmetric Hamiltonian $H$, `unitaryEvolutionOp H t` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_unitaryEvolutionOp {n : ℕ} {H : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hH : H.IsSymmetric) (t : ℝ) (ψ : QubitSpace n) : ‖unitaryEvolutionOp H t ψ‖ = ‖ψ‖ :=
  norm_of_inner_eq (inner_unitaryEvolutionOp hH t) ψ

/-- Any $H$-invariant submodule $W$ is invariant under `unitaryEvolutionOp H t`. -/
theorem unitaryEvolutionOp_mapsTo_submodule {n : ℕ} {H : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (W : Submodule ℂ (QubitSpace n)) (hW : ∀ ψ ∈ W, H ψ ∈ W) (t : ℝ) :
    Set.MapsTo (unitaryEvolutionOp H t) W W := by
  intro ψ hψ; change (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.toContinuousLinearMap)) ψ ∈ W
  have hpow : ∀ k : ℕ, (H ^ k) ψ ∈ W := fun k ↦ by
    induction k with
    | zero => simpa using hψ
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hW _ ih
  exact (Submodule.isClosed_of_finiteDimensional W).mem_of_tendsto
    (hasSum_exp_smul_apply H (-Complex.I * (t : ℂ)) ψ).tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ ↦
      Submodule.sum_mem W fun k _ ↦ Submodule.smul_mem W _ (hpow k))

/-- On an eigenvector $H v = \mu v$, `unitaryEvolutionOp H t v = e^{-i t \mu} v`. -/
theorem unitaryEvolutionOp_eigenvector {n : ℕ} {H : QubitSpace n →ₗ[ℂ] QubitSpace n}
    {v : QubitSpace n} {μ : ℂ} (hv : H v = μ • v) (t : ℝ) :
    unitaryEvolutionOp H t v = Complex.exp (-Complex.I * (t : ℂ) * μ) • v := by
  change (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.toContinuousLinearMap)) v =
    Complex.exp (-Complex.I * (t : ℂ) * μ) • v
  have hpow : ∀ k : ℕ, (H ^ k) v = μ ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, ← pow_succ]
  have h1' : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ * (-Complex.I * (t : ℂ) * μ) ^ k) • v)
      ((NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.toContinuousLinearMap)) v) :=
    (hasSum_exp_smul_apply H (-Complex.I * (t : ℂ)) v).congr_fun fun k ↦ by
      rw [hpow k, smul_smul, mul_pow, mul_assoc]
  have h2 := (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ)
    (-Complex.I * (t : ℂ) * μ) (mem_expSeries_eball _)).map
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v).toContinuousLinearMap
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v).continuous_of_finiteDimensional
  have h2' : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ * (-Complex.I * (t : ℂ) * μ) ^ k) • v)
      (Complex.exp (-Complex.I * (t : ℂ) * μ) • v) := by
    rw [Complex.exp_eq_exp_ℂ]; exact h2.congr_fun fun k ↦ by simp [smul_eq_mul]
  exact h1'.unique h2'

/-- Continuous-time complete-graph XY mixer $\exp(-i \frac{\beta}{2} H_{\mathrm{norm}})$. -/
noncomputable def completeXYBlockMixer (n : ℕ) (β : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  unitaryEvolutionOp (normalizedCompleteXYHamiltonian n) (β / 2)

/-- Definitional expansion of `completeXYBlockMixer`. -/
lemma completeXYBlockMixer_def (n : ℕ) (β : ℝ) : completeXYBlockMixer n β =
    unitaryEvolutionOp (normalizedCompleteXYHamiltonian n) (β / 2) := by rfl

/-- At $\beta = 0$, `completeXYBlockMixer n 0` is the identity operator. -/
@[simp] lemma completeXYBlockMixer_zero (n : ℕ) : completeXYBlockMixer n 0 = LinearMap.id := by
  rw [completeXYBlockMixer_def, zero_div, unitaryEvolutionOp_zero]

/-- Group law $U_{\mathrm{block}}(\beta_1 + \beta_2) = U_{\mathrm{block}}(\beta_1) \circ
U_{\mathrm{block}}(\beta_2)$. -/
lemma completeXYBlockMixer_add (n : ℕ) (β₁ β₂ : ℝ) : completeXYBlockMixer n (β₁ + β₂) =
    completeXYBlockMixer n β₁ ∘ₗ completeXYBlockMixer n β₂ := by
  rw [completeXYBlockMixer_def, completeXYBlockMixer_def, completeXYBlockMixer_def, add_div,
    unitaryEvolutionOp_add]

/-- `completeXYBlockMixer n β` preserves inner products (is unitary). -/
lemma inner_completeXYBlockMixer (n : ℕ) (β : ℝ) (ψ φ : QubitSpace n) :
    ⟪completeXYBlockMixer n β ψ, completeXYBlockMixer n β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [completeXYBlockMixer_def]
  exact inner_unitaryEvolutionOp (isSymmetric_normalizedCompleteXYHamiltonian n) (β / 2) ψ φ

/-- `completeXYBlockMixer n β` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_completeXYBlockMixer (n : ℕ) (β : ℝ) (ψ : QubitSpace n) :
    ‖completeXYBlockMixer n β ψ‖ = ‖ψ‖ := norm_of_inner_eq (inner_completeXYBlockMixer n β) ψ

/-- `completeXYBlockMixer n β` preserves `fixedWeightSubspace n k`. -/
lemma completeXYBlockMixer_mapsTo_fixedWeightSubspace (n : ℕ) (β : ℝ) (k : ℕ) :
    Set.MapsTo (completeXYBlockMixer n β) (fixedWeightSubspace n k) (fixedWeightSubspace n k) := by
  rw [completeXYBlockMixer_def]
  exact unitaryEvolutionOp_mapsTo_submodule (fixedWeightSubspace n k)
    (fun _ hψ ↦ normalizedCompleteXYHamiltonian_mapsTo_fixedWeightSubspace n k hψ) (β / 2)

end UnitaryEvolutionAndCompleteXYMixer

section ProductMixerTrotterAndColumnBound

/-- Multi-register complete-graph XY product mixer $U_{\mathrm{block}}(\beta)^{\otimes m}$. -/
noncomputable def completeXYProductMixer (m n : ℕ) (β : ℝ) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) :=
  productLiftOp (fun _ : Fin m ↦ completeXYBlockMixer n β)

/-- Definitional expansion of `completeXYProductMixer`. -/
lemma completeXYProductMixer_def (m n : ℕ) (β : ℝ) :
    completeXYProductMixer m n β = productLiftOp (fun _ : Fin m ↦ completeXYBlockMixer n β) := by
  rfl

/-- `completeXYProductMixer m n β` preserves inner products (is unitary). -/
lemma inner_completeXYProductMixer (m n : ℕ) (β : ℝ) (ψ φ : QubitSpace (m * n)) :
    ⟪completeXYProductMixer m n β ψ, completeXYProductMixer m n β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [completeXYProductMixer_def]
  exact inner_productLiftOp (fun _ ↦ inner_completeXYBlockMixer n β) ψ φ

/-- `completeXYProductMixer m n β` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_completeXYProductMixer (m n : ℕ) (β : ℝ) (ψ : QubitSpace (m * n)) :
    ‖completeXYProductMixer m n β ψ‖ = ‖ψ‖ :=
  norm_of_inner_eq (inner_completeXYProductMixer m n β) ψ

/-- `completeXYProductMixer m n β` preserves `productOneHotSubspace m n`. -/
lemma completeXYProductMixer_mapsTo_productOneHotSubspace (m n : ℕ) (β : ℝ) :
    Set.MapsTo (completeXYProductMixer m n β)
      (productOneHotSubspace m n) (productOneHotSubspace m n) := by
  rw [completeXYProductMixer_def]
  exact productLiftOp_mapsTo_productOneHotSubspace
    (fun _ ↦ completeXYBlockMixer_mapsTo_fixedWeightSubspace n β 1)

/-- Multi-register one-hot matrix elements of `completeXYProductMixer` factor across blocks. -/
lemma inner_productOneHotKet_completeXYProductMixer_eq_prod {m n : ℕ} (β : ℝ)
    (z x : Fin m → Fin n) :
    ⟪productOneHotKet z, completeXYProductMixer m n β (productOneHotKet x)⟫_ℂ =
      ∏ b : Fin m, ⟪qubitOneHotKet (z b), completeXYBlockMixer n β (qubitOneHotKet (x b))⟫_ℂ := by
  rw [completeXYProductMixer_def, inner_productOneHotKet_productLiftOp]

/-- Single-edge two-qubit XY exchange unitary $\exp(-i \frac{\theta}{2} (X_u X_v + Y_u Y_v))$. -/
noncomputable def xyEdgeUnitary {n : ℕ} (e : Sym2 (Fin n)) (θ : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  unitaryEvolutionOp (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e) (θ / 2)

/-- Definitional expansion of `xyEdgeUnitary`. -/
lemma xyEdgeUnitary_def {n : ℕ} (e : Sym2 (Fin n)) (θ : ℝ) : xyEdgeUnitary e θ =
    unitaryEvolutionOp (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e) (θ / 2) := by rfl

/-- At $\theta = 0$, `xyEdgeUnitary e 0` is the identity operator. -/
@[simp] lemma xyEdgeUnitary_zero {n : ℕ} (e : Sym2 (Fin n)) : xyEdgeUnitary e 0 = LinearMap.id := by
  rw [xyEdgeUnitary_def, zero_div, unitaryEvolutionOp_zero]

/-- Every single-edge XY unitary `xyEdgeUnitary e θ` preserves inner products (is unitary). -/
lemma inner_xyEdgeUnitary {n : ℕ} (e : Sym2 (Fin n)) (θ : ℝ) (ψ φ : QubitSpace n) :
    ⟪xyEdgeUnitary e θ ψ, xyEdgeUnitary e θ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [xyEdgeUnitary_def]
  induction e using Sym2.ind with
  | _ u v => exact inner_unitaryEvolutionOp (isSymmetric_xyExchangeOp u v) (θ / 2) ψ φ

/-- Every single-edge XY unitary `xyEdgeUnitary e θ` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_xyEdgeUnitary {n : ℕ} (e : Sym2 (Fin n)) (θ : ℝ) (ψ : QubitSpace n) :
    ‖xyEdgeUnitary e θ ψ‖ = ‖ψ‖ := norm_of_inner_eq (inner_xyEdgeUnitary e θ) ψ

/-- Every single-edge XY unitary `xyEdgeUnitary e θ` preserves `fixedWeightSubspace n k`. -/
lemma xyEdgeUnitary_mapsTo_fixedWeightSubspace {n : ℕ} (e : Sym2 (Fin n)) (θ : ℝ) (k : ℕ) :
    Set.MapsTo (xyEdgeUnitary e θ) (fixedWeightSubspace n k) (fixedWeightSubspace n k) := by
  rw [xyEdgeUnitary_def]
  induction e using Sym2.ind with | _ u v =>
    exact unitaryEvolutionOp_mapsTo_submodule (fixedWeightSubspace n k)
      (fun _ hψ ↦ xyExchangeOp_mapsTo_fixedWeightSubspace u v k hψ) (θ / 2)

/-- Matching-layered $s$-step Trotterized complete-graph XY block mixer. -/
noncomputable def completeXYTrotterBlockMixer (n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  let θ : ℝ := β / ((s : ℝ) * ((n : ℝ) - 1))
  ((order.map fun c ↦
    ((completeGraphMatching n hn c).toList.map fun e ↦ xyEdgeUnitary e θ).foldr
      LinearMap.comp LinearMap.id).foldr LinearMap.comp LinearMap.id) ^ s

/-- Definitional expansion of `completeXYTrotterBlockMixer`. -/
lemma completeXYTrotterBlockMixer_def (n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ) :
    completeXYTrotterBlockMixer n hn order s β =
      let θ : ℝ := β / ((s : ℝ) * ((n : ℝ) - 1))
      ((order.map fun c ↦
        ((completeGraphMatching n hn c).toList.map fun e ↦ xyEdgeUnitary e θ).foldr
          LinearMap.comp LinearMap.id).foldr LinearMap.comp LinearMap.id) ^ s := by rfl

/-- With $0$ Trotter steps, `completeXYTrotterBlockMixer` is the identity operator. -/
@[simp] lemma completeXYTrotterBlockMixer_zero (n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (β : ℝ) :
    completeXYTrotterBlockMixer n hn order 0 β = LinearMap.id := by rfl

private lemma inner_foldr_comp {n : ℕ} (L : List (QubitSpace n →ₗ[ℂ] QubitSpace n))
    (hL : ∀ T ∈ L, ∀ ψ φ, ⟪T ψ, T φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (ψ φ : QubitSpace n) :
    ⟪L.foldr LinearMap.comp LinearMap.id ψ, L.foldr LinearMap.comp LinearMap.id φ⟫_ℂ =
      ⟪ψ, φ⟫_ℂ := by
  induction L with
  | nil => simp
  | cons T L ih =>
    rw [List.foldr_cons, LinearMap.comp_apply, LinearMap.comp_apply, hL T List.mem_cons_self]
    exact ih fun S hS ↦ hL S (List.mem_cons_of_mem T hS)

private lemma mapsTo_foldr_comp {n : ℕ} (W : Set (QubitSpace n))
    (L : List (QubitSpace n →ₗ[ℂ] QubitSpace n)) (hL : ∀ T ∈ L, Set.MapsTo T W W) :
    Set.MapsTo ⇑(L.foldr LinearMap.comp LinearMap.id) W W := by
  induction L with
  | nil => intro ψ hψ; simpa using hψ
  | cons T L ih =>
    intro ψ hψ; rw [List.foldr_cons, LinearMap.comp_apply]
    exact hL T List.mem_cons_self (ih (fun S hS ↦ hL S (List.mem_cons_of_mem T hS)) hψ)

private lemma inner_pow {n : ℕ} (T : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hT : ∀ ψ φ, ⟪T ψ, T φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (s : ℕ) (ψ φ : QubitSpace n) :
    ⟪(T ^ s) ψ, (T ^ s) φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hT, ih]

private lemma mapsTo_pow {n : ℕ} (W : Set (QubitSpace n))
    (T : QubitSpace n →ₗ[ℂ] QubitSpace n) (hT : Set.MapsTo T W W) (s : ℕ) :
    Set.MapsTo ⇑(T ^ s) W W := by
  induction s with
  | zero => intro ψ hψ; simpa using hψ
  | succ s ih => intro ψ hψ; rw [pow_succ', mul_apply_eq_comp]; exact hT (ih hψ)

/-- Every Trotterized complete-graph XY block mixer preserves inner products (is unitary). -/
lemma inner_completeXYTrotterBlockMixer (n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ) (ψ φ : QubitSpace n) :
    ⟪completeXYTrotterBlockMixer n hn order s β ψ,
        completeXYTrotterBlockMixer n hn order s β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [completeXYTrotterBlockMixer_def]
  refine inner_pow _ (fun u v ↦ inner_foldr_comp _ (fun T hT ↦ ?_) u v) s ψ φ
  rcases List.mem_map.mp hT with ⟨c, _, rfl⟩
  refine inner_foldr_comp _ fun S hS ↦ ?_
  rcases List.mem_map.mp hS with ⟨e, _, rfl⟩; exact inner_xyEdgeUnitary e _

/-- Every Trotterized complete-graph XY block mixer preserves the $\ell^2$ norm. -/
@[simp] lemma norm_completeXYTrotterBlockMixer (n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ) (ψ : QubitSpace n) :
    ‖completeXYTrotterBlockMixer n hn order s β ψ‖ = ‖ψ‖ :=
  norm_of_inner_eq (inner_completeXYTrotterBlockMixer n hn order s β) ψ

/-- Every Trotterized complete-graph XY block mixer preserves `fixedWeightSubspace n k`. -/
lemma completeXYTrotterBlockMixer_mapsTo_fixedWeightSubspace (n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ) (k : ℕ) :
    Set.MapsTo (completeXYTrotterBlockMixer n hn order s β)
      (fixedWeightSubspace n k) (fixedWeightSubspace n k) := by
  rw [completeXYTrotterBlockMixer_def]
  refine mapsTo_pow (fixedWeightSubspace n k : Set (QubitSpace n)) _
    (mapsTo_foldr_comp (fixedWeightSubspace n k : Set (QubitSpace n)) _ fun T hT ↦ ?_) s
  rcases List.mem_map.mp hT with ⟨c, _, rfl⟩
  refine mapsTo_foldr_comp (fixedWeightSubspace n k : Set (QubitSpace n)) _ fun S hS ↦ ?_
  rcases List.mem_map.mp hS with ⟨e, _, rfl⟩; exact xyEdgeUnitary_mapsTo_fixedWeightSubspace e _ k

/-- Multi-register product of Trotterized complete-graph XY block mixers on `QubitSpace (m * n)`. -/
noncomputable def completeXYTrotterProductMixer (m n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) :=
  productLiftOp (fun _ : Fin m ↦ completeXYTrotterBlockMixer n hn order s β)

/-- Definitional expansion of `completeXYTrotterProductMixer`. -/
lemma completeXYTrotterProductMixer_def (m n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ) :
    completeXYTrotterProductMixer m n hn order s β =
      productLiftOp (fun _ : Fin m ↦ completeXYTrotterBlockMixer n hn order s β) := by rfl

/-- Every Trotterized complete-graph XY product mixer preserves inner products (is unitary). -/
lemma inner_completeXYTrotterProductMixer (m n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ)
    (ψ φ : QubitSpace (m * n)) :
    ⟪completeXYTrotterProductMixer m n hn order s β ψ,
        completeXYTrotterProductMixer m n hn order s β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [completeXYTrotterProductMixer_def]
  exact inner_productLiftOp (fun _ ↦ inner_completeXYTrotterBlockMixer n hn order s β) ψ φ

/-- Every Trotterized complete-graph XY product mixer preserves the $\ell^2$ norm. -/
@[simp] lemma norm_completeXYTrotterProductMixer (m n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ)
    (ψ : QubitSpace (m * n)) : ‖completeXYTrotterProductMixer m n hn order s β ψ‖ = ‖ψ‖ :=
  norm_of_inner_eq (inner_completeXYTrotterProductMixer m n hn order s β) ψ

/-- Every Trotterized complete-graph XY product mixer preserves `productOneHotSubspace m n`. -/
lemma completeXYTrotterProductMixer_mapsTo_productOneHotSubspace (m n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ) :
    Set.MapsTo (completeXYTrotterProductMixer m n hn order s β)
      (productOneHotSubspace m n) (productOneHotSubspace m n) := by
  rw [completeXYTrotterProductMixer_def]
  exact productLiftOp_mapsTo_productOneHotSubspace
    (fun _ ↦ completeXYTrotterBlockMixer_mapsTo_fixedWeightSubspace n hn order s β 1)

/-- Multi-register one-hot matrix elements of `completeXYTrotterProductMixer` factor blockwise. -/
lemma inner_productOneHotKet_completeXYTrotterProductMixer (m n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (β : ℝ) (z x : Fin m → Fin n) :
    ⟪productOneHotKet z,
        completeXYTrotterProductMixer m n hn order s β (productOneHotKet x)⟫_ℂ =
      ∏ b : Fin m,
        ⟪qubitOneHotKet (z b),
          completeXYTrotterBlockMixer n hn order s β (qubitOneHotKet (x b))⟫_ℂ := by
  rw [completeXYTrotterProductMixer_def, inner_productOneHotKet_productLiftOp]

/-- For any inner-product-preserving operator $U$ mapping `fixedWeightSubspace n 1` into itself,
the squared column amplitudes sum to $1$: $\sum_a \|\langle e_a, U e_c \rangle\|^2 = 1$. -/
theorem sum_norm_sq_inner_qubitOneHotKet_eq_one {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (c : Fin n) :
    ∑ a : Fin n, ‖⟪qubitOneHotKet a, U (qubitOneHotKet c)⟫_ℂ‖ ^ 2 = 1 := by
  have hexp : U (qubitOneHotKet c) =
    ∑ a : Fin n, ⟪qubitOneHotKet a, U (qubitOneHotKet c)⟫_ℂ • qubitOneHotKet a :=
    (eq_sum_qubitOneHotKet_of_mem (hmap (qubitOneHotKet_mem_fixedWeightSubspace c))).trans
      (Finset.sum_congr rfl fun a _ ↦ by rw [← inner_ket_left, ← qubitOneHotKet_def])
  have hinner : ⟪U (qubitOneHotKet c), U (qubitOneHotKet c)⟫_ℂ = 1 := by
    rw [hU, inner_qubitOneHotKet_self]
  have hnormSq : ((∑ a : Fin n, ‖⟪qubitOneHotKet a, U (qubitOneHotKet c)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← hinner]; nth_rw 1 [hexp]; nth_rw 2 [hexp]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_qubitOneHotKet,
      mul_ite, mul_one, mul_zero, Complex.ofReal_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective (by simpa using hnormSq)

/-- For inner-product-preserving $U$ on `QubitSpace n`, $\|\langle e_a, U e_c \rangle\| \le 1$. -/
theorem norm_inner_qubitOneHotKet_le_one {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (a c : Fin n) :
    ‖⟪qubitOneHotKet a, U (qubitOneHotKet c)⟫_ℂ‖ ≤ 1 := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (qubitOneHotKet a) (U (qubitOneHotKet c))
  have hnorm : ‖U (qubitOneHotKet c)‖ = 1 := by rw [norm_of_inner_eq hU, norm_qubitOneHotKet]
  simpa [norm_qubitOneHotKet, hnorm] using hcs

/-- **General One-Hot Column $\ell^1$ Lower Bound**: for any inner-product-preserving operator $U$
mapping `fixedWeightSubspace n 1` into itself, $1 \le \sum_a \|\langle e_a, U e_c \rangle\|$. -/
theorem one_le_sum_norm_inner_qubitOneHotKet {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (c : Fin n) :
    1 ≤ ∑ a : Fin n, ‖⟪qubitOneHotKet a, U (qubitOneHotKet c)⟫_ℂ‖ := by
  rw [← sum_norm_sq_inner_qubitOneHotKet_eq_one U hU hmap c]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h0 : 0 ≤ ‖⟪qubitOneHotKet a, U (qubitOneHotKet c)⟫_ℂ‖ := norm_nonneg _
  have h1 : ‖⟪qubitOneHotKet a, U (qubitOneHotKet c)⟫_ℂ‖ ≤ 1 :=
    norm_inner_qubitOneHotKet_le_one U hU a c
  nlinarith

end ProductMixerTrotterAndColumnBound

section TrotterConvergence

private lemma norm_exp_sub_one_le_exp {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (X : A) :
    ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
  have hexp := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) X (mem_expSeries_eball X)
  have hshift : HasSum (fun k : ℕ ↦ ((Nat.factorial (k + 1) : ℝ)⁻¹ • X ^ (k + 1)))
      (NormedSpace.exp X - 1) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • X ^ n) 1]
    simpa using hexp
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖((Nat.factorial (k + 1) : ℝ)⁻¹ • X ^ (k + 1))‖) :=
    (summable_nat_add_iff 1).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X)
  have hreal_exp : HasSum (fun k : ℕ ↦ ((Nat.factorial (k + 1) : ℝ)⁻¹ • ‖X‖ ^ (k + 1)))
      (Real.exp ‖X‖ - 1) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • ‖X‖ ^ n) 1,
      Real.exp_eq_exp_ℝ]
    simpa using NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) ‖X‖
      (mem_expSeries_eball ‖X‖)
  calc ‖NormedSpace.exp X - 1‖
      = ‖∑' k : ℕ, ((Nat.factorial (k + 1) : ℝ)⁻¹ • X ^ (k + 1))‖ := by rw [hshift.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖((Nat.factorial (k + 1) : ℝ)⁻¹ • X ^ (k + 1))‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ((Nat.factorial (k + 1) : ℝ)⁻¹ • ‖X‖ ^ (k + 1)) := by
      refine hnorm_sum.tsum_le_tsum (fun k ↦ ?_) hreal_exp.summable
      rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos k)) (by positivity)
    _ = Real.exp ‖X‖ - 1 := hreal_exp.tsum_eq

private lemma norm_exp_sub_one_sub_id_le_exp {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (X : A) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖ := by
  have hexp := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) X (mem_expSeries_eball X)
  have hshift : HasSum (fun k : ℕ ↦ ((Nat.factorial (k + 2) : ℝ)⁻¹ • X ^ (k + 2)))
      (NormedSpace.exp X - 1 - X) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • X ^ n) 2]
    simpa [Finset.sum_range_succ, sub_sub, add_comm, add_left_comm, add_assoc] using hexp
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖((Nat.factorial (k + 2) : ℝ)⁻¹ • X ^ (k + 2))‖) :=
    (summable_nat_add_iff 2).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X)
  have hreal_exp : HasSum (fun k : ℕ ↦ ((Nat.factorial (k + 2) : ℝ)⁻¹ • ‖X‖ ^ (k + 2)))
      (Real.exp ‖X‖ - 1 - ‖X‖) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • ‖X‖ ^ n) 2,
      Real.exp_eq_exp_ℝ]
    simpa [Finset.sum_range_succ, sub_sub, add_comm, add_left_comm, add_assoc] using
      NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) ‖X‖ (mem_expSeries_eball ‖X‖)
  calc ‖NormedSpace.exp X - 1 - X‖
      = ‖∑' k : ℕ, ((Nat.factorial (k + 2) : ℝ)⁻¹ • X ^ (k + 2))‖ := by rw [hshift.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖((Nat.factorial (k + 2) : ℝ)⁻¹ • X ^ (k + 2))‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ((Nat.factorial (k + 2) : ℝ)⁻¹ • ‖X‖ ^ (k + 2)) := by
      refine hnorm_sum.tsum_le_tsum (fun k ↦ ?_) hreal_exp.summable
      rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (by positivity)
    _ = Real.exp ‖X‖ - 1 - ‖X‖ := hreal_exp.tsum_eq

private lemma real_exp_sub_one_sub_id_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 - x ≤ x ^ 2 := by
  have hxnorm : ‖x‖ ≤ 1 := by rwa [Real.norm_of_nonneg hx0]
  have h := Real.norm_exp_sub_one_sub_id_le hxnorm
  rw [Real.norm_of_nonneg hx0] at h
  exact (le_abs_self _).trans h

private lemma norm_exp_list_prod_sub_one_le_exp {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (L : List A) :
    ‖(L.map NormedSpace.exp).prod - 1‖ ≤ Real.exp (L.map norm).sum - 1 := by
  induction L with
  | nil => simp
  | cons X xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hsplit : NormedSpace.exp X * (xs.map NormedSpace.exp).prod - 1 =
        (NormedSpace.exp X - 1) * ((xs.map NormedSpace.exp).prod - 1) +
          (NormedSpace.exp X - 1) + ((xs.map NormedSpace.exp).prod - 1) := by noncomm_ring
    have h1 : ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := norm_exp_sub_one_le_exp X
    have ha : 0 ≤ Real.exp ‖X‖ - 1 := sub_nonneg.mpr (Real.one_le_exp (norm_nonneg X))
    have hb : 0 ≤ Real.exp (xs.map norm).sum - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (List.sum_nonneg fun r hr ↦ by
        simp only [List.mem_map] at hr; rcases hr with ⟨Y, _, rfl⟩; exact norm_nonneg Y))
    calc ‖NormedSpace.exp X * (xs.map NormedSpace.exp).prod - 1‖
        ≤ ‖(NormedSpace.exp X - 1) * ((xs.map NormedSpace.exp).prod - 1) +
            (NormedSpace.exp X - 1)‖ + ‖(xs.map NormedSpace.exp).prod - 1‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖(NormedSpace.exp X - 1) * ((xs.map NormedSpace.exp).prod - 1)‖ +
            ‖NormedSpace.exp X - 1‖ + ‖(xs.map NormedSpace.exp).prod - 1‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖NormedSpace.exp X - 1‖ * ‖(xs.map NormedSpace.exp).prod - 1‖ +
            ‖NormedSpace.exp X - 1‖ + ‖(xs.map NormedSpace.exp).prod - 1‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ (Real.exp ‖X‖ - 1) * (Real.exp (xs.map norm).sum - 1) +
            (Real.exp ‖X‖ - 1) + (Real.exp (xs.map norm).sum - 1) := by gcongr
      _ = Real.exp (‖X‖ + (xs.map norm).sum) - 1 := by rw [Real.exp_add]; ring

private lemma norm_exp_list_prod_sub_one_sub_sum_le {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (L : List A) :
    ‖(L.map NormedSpace.exp).prod - 1 - L.sum‖ ≤
      Real.exp (L.map norm).sum - 1 - (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons X xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hsplit : NormedSpace.exp X * (xs.map NormedSpace.exp).prod - 1 - (X + xs.sum) =
        (NormedSpace.exp X - 1 - X) + ((xs.map NormedSpace.exp).prod - 1 - xs.sum) +
          (NormedSpace.exp X - 1) * ((xs.map NormedSpace.exp).prod - 1) := by noncomm_ring
    have ha : 0 ≤ Real.exp ‖X‖ - 1 := sub_nonneg.mpr (Real.one_le_exp (norm_nonneg X))
    have hb : 0 ≤ Real.exp (xs.map norm).sum - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (List.sum_nonneg fun r hr ↦ by
        simp only [List.mem_map] at hr; rcases hr with ⟨Y, _, rfl⟩; exact norm_nonneg Y))
    calc ‖NormedSpace.exp X * (xs.map NormedSpace.exp).prod - 1 - (X + xs.sum)‖
        ≤ ‖(NormedSpace.exp X - 1 - X) + ((xs.map NormedSpace.exp).prod - 1 - xs.sum)‖ +
            ‖(NormedSpace.exp X - 1) * ((xs.map NormedSpace.exp).prod - 1)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖NormedSpace.exp X - 1 - X‖ + ‖(xs.map NormedSpace.exp).prod - 1 - xs.sum‖ +
            ‖NormedSpace.exp X - 1‖ * ‖(xs.map NormedSpace.exp).prod - 1‖ := by
          gcongr
          · exact norm_add_le _ _
          · exact norm_mul_le _ _
      _ ≤ (Real.exp ‖X‖ - 1 - ‖X‖) +
            (Real.exp (xs.map norm).sum - 1 - (xs.map norm).sum) +
            (Real.exp ‖X‖ - 1) * (Real.exp (xs.map norm).sum - 1) := by
          gcongr
          · exact norm_exp_sub_one_sub_id_le_exp X
          · exact norm_exp_sub_one_le_exp X
          · exact norm_exp_list_prod_sub_one_le_exp xs
      _ = Real.exp (‖X‖ + (xs.map norm).sum) - 1 - (‖X‖ + (xs.map norm).sum) := by
          rw [Real.exp_add]; ring

private lemma norm_pow_sub_pow_le {A : Type*} [NormedRing A] [NormOneClass A]
    (U V : A) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (s : ℕ) :
    ‖U ^ s - V ^ s‖ ≤ (s : ℝ) * ‖U - V‖ := by
  have hpow_le : ∀ k : ℕ, ‖U ^ k‖ ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk =>
      calc ‖U ^ (k + 1)‖ = ‖U * U ^ k‖ := by rw [pow_succ']
        _ ≤ ‖U‖ * ‖U ^ k‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul hU ihk (norm_nonneg _) (by positivity)
        _ = 1 := mul_one 1
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', pow_succ']
    have hsplit : U * U ^ s - V * V ^ s = (U - V) * U ^ s + V * (U ^ s - V ^ s) := by noncomm_ring
    calc ‖U * U ^ s - V * V ^ s‖
        = ‖(U - V) * U ^ s + V * (U ^ s - V ^ s)‖ := by rw [hsplit]
      _ ≤ ‖(U - V) * U ^ s‖ + ‖V * (U ^ s - V ^ s)‖ := norm_add_le _ _
      _ ≤ ‖U - V‖ * ‖U ^ s‖ + ‖V‖ * ‖U ^ s - V ^ s‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖U - V‖ * 1 + 1 * ((s : ℝ) * ‖U - V‖) := by have := hpow_le s; gcongr
      _ = ((s + 1 : ℕ) : ℝ) * ‖U - V‖ := by push_cast; ring

private lemma exp_nat_smul_eq_pow {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (H : A) (s : ℕ) (hs : s ≠ 0) :
    NormedSpace.exp H = (NormedSpace.exp ((s : ℝ)⁻¹ • H)) ^ s := by
  have hcomm : ∀ k : ℕ, NormedSpace.exp (((k : ℝ) * (s : ℝ)⁻¹) • H) =
      (NormedSpace.exp ((s : ℝ)⁻¹ • H)) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hcomm1 : Commute (((k : ℝ) * (s : ℝ)⁻¹) • H) ((s : ℝ)⁻¹ • H) :=
        ((Commute.refl H).smul_left _).smul_right _
      calc NormedSpace.exp (((↑(k + 1) : ℝ) * (s : ℝ)⁻¹) • H)
          = NormedSpace.exp (((k : ℝ) * (s : ℝ)⁻¹) • H + (s : ℝ)⁻¹ • H) := by
            congr 1; push_cast; rw [add_mul, one_mul, add_smul]
        _ = NormedSpace.exp (((k : ℝ) * (s : ℝ)⁻¹) • H) * NormedSpace.exp ((s : ℝ)⁻¹ • H) :=
          NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm1
            (mem_expSeries_eball _) (mem_expSeries_eball _)
        _ = (NormedSpace.exp ((s : ℝ)⁻¹ • H)) ^ (k + 1) := by rw [ih, pow_succ]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  have h1 := hcomm s
  rw [mul_inv_cancel₀ hs0, one_smul] at h1
  exact h1

private lemma list_map_smul_sum {A : Type*} [AddCommMonoid A] [Module ℝ A] (r : ℝ) (L : List A) :
    (L.map (r • ·)).sum = r • L.sum := by
  induction L with
  | nil => simp
  | cons X xs ih => simp [smul_add, ih]

private lemma list_map_norm_smul_sum {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (r : ℝ) (hr : 0 ≤ r) (L : List A) :
    ((L.map (r • ·)).map norm).sum = r * (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons X xs ih =>
    simp only [List.map_cons, List.sum_cons, norm_smul, Real.norm_of_nonneg hr, mul_add]
    rw [ih]

private lemma norm_list_sum_le_sum_norm {A : Type*} [SeminormedAddCommGroup A] (L : List A) :
    ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons X xs ih =>
    simp only [List.sum_cons, List.map_cons]; exact (norm_add_le _ _).trans (by gcongr)

private lemma tendsto_list_prod_exp_pow {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (L : List A)
    (hstep : ∀ s : ℕ, s ≠ 0 → ‖(L.map fun X ↦ NormedSpace.exp ((s : ℝ)⁻¹ • X)).prod‖ ≤ 1)
    (hnorm_exact : ∀ s : ℕ, s ≠ 0 → ‖NormedSpace.exp ((s : ℝ)⁻¹ • L.sum)‖ ≤ 1) :
    Filter.Tendsto (fun s : ℕ ↦ ((L.map fun X ↦ NormedSpace.exp ((s : ℝ)⁻¹ • X)).prod) ^ s)
      Filter.atTop (nhds (NormedSpace.exp L.sum)) := by
  let M : ℝ := (L.map norm).sum
  have hM : 0 ≤ M := List.sum_nonneg fun r hr ↦ by
    simp only [List.mem_map] at hr; rcases hr with ⟨X, _, rfl⟩; exact norm_nonneg X
  have hH : ‖L.sum‖ ≤ M := norm_list_sum_le_sum_norm L
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := exists_nat_gt (max M (2 * M ^ 2 / ε))
  refine ⟨max S 1, fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := (le_max_right S 1).trans hs
  have hs0 : s ≠ 0 := Nat.pos_iff_ne_zero.mp hs1
  have hs_real : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hM_le_s : M ≤ s :=
    (le_max_left M _).trans (hS.le.trans (Nat.cast_le.mpr ((le_max_left S 1).trans hs)))
  have h_inv_nonneg : 0 ≤ (s : ℝ)⁻¹ := by positivity
  have hM_div_le_one : (s : ℝ)⁻¹ * M ≤ 1 := by
    rw [inv_mul_le_iff₀ hs_real, mul_one]; exact hM_le_s
  have hH_div_le_one : ‖(s : ℝ)⁻¹ • L.sum‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg h_inv_nonneg]
    exact (mul_le_mul_of_nonneg_left hH h_inv_nonneg).trans hM_div_le_one
  let U := (L.map fun X ↦ NormedSpace.exp ((s : ℝ)⁻¹ • X)).prod
  let V := NormedSpace.exp ((s : ℝ)⁻¹ • L.sum)
  have hU_le : ‖U‖ ≤ 1 := hstep s hs0
  have hV_le : ‖V‖ ≤ 1 := hnorm_exact s hs0
  have h_diff1 : ‖U - 1 - (s : ℝ)⁻¹ • L.sum‖ ≤ ((s : ℝ)⁻¹ * M) ^ 2 := by
    have hmap_comp : (L.map fun X ↦ NormedSpace.exp ((s : ℝ)⁻¹ • X)) =
        ((L.map ((s : ℝ)⁻¹ • ·)).map NormedSpace.exp) := by simp [List.map_map]
    have h_sum_scaled : (L.map ((s : ℝ)⁻¹ • ·)).sum = (s : ℝ)⁻¹ • L.sum := list_map_smul_sum _ L
    have h_norm_scaled : ((L.map ((s : ℝ)⁻¹ • ·)).map norm).sum = (s : ℝ)⁻¹ * M :=
      list_map_norm_smul_sum _ h_inv_nonneg L
    calc ‖U - 1 - (s : ℝ)⁻¹ • L.sum‖
        = ‖((L.map ((s : ℝ)⁻¹ • ·)).map NormedSpace.exp).prod - 1 -
            (L.map ((s : ℝ)⁻¹ • ·)).sum‖ := by dsimp only [U]; rw [hmap_comp, h_sum_scaled]
      _ ≤ Real.exp ((L.map ((s : ℝ)⁻¹ • ·)).map norm).sum - 1 -
            ((L.map ((s : ℝ)⁻¹ • ·)).map norm).sum := norm_exp_list_prod_sub_one_sub_sum_le _
      _ = Real.exp ((s : ℝ)⁻¹ * M) - 1 - (s : ℝ)⁻¹ * M := by rw [h_norm_scaled]
      _ ≤ ((s : ℝ)⁻¹ * M) ^ 2 :=
        real_exp_sub_one_sub_id_le_sq (mul_nonneg h_inv_nonneg hM) hM_div_le_one
  have h_diff2 : ‖V - 1 - (s : ℝ)⁻¹ • L.sum‖ ≤ ((s : ℝ)⁻¹ * M) ^ 2 := by
    have h0 : 0 ≤ ‖(s : ℝ)⁻¹ • L.sum‖ := norm_nonneg _
    have h1 := norm_exp_sub_one_sub_id_le_exp ((s : ℝ)⁻¹ • L.sum)
    have h2 := real_exp_sub_one_sub_id_le_sq h0 hH_div_le_one
    have h3 : ‖(s : ℝ)⁻¹ • L.sum‖ ^ 2 ≤ ((s : ℝ)⁻¹ * M) ^ 2 := by
      have hsub : ‖(s : ℝ)⁻¹ • L.sum‖ ≤ (s : ℝ)⁻¹ * M := by
        rw [norm_smul, Real.norm_of_nonneg h_inv_nonneg]
        exact mul_le_mul_of_nonneg_left hH h_inv_nonneg
      exact pow_le_pow_left₀ h0 hsub 2
    exact h1.trans (h2.trans h3)
  have h_UV : ‖U - V‖ ≤ 2 * ((s : ℝ)⁻¹ * M) ^ 2 := by
    have hsplit : U - V = (U - 1 - (s : ℝ)⁻¹ • L.sum) - (V - 1 - (s : ℝ)⁻¹ • L.sum) := by abel
    calc ‖U - V‖ = ‖(U - 1 - (s : ℝ)⁻¹ • L.sum) - (V - 1 - (s : ℝ)⁻¹ • L.sum)‖ := by rw [hsplit]
      _ ≤ ‖U - 1 - (s : ℝ)⁻¹ • L.sum‖ + ‖V - 1 - (s : ℝ)⁻¹ • L.sum‖ := norm_sub_le _ _
      _ ≤ ((s : ℝ)⁻¹ * M) ^ 2 + ((s : ℝ)⁻¹ * M) ^ 2 := add_le_add h_diff1 h_diff2
      _ = 2 * ((s : ℝ)⁻¹ * M) ^ 2 := by ring
  rw [dist_eq_norm, exp_nat_smul_eq_pow L.sum s hs0]
  have h_pow : ‖U ^ s - V ^ s‖ ≤ (s : ℝ) * ‖U - V‖ := norm_pow_sub_pow_le U V hU_le hV_le s
  have h_bound : (s : ℝ) * (2 * ((s : ℝ)⁻¹ * M) ^ 2) = 2 * M ^ 2 / (s : ℝ) := by field_simp
  have h_lt : 2 * M ^ 2 / (s : ℝ) < ε := by
    have hs_gt : 2 * M ^ 2 / ε < (s : ℝ) :=
      (le_max_right M _).trans_lt (hS.trans_le (Nat.cast_le.mpr ((le_max_left S 1).trans hs)))
    rw [div_lt_iff₀ hs_real]; rw [div_lt_iff₀ hε] at hs_gt; linarith
  exact (h_pow.trans (mul_le_mul_of_nonneg_left h_UV hs_real.le)).trans_lt (h_bound ▸ h_lt)

private lemma foldr_comp_toCLM_eq_prod {n : ℕ} (L : List (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
    (L.foldr LinearMap.comp LinearMap.id).toContinuousLinearMap =
      (L.map LinearMap.toContinuousLinearMap).prod := by
  induction L with
  | nil => ext1 ψ; rfl
  | cons T xs ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    ext1 ψ
    change T ((xs.foldr LinearMap.comp LinearMap.id) ψ) =
      T ((xs.map LinearMap.toContinuousLinearMap).prod ψ)
    rw [← LinearMap.coe_toContinuousLinearMap' (xs.foldr LinearMap.comp LinearMap.id), ih]

private lemma clm_pow_eq_toCLM_pow {n : ℕ} (T : QubitSpace n →ₗ[ℂ] QubitSpace n) (s : ℕ) :
    (T ^ s).toContinuousLinearMap = T.toContinuousLinearMap ^ s := by
  induction s with
  | zero => ext1 ψ; rfl
  | succ s ih =>
    rw [pow_succ', pow_succ']
    ext1 ψ
    change T ((T ^ s) ψ) = T.toContinuousLinearMap ((T.toContinuousLinearMap ^ s) ψ)
    rw [← LinearMap.coe_toContinuousLinearMap' (T ^ s), ih]; rfl

private lemma clm_norm_le_one_of_inner {n : ℕ} (T : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hT : ∀ ψ φ, ⟪T ψ, T φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) : ‖T.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  have hnorm : ‖T ψ‖ = ‖ψ‖ := norm_of_inner_eq hT ψ
  change ‖T ψ‖ ≤ 1 * ‖ψ‖
  rw [hnorm, one_mul]

private lemma step_prod_eq_trotter_step {n : ℕ} (hn1 : 1 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n))) (s : ℕ) (hs0 : s ≠ 0) (β : ℝ) :
    let a : ℂ := -Complex.I * ((β / (2 * ((n : ℝ) - 1)) : ℝ) : ℂ)
    let baseHs : List (QubitSpace n →L[ℂ] QubitSpace n) :=
      order.flatMap fun c ↦
        (completeGraphMatching n hn1 c).toList.map fun e ↦
          (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e).toContinuousLinearMap
    let Hs : List (QubitSpace n →L[ℂ] QubitSpace n) := baseHs.map (a • ·)
    (Hs.map fun X ↦ NormedSpace.exp ((s : ℝ)⁻¹ • X)).prod =
      ((order.map fun c ↦
        ((completeGraphMatching n hn1 c).toList.map fun e ↦
          xyEdgeUnitary e (β / ((s : ℝ) * ((n : ℝ) - 1)))).foldr
          LinearMap.comp LinearMap.id).foldr LinearMap.comp LinearMap.id).toContinuousLinearMap :=
  by
  intro a baseHs Hs
  have hs0' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
  have h_edge : ∀ e : Sym2 (Fin n),
      NormedSpace.exp ((s : ℝ)⁻¹ •
          (a • (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e).toContinuousLinearMap)) =
        (xyEdgeUnitary e (β / ((s : ℝ) * ((n : ℝ) - 1)))).toContinuousLinearMap := fun e ↦ by
    rw [xyEdgeUnitary_def, unitaryEvolutionOp_def]
    have heq_clm :
        (s : ℝ)⁻¹ • (a • (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e).toContinuousLinearMap) =
          (-Complex.I * ((β / ((s : ℝ) * ((n : ℝ) - 1)) / 2 : ℝ) : ℂ)) •
            (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e).toContinuousLinearMap := by
      ext1 ψ
      simp only [smul_apply]
      change ((s : ℝ)⁻¹ : ℝ) • (a • (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e) ψ) =
        (-Complex.I * ((β / ((s : ℝ) * ((n : ℝ) - 1)) / 2 : ℝ) : ℂ)) •
          (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e) ψ
      rw [← Complex.coe_smul, smul_smul]; congr 1
      dsimp only [a]; push_cast; field_simp
    rw [heq_clm]; rfl
  rw [foldr_comp_toCLM_eq_prod]
  dsimp only [Hs, baseHs]
  induction order with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, foldr_comp_toCLM_eq_prod]
    rw [ih]
    congr 1
    simp only [List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left fun e _ ↦ h_edge e

private lemma baseHs_sum_eq {n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) :
    let hn1 : 1 ≤ n := by omega
    let baseHs : List (QubitSpace n →L[ℂ] QubitSpace n) :=
      order.flatMap fun c ↦
        (completeGraphMatching n hn1 c).toList.map fun e ↦
          (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e).toContinuousLinearMap
    baseHs.sum = (completeXYHamiltonian n).toContinuousLinearMap := by
  intro hn1 baseHs
  have h1 : baseHs.sum =
      (order.map fun c ↦
        ∑ e ∈ completeGraphMatching n hn1 c,
          (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e).toContinuousLinearMap).sum := by
    dsimp only [baseHs]
    clear hnd hmem
    induction order with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons]
      rw [ih]
      congr 1
      rw [← Finset.sum_map_toList (completeGraphMatching n hn1 c)
        (fun e ↦ (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e).toContinuousLinearMap)]
  rw [h1, ← List.sum_toFinset _ hnd]
  have huniv : order.toFinset = Finset.univ := by ext c; simp [hmem c]
  rw [huniv, ← Finset.sum_biUnion (fun c₁ _ c₂ _ hne ↦
    disjoint_completeGraphMatching_of_ne hn1 hne), biUnion_completeGraphMatching_eq_edgeFinset]
  rw [completeXYHamiltonian_def, xyGraphHamiltonian_def]
  ext1 ψ; simp

/-- **First-Order Lie--Trotter Convergence for `completeXYTrotterBlockMixer`**: for $n \ge 2$ and
any duplicate-free ordering covering all edge colors of $K_n$, the Trotterized block mixer
converges in operator norm to `completeXYBlockMixer n β` as $s \to \infty$. -/
theorem tendsto_completeXYTrotterBlockMixer {n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) (β : ℝ) :
    Filter.Tendsto
      (fun s : ℕ ↦ (completeXYTrotterBlockMixer n (by omega) order s β).toContinuousLinearMap)
      Filter.atTop (nhds (completeXYBlockMixer n β).toContinuousLinearMap) := by
  have hn1 : 1 ≤ n := by omega
  let a : ℂ := -Complex.I * ((β / (2 * ((n : ℝ) - 1)) : ℝ) : ℂ)
  let baseHs : List (QubitSpace n →L[ℂ] QubitSpace n) :=
    order.flatMap fun c ↦
      (completeGraphMatching n hn1 c).toList.map fun e ↦
        (Sym2.lift ⟨xyExchangeOp, xyExchangeOp_comm⟩ e).toContinuousLinearMap
  let Hs : List (QubitSpace n →L[ℂ] QubitSpace n) := baseHs.map (a • ·)
  have hsum_eq : Hs.sum = (-Complex.I * ((β / 2 : ℝ) : ℂ)) •
      (normalizedCompleteXYHamiltonian n).toContinuousLinearMap := by
    dsimp only [Hs]
    have hmap_sum : (baseHs.map (a • ·)).sum = a • baseHs.sum := by
      have hgen : ∀ L : List (QubitSpace n →L[ℂ] QubitSpace n), (L.map (a • ·)).sum = a • L.sum :=
        fun L ↦ by
          induction L with
          | nil => simp
          | cons T xs ih => simp [smul_add, ih]
      exact hgen baseHs
    rw [hmap_sum, baseHs_sum_eq hn order hnd hmem]
    ext1 ψ
    change a • (completeXYHamiltonian n ψ) =
      (-Complex.I * ((β / 2 : ℝ) : ℂ)) • normalizedCompleteXYHamiltonian n ψ
    rw [normalizedCompleteXYHamiltonian_def, LinearMap.smul_apply, smul_smul]
    congr 1
    have hn_real2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn1_ne : ((n : ℂ) - 1) ≠ 0 := by exact_mod_cast (by linarith : (n : ℝ) - 1 ≠ 0)
    dsimp only [a]; push_cast; field_simp
  have hstep : ∀ s : ℕ, s ≠ 0 →
      ‖(Hs.map fun X ↦ NormedSpace.exp ((s : ℝ)⁻¹ • X)).prod‖ ≤ 1 := fun s hs0 ↦ by
    rw [step_prod_eq_trotter_step hn1 order s hs0 β]
    refine clm_norm_le_one_of_inner _ (fun u v ↦ ?_)
    refine inner_foldr_comp _ (fun T hT ↦ ?_) u v
    rcases List.mem_map.mp hT with ⟨c, _, rfl⟩
    refine inner_foldr_comp _ (fun S hS ↦ ?_)
    rcases List.mem_map.mp hS with ⟨e, _, rfl⟩
    exact inner_xyEdgeUnitary e _
  have hnorm_exact : ∀ s : ℕ, s ≠ 0 →
      ‖NormedSpace.exp ((s : ℝ)⁻¹ • Hs.sum)‖ ≤ 1 := fun s _ ↦ by
    have heq_unitary : NormedSpace.exp ((s : ℝ)⁻¹ • Hs.sum) =
        (completeXYBlockMixer n ((s : ℝ)⁻¹ * β)).toContinuousLinearMap := by
      rw [hsum_eq, completeXYBlockMixer_def, unitaryEvolutionOp_def]
      have hsmul : (s : ℝ)⁻¹ • ((-Complex.I * ((β / 2 : ℝ) : ℂ)) •
            (normalizedCompleteXYHamiltonian n).toContinuousLinearMap) =
          (-Complex.I * ((((s : ℝ)⁻¹ * β / 2 : ℝ) : ℂ))) •
            (normalizedCompleteXYHamiltonian n).toContinuousLinearMap := by
        ext1 ψ
        simp only [smul_apply]
        change ((s : ℝ)⁻¹ : ℝ) • ((-Complex.I * ((β / 2 : ℝ) : ℂ)) •
            normalizedCompleteXYHamiltonian n ψ) =
          (-Complex.I * (((s : ℝ)⁻¹ * β / 2 : ℝ) : ℂ)) •
            normalizedCompleteXYHamiltonian n ψ
        rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
      rw [hsmul]; rfl
    rw [heq_unitary]
    exact clm_norm_le_one_of_inner _ (inner_completeXYBlockMixer n ((s : ℝ)⁻¹ * β))
  have htend := tendsto_list_prod_exp_pow Hs hstep hnorm_exact
  have hexp_eq : NormedSpace.exp Hs.sum = (completeXYBlockMixer n β).toContinuousLinearMap := by
    rw [hsum_eq, completeXYBlockMixer_def, unitaryEvolutionOp_def]; rfl
  rw [hexp_eq] at htend
  refine htend.congr' (Filter.eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  have hs0 : s ≠ 0 := by omega
  rw [step_prod_eq_trotter_step hn1 order s hs0 β, ← clm_pow_eq_toCLM_pow]
  rfl

/-- Matrix-element Lie--Trotter convergence: for $n \ge 2$ and any valid edge-coloring ordering,
$\langle e_a, U_{\mathrm{Trot}}(n, \sigma, s, \beta) e_c \rangle \to
\langle e_a, U_{\mathrm{block}}(n, \beta) e_c \rangle$ as $s \to \infty$. -/
theorem tendsto_inner_qubitOneHotKet_completeXYTrotterBlockMixer {n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) (β : ℝ) (a c : Fin n) :
    Filter.Tendsto (fun s : ℕ ↦
        ⟪qubitOneHotKet a, completeXYTrotterBlockMixer n (by omega) order s β (qubitOneHotKet c)⟫_ℂ)
      Filter.atTop (nhds ⟪qubitOneHotKet a, completeXYBlockMixer n β (qubitOneHotKet c)⟫_ℂ) := by
  have ht := tendsto_completeXYTrotterBlockMixer hn order hnd hmem β
  have hev : Filter.Tendsto (fun T : QubitSpace n →L[ℂ] QubitSpace n ↦ T (qubitOneHotKet c))
      (nhds (completeXYBlockMixer n β).toContinuousLinearMap)
      (nhds ((completeXYBlockMixer n β).toContinuousLinearMap (qubitOneHotKet c))) :=
    (ContinuousLinearMap.apply ℂ (QubitSpace n) (qubitOneHotKet c)).continuous.tendsto _
  have hinner : Filter.Tendsto (fun ψ : QubitSpace n ↦ ⟪qubitOneHotKet a, ψ⟫_ℂ)
      (nhds ((completeXYBlockMixer n β).toContinuousLinearMap (qubitOneHotKet c)))
      (nhds ⟪qubitOneHotKet a, completeXYBlockMixer n β (qubitOneHotKet c)⟫_ℂ) :=
    (continuous_const.inner continuous_id).tendsto _
  exact hinner.comp (hev.comp ht)

end TrotterConvergence

section Witnesses

/-- Concrete spectral witness on `QubitSpace 4`: `uniformOneHotState 4` is a unit eigenvector of
`normalizedCompleteXYHamiltonian 4` with eigenvalue $2$, and every deviation vector
$|e_q\rangle - \frac{1}{2} |W_4\rangle$ is nonzero with eigenvalue $-\frac{2}{3}$. -/
theorem witness_normalizedCompleteXYHamiltonian_fin_four :
    IsNormalizedState (uniformOneHotState 4) ∧
      normalizedCompleteXYHamiltonian 4 (uniformOneHotState 4) = (2 : ℂ) • uniformOneHotState 4 ∧
      ∀ q : Fin 4, qubitOneHotKet q - ((1 / 2 : ℝ) : ℂ) • uniformOneHotState 4 ≠ 0 ∧
        normalizedCompleteXYHamiltonian 4
            (qubitOneHotKet q - ((1 / 2 : ℝ) : ℂ) • uniformOneHotState 4) =
          ((-2 / 3 : ℝ) : ℂ) • (qubitOneHotKet q - ((1 / 2 : ℝ) : ℂ) • uniformOneHotState 4) := by
  have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨isNormalizedState_uniformOneHotState (by decide),
    normalizedCompleteXYHamiltonian_uniformOneHotState (by decide), fun q ↦ ⟨?_, ?_⟩⟩
  · intro hzero; have hin := congrArg (fun ψ ↦ ⟪qubitOneHotKet q, ψ⟫_ℂ) hzero
    simp only [inner_sub_right, inner_smul_right, inner_qubitOneHotKet_self,
      inner_qubitOneHotKet_uniformOneHotState, inner_zero_right, hsqrt4] at hin
    norm_num at hin
  · have hdev := normalizedCompleteXYHamiltonian_oneHotDev (n := 4) (by decide) q
    rw [hsqrt4, show (-2 / ((4 : ℕ) - 1 : ℝ) : ℝ) = -2 / 3 by norm_num] at hdev; exact hdev

/-- Concrete non-vacuity witness for Trotterized complete-graph XY mixers and the one-hot column
$\ell^1$ lower bound on `QubitSpace 3`. -/
theorem witness_completeXYTrotterBlockMixer_fin_three :
    let order : List (Fin (completeGraphChromaticIndex 3)) :=
      List.finRange (completeGraphChromaticIndex 3)
    ∀ (s : ℕ) (β : ℝ) (c : Fin 3),
      1 ≤ ∑ a : Fin 3,
        ‖⟪qubitOneHotKet a,
          completeXYTrotterBlockMixer 3 (by decide) order s β (qubitOneHotKet c)⟫_ℂ‖ := by
  intro order s β c
  exact one_le_sum_norm_inner_qubitOneHotKet
    (completeXYTrotterBlockMixer 3 (by decide) order s β)
    (inner_completeXYTrotterBlockMixer 3 (by decide) order s β)
    (completeXYTrotterBlockMixer_mapsTo_fixedWeightSubspace 3 (by decide) order s β 1) c

end Witnesses

end QuantumInformation
