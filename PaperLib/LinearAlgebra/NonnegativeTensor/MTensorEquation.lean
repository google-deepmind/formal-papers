module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Inverse

import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Z-Tensor and Nonsingular M-Tensor Equations over the Nonnegative Orthant

Reusable finite-dimensional theory of multilinear systems `contract A x = b` (`𝒜 x^{m-1} = b`)
for `Z`-tensors and nonsingular `M`-tensors (`2 ≤ m`) over `ℝ` (Ding–Qi–Wei 2013; Ding–Wei 2016;
Liu–Li–Vong 2018), extending `PaperLib.LinearAlgebra.NonnegativeTensor.Inverse`:

1. **Z- and M-tensor structural API**: off-diagonal nonpositivity, diagonal-minus-nonnegative
   decomposition `A = D - B`, principal subtensor and reindexing preservation, and Z-matrix
   inheritance for the majorization matrix `A.majorizationMatrix`.
2. **Ding–Qi–Wei (2013) characterization and principal inheritance**: a `Z`-tensor `A` (`2 ≤ m`)
   is a nonsingular `M`-tensor iff `∃ x ∈ posOrthant V, ∀ i, 0 < contract A x i`; consequences
   include strict diagonal positivity, closure under all principal subtensors `A.subtensor I`,
   upward closure among `Z`-tensors, and `A.majorizationMatrix.IsNonsingularMMatrix` (Liu–Li–Vong
   2018).
3. **Comparison, positivity, uniqueness, and solvability**: positivity of nonnegative vectors with
   positive contraction, ratio-maximum comparison `contract A x ≤ contract A y → x ≤ y` against
   positive `y` with `0 < contract A y`, uniqueness for `contract A x = b` with `b > 0`, trivial
   kernel in `nonnegOrthant V` when `b = 0`, and unique solvability for every `b ∈ posOrthant V`.
4. **Concrete `Fin 2` sharpness witnesses**: an order-3 nonsingular `M`-tensor on `Fin 2` having a
   unique nonnegative solution for `b = ![3, 1]` yet two nonnegative solutions for `b = ![0, 1]`,
   and a `Z`-tensor with positive diagonal annihilating `![1, 1]` (not a nonsingular `M`-tensor).

## Main declarations

* `Hypermatrix.IsZTensor.offDiag_nonpos`, `Hypermatrix.IsZTensor.exists_diagonal_sub`,
  `Hypermatrix.IsZTensor.subtensor`, `Hypermatrix.IsZTensor.reindex`,
  `Hypermatrix.isZTensor_reindex_iff`, `Hypermatrix.isMTensor_reindex_iff`,
  `Hypermatrix.isNonsingularMTensor_reindex_iff`,
  `Hypermatrix.IsZTensor.majorizationMatrix_isZMatrix`.
* `Hypermatrix.isNonsingularMTensor_iff_exists_pos_contract_pos`,
  `Hypermatrix.IsNonsingularMTensor.diag_pos`, `Hypermatrix.IsNonsingularMTensor.subtensor`,
  `Hypermatrix.IsNonsingularMTensor.of_isZTensor_of_le`,
  `Hypermatrix.IsNonsingularMTensor.majorizationMatrix_isNonsingularMMatrix`,
  `Hypermatrix.IsNonsingularMTensor.exists_pos_contract_pos_ge`.
* `Hypermatrix.IsZTensor.pos_of_contract_pos_of_nonneg`,
  `Hypermatrix.IsZTensor.le_of_contract_le_of_pos`,
  `Hypermatrix.IsZTensor.eq_of_contract_eq_of_pos`,
  `Hypermatrix.IsNonsingularMTensor.eq_zero_of_contract_eq_zero`,
  `Hypermatrix.IsNonsingularMTensor.existsUnique_pos_solution_of_pos`,
  `Hypermatrix.IsNonsingularMTensor.existsUnique_nonneg_solution_of_pos`.
* `Hypermatrix.mTensorWitnessFinTwo`,
  `Hypermatrix.exists_isNonsingularMTensor_finTwo_nonunique_nonneg_of_not_pos`,
  `Hypermatrix.exists_isZTensor_not_isNonsingularMTensor_finTwo`.

## References

* Chun-Hua Guo, *Computing the extremal nonnegative solutions of the M-tensor equation with a
  nonnegative right side vector*, arXiv:2210.15171 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped BigOperators Matrix Topology

namespace Hypermatrix

private lemma prod_le_prod_mte {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma contract_mono_vec_mte {r : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix r V ℝ}
    (hNonneg : A.IsNonneg) {x y : V → ℝ} (hx : x ∈ nonnegOrthant V) (hxy : ∀ i, x i ≤ y i)
    (i : V) : contract A x i ≤ contract A y i := by
  cases r with
  | zero => simp
  | succ k =>
    refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hNonneg _)
    exact prod_le_prod_mte (fun j _ ↦ hx (m j)) (fun j _ ↦ hxy (m j))

private lemma coord_le_one_mte {r : ℕ} {V : Type*} [Fintype V] (hr : 1 ≤ r)
    {x : V → ℝ} (hx : x ∈ unitSphereNonneg r V) (i : V) : x i ≤ 1 := by
  have hpow : x i ^ r ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx.1 j) r) (Finset.mem_univ i)).trans_eq hx.2
  by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by omega : r ≠ 0)]

private lemma exists_coord_ne_zero_mte {V R : Type*} [Zero R] {x : V → R} (hx : x ≠ 0) :
    ∃ i : V, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma spectralRadius_zero_isEmpty {m : ℕ} {V : Type*} [Fintype V] [IsEmpty V]
    (B : Hypermatrix m V ℝ) : B.spectralRadius = 0 := by
  rw [spectralRadius_def]
  have hS : { t : ℝ | ∃ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex B) μ ∧ t = ‖μ‖ } = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro μ ⟨z, hz, _⟩ _
    exact hz (Subsingleton.elim z 0)
  rw [hS, Real.sSup_empty]

/-! ### Section 1: Structural Z- and M-tensor API -/

section StructuralAPI

variable {m : ℕ} {V W : Type*}

/-- Every entry of a `Z`-tensor with two distinct mode coordinates is nonpositive. -/
theorem IsZTensor.offDiag_nonpos {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {idx : Fin m → V} {j k : Fin m} (hjk : idx j ≠ idx k) : A idx ≤ 0 :=
  hA idx fun h ↦ hjk (h j k)

/-- Diagonal-minus-nonnegative decomposition of a `Z`-tensor (`1 ≤ m`):
`A = diagonalTensor m (fun i ↦ A fun _ ↦ i) - B` with `B.IsNonneg`. -/
theorem IsZTensor.exists_diagonal_sub [DecidableEq V] (hm : 1 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) :
    ∃ B : Hypermatrix m V ℝ,
      B.IsNonneg ∧ A = diagonalTensor m (fun i ↦ A fun _ ↦ i) - B := by
  let d : V → ℝ := fun i ↦ A fun _ ↦ i
  refine ⟨diagonalTensor m d - A, fun idx ↦ ?_, by ext idx; simp [d]⟩
  rw [Pi.sub_apply, sub_nonneg]
  by_cases hall : ∀ j k : Fin m, idx j = idx k
  · have hidx : idx = fun _ ↦ idx ⟨0, hm⟩ := funext fun j ↦ hall j ⟨0, hm⟩
    rw [hidx, diagonalTensor_const hm d (idx ⟨0, hm⟩)]
  · obtain ⟨j, k, hjk⟩ : ∃ j k : Fin m, idx j ≠ idx k := by push Not at hall; exact hall
    rw [diagonalTensor_apply_of_ne d hjk]
    exact hA.offDiag_nonpos hjk

/-- Principal subtensors inherit `IsZTensor`. -/
theorem IsZTensor.subtensor {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) (I : Set V) :
    (A.subtensor I).IsZTensor := by
  intro idx hne
  exact hA (Subtype.val ∘ idx) fun h ↦ hne fun j k ↦ Subtype.ext (h j k)

/-- Bijective reindexing preserves `IsZTensor`. -/
theorem IsZTensor.reindex (e : W ≃ V) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) :
    (A.reindex e).IsZTensor := by
  intro idx hne
  exact hA (e ∘ idx) fun h ↦ hne fun j k ↦ e.injective (h j k)

/-- Bijective reindexing preserves and reflects `IsZTensor`. -/
theorem isZTensor_reindex_iff (e : W ≃ V) (A : Hypermatrix m V ℝ) :
    (A.reindex e).IsZTensor ↔ A.IsZTensor :=
  ⟨fun h ↦ by simpa using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- Bijective reindexing preserves and reflects `IsMTensor`. -/
theorem isMTensor_reindex_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : W ≃ V) (A : Hypermatrix m V ℝ) : (A.reindex e).IsMTensor ↔ A.IsMTensor := by
  constructor
  · rintro ⟨s, B, hB, hρ, hEq⟩
    refine ⟨s, B.reindex e.symm, (isNonneg_reindex_iff e.symm B).mpr hB,
      (spectralRadius_reindex e.symm B).symm ▸ hρ, ?_⟩
    have hA : A = (A.reindex e).reindex e.symm := by simp
    rw [hA, hEq]
    ext idx
    simp
  · rintro ⟨s, B, hB, hρ, rfl⟩
    refine ⟨s, B.reindex e, (isNonneg_reindex_iff e B).mpr hB,
      (spectralRadius_reindex e B).symm ▸ hρ, ?_⟩
    ext idx
    simp

/-- Bijective reindexing preserves and reflects `IsNonsingularMTensor`. -/
theorem isNonsingularMTensor_reindex_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : W ≃ V) (A : Hypermatrix m V ℝ) :
    (A.reindex e).IsNonsingularMTensor ↔ A.IsNonsingularMTensor := by
  constructor
  · rintro ⟨s, B, hB, hρ, hEq⟩
    refine ⟨s, B.reindex e.symm, (isNonneg_reindex_iff e.symm B).mpr hB,
      (spectralRadius_reindex e.symm B).symm ▸ hρ, ?_⟩
    have hA : A = (A.reindex e).reindex e.symm := by simp
    rw [hA, hEq]
    ext idx
    simp
  · rintro ⟨s, B, hB, hρ, rfl⟩
    refine ⟨s, B.reindex e, (isNonneg_reindex_iff e B).mpr hB,
      (spectralRadius_reindex e B).symm ▸ hρ, ?_⟩
    ext idx
    simp

/-- The majorization matrix of a `Z`-tensor of order `2 ≤ m` is a `Z`-matrix. -/
theorem IsZTensor.majorizationMatrix_isZMatrix (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) : A.majorizationMatrix.IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  rw [majorizationMatrix_apply]
  have h01 : majorizationIdx m i j ⟨0, by omega⟩ ≠ majorizationIdx m i j ⟨1, by omega⟩ := by
    simpa [majorizationIdx_apply] using hij
  exact hA.offDiag_nonpos h01

end StructuralAPI

/-! ### Section 2: Ding–Qi–Wei characterization, subtensors, and majorization M-matrix -/

section DingQiWei

variable {m : ℕ} {V : Type*} [Fintype V]

/-- **Ding–Qi–Wei (2013) characterization**: a `Z`-tensor `A` of order `2 ≤ m` is a nonsingular
`M`-tensor if and only if there exists a strictly positive vector `x ∈ posOrthant V` such that
`contract A x` is strictly positive coordinatewise. -/
theorem isNonsingularMTensor_iff_exists_pos_contract_pos [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) :
    A.IsNonsingularMTensor ↔ ∃ x ∈ posOrthant V, ∀ i : V, 0 < contract A x i := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · constructor
    · intro _; exact ⟨fun i ↦ (IsEmpty.false i).elim, fun i ↦ (IsEmpty.false i).elim,
        fun i ↦ (IsEmpty.false i).elim⟩
    · intro _
      refine ⟨1, 0, isNonneg_zero, ?_,
        funext fun idx ↦ (IsEmpty.false (idx ⟨0, by omega⟩)).elim⟩
      rw [spectralRadius_zero_isEmpty]
      exact zero_lt_one
  · constructor
    · rintro ⟨s, B, hB, hρ, rfl⟩
      let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by positivity
      have heps_le : ∀ n : ℕ, eps n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by linarith)
      have hstep : ∀ n : ℕ, ∃ x ∈ unitSphereNonneg m V,
          x ∈ posOrthant V ∧ ∃ μ : ℝ, 0 < μ ∧ (perturbAllOnes B (eps n)).IsEigenvector μ x :=
        fun n ↦ exists_isEigenvector_unitSphereNonneg_posOrthant_of_pos hm
          (perturbAllOnes_pos hB (heps_pos n))
      choose xseq hx_sph hx_pos μseq hμ_pos hx_eig using hstep
      by_cases hex : ∃ n : ℕ, μseq n < s
      · obtain ⟨n, hn⟩ := hex
        refine ⟨xseq n, hx_pos n, fun i ↦ ?_⟩
        rw [contract_sub, contract_smul_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          contract_unitTensor_apply (by omega)]
        have hcon_le : contract B (xseq n) i ≤ contract (perturbAllOnes B (eps n)) (xseq n) i :=
          contract_mono (fun idx ↦ by rw [perturbAllOnes_apply]; linarith [heps_pos n])
            (fun j ↦ (hx_pos n j).le) i
        have heq : contract (perturbAllOnes B (eps n)) (xseq n) i =
            μseq n * xseq n i ^ (m - 1) := by
          simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using congrFun (hx_eig n).2 i
        have hlt : μseq n * xseq n i ^ (m - 1) < s * xseq n i ^ (m - 1) :=
          mul_lt_mul_of_pos_right hn (pow_pos (hx_pos n i) _)
        linarith
      · exfalso
        push Not at hex
        let M : ℝ := ∑ idx : Fin m → V, (B idx + 1)
        have hμ_le : ∀ n : ℕ, μseq n ≤ M := fun n ↦ by
          have heval : μseq n = eval (perturbAllOnes B (eps n)) (xseq n) := by
            rw [eval_eq_sum_mul_contract (by omega)]
            have hsum : (∑ i : V, xseq n i * contract (perturbAllOnes B (eps n)) (xseq n) i) =
                μseq n * ∑ i : V, xseq n i ^ m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have heq := congrFun (hx_eig n).2 i
              simp only [Pi.smul_apply, smul_eq_mul, powVec_apply] at heq
              rw [heq]
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
              rw [Nat.add_sub_cancel, pow_succ']
              ring
            rw [hsum, (hx_sph n).2, mul_one]
          rw [heval, eval_def]
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          have hcoef : perturbAllOnes B (eps n) idx ≤ B idx + 1 := by
            rw [perturbAllOnes_apply]; linarith [heps_le n]
          have hprod : ∏ j : Fin m, xseq n (idx j) ≤ 1 :=
            (prod_le_prod_mte (fun j _ ↦ (hx_pos n (idx j)).le)
              fun j _ ↦ coord_le_one_mte (by omega) (hx_sph n) (idx j)).trans_eq
              Finset.prod_const_one
          calc perturbAllOnes B (eps n) idx * ∏ j : Fin m, xseq n (idx j)
              ≤ perturbAllOnes B (eps n) idx * 1 :=
                mul_le_mul_of_nonneg_left hprod (perturbAllOnes_pos hB (heps_pos n) idx).le
            _ ≤ B idx + 1 := by linarith
        have hK : IsCompact ((Set.Icc 0 M) ×ˢ unitSphereNonneg m V) :=
          isCompact_Icc.prod (isCompact_unitSphereNonneg (by omega) V)
        obtain ⟨⟨μ, x⟩, ⟨_, hx_mem⟩, φ, hφ_mono, hlim⟩ := hK.tendsto_subseq
          (x := fun n ↦ (μseq n, xseq n)) fun n ↦ ⟨⟨(hμ_pos n).le, hμ_le n⟩, hx_sph n⟩
        have hlim_μ : Tendsto (fun k ↦ μseq (φ k)) atTop (𝓝 μ) :=
          continuous_fst.continuousAt.tendsto.comp hlim
        have hlim_x : Tendsto (fun k ↦ xseq (φ k)) atTop (𝓝 x) :=
          continuous_snd.continuousAt.tendsto.comp hlim
        have heps_lim : Tendsto (fun k ↦ eps (φ k)) atTop (𝓝 0) :=
          (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
            tendsto_natCast_atTop_atTop)).comp hφ_mono.tendsto_atTop
        have hs_le : s ≤ μ := ge_of_tendsto hlim_μ (Eventually.of_forall fun k ↦ hex (φ k))
        have heig : B.IsEigenvector μ x := by
          refine ⟨ne_zero_of_mem_unitSphereNonneg (by omega) hx_mem, funext fun i ↦ ?_⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
          have hL : Tendsto (fun j ↦ contract (perturbAllOnes B (eps (φ j))) (xseq (φ j)) i)
              atTop (𝓝 (contract B x i)) := by
            simp only [contract_apply_succ, perturbAllOnes_apply]
            refine tendsto_finsetSum _ fun idx _ ↦ ?_
            have hcoef : Tendsto (fun j ↦ B (Fin.cons i idx) + eps (φ j))
                atTop (𝓝 (B (Fin.cons i idx))) := by
              simpa using tendsto_const_nhds.add heps_lim
            exact hcoef.mul (tendsto_finsetProd _ fun l _ ↦
              (continuous_apply (idx l)).continuousAt.tendsto.comp hlim_x)
          have hR : Tendsto (fun j ↦ μseq (φ j) * xseq (φ j) i ^ k) atTop (𝓝 (μ * x i ^ k)) :=
            hlim_μ.mul (((continuous_apply i).continuousAt.tendsto.comp hlim_x).pow k)
          have heq_seq : (fun j ↦ contract (perturbAllOnes B (eps (φ j))) (xseq (φ j)) i) =
              fun j ↦ μseq (φ j) * xseq (φ j) i ^ k := funext fun j ↦ by
            simpa [contract_apply_succ, Pi.smul_apply, smul_eq_mul, powVec_apply] using
              congrFun (hx_eig (φ j)).2 i
          rw [heq_seq] at hL
          simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using tendsto_nhds_unique hL hR
        have hle_ρ : μ ≤ B.spectralRadius :=
          (le_abs_self μ).trans (abs_le_spectralRadius (by omega) heig.isEigenvalue)
        linarith
    · rintro ⟨x, hx_pos, hcon⟩
      obtain ⟨s, B, _, hB, rfl⟩ := (isZTensor_iff_exists_smul_unitTensor_sub (by omega) A).mp hA
      obtain ⟨y, hy_sph, hy_eig⟩ :=
        exists_isEigenvector_spectralRadius_unitSphereNonneg_of_isNonneg hm hB
      have hy_nn : y ∈ nonnegOrthant V := hy_sph.1
      have hy_ne : y ≠ 0 := ne_zero_of_mem_unitSphereNonneg (by omega) hy_sph
      obtain ⟨i₁, hi₁⟩ := exists_coord_ne_zero_mte hy_ne
      obtain ⟨i₀, -, hmax⟩ :=
        Finset.exists_max_image Finset.univ (fun i ↦ y i / x i) ⟨i₁, Finset.mem_univ i₁⟩
      set c : ℝ := y i₀ / x i₀
      have hc_pos : 0 < c :=
        lt_of_lt_of_le (div_pos (lt_of_le_of_ne (hy_nn i₁) hi₁.symm) (hx_pos i₁))
          (hmax i₁ (Finset.mem_univ i₁))
      have hyi₀ : y i₀ = c * x i₀ := (div_mul_cancel₀ (y i₀) (hx_pos i₀).ne').symm
      have hle : ∀ j : V, y j ≤ c * x j := fun j ↦
        (div_le_iff₀ (hx_pos j)).mp (hmax j (Finset.mem_univ j))
      have hcon_i₀ : contract B x i₀ < s * x i₀ ^ (m - 1) := by
        have hlt := hcon i₀
        rw [contract_sub, contract_smul_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          contract_unitTensor_apply (by omega)] at hlt
        linarith
      have hcx_pow_pos : 0 < (c * x i₀) ^ (m - 1) := pow_pos (mul_pos hc_pos (hx_pos i₀)) _
      have hB_lt : B.spectralRadius * (c * x i₀) ^ (m - 1) < s * (c * x i₀) ^ (m - 1) := by
        calc B.spectralRadius * (c * x i₀) ^ (m - 1)
            = B.spectralRadius * y i₀ ^ (m - 1) := by rw [hyi₀]
          _ = contract B y i₀ := by
              simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using (congrFun hy_eig.2 i₀).symm
          _ ≤ contract B (c • x) i₀ := contract_mono_vec_mte hB hy_nn hle i₀
          _ = c ^ (m - 1) * contract B x i₀ := by rw [contract_smul_right (by omega)]; rfl
          _ < c ^ (m - 1) * (s * x i₀ ^ (m - 1)) :=
              mul_lt_mul_of_pos_left hcon_i₀ (pow_pos hc_pos _)
          _ = s * (c * x i₀) ^ (m - 1) := by rw [mul_pow]; ring
      exact ⟨s, B, hB, lt_of_mul_lt_mul_right hB_lt hcx_pow_pos.le, rfl⟩

/-- Every diagonal entry of a nonsingular `M`-tensor (`2 ≤ m`) is strictly positive. -/
theorem IsNonsingularMTensor.diag_pos [DecidableEq V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) (i : V) : 0 < A (fun _ ↦ i) := by
  obtain ⟨x, hx_pos, hcon⟩ :=
    (isNonsingularMTensor_iff_exists_pos_contract_pos hm hA.isZTensor).mp hA
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlt : 0 < contract A x i := hcon i
  rw [contract_apply_succ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ ↦ i))]
    at hlt
  have hcons_eq : Fin.cons i (fun _ : Fin (k + 1) ↦ i) = fun _ ↦ i := by
    ext j; cases j using Fin.cases <;> rfl
  have hrest_nonpos :
      ∑ t ∈ Finset.univ.erase (fun _ : Fin (k + 1) ↦ i),
        A (Fin.cons i t) * ∏ l : Fin (k + 1), x (t l) ≤ 0 := by
    refine Finset.sum_nonpos fun t ht ↦ ?_
    have hne : t ≠ fun _ ↦ i := (Finset.mem_erase.mp ht).1
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
    have hoff : A (Fin.cons i t) ≤ 0 :=
      hA.isZTensor.offDiag_nonpos (j := 0) (k := l.succ) (by simpa using Ne.symm hl)
    exact mul_nonpos_of_nonpos_of_nonneg hoff (Finset.prod_nonneg fun s _ ↦ (hx_pos (t s)).le)
  have hdiag_mul : 0 < A (fun _ ↦ i) * x i ^ (k + 1) := by
    have hprod : ∏ l : Fin (k + 1), x i = x i ^ (k + 1) := by
      simp [Finset.prod_const, Fintype.card_fin]
    rw [hcons_eq, hprod] at hlt
    linarith
  exact pos_of_mul_pos_left hdiag_mul (pow_pos (hx_pos i) _).le

/-- Every principal subtensor `A.subtensor I` of a nonsingular `M`-tensor (`2 ≤ m`) is a
nonsingular `M`-tensor. -/
theorem IsNonsingularMTensor.subtensor [DecidableEq V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) (I : Set V) [Fintype I] [DecidableEq I] :
    (A.subtensor I).IsNonsingularMTensor := by
  classical
  refine (isNonsingularMTensor_iff_exists_pos_contract_pos hm (hA.isZTensor.subtensor I)).mpr ?_
  obtain ⟨x, hx_pos, hcon⟩ :=
    (isNonsingularMTensor_iff_exists_pos_contract_pos hm hA.isZTensor).mp hA
  refine ⟨x ∘ Subtype.val, fun i ↦ hx_pos i.val, fun i ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsub_le : contract A x i.val ≤ contract (A.subtensor I) (x ∘ Subtype.val) i := by
    rw [contract_apply_succ, contract_apply_succ]
    let f : (Fin (k + 1) → I) → (Fin (k + 1) → V) := fun t l ↦ (t l).val
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ funext fun l ↦ Subtype.ext (congrFun h l)
    let S : Finset (Fin (k + 1) → V) := Finset.univ.map ⟨f, hf_inj⟩
    have hmap :
        (∑ t : Fin (k + 1) → I,
            (A.subtensor I) (Fin.cons i t) * ∏ l : Fin (k + 1), (x ∘ Subtype.val) (t l)) =
          ∑ t ∈ S, A (Fin.cons i.val t) * ∏ l : Fin (k + 1), x (t l) := by
      dsimp only [S]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hcons : Subtype.val ∘ Fin.cons i t = Fin.cons i.val (f t) := by
        ext l; cases l using Fin.cases <;> rfl
      simp [subtensor_apply, hcons, f]
    rw [hmap, ← Finset.sum_add_sum_compl S]
    have hcompl_nonpos :
        ∑ t ∈ Sᶜ, A (Fin.cons i.val t) * ∏ l : Fin (k + 1), x (t l) ≤ 0 := by
      refine Finset.sum_nonpos fun t ht ↦ ?_
      have ht_not : t ∉ S := Finset.mem_compl.mp ht
      have hnot_all : ¬ ∀ l : Fin (k + 1), t l ∈ I := fun hall ↦
        ht_not (Finset.mem_map.mpr ⟨fun l ↦ ⟨t l, hall l⟩, Finset.mem_univ _, rfl⟩)
      push Not at hnot_all
      obtain ⟨l, hl⟩ := hnot_all
      have hne : i.val ≠ t l := fun heq ↦ hl (heq ▸ i.property)
      have hoff : A (Fin.cons i.val t) ≤ 0 :=
        hA.isZTensor.offDiag_nonpos (j := 0) (k := l.succ) (by simpa using hne)
      exact mul_nonpos_of_nonpos_of_nonneg hoff (Finset.prod_nonneg fun s _ ↦ (hx_pos (t s)).le)
    linarith
  exact (hcon i.val).trans_le hsub_le

/-- If `A` is a nonsingular `M`-tensor and `B` is a `Z`-tensor with `A ≤ B` entrywise (`2 ≤ m`),
then `B` is also a nonsingular `M`-tensor. -/
theorem IsNonsingularMTensor.of_isZTensor_of_le [DecidableEq V] (hm : 2 ≤ m)
    {A B : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) (hB : B.IsZTensor)
    (hAB : ∀ idx, A idx ≤ B idx) : B.IsNonsingularMTensor := by
  obtain ⟨x, hx_pos, hcon⟩ :=
    (isNonsingularMTensor_iff_exists_pos_contract_pos hm hA.isZTensor).mp hA
  exact (isNonsingularMTensor_iff_exists_pos_contract_pos hm hB).mpr
    ⟨x, hx_pos, fun i ↦ (hcon i).trans_le (contract_mono hAB (fun j ↦ (hx_pos j).le) i)⟩

/-- **Liu–Li–Vong (2018)**: the majorization matrix of any nonsingular `M`-tensor (`2 ≤ m`) is a
nonsingular `M`-matrix. -/
theorem IsNonsingularMTensor.majorizationMatrix_isNonsingularMMatrix [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) :
    A.majorizationMatrix.IsNonsingularMMatrix := by
  have hZ : A.majorizationMatrix.IsZMatrix := hA.isZTensor.majorizationMatrix_isZMatrix hm
  obtain ⟨x, hx_pos, hcon⟩ :=
    (isNonsingularMTensor_iff_exists_pos_contract_pos hm hA.isZTensor).mp hA
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let w : V → ℝ := powVec (k + 1) x
  have hw_pos : ∀ i : V, 0 < w i := fun i ↦ pow_pos (hx_pos i) _
  have hMw_pos : ∀ i : V, 0 < (A.majorizationMatrix *ᵥ w) i := by
    intro i
    have hle : contract A x i ≤ (A.majorizationMatrix *ᵥ w) i := by
      rw [contract_apply_succ]
      let f : V → Fin (k + 1) → V := fun j _ ↦ j
      have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ congrFun h 0
      let S : Finset (Fin (k + 1) → V) := Finset.univ.map ⟨f, hf_inj⟩
      have hmap : (A.majorizationMatrix *ᵥ w) i =
          ∑ t ∈ S, A (Fin.cons i t) * ∏ l : Fin (k + 1), x (t l) := by
        dsimp only [S]
        rw [Finset.sum_map, Matrix.mulVec, dotProduct]
        change ∑ j : V, A.majorizationMatrix i j * w j = _
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [majorizationMatrix_succ_apply]
        simp [w, powVec_apply, f, Finset.prod_const, Fintype.card_fin]
      rw [hmap, ← Finset.sum_add_sum_compl S]
      have hcompl_nonpos :
          ∑ t ∈ Sᶜ, A (Fin.cons i t) * ∏ l : Fin (k + 1), x (t l) ≤ 0 := by
        refine Finset.sum_nonpos fun t ht ↦ ?_
        have ht_not : t ∉ S := Finset.mem_compl.mp ht
        have hnot_const : ¬ ∀ l : Fin (k + 1), t l = t 0 := fun hall ↦
          ht_not (Finset.mem_map.mpr ⟨t 0, Finset.mem_univ _, funext fun l ↦ (hall l).symm⟩)
        push Not at hnot_const
        obtain ⟨l, hl⟩ := hnot_const
        have hoff : A (Fin.cons i t) ≤ 0 :=
          hA.isZTensor.offDiag_nonpos (j := (0 : Fin (k + 1)).succ) (k := l.succ)
            (by simpa using hl.symm)
        exact mul_nonpos_of_nonpos_of_nonneg hoff (Finset.prod_nonneg fun s _ ↦ (hx_pos (t s)).le)
      linarith
    exact (hcon i).trans_le hle
  have hdiag : ∀ i : V, 0 ≤ A.majorizationMatrix i i := fun i ↦ by
    have hlt := hMw_pos i
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hlt
    have hrest : ∑ j ∈ Finset.univ.erase i, A.majorizationMatrix i j * w j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦
        mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm)
          (hw_pos j).le
    have hmul_pos : 0 < A.majorizationMatrix i i * w i := by linarith
    exact (pos_of_mul_pos_left hmul_pos (hw_pos i).le).le
  rw [← Matrix.isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix hZ hdiag]
  have hcmp : A.majorizationMatrix.comparisonMatrix = A.majorizationMatrix :=
    Matrix.comparisonMatrix_eq_self_of_isZMatrix hZ hdiag
  exact (Matrix.isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos A.majorizationMatrix).mpr
    ⟨w, hw_pos, fun i ↦ by simpa [hcmp] using hMw_pos i⟩

/-- For any nonsingular `M`-tensor `A` (`2 ≤ m`) and any real vector `b`, there exists `x > 0`
such that `0 < contract A x` and `b ≤ contract A x` coordinatewise. -/
theorem IsNonsingularMTensor.exists_pos_contract_pos_ge [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) (b : V → ℝ) :
    ∃ x ∈ posOrthant V, (∀ i, 0 < contract A x i) ∧ ∀ i, b i ≤ contract A x i := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · exact ⟨fun i ↦ (IsEmpty.false i).elim, fun i ↦ (IsEmpty.false i).elim,
      fun i ↦ (IsEmpty.false i).elim, fun i ↦ (IsEmpty.false i).elim⟩
  · obtain ⟨y, hy_pos, hcon⟩ :=
      (isNonsingularMTensor_iff_exists_pos_contract_pos hm hA.isZTensor).mp hA
    let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ b i / contract A y i)
    let c : ℝ := max rmax 1
    have hc1 : 1 ≤ c := le_max_right rmax 1
    have hc_pos : 0 < c := zero_lt_one.trans_le hc1
    have hcpow : c ≤ c ^ (m - 1) := by
      nth_rw 1 [← pow_one c]
      exact pow_le_pow_right₀ hc1 (by omega)
    refine ⟨c • y, fun i ↦ mul_pos hc_pos (hy_pos i), fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [contract_smul_right (by omega), Pi.smul_apply, smul_eq_mul]
      exact mul_pos (pow_pos hc_pos _) (hcon i)
    · rw [contract_smul_right (by omega), Pi.smul_apply, smul_eq_mul]
      have hdiv : b i / contract A y i ≤ c :=
        (Finset.le_sup' (fun j ↦ b j / contract A y j) (Finset.mem_univ i)).trans (le_max_left _ _)
      have hmul : b i ≤ c * contract A y i := (div_le_iff₀ (hcon i)).mp hdiv
      exact hmul.trans (mul_le_mul_of_nonneg_right hcpow (hcon i).le)

end DingQiWei

/-! ### Section 3: Comparison, uniqueness, and solvability -/

section ComparisonAndSolvability

variable {m : ℕ} {V : Type*} [Fintype V]

/-- If `A` is a `Z`-tensor (`2 ≤ m`), `x ≥ 0`, and `contract A x > 0` coordinatewise, then
`x > 0` coordinatewise. -/
theorem IsZTensor.pos_of_contract_pos_of_nonneg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {x : V → ℝ} (hx : x ∈ nonnegOrthant V)
    (hcon : ∀ i : V, 0 < contract A x i) : x ∈ posOrthant V := by
  classical
  intro i
  by_contra hle
  have hxi0 : x i = 0 := le_antisymm (not_lt.mp hle) (hx i)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlt : 0 < contract A x i := hcon i
  rw [contract_apply_succ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ ↦ i))]
    at hlt
  have hdiag0 : A (Fin.cons i (fun _ : Fin (k + 1) ↦ i)) *
      ∏ l : Fin (k + 1), x ((fun _ : Fin (k + 1) ↦ i) l) = 0 := by
    simp [Finset.prod_const, Fintype.card_fin, hxi0, zero_pow (Nat.succ_ne_zero k)]
  have hrest_nonpos :
      ∑ t ∈ Finset.univ.erase (fun _ : Fin (k + 1) ↦ i),
        A (Fin.cons i t) * ∏ l : Fin (k + 1), x (t l) ≤ 0 := by
    refine Finset.sum_nonpos fun t ht ↦ ?_
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (Finset.mem_erase.mp ht).1
    have hoff : A (Fin.cons i t) ≤ 0 :=
      hA.offDiag_nonpos (j := 0) (k := l.succ) (by simpa using Ne.symm hl)
    exact mul_nonpos_of_nonpos_of_nonneg hoff (Finset.prod_nonneg fun s _ ↦ hx (t s))
  linarith

/-- **Z-tensor monotonicity / comparison**: if `A` is a `Z`-tensor (`2 ≤ m`), `x ≥ 0`, `y > 0`,
`0 < contract A y`, and `contract A x ≤ contract A y` coordinatewise, then `x ≤ y`. -/
theorem IsZTensor.le_of_contract_le_of_pos (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {x y : V → ℝ} (hx : x ∈ nonnegOrthant V) (hy : y ∈ posOrthant V)
    (hcon : ∀ i : V, contract A x i ≤ contract A y i) (hpos : ∀ i : V, 0 < contract A y i) :
    x ≤ y := by
  classical
  intro i
  by_contra hlt
  push Not at hlt
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ x j / y j) ⟨i, Finset.mem_univ i⟩
  set t : ℝ := x i₀ / y i₀
  have ht_gt : 1 < t := ((one_lt_div (hy i)).mpr hlt).trans_le (hmax i (Finset.mem_univ i))
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt
  have hxi₀ : x i₀ = t * y i₀ := (div_mul_cancel₀ (x i₀) (hy i₀).ne').symm
  have hle_ty : ∀ j : V, x j ≤ t * y j := fun j ↦
    (div_le_iff₀ (hy j)).mp (hmax j (Finset.mem_univ j))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let t₀ : Fin (k + 1) → V := fun _ ↦ i₀
  have hty_le_x : contract A (t • y) i₀ ≤ contract A x i₀ := by
    rw [contract_apply_succ, contract_apply_succ,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀)]
    have hdiag_eq :
        A (Fin.cons i₀ t₀) * ∏ l : Fin (k + 1), (t • y) (t₀ l) =
          A (Fin.cons i₀ t₀) * ∏ l : Fin (k + 1), x (t₀ l) := by
      simp [t₀, Pi.smul_apply, smul_eq_mul, hxi₀]
    rw [hdiag_eq]
    refine add_le_add_right (Finset.sum_le_sum fun m hm_mem ↦ ?_) _
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hm_mem).1
    have hoff : A (Fin.cons i₀ m) ≤ 0 :=
      hA.offDiag_nonpos (j := 0) (k := l.succ) (by simpa [t₀] using Ne.symm hl)
    have hprod : ∏ s : Fin (k + 1), x (m s) ≤ ∏ s : Fin (k + 1), (t • y) (m s) :=
      prod_le_prod_mte (fun s _ ↦ hx (m s)) fun s _ ↦ hle_ty (m s)
    exact mul_le_mul_of_nonpos_left hprod hoff
  have hchain : t ^ (k + 1) * contract A y i₀ ≤ contract A y i₀ := by
    calc t ^ (k + 1) * contract A y i₀
        = contract A (t • y) i₀ := by
            rw [contract_smul_right (by omega), show k + 2 - 1 = k + 1 from rfl]; rfl
      _ ≤ contract A x i₀ := hty_le_x
      _ ≤ contract A y i₀ := hcon i₀
  have htpow : 1 < t ^ (k + 1) := one_lt_pow₀ ht_gt (Nat.succ_ne_zero k)
  have hstrict : contract A y i₀ < t ^ (k + 1) * contract A y i₀ :=
    lt_mul_of_one_lt_left (hpos i₀) htpow
  linarith

/-- **Z-tensor solution uniqueness for positive right-hand side**: if `A` is a `Z`-tensor
(`2 ≤ m`), `x, y ∈ nonnegOrthant V`, `contract A x = contract A y`, and `0 < contract A y`
coordinatewise, then `x = y`. -/
theorem IsZTensor.eq_of_contract_eq_of_pos (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {x y : V → ℝ} (hx : x ∈ nonnegOrthant V) (hy : y ∈ nonnegOrthant V)
    (hcon : contract A x = contract A y) (hpos : ∀ i : V, 0 < contract A y i) : x = y := by
  have hy_pos : y ∈ posOrthant V := hA.pos_of_contract_pos_of_nonneg hm hy hpos
  have hx_pos : x ∈ posOrthant V :=
    hA.pos_of_contract_pos_of_nonneg hm hx fun i ↦ by rw [congrFun hcon i]; exact hpos i
  refine le_antisymm ?_ ?_
  · exact hA.le_of_contract_le_of_pos hm hx hy_pos (fun i ↦ (congrFun hcon i).le) hpos
  · exact hA.le_of_contract_le_of_pos hm hy hx_pos (fun i ↦ (congrFun hcon i).symm.le)
      fun i ↦ by rw [congrFun hcon i]; exact hpos i

/-- The only nonnegative solution to `contract A x = 0` for a nonsingular `M`-tensor `A`
(`2 ≤ m`) is `x = 0`. -/
theorem IsNonsingularMTensor.eq_zero_of_contract_eq_zero [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {x : V → ℝ}
    (hx : x ∈ nonnegOrthant V) (hcon : contract A x = 0) : x = 0 := by
  obtain ⟨y, hy_pos, hcon_y⟩ :=
    (isNonsingularMTensor_iff_exists_pos_contract_pos hm hA.isZTensor).mp hA
  ext i
  by_contra hne
  have hxi_pos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hne)
  let eps : ℝ := x i / (2 * y i)
  have heps_pos : 0 < eps := div_pos hxi_pos (mul_pos two_pos (hy_pos i))
  have hle : x ≤ eps • y := by
    refine hA.isZTensor.le_of_contract_le_of_pos hm hx (fun j ↦ mul_pos heps_pos (hy_pos j))
      (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [congrFun hcon j, Pi.zero_apply, contract_smul_right (by omega), Pi.smul_apply,
        smul_eq_mul]
      exact mul_nonneg (pow_nonneg heps_pos.le _) (hcon_y j).le
    · rw [contract_smul_right (by omega), Pi.smul_apply, smul_eq_mul]
      exact mul_pos (pow_pos heps_pos _) (hcon_y j)
  have hxi_le : x i ≤ eps * y i := hle i
  have heps_eq : eps * y i = x i / 2 := by
    dsimp only [eps]
    field_simp [(hy_pos i).ne']
  linarith

/-- **Ding–Wei (2016) unique positive solvability**: for any nonsingular `M`-tensor `A`
(`2 ≤ m`) and strictly positive `b ∈ posOrthant V`, the equation `contract A x = b` has a unique
strictly positive solution. -/
theorem IsNonsingularMTensor.existsUnique_pos_solution_of_pos [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {b : V → ℝ} (hb : b ∈ posOrthant V) :
    ∃! x : V → ℝ, x ∈ posOrthant V ∧ contract A x = b := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · refine ⟨fun i ↦ (IsEmpty.false i).elim,
      ⟨fun i ↦ (IsEmpty.false i).elim, Subsingleton.elim _ _⟩,
      fun y _ ↦ Subsingleton.elim _ _⟩
  · let d : V → ℝ := fun i ↦ A fun _ ↦ i
    have hd_pos : ∀ i : V, 0 < d i := hA.diag_pos hm
    obtain ⟨B, hB, hAB⟩ := hA.isZTensor.exists_diagonal_sub (by omega : 1 ≤ m)
    obtain ⟨u, hu_pos, _, hu_ge⟩ := hA.exists_pos_contract_pos_ge hm b
    have hAB' : ∀ z : V → ℝ, contract A z = fun i ↦ d i * z i ^ (m - 1) - contract B z i := by
      intro z
      ext i
      rw [hAB, contract_sub, Pi.sub_apply, contract_diagonalTensor_apply (by omega)]
    have hu_bound : ∀ i : V, contract B u i + b i ≤ d i * u i ^ (m - 1) := fun i ↦ by
      have h := hu_ge i
      rw [hAB'] at h
      linarith
    let p : ℝ := ((m - 1 : ℕ) : ℝ)⁻¹
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hp_pos : 0 < p := inv_pos.mpr hm1_pos
    let T : (V → ℝ) → (V → ℝ) := fun z i ↦ ((contract B z i + b i) / d i) ^ p
    have hT_pow : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → ∀ i : V,
        d i * (T z i) ^ (m - 1) = contract B z i + b i := fun z hz i ↦ by
      have hnum : 0 < contract B z i + b i :=
        add_pos_of_nonneg_of_pos (contract_nonneg hB hz i) (hb i)
      have harg : 0 < (contract B z i + b i) / d i := div_pos hnum (hd_pos i)
      dsimp only [T]
      rw [← Real.rpow_natCast, ← Real.rpow_mul harg.le]
      have hexp : p * ((m - 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ hm1_pos.ne'
      rw [hexp, Real.rpow_one, mul_div_cancel₀ _ (hd_pos i).ne']
    have hT_nonneg : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → ∀ i : V, 0 ≤ T z i := fun z hz i ↦
      Real.rpow_nonneg (div_nonneg (add_nonneg (contract_nonneg hB hz i) (hb i).le)
        (hd_pos i).le) p
    have hT_mono : ∀ z w : V → ℝ, (∀ i, 0 ≤ z i) → (∀ i, z i ≤ w i) → ∀ i : V, T z i ≤ T w i :=
      fun z w hz hzw i ↦ by
        refine Real.rpow_le_rpow (div_nonneg (add_nonneg (contract_nonneg hB hz i) (hb i).le)
          (hd_pos i).le) ?_ hp_pos.le
        exact div_le_div_of_nonneg_right
          (add_le_add (contract_mono_vec_mte hB hz hzw i) le_rfl) (hd_pos i).le
    have hT_le_u : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → (∀ i, z i ≤ u i) → ∀ i : V, T z i ≤ u i :=
      fun z hz hzu i ↦ by
        have hpow_le : (T z i) ^ (m - 1) ≤ (u i) ^ (m - 1) := by
          have h1 : d i * (T z i) ^ (m - 1) = contract B z i + b i := hT_pow z hz i
          have h2 : contract B z i + b i ≤ contract B u i + b i :=
            add_le_add (contract_mono_vec_mte hB hz hzu i) le_rfl
          have h3 : d i * (T z i) ^ (m - 1) ≤ d i * (u i) ^ (m - 1) :=
            h1 ▸ h2.trans (hu_bound i)
          exact le_of_mul_le_mul_left h3 (hd_pos i)
        by_contra hgt
        push Not at hgt
        exact absurd (pow_lt_pow_left₀ hgt (hu_pos i).le (by omega)) (not_lt.mpr hpow_le)
    let zseq : ℕ → V → ℝ := fun k ↦ T^[k] 0
    have hz_step : ∀ k : ℕ, zseq (k + 1) = T (zseq k) := fun k ↦ Function.iterate_succ_apply' T k 0
    have hz_props : ∀ k : ℕ, (∀ i, 0 ≤ zseq k i) ∧ (∀ i, zseq k i ≤ u i) ∧
        (∀ i, zseq k i ≤ zseq (k + 1) i) := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun _ ↦ le_rfl, fun i ↦ (hu_pos i).le, fun i ↦ ?_⟩
        rw [hz_step 0]
        exact hT_nonneg (zseq 0) (fun _ ↦ le_rfl) i
      | succ k ih =>
        refine ⟨fun i ↦ by rw [hz_step k]; exact hT_nonneg (zseq k) ih.1 i,
          fun i ↦ by rw [hz_step k]; exact hT_le_u (zseq k) ih.1 ih.2.1 i, fun i ↦ ?_⟩
        calc zseq (k + 1) i = T (zseq k) i := by rw [hz_step k]
          _ ≤ T (zseq (k + 1)) i := hT_mono (zseq k) (zseq (k + 1)) ih.1 ih.2.2 i
          _ = zseq (k + 1 + 1) i := by rw [hz_step (k + 1)]
    have hz_mono : ∀ i : V, Monotone (fun k ↦ zseq k i) := fun i ↦
      monotone_nat_of_le_succ fun k ↦ (hz_props k).2.2 i
    have hz_bdd : ∀ i : V, BddAbove (Set.range (fun k ↦ zseq k i)) := fun i ↦
      ⟨u i, fun _ ⟨k, hk⟩ ↦ hk ▸ (hz_props k).2.1 i⟩
    let xstar : V → ℝ := fun i ↦ ⨆ k : ℕ, zseq k i
    have hx_lim : Tendsto zseq atTop (𝓝 xstar) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup (hz_mono i) (hz_bdd i)
    have hx_nn : xstar ∈ nonnegOrthant V := fun i ↦
      (hz_props 0).1 i |>.trans (le_ciSup (hz_bdd i) 0)
    have hx_eq : contract A xstar = b := by
      ext i
      rw [hAB' xstar, sub_eq_iff_eq_add, add_comm (b i)]
      have hcon_cont : Tendsto (fun n ↦ contract B (zseq n) i + b i) atTop
          (𝓝 (contract B xstar i + b i)) := by
        cases m with
        | zero => omega
        | succ k =>
          simp only [contract_apply_succ]
          refine (tendsto_finsetSum _ fun t _ ↦ tendsto_const_nhds.mul
            (tendsto_finsetProd _ fun l _ ↦
              (continuous_apply (t l)).continuousAt.tendsto.comp hx_lim)).add tendsto_const_nhds
      have hlhs_lim : Tendsto (fun n ↦ d i * (zseq (n + 1) i) ^ (m - 1)) atTop
          (𝓝 (d i * (xstar i) ^ (m - 1))) := by
        have hx_coord : Tendsto (fun n ↦ zseq (n + 1) i) atTop (𝓝 (xstar i)) :=
          (tendsto_add_atTop_iff_nat 1).mpr ((continuous_apply i).continuousAt.tendsto.comp hx_lim)
        exact tendsto_const_nhds.mul (hx_coord.pow (m - 1))
      have heq_seq : (fun n ↦ d i * (zseq (n + 1) i) ^ (m - 1)) =
          fun n ↦ contract B (zseq n) i + b i := funext fun n ↦ by
        rw [hz_step n]
        exact hT_pow (zseq n) (hz_props n).1 i
      rw [heq_seq] at hlhs_lim
      exact tendsto_nhds_unique hlhs_lim hcon_cont
    have hx_pos : xstar ∈ posOrthant V :=
      hA.isZTensor.pos_of_contract_pos_of_nonneg hm hx_nn fun i ↦ by
        rw [congrFun hx_eq i]; exact hb i
    refine ⟨xstar, ⟨hx_pos, hx_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
    exact hA.isZTensor.eq_of_contract_eq_of_pos hm
      (posOrthant_subset_nonnegOrthant V hy_pos) hx_nn (hy_eq.trans hx_eq.symm)
      fun i ↦ by rw [congrFun hx_eq i]; exact hb i

/-- For any nonsingular `M`-tensor `A` (`2 ≤ m`) and strictly positive `b ∈ posOrthant V`,
`contract A x = b` has a unique nonnegative solution (and it is strictly positive). -/
theorem IsNonsingularMTensor.existsUnique_nonneg_solution_of_pos [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {b : V → ℝ} (hb : b ∈ posOrthant V) :
    ∃! x : V → ℝ, x ∈ nonnegOrthant V ∧ contract A x = b := by
  obtain ⟨x, ⟨hx_pos, hx_eq⟩, _⟩ := hA.existsUnique_pos_solution_of_pos hm hb
  refine ⟨x, ⟨posOrthant_subset_nonnegOrthant V hx_pos, hx_eq⟩, fun y ⟨hy_nn, hy_eq⟩ ↦ ?_⟩
  exact hA.isZTensor.eq_of_contract_eq_of_pos hm hy_nn
    (posOrthant_subset_nonnegOrthant V hx_pos) (hy_eq.trans hx_eq.symm)
    fun i ↦ by rw [congrFun hx_eq i]; exact hb i

end ComparisonAndSolvability

/-! ### Section 4: Concrete `Fin 2` sharpness witnesses -/

section Witnesses

private lemma sum_funFinTwo_finTwo {R : Type*} [AddCommMonoid R] (f : (Fin 2 → Fin 2) → R) :
    ∑ t : Fin 2 → Fin 2, f t = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun t ↦ (t 0, t 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun t ↦ funext fun j ↦ by fin_cases j <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  change f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) = _
  abel

/-- Order-`3` hypermatrix on `Fin 2` with diagonal entries `1`, off-diagonal entry `-2` at
`![0, 0, 1]`, and `0` elsewhere (`(𝒜 x²)_0 = x₀² - 2 x₀ x₁`, `(𝒜 x²)_1 = x₁²`). -/
def mTensorWitnessFinTwo : Hypermatrix 3 (Fin 2) ℝ :=
  fun idx ↦ if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] then 1
    else if idx = ![0, 0, 1] then -2 else 0

theorem mTensorWitnessFinTwo_def :
    mTensorWitnessFinTwo =
      fun idx : Fin 3 → Fin 2 ↦
        if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] then (1 : ℝ)
        else if idx = ![0, 0, 1] then -2 else 0 := by rfl

@[simp, grind =]
theorem mTensorWitnessFinTwo_apply (idx : Fin 3 → Fin 2) :
    mTensorWitnessFinTwo idx =
      if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] then 1
      else if idx = ![0, 0, 1] then -2 else 0 := by rfl

private lemma contract_mTensorWitnessFinTwo (x : Fin 2 → ℝ) :
    contract mTensorWitnessFinTwo x = ![x 0 ^ 2 - 2 * x 0 * x 1, x 1 ^ 2] := by
  ext i
  fin_cases i
  · change contract mTensorWitnessFinTwo x 0 = ![x 0 ^ 2 - 2 * x 0 * x 1, x 1 ^ 2] 0
    rw [contract_apply_succ, sum_funFinTwo_finTwo]
    have c00 : (Fin.cons 0 ![0, 0] : Fin 3 → Fin 2) = ![0, 0, 0] := by
      ext j; fin_cases j <;> rfl
    have c01 : (Fin.cons 0 ![0, 1] : Fin 3 → Fin 2) = ![0, 0, 1] := by
      ext j; fin_cases j <;> rfl
    have c10 : (Fin.cons 0 ![1, 0] : Fin 3 → Fin 2) = ![0, 1, 0] := by
      ext j; fin_cases j <;> rfl
    have c11 : (Fin.cons 0 ![1, 1] : Fin 3 → Fin 2) = ![0, 1, 1] := by
      ext j; fin_cases j <;> rfl
    rw [c00, c01, c10, c11]
    simp [mTensorWitnessFinTwo_apply, Fin.prod_univ_two]
    ring
  · change contract mTensorWitnessFinTwo x 1 = ![x 0 ^ 2 - 2 * x 0 * x 1, x 1 ^ 2] 1
    rw [contract_apply_succ, sum_funFinTwo_finTwo]
    have c00 : (Fin.cons 1 ![0, 0] : Fin 3 → Fin 2) = ![1, 0, 0] := by
      ext j; fin_cases j <;> rfl
    have c01 : (Fin.cons 1 ![0, 1] : Fin 3 → Fin 2) = ![1, 0, 1] := by
      ext j; fin_cases j <;> rfl
    have c10 : (Fin.cons 1 ![1, 0] : Fin 3 → Fin 2) = ![1, 1, 0] := by
      ext j; fin_cases j <;> rfl
    have c11 : (Fin.cons 1 ![1, 1] : Fin 3 → Fin 2) = ![1, 1, 1] := by
      ext j; fin_cases j <;> rfl
    rw [c00, c01, c10, c11]
    simp [mTensorWitnessFinTwo_apply, Fin.prod_univ_two]
    ring

/-- Sharpness witness: `mTensorWitnessFinTwo` is a nonsingular `M`-tensor whose equation
`contract A x = ![3, 1]` has the unique nonnegative solution `![3, 1]`, while for the nonnegative
(non-positive) right-hand side `![0, 1]` it admits two distinct nonnegative solutions `![0, 1]` and
`![2, 1]`. -/
theorem exists_isNonsingularMTensor_finTwo_nonunique_nonneg_of_not_pos :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ,
      A.IsNonsingularMTensor ∧
      (∀ x ∈ nonnegOrthant (Fin 2), contract A x = ![3, 1] → x = ![3, 1]) ∧
      contract A ![3, 1] = ![3, 1] ∧
      ![0, 1] ∈ nonnegOrthant (Fin 2) ∧
      ![2, 1] ∈ nonnegOrthant (Fin 2) ∧
      (![0, 1] : Fin 2 → ℝ) ≠ ![2, 1] ∧
      contract A ![0, 1] = ![0, 1] ∧
      contract A ![2, 1] = ![0, 1] := by
  have hZ : mTensorWitnessFinTwo.IsZTensor := by
    intro idx hall
    rw [mTensorWitnessFinTwo_apply]
    split_ifs with hdiag hoff
    · exfalso
      rcases hdiag with rfl | rfl <;> exact hall fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl
    · norm_num
    · norm_num
  have hM : mTensorWitnessFinTwo.IsNonsingularMTensor := by
    refine (isNonsingularMTensor_iff_exists_pos_contract_pos (by decide) hZ).mpr ?_
    refine ⟨![3, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
    rw [contract_mTensorWitnessFinTwo]
    fin_cases i <;> norm_num
  refine ⟨mTensorWitnessFinTwo, hM, fun x hx hcon ↦ ?_, ?_,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    by intro h; have := congrFun h 0; norm_num at this, ?_, ?_⟩
  · have h31_eq : contract mTensorWitnessFinTwo ![3, 1] = ![3, 1] := by
      rw [contract_mTensorWitnessFinTwo]; ext i; fin_cases i <;> norm_num
    exact hZ.eq_of_contract_eq_of_pos (by decide) hx (fun i ↦ by fin_cases i <;> norm_num)
      (hcon.trans h31_eq.symm) fun i ↦ by rw [h31_eq]; fin_cases i <;> norm_num
  · rw [contract_mTensorWitnessFinTwo]; ext i; fin_cases i <;> norm_num
  · rw [contract_mTensorWitnessFinTwo]; ext i; fin_cases i <;> norm_num
  · rw [contract_mTensorWitnessFinTwo]; ext i; fin_cases i <;> norm_num

/-- Sharpness witness: there exists an order-`3` `Z`-tensor on `Fin 2` with strictly positive
diagonal entries (`1`) that annihilates `![1, 1]`, hence fails to be a nonsingular `M`-tensor. -/
theorem exists_isZTensor_not_isNonsingularMTensor_finTwo :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ,
      A.IsZTensor ∧ (∀ i : Fin 2, 0 < A fun _ ↦ i) ∧
      ∃ x ∈ nonnegOrthant (Fin 2), x ≠ 0 ∧ contract A x = 0 ∧ ¬ A.IsNonsingularMTensor := by
  let A : Hypermatrix 3 (Fin 2) ℝ :=
    fun idx ↦ if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] then 1
      else if idx = ![0, 1, 1] ∨ idx = ![1, 0, 0] then -1 else 0
  have hZ : A.IsZTensor := by
    intro idx hall
    dsimp only [A]
    split_ifs with hdiag hoff
    · exfalso; rcases hdiag with rfl | rfl <;> exact hall fun j k ↦ by
        fin_cases j <;> fin_cases k <;> rfl
    · norm_num
    · norm_num
  have hdiag : ∀ i : Fin 2, 0 < A fun _ ↦ i := fun i ↦ by
    fin_cases i
    · have h0 : (fun _ : Fin 3 ↦ (0 : Fin 2)) = ![0, 0, 0] := by ext j; fin_cases j <;> rfl
      simp [A, h0]
    · have h1 : (fun _ : Fin 3 ↦ (1 : Fin 2)) = ![1, 1, 1] := by ext j; fin_cases j <;> rfl
      simp [A, h1]
  have hcon11 : contract A ![1, 1] = 0 := by
    ext i
    fin_cases i
    · rw [contract_apply_succ, sum_funFinTwo_finTwo]
      have c00 : (Fin.cons 0 ![0, 0] : Fin 3 → Fin 2) = ![0, 0, 0] := by
        ext j; fin_cases j <;> rfl
      have c01 : (Fin.cons 0 ![0, 1] : Fin 3 → Fin 2) = ![0, 0, 1] := by
        ext j; fin_cases j <;> rfl
      have c10 : (Fin.cons 0 ![1, 0] : Fin 3 → Fin 2) = ![0, 1, 0] := by
        ext j; fin_cases j <;> rfl
      have c11 : (Fin.cons 0 ![1, 1] : Fin 3 → Fin 2) = ![0, 1, 1] := by
        ext j; fin_cases j <;> rfl
      simp [A, c00, c01, c10, c11, Fin.prod_univ_two]
    · rw [contract_apply_succ, sum_funFinTwo_finTwo]
      have c00 : (Fin.cons 1 ![0, 0] : Fin 3 → Fin 2) = ![1, 0, 0] := by
        ext j; fin_cases j <;> rfl
      have c01 : (Fin.cons 1 ![0, 1] : Fin 3 → Fin 2) = ![1, 0, 1] := by
        ext j; fin_cases j <;> rfl
      have c10 : (Fin.cons 1 ![1, 0] : Fin 3 → Fin 2) = ![1, 1, 0] := by
        ext j; fin_cases j <;> rfl
      have c11 : (Fin.cons 1 ![1, 1] : Fin 3 → Fin 2) = ![1, 1, 1] := by
        ext j; fin_cases j <;> rfl
      simp [A, c00, c01, c10, c11, Fin.prod_univ_two]
  have hnotM : ¬ A.IsNonsingularMTensor := fun hM ↦ by
    have h0 := hM.eq_zero_of_contract_eq_zero (by decide)
      (fun i ↦ by fin_cases i <;> norm_num) hcon11
    have hval := congrFun h0 0
    norm_num at hval
  refine ⟨A, hZ, hdiag, ![1, 1], fun i ↦ by fin_cases i <;> norm_num,
    fun h ↦ by have := congrFun h 0; norm_num at this, hcon11, hnotM⟩

end Witnesses

end Hypermatrix
