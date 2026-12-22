module

public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
public import PaperLib.LinearAlgebra.Matrix.KolmogorovMatrix
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.Queueing.QuasiBirthDeath
public import PaperLib.Probability.Queueing.SubstochasticRouting

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import PaperLib.Probability.Queueing.FiniteBlockTridiagonal
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Neuts Rate Matrices for Continuous-Time Quasi-Birth-and-Death Processes

Foundational algebraic, order-theoretic, and spectral theory of Neuts' rate matrix $R$ for
homogeneous continuous-time quasi-birth-and-death (QBD) generators $(B, A_0, A_1, A_2)$ on a
finite phase space $\Phi$:

* **M-matrix invertibility of $-A_1$ and finite-state Poisson equations**: whenever
  $A = A_0 + A_1 + A_2$ is a block-irreducible Markov generator with $A_0 + A_2 \neq 0$,
  $-A_1$ is a nonsingular M-matrix (hence invertible with $(-A_1)^{-1} \ge 0$), $A$ admits a
  unique strictly positive stationary probability vector $\varphi \in \mathbb{R}^\Phi$, and the
  Poisson equation $A h = v$ is solvable for every centered right-hand side $\varphi \cdot v = 0$.
* **Neuts' monotone iteration and minimal nonnegative rate matrix**: the Picard-type sequence
  $R_0 = 0$, $R_{n+1} = (A_0 + R_n^2 A_2)(-A_1)^{-1}$ is entrywise nondecreasing, bounded above
  by every nonnegative solution of $A_0 + R A_1 + R^2 A_2 = 0$, and—under subcritical level
  drift $(\varphi A_0) \cdot \mathbf{1} < (\varphi A_2) \cdot \mathbf{1}$—converges entrywise and
  in every matrix norm to the minimal nonnegative rate matrix $R = \sup_n R_n$.
* **Spectral contraction and censored boundary generator**: under subcritical drift,
  $\mathrm{sp}(R) < 1$, $(I - R)^{-1} = \sum_{k=0}^\infty R^k \ge 0$, $R(A_2 \mathbf{1}) =
  A_0 \mathbf{1}$, and the censored boundary block generator
  $\begin{pmatrix} B & A_0 \\ A_2 & A_1 + R A_2 \end{pmatrix}$ is a conservative Markov
  generator on $\Phi \oplus \Phi$.

## Main declarations

* `Matrix.isNonsingularMMatrix_neg_of_isBlockIrreducible`,
  `Matrix.isUnit_neg_of_isBlockIrreducible`, `Matrix.inv_neg_nonneg_of_isBlockIrreducible`.
* `Matrix.existsUnique_stationaryVec_of_isBlockIrreducible`,
  `Matrix.exists_mulVec_eq_of_dotProduct_eq_zero`.
* `ProbabilityTheory.neutsRateIter`, `ProbabilityTheory.neutsRateMatrix`,
  `ProbabilityTheory.neutsRateIter_nonneg`, `ProbabilityTheory.neutsRateIter_mono`,
  `ProbabilityTheory.neutsRateIter_le_of_isRateMatrix`,
  `ProbabilityTheory.vecMul_neutsRateIter_le`.
* `ProbabilityTheory.tendsto_neutsRateIter`, `ProbabilityTheory.isRateMatrix_neutsRateMatrix`,
  `ProbabilityTheory.neutsRateMatrix_le_of_isRateMatrix`,
  `ProbabilityTheory.exists_norm_neutsRateIter_sub_lt`.
* `ProbabilityTheory.realSpectralRadius_neutsRateMatrix_lt_one`,
  `ProbabilityTheory.isUnit_one_sub_neutsRateMatrix`,
  `ProbabilityTheory.hasSum_pow_neutsRateMatrix`,
  `ProbabilityTheory.inv_one_sub_neutsRateMatrix_nonneg`,
  `ProbabilityTheory.neutsRateMatrix_mulVec_down_eq_up`.
* `ProbabilityTheory.qbdBoundaryGen`,
  `ProbabilityTheory.isMarkovGenerator_qbdBoundaryGen`.

## References

* Yan-Xia Chang, Quan-Lin Li, Qing Wang, Xing-Shuo Song, *Dynamic Practical Byzantine Fault
  Tolerance and Its Blockchain System: A Large-Scale Markov Modeling*, arXiv:2210.14003 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix Topology
open scoped BigOperators

namespace Matrix

section MMatrixAndPoisson

variable {Φ : Type*} [Fintype Φ]

private lemma exists_list_chain_of_rtg {α : Type*} {r : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen r x y) :
    ∃ l : List α, l.IsChain r ∧ l.head? = some x ∧ l.getLast? = some y := by
  induction h with
  | refl => exact ⟨[x], List.IsChain.singleton x, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨l, hc, hh, hl⟩
    refine ⟨l ++ [c], ?_, ?_, ?_⟩
    · refine List.IsChain.append hc (List.IsChain.singleton c) fun a ha b' hb' ↦ ?_
      rw [hl, Option.mem_some_iff] at ha; rw [List.head?_cons, Option.mem_some_iff] at hb'
      subst ha hb'; exact hbc
    · cases l with
      | nil => simp at hl
      | cons a t => simpa using hh
    · simp

private lemma rtg_neg_offDiagAdj_of_nonpos_chain {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j) :
    ∀ (l : List Φ), l.IsChain (fun a b ↦ a ≠ b ∧ 0 < (A₀ + A₁ + A₂) a b) →
      (∀ z ∈ l.dropLast, ((A₀ + A₂) *ᵥ (1 : Φ → ℝ)) z ≤ 0) →
      ∀ {x y : Φ}, l.head? = some x → l.getLast? = some y →
        Relation.ReflTransGen (-A₁).OffDiagAdj x y := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hh; simp at hh
  | cons a t ih =>
    intro hc hdrop x y hh hl
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      exact Relation.ReflTransGen.refl
    | cons b rest =>
      rw [List.isChain_cons_cons] at hc
      have ha_mem : a ∈ (a :: b :: rest).dropLast := by simp
      have ha_le : ((A₀ + A₂) *ᵥ (1 : Φ → ℝ)) a ≤ 0 := hdrop a ha_mem
      have hsum_nn : ∀ c : Φ, 0 ≤ (A₀ + A₂) a c :=
        fun c ↦ add_nonneg (hA₀ a c) (hA₂ a c)
      have ha_sum_le : ∑ c : Φ, (A₀ + A₂) a c ≤ 0 := by
        simpa [Matrix.mulVec, dotProduct] using ha_le
      have ha_sum_eq : ∑ c : Φ, (A₀ + A₂) a c = 0 :=
        le_antisymm ha_sum_le (Finset.sum_nonneg fun c _ ↦ hsum_nn c)
      have h02_ab : (A₀ + A₂) a b = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ hsum_nn c)).mp ha_sum_eq b
          (Finset.mem_univ b)
      have hA1_pos : 0 < A₁ a b := by
        have h1 := hc.1.2
        simp only [Matrix.add_apply] at h1 h02_ab
        linarith
      have hadj : (-A₁).OffDiagAdj a b := ⟨hc.1.1, by simp [hA1_pos.ne']⟩
      have hdrop' : ∀ z ∈ (b :: rest).dropLast, ((A₀ + A₂) *ᵥ (1 : Φ → ℝ)) z ≤ 0 := by
        intro z hzm
        exact hdrop z (by simp [hzm])
      exact Relation.ReflTransGen.head hadj
        (ih hc.2 hdrop' rfl (by simpa only [List.getLast?_cons_cons] using hl))

private lemma exists_rtg_to_pred_of_chain {α : Type*} {r : α → α → Prop} {p : α → Prop} :
    ∀ (l : List α), l.IsChain r → ∀ {x y : α},
      l.head? = some x → l.getLast? = some y → p y →
      ∃ k : α, p k ∧ ∃ l' : List α, l'.IsChain r ∧ l'.head? = some x ∧ l'.getLast? = some k ∧
        ∀ z ∈ l'.dropLast, ¬ p z := by
  intro l
  induction l with
  | nil => intro _ _ _ hh; simp at hh
  | cons a t ih =>
    intro hc x y hh hl hy
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    by_cases hpa : p a
    · exact ⟨a, hpa, [a], List.IsChain.singleton a, rfl, rfl, by simp⟩
    · cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        exact absurd hy hpa
      | cons b rest =>
        rw [List.isChain_cons_cons] at hc
        obtain ⟨k, hpk, l', hc', hh', hl', hdrop'⟩ :=
          ih hc.2 rfl (by simpa only [List.getLast?_cons_cons] using hl) hy
        refine ⟨k, hpk, a :: l', ?_, rfl, ?_, ?_⟩
        · cases l' with
          | nil => simp at hh'
          | cons u t' =>
            simp only [List.head?_cons, Option.some.injEq] at hh'
            subst hh'
            exact List.isChain_cons_cons.mpr ⟨hc.1, hc'⟩
        · cases l' with
          | nil => simp at hh'
          | cons u t' => simpa using hl'
        · intro z hz
          cases l' with
          | nil => simp at hh'
          | cons u t' =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil u t'),
              List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hpa
            · exact hdrop' z hz'

/-- If `A₀ + A₁ + A₂` is a block-irreducible Markov generator with `A₀, A₂ ≥ 0` and
`A₀ + A₂ ≠ 0`, then `-A₁` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_neg_of_isBlockIrreducible [DecidableEq Φ]
    {A₀ A₁ A₂ : Matrix Φ Φ ℝ} (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler)
    (hA₂ : ∀ i j, 0 ≤ A₂ i j) (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible) (hne : A₀ + A₂ ≠ 0) :
    (-A₁).IsNonsingularMMatrix := by
  have hZ : (-A₁).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    simp only [Matrix.neg_apply, neg_nonpos]
    exact hA₁.offDiag hij
  have hrow_eq : (-A₁) *ᵥ (1 : Φ → ℝ) = (A₀ + A₂) *ᵥ (1 : Φ → ℝ) := by
    ext i
    have hi := congr_fun hrow i
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Pi.neg_apply, Pi.add_apply,
      Pi.zero_apply] at hi ⊢
    linarith
  have hrow_nn : ∀ i : Φ, 0 ≤ ((-A₁) *ᵥ (1 : Φ → ℝ)) i := fun i ↦ by
    rw [hrow_eq]
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.add_apply]
    exact Finset.sum_nonneg fun j _ ↦ add_nonneg (hA₀ i j) (hA₂ i j)
  refine hZ.isNonsingularMMatrix_of_reachable hrow_nn fun i ↦ ?_
  obtain ⟨k₀, j₀, hkj⟩ : ∃ k₀ j₀ : Φ, (A₀ + A₂) k₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Matrix.ext fun a b ↦ hall a b)
  have hk₀_pos : 0 < ((A₀ + A₂) *ᵥ (1 : Φ → ℝ)) k₀ := by
    have hnn : ∀ j : Φ, 0 ≤ (A₀ + A₂) k₀ j := fun j ↦ add_nonneg (hA₀ k₀ j) (hA₂ k₀ j)
    have hpos_entry : 0 < (A₀ + A₂) k₀ j₀ := lt_of_le_of_ne (hnn j₀) (Ne.symm hkj)
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact lt_of_lt_of_le hpos_entry
      (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ j₀))
  have hA_off : ∀ a b : Φ, a ≠ b → 0 ≤ (A₀ + A₁ + A₂) a b := fun a b hab ↦ by
    simp only [Matrix.add_apply]
    exact add_nonneg (add_nonneg (hA₀ a b) (hA₁.offDiag hab)) (hA₂ a b)
  have hreach := hirr.forall_reflTransGen_ne_and_pos hA_off i k₀
  obtain ⟨l, hc, hh, hl⟩ := exists_list_chain_of_rtg hreach
  classical
  obtain ⟨k, hpk, l', hc', hh', hl', hdrop'⟩ :=
    exists_rtg_to_pred_of_chain (p := fun z ↦ 0 < ((A₀ + A₂) *ᵥ (1 : Φ → ℝ)) z)
      l hc hh hl hk₀_pos
  have hrtg := rtg_neg_offDiagAdj_of_nonpos_chain hA₀ hA₂ l' hc'
    (fun z hz ↦ le_of_not_gt (hdrop' z hz)) hh' hl'
  exact ⟨k, hrtg, by simpa only [hrow_eq] using hpk⟩

/-- Under the hypotheses of `isNonsingularMMatrix_neg_of_isBlockIrreducible`, `-A₁` is a unit. -/
theorem isUnit_neg_of_isBlockIrreducible [DecidableEq Φ]
    {A₀ A₁ A₂ : Matrix Φ Φ ℝ} (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler)
    (hA₂ : ∀ i j, 0 ≤ A₂ i j) (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible) (hne : A₀ + A₂ ≠ 0) :
    IsUnit (-A₁) :=
  (isNonsingularMMatrix_neg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne).isUnit

/-- Under the hypotheses of `isNonsingularMMatrix_neg_of_isBlockIrreducible`, `(-A₁)⁻¹ ≥ 0`. -/
theorem inv_neg_nonneg_of_isBlockIrreducible [DecidableEq Φ]
    {A₀ A₁ A₂ : Matrix Φ Φ ℝ} (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler)
    (hA₂ : ∀ i j, 0 ≤ A₂ i j) (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible) (hne : A₀ + A₂ ≠ 0) (i j : Φ) :
    0 ≤ (-A₁)⁻¹ i j :=
  (isNonsingularMMatrix_neg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne).inv_nonneg i j

/-- Every block-irreducible Markov generator `A` admits a unique entrywise strictly positive
stationary probability row vector `φ` (`φ ᵥ* A = 0` and `∑ i, φ i = 1`). -/
theorem existsUnique_stationaryVec_of_isBlockIrreducible {A : Matrix Φ Φ ℝ}
    (hA : A.IsMarkovGenerator) (hirr : A.IsBlockIrreducible) :
    ∃! φ : Φ → ℝ, (∀ i, 0 < φ i) ∧ φ ᵥ* A = 0 ∧ ∑ i, φ i = 1 := by
  have hK : Aᵀ.IsKolmogorov := by
    rw [Matrix.isKolmogorov_iff]
    exact ⟨hA.isMetzler.transpose, fun j ↦ by simpa using hA.row_sum j⟩
  have hirrT : Aᵀ.IsBlockIrreducible := Matrix.isBlockIrreducible_transpose_iff.mpr hirr
  obtain ⟨φ, ⟨hφ, _⟩, huniq⟩ := hK.existsUnique_normalized_perronVec_of_isBlockIrreducible hirrT
  refine ⟨φ, ⟨hφ.1, by simpa [Matrix.mulVec_transpose] using hφ.2.1, hφ.2.2⟩,
    fun φ' ⟨h1, h2, h3⟩ ↦ huniq φ' ⟨⟨h1, by simpa [Matrix.mulVec_transpose] using h2, h3⟩, ?_⟩⟩
  intro w hw
  have hZneg : (-Aᵀ).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_nonpos]
    exact hA.offDiag hij.symm
  have hirr_neg : (-Aᵀ).IsBlockIrreducible := (Matrix.isBlockIrreducible_neg_iff Aᵀ).mpr hirrT
  have hspan := (hZneg.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible hirr_neg h1
    (by rw [Matrix.neg_mulVec, Matrix.mulVec_transpose, h2, neg_zero]) w).mp
    (by rw [Matrix.neg_mulVec, hw, neg_zero])
  rcases hspan with ⟨c, rfl⟩
  have hsum : ∑ i, (c • φ') i = c := by simp [← Finset.mul_sum, h3]
  rw [hsum]

/-- **Finite-state Poisson equation**: for a block-irreducible Markov generator `A` with
stationary probability vector `φ`, every centered vector `v` (`φ ⬝ᵥ v = 0`) lies in the
column space of `A` (`∃ h, A *ᵥ h = v`). -/
theorem exists_mulVec_eq_of_dotProduct_eq_zero {A : Matrix Φ Φ ℝ}
    (hA : A.IsMarkovGenerator) (hirr : A.IsBlockIrreducible) {φ : Φ → ℝ}
    (hφ_pos : ∀ i, 0 < φ i) (hφ_stat : φ ᵥ* A = 0) {v : Φ → ℝ} (hv : φ ⬝ᵥ v = 0) :
    ∃ h : Φ → ℝ, A *ᵥ h = v := by
  classical
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hcompl := Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose Aᵀ
  have hsup : LinearMap.ker Aᵀ.mulVecLin ⊔ LinearMap.range Aᵀᴴ.mulVecLin = ⊤ := hcompl.sup_eq_top
  have hv_mem : v ∈ LinearMap.ker Aᵀ.mulVecLin ⊔ LinearMap.range Aᵀᴴ.mulVecLin := by
    rw [hsup]
    trivial
  obtain ⟨k, hk_ker, r, ⟨h, rfl⟩, hkr⟩ := Submodule.mem_sup.mp hv_mem
  have hATk : Aᵀ *ᵥ k = 0 := hk_ker
  have hZneg : (-Aᵀ).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_nonpos]
    exact hA.offDiag hij.symm
  have hirr_neg : (-Aᵀ).IsBlockIrreducible :=
    (Matrix.isBlockIrreducible_neg_iff Aᵀ).mpr (Matrix.isBlockIrreducible_transpose_iff.mpr hirr)
  have hnegATφ : (-Aᵀ) *ᵥ φ = 0 := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_transpose, hφ_stat, neg_zero]
  obtain ⟨c, rfl⟩ := (hZneg.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible hirr_neg
    hφ_pos hnegATφ k).mp (by rw [Matrix.neg_mulVec, hATk, neg_zero])
  have hATH : Aᵀᴴ = A := by ext i j; simp
  have hdot_range : φ ⬝ᵥ (A *ᵥ h) = 0 := by
    rw [Matrix.dotProduct_mulVec, hφ_stat, zero_dotProduct]
  have hdot_k : φ ⬝ᵥ (c • φ) = c * (φ ⬝ᵥ φ) := by
    simp [dotProduct_smul, smul_eq_mul]
  have hdot_sum : φ ⬝ᵥ (c • φ) + φ ⬝ᵥ (A *ᵥ h) = 0 := by
    rw [← dotProduct_add]
    simpa [hATH] using (congr_arg (φ ⬝ᵥ ·) hkr).trans hv
  rw [hdot_range, add_zero, hdot_k] at hdot_sum
  have hφφ_pos : 0 < φ ⬝ᵥ φ := by
    obtain ⟨i₀⟩ := hirr.nonempty
    simp only [dotProduct]
    exact Finset.sum_pos (fun i _ ↦ mul_pos (hφ_pos i) (hφ_pos i)) ⟨i₀, Finset.mem_univ i₀⟩
  have hc0 : c = 0 := (mul_eq_zero.mp hdot_sum).resolve_right hφφ_pos.ne'
  subst hc0
  rw [zero_smul, zero_add] at hkr
  exact ⟨h, by simpa [hATH] using hkr⟩

/-- **Dual finite-state Poisson equation**: for a block-irreducible Markov generator `A`,
every vector `v` with zero total sum (`(1 : Φ → ℝ) ⬝ᵥ v = 0`) lies in the column space of `Aᵀ`
(`∃ h, Aᵀ *ᵥ h = v`). -/
theorem exists_transpose_mulVec_eq_of_dotProduct_eq_zero {A : Matrix Φ Φ ℝ}
    (hA : A.IsMarkovGenerator) (hirr : A.IsBlockIrreducible)
    {v : Φ → ℝ} (hv : (1 : Φ → ℝ) ⬝ᵥ v = 0) :
    ∃ h : Φ → ℝ, Aᵀ *ᵥ h = v := by
  classical
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hcompl := Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose A
  have hsup : LinearMap.ker A.mulVecLin ⊔ LinearMap.range Aᴴ.mulVecLin = ⊤ := hcompl.sup_eq_top
  have hv_mem : v ∈ LinearMap.ker A.mulVecLin ⊔ LinearMap.range Aᴴ.mulVecLin := by
    rw [hsup]
    trivial
  obtain ⟨k, hk_ker, r, ⟨h, rfl⟩, hkr⟩ := Submodule.mem_sup.mp hv_mem
  have hAk : A *ᵥ k = 0 := hk_ker
  have hZneg : (-A).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    simp only [Matrix.neg_apply, neg_nonpos]
    exact hA.offDiag hij
  have hirr_neg : (-A).IsBlockIrreducible := (Matrix.isBlockIrreducible_neg_iff A).mpr hirr
  have h1eq : (1 : Φ → ℝ) = fun _ ↦ 1 := rfl
  have hA1 : A *ᵥ (1 : Φ → ℝ) = 0 := by rw [h1eq]; exact hA.mulVec_const 1
  have hnegA1 : (-A) *ᵥ (1 : Φ → ℝ) = 0 := by rw [Matrix.neg_mulVec, hA1, neg_zero]
  obtain ⟨c, rfl⟩ := (hZneg.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible hirr_neg
    (fun _ ↦ zero_lt_one) hnegA1 k).mp (by rw [Matrix.neg_mulVec, hAk, neg_zero])
  have hAH : Aᴴ = Aᵀ := by ext i j; simp
  have hkr' : c • (1 : Φ → ℝ) + Aᵀ *ᵥ h = v := by rw [← hAH]; exact hkr
  have hdot_range : (1 : Φ → ℝ) ⬝ᵥ (Aᵀ *ᵥ h) = 0 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hA1, zero_dotProduct]
  have hdot_k : (1 : Φ → ℝ) ⬝ᵥ (c • (1 : Φ → ℝ)) = c * ((1 : Φ → ℝ) ⬝ᵥ (1 : Φ → ℝ)) := by
    simp [dotProduct_smul, smul_eq_mul]
  have hdot_sum : (1 : Φ → ℝ) ⬝ᵥ (c • (1 : Φ → ℝ)) + (1 : Φ → ℝ) ⬝ᵥ (Aᵀ *ᵥ h) = 0 := by
    rw [← dotProduct_add, hkr', hv]
  rw [hdot_range, add_zero, hdot_k] at hdot_sum
  have h11_pos : 0 < (1 : Φ → ℝ) ⬝ᵥ (1 : Φ → ℝ) := by
    obtain ⟨i₀⟩ := hirr.nonempty
    simp only [dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_pos (fun _ _ ↦ zero_lt_one) ⟨i₀, Finset.mem_univ i₀⟩
  have hc0 : c = 0 := (mul_eq_zero.mp hdot_sum).resolve_right h11_pos.ne'
  subst hc0
  rw [zero_smul, zero_add] at hkr'
  exact ⟨h, hkr'⟩

end MMatrixAndPoisson

end Matrix

namespace ProbabilityTheory

section NeutsRateIteration

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [DecidableEq Φ] in
private lemma mat_mul_nonneg {M N : Matrix Φ Φ ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hN : ∀ i j, 0 ≤ N i j) (i j : Φ) : 0 ≤ (M * N) i j :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM i k) (hN k j)

private lemma mat_pow_nonneg {M : Matrix Φ Φ ℝ} (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : Φ) :
    0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact mat_mul_nonneg ih hM i j

omit [DecidableEq Φ] in
private lemma mat_mul_le_mul {M₁ M₂ N₁ N₂ : Matrix Φ Φ ℝ}
    (hM₁ : ∀ i j, 0 ≤ M₁ i j) (hM : ∀ i j, M₁ i j ≤ M₂ i j)
    (hN₁ : ∀ i j, 0 ≤ N₁ i j) (hN : ∀ i j, N₁ i j ≤ N₂ i j) (i j : Φ) :
    (M₁ * N₁) i j ≤ (M₂ * N₂) i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul (hM i k) (hN k j) (hN₁ k j)
    (le_trans (hM₁ i k) (hM i k))

private lemma mat_sq_le_sq {M₁ M₂ : Matrix Φ Φ ℝ}
    (hM₁ : ∀ i j, 0 ≤ M₁ i j) (hM : ∀ i j, M₁ i j ≤ M₂ i j) (i j : Φ) :
    (M₁ ^ 2) i j ≤ (M₂ ^ 2) i j := by
  rw [sq, sq]
  exact mat_mul_le_mul hM₁ hM hM₁ hM i j

omit [DecidableEq Φ] in
private lemma vecMul_le_of_nonneg {v w : Φ → ℝ} (hvw : ∀ i, v i ≤ w i)
    {M : Matrix Φ Φ ℝ} (hM : ∀ i j, 0 ≤ M i j) (j : Φ) :
    (v ᵥ* M) j ≤ (w ᵥ* M) j := by
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hvw i) (hM i j)

omit [DecidableEq Φ] in
private lemma vecMul_nonneg_of_nonneg {v : Φ → ℝ} (hv : ∀ i, 0 ≤ v i)
    {M : Matrix Φ Φ ℝ} (hM : ∀ i j, 0 ≤ M i j) (j : Φ) :
    0 ≤ (v ᵥ* M) j := by
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (hM i j)

/-- Neuts' Picard-type matrix sequence $R_0 = 0$, $R_{n+1} = (A_0 + R_n^2 A_2)(-A_1)^{-1}$. -/
noncomputable def neutsRateIter (A₀ A₁ A₂ : Matrix Φ Φ ℝ) : ℕ → Matrix Φ Φ ℝ
  | 0 => 0
  | n + 1 => (A₀ + neutsRateIter A₀ A₁ A₂ n ^ 2 * A₂) * (-A₁)⁻¹

@[simp] theorem neutsRateIter_zero (A₀ A₁ A₂ : Matrix Φ Φ ℝ) :
    neutsRateIter A₀ A₁ A₂ 0 = 0 := by rw [neutsRateIter]

@[simp] theorem neutsRateIter_succ (A₀ A₁ A₂ : Matrix Φ Φ ℝ) (n : ℕ) :
    neutsRateIter A₀ A₁ A₂ (n + 1) = (A₀ + neutsRateIter A₀ A₁ A₂ n ^ 2 * A₂) * (-A₁)⁻¹ := by
  rw [neutsRateIter]

/-- Entrywise nonnegativity of `neutsRateIter`. -/
theorem neutsRateIter_nonneg {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hA₁inv : ∀ i j, 0 ≤ (-A₁)⁻¹ i j) (n : ℕ) (i j : Φ) :
    0 ≤ neutsRateIter A₀ A₁ A₂ n i j := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [neutsRateIter_succ]
    refine mat_mul_nonneg (fun a b ↦ add_nonneg (hA₀ a b) ?_) hA₁inv i j
    exact mat_mul_nonneg (mat_pow_nonneg ih 2) hA₂ a b

/-- Entrywise monotonicity `R_n ≤ R_{n+1}` of `neutsRateIter`. -/
theorem neutsRateIter_mono {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hA₁inv : ∀ i j, 0 ≤ (-A₁)⁻¹ i j) (n : ℕ) (i j : Φ) :
    neutsRateIter A₀ A₁ A₂ n i j ≤ neutsRateIter A₀ A₁ A₂ (n + 1) i j := by
  induction n generalizing i j with
  | zero =>
    rw [neutsRateIter_zero, Matrix.zero_apply]
    exact neutsRateIter_nonneg hA₀ hA₂ hA₁inv 1 i j
  | succ n ih =>
    rw [neutsRateIter_succ, neutsRateIter_succ]
    have hnn := neutsRateIter_nonneg hA₀ hA₂ hA₁inv n
    refine mat_mul_le_mul
      (fun a b ↦ add_nonneg (hA₀ a b) (mat_mul_nonneg (mat_pow_nonneg hnn 2) hA₂ a b))
      (fun a b ↦ add_le_add_right
        (mat_mul_le_mul (mat_pow_nonneg hnn 2) (mat_sq_le_sq hnn ih)
          hA₂ (fun _ _ ↦ le_rfl) a b) _)
      hA₁inv (fun _ _ ↦ le_rfl) i j

/-- Every nonnegative solution `R` of `IsRateMatrix A₀ A₁ A₂ R` dominates `neutsRateIter`. -/
theorem neutsRateIter_le_of_isRateMatrix {A₀ A₁ A₂ R : Matrix Φ Φ ℝ}
    (hR : IsRateMatrix A₀ A₁ A₂ R) (hRnn : ∀ i j, 0 ≤ R i j)
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hA₁ : IsUnit (-A₁)) (hA₁inv : ∀ i j, 0 ≤ (-A₁)⁻¹ i j) (n : ℕ) (i j : Φ) :
    neutsRateIter A₀ A₁ A₂ n i j ≤ R i j := by
  have hReq : R = (A₀ + R ^ 2 * A₂) * (-A₁)⁻¹ := by
    have h1 : R * (-A₁) = A₀ + R ^ 2 * A₂ := by
      rw [Matrix.mul_neg]
      have h0 : A₀ + R * A₁ + R ^ 2 * A₂ = 0 := hR
      calc
        -(R * A₁) = A₀ + R ^ 2 * A₂ - (A₀ + R * A₁ + R ^ 2 * A₂) := by abel
        _ = A₀ + R ^ 2 * A₂ := by rw [h0, sub_zero]
    rw [← h1, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA₁), Matrix.mul_one]
  induction n generalizing i j with
  | zero =>
    rw [neutsRateIter_zero, Matrix.zero_apply]
    exact hRnn i j
  | succ n ih =>
    rw [neutsRateIter_succ, hReq]
    have hnn := neutsRateIter_nonneg hA₀ hA₂ hA₁inv n
    refine mat_mul_le_mul
      (fun a b ↦ add_nonneg (hA₀ a b) (mat_mul_nonneg (mat_pow_nonneg hnn 2) hA₂ a b))
      (fun a b ↦ add_le_add_right
        (mat_mul_le_mul (mat_pow_nonneg hnn 2) (mat_sq_le_sq hnn ih)
          hA₂ (fun _ _ ↦ le_rfl) a b) _)
      hA₁inv (fun _ _ ↦ le_rfl) i j

omit [DecidableEq Φ] in
private lemma add_ne_zero_of_subcritical {A₀ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    {φ : Φ → ℝ} (hφ_pos : ∀ i, 0 < φ i)
    (hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ)) :
    A₀ + A₂ ≠ 0 := by
  intro h0
  have hA₂0 : A₂ = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    have hij : (A₀ + A₂) i j = (0 : Matrix Φ Φ ℝ) i j :=
      congr_arg (fun M : Matrix Φ Φ ℝ ↦ M i j) h0
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    linarith [hA₀ i j, hA₂ i j]
  have h1 : 0 ≤ (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) := by
    simp only [dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ vecMul_nonneg_of_nonneg (fun i ↦ (hφ_pos i).le) hA₀ j
  rw [hA₂0, Matrix.vecMul_zero, zero_dotProduct] at hdrift
  linarith

omit [DecidableEq Φ] in
private lemma isMarkovGenerator_of_qbd_blocks {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0) :
    (A₀ + A₁ + A₂).IsMarkovGenerator :=
  ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ by
    simp only [Matrix.add_apply]
    exact add_nonneg (add_nonneg (hA₀ i j) (hA₁.offDiag hij)) (hA₂ i j),
   fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congr_fun hrow i⟩

/-- **Subcritical Foster–Lyapunov contraction bound**: when $A = A_0 + A_1 + A_2$ is a
block-irreducible Markov generator with stationary probability vector $\varphi$ and strictly
negative level drift $(\varphi A_0)\cdot \mathbf{1} < (\varphi A_2)\cdot \mathbf{1}$, there
exist a strictly positive weight vector $w$ and $\varepsilon \in (0, 1)$ such that
$w R_n \le (1 - \varepsilon) w$ entrywise for every Neuts iterate $R_n$. -/
theorem vecMul_neutsRateIter_le {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible)
    {φ : Φ → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0)
    (hφ_sum : ∑ i, φ i = 1)
    (hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ)) :
    ∃ w : Φ → ℝ, (∀ i, 0 < w i) ∧ ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ n : ℕ, w ᵥ* neutsRateIter A₀ A₁ A₂ n ≤ (1 - ε) • w := by
  have hne := add_ne_zero_of_subcritical hA₀ hA₂ hφ_pos hdrift
  have hA_gen := isMarkovGenerator_of_qbd_blocks hA₀ hA₁ hA₂ hrow
  have hA₁u := Matrix.isUnit_neg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne
  have hA₁inv := Matrix.inv_neg_nonneg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne
  let d : ℝ := (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ) - (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ)
  have hd_pos : 0 < d := sub_pos.mpr hdrift
  let rhs : Φ → ℝ := (A₂ᵀ - A₀ᵀ) *ᵥ φ - d • φ
  have hrhs_orth : (1 : Φ → ℝ) ⬝ᵥ rhs = 0 := by
    have h1 : (1 : Φ → ℝ) ⬝ᵥ ((A₂ᵀ - A₀ᵀ) *ᵥ φ) =
        (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ) - (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.vecMul_transpose, dotProduct_comm (A₂ *ᵥ 1) φ,
        dotProduct_comm (A₀ *ᵥ 1) φ, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    have h2 : (1 : Φ → ℝ) ⬝ᵥ (d • φ) = d := by
      simp [dotProduct, ← Finset.mul_sum, hφ_sum]
    simp [rhs, dotProduct_sub, h1, h2, d]
  obtain ⟨h, hh⟩ := Matrix.exists_transpose_mulVec_eq_of_dotProduct_eq_zero hA_gen hirr hrhs_orth
  have hneΦ : Nonempty Φ := hirr.nonempty
  have hATφ : (A₀ + A₁ + A₂)ᵀ *ᵥ φ = 0 := by
    rw [Matrix.mulVec_transpose, hφ_stat]
  let H : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |h i|)
  have hH_pos : 0 < H := by
    obtain ⟨i₀⟩ := hneΦ
    have hle := Finset.le_sup' (fun i ↦ |h i|) (Finset.mem_univ i₀)
    have habs : 0 ≤ |h i₀| := abs_nonneg _
    dsimp [H]; linarith
  let B : Φ → ℝ := fun i ↦ |((A₂ᵀ *ᵥ φ) i)| + |(((A₁ᵀ + 2 • A₂ᵀ) *ᵥ h) i)| + |((A₂ᵀ *ᵥ h) i)|
  let M : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty B
  have hM_pos : 0 < M := by
    obtain ⟨i₀⟩ := hneΦ
    have hBi : 0 ≤ B i₀ := by dsimp [B]; positivity
    have hle := Finset.le_sup' B (Finset.mem_univ i₀)
    dsimp [M]; linarith
  let φmin : ℝ := Finset.univ.inf' Finset.univ_nonempty φ
  have hφmin_pos : 0 < φmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hφ_pos i
  let ε : ℝ := min (1 / 2) (min (φmin / (2 * H)) ((d * φmin) / (2 * M)))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (lt_min (div_pos hφmin_pos (by positivity))
      (div_pos (mul_pos hd_pos hφmin_pos) (by positivity)))
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let w : Φ → ℝ := φ + ε • h
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by
    have hhi : |h i| ≤ H := by
      have hle := Finset.le_sup' (fun k ↦ |h k|) (Finset.mem_univ i)
      dsimp [H]; linarith
    have hφi : φmin ≤ φ i := Finset.inf'_le φ (Finset.mem_univ i)
    have hεH : ε ≤ φmin / (2 * H) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hbound_h : ε * |h i| ≤ φ i / 2 := by
      calc ε * |h i| ≤ ε * H := mul_le_mul_of_nonneg_left hhi hε_pos.le
        _ ≤ (φmin / (2 * H)) * H := mul_le_mul_of_nonneg_right hεH hH_pos.le
        _ = φmin / 2 := by field_simp [hH_pos.ne']
        _ ≤ φ i / 2 := by linarith
    have hneg_le : -(ε * h i) ≤ ε * |h i| := by
      calc -(ε * h i) = ε * (-h i) := by ring
        _ ≤ ε * |h i| := mul_le_mul_of_nonneg_left (neg_le_abs _) hε_pos.le
    have hw_eq : w i = φ i + ε * h i := rfl
    linarith [hφ_pos i]
  have hquad : w ᵥ* (A₀ + (1 - ε) • A₁ + (1 - ε) ^ 2 • A₂) ≤ 0 := by
    intro j
    have hA1φ : A₁ᵀ *ᵥ φ = -(A₀ᵀ + A₂ᵀ) *ᵥ φ := by
      have h0 : (A₀ᵀ + A₁ᵀ + A₂ᵀ) *ᵥ φ = 0 := by
        simpa [Matrix.transpose_add] using hATφ
      ext i
      have hi := congr_fun h0 i
      simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply,
        Pi.zero_apply] at hi ⊢
      linarith
    have hstep1 : ((A₀ᵀ + (1 - ε) • A₁ᵀ + (1 - ε) ^ 2 • A₂ᵀ) *ᵥ φ) j =
        ε * ((A₀ᵀ - A₂ᵀ) *ᵥ φ) j + ε ^ 2 * (A₂ᵀ *ᵥ φ) j := by
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hA1φ, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Matrix.neg_mulVec, Pi.neg_apply, smul_eq_mul]
      ring
    have hstep2 : ((A₀ᵀ + (1 - ε) • A₁ᵀ + (1 - ε) ^ 2 • A₂ᵀ) *ᵥ h) j =
        rhs j + ε * (-((A₁ᵀ + 2 • A₂ᵀ) *ᵥ h) j + ε * (A₂ᵀ *ᵥ h) j) := by
      have hATh_j : ((A₀ᵀ + A₁ᵀ + A₂ᵀ) *ᵥ h) j = rhs j := by
        simpa [Matrix.transpose_add] using congr_fun hh j
      rw [← hATh_j]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hMj : B j ≤ M := by
      have := Finset.le_sup' B (Finset.mem_univ j)
      dsimp [M]; linarith
    have hε_le_one : ε ≤ 1 := hε_lt_one.le
    have hC_le : (A₂ᵀ *ᵥ φ) j - ((A₁ᵀ + 2 • A₂ᵀ) *ᵥ h) j + ε * (A₂ᵀ *ᵥ h) j ≤ M := by
      have h1 : (A₂ᵀ *ᵥ φ) j ≤ |(A₂ᵀ *ᵥ φ) j| := le_abs_self _
      have h2 : -((A₁ᵀ + 2 • A₂ᵀ) *ᵥ h) j ≤ |((A₁ᵀ + 2 • A₂ᵀ) *ᵥ h) j| := neg_le_abs _
      have h3 : ε * (A₂ᵀ *ᵥ h) j ≤ |(A₂ᵀ *ᵥ h) j| := by
        calc ε * (A₂ᵀ *ᵥ h) j ≤ ε * |(A₂ᵀ *ᵥ h) j| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
          _ ≤ 1 * |(A₂ᵀ *ᵥ h) j| := mul_le_mul_of_nonneg_right hε_le_one (abs_nonneg _)
          _ = |(A₂ᵀ *ᵥ h) j| := one_mul _
      dsimp [B] at hMj
      linarith
    have hεM : ε * M ≤ d * φ j / 2 := by
      have hφj : φmin ≤ φ j := Finset.inf'_le φ (Finset.mem_univ j)
      have hε_bound : ε ≤ (d * φmin) / (2 * M) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      calc ε * M ≤ ((d * φmin) / (2 * M)) * M :=
            mul_le_mul_of_nonneg_right hε_bound hM_pos.le
        _ = d * φmin / 2 := by field_simp [hM_pos.ne']
        _ ≤ d * φ j / 2 := by nlinarith [hd_pos]
    have hlhs_eq : (w ᵥ* (A₀ + (1 - ε) • A₁ + (1 - ε) ^ 2 • A₂)) j =
        ((A₀ᵀ + (1 - ε) • A₁ᵀ + (1 - ε) ^ 2 • A₂ᵀ) *ᵥ w) j := by
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hlhs_eq]
    dsimp [w]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hstep1, hstep2]
    dsimp [rhs]
    simp only [Pi.sub_apply, Matrix.sub_mulVec]
    have hquad_bound : ε ^ 2 * ((A₂ᵀ *ᵥ φ) j - ((A₁ᵀ + 2 • A₂ᵀ) *ᵥ h) j + ε * (A₂ᵀ *ᵥ h) j) ≤
        ε * (ε * M) := by
      nlinarith [sq_nonneg ε, hε_pos]
    nlinarith [hε_pos]
  let α : ℝ := 1 - ε
  have hα_pos : 0 < α := sub_pos.mpr hε_lt_one
  have hquad' : ∀ j, (w ᵥ* (A₀ + α ^ 2 • A₂)) j ≤ α * (w ᵥ* (-A₁)) j := by
    intro j
    have hj := hquad j
    simp only [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_neg, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    dsimp [α]
    linarith
  refine ⟨w, hw_pos, ε, hε_pos, hε_lt_one, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro j
    rw [neutsRateIter_zero, Matrix.vecMul_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (sub_nonneg.mpr hε_lt_one.le) (hw_pos j).le
  | succ n ih =>
    intro j
    have ih2 : ∀ k, (w ᵥ* neutsRateIter A₀ A₁ A₂ n ^ 2) k ≤ α ^ 2 * w k := by
      intro k
      rw [sq, ← Matrix.vecMul_vecMul]
      have hnn := neutsRateIter_nonneg hA₀ hA₂ hA₁inv n
      calc ((w ᵥ* neutsRateIter A₀ A₁ A₂ n) ᵥ* neutsRateIter A₀ A₁ A₂ n) k
          ≤ ((α • w) ᵥ* neutsRateIter A₀ A₁ A₂ n) k := vecMul_le_of_nonneg ih hnn k
        _ = α * (w ᵥ* neutsRateIter A₀ A₁ A₂ n) k := by
            rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
        _ ≤ α * (α * w k) := mul_le_mul_of_nonneg_left (ih k) hα_pos.le
        _ = α ^ 2 * w k := by ring
    rw [neutsRateIter_succ, ← Matrix.vecMul_vecMul]
    have hstep_le : ∀ k, (w ᵥ* (A₀ + neutsRateIter A₀ A₁ A₂ n ^ 2 * A₂)) k ≤
        α * (w ᵥ* (-A₁)) k := by
      intro k
      rw [Matrix.vecMul_add, Pi.add_apply, ← Matrix.vecMul_vecMul]
      have hA₂_part : ((w ᵥ* neutsRateIter A₀ A₁ A₂ n ^ 2) ᵥ* A₂) k ≤
          α ^ 2 * (w ᵥ* A₂) k := by
        calc ((w ᵥ* neutsRateIter A₀ A₁ A₂ n ^ 2) ᵥ* A₂) k
            ≤ ((α ^ 2 • w) ᵥ* A₂) k := vecMul_le_of_nonneg ih2 hA₂ k
          _ = α ^ 2 * (w ᵥ* A₂) k := by
              rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
      have hq := hquad' k
      simp only [Matrix.vecMul_add, Matrix.vecMul_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hq
      linarith
    calc ((w ᵥ* (A₀ + neutsRateIter A₀ A₁ A₂ n ^ 2 * A₂)) ᵥ* (-A₁)⁻¹) j
        ≤ ((α • (w ᵥ* (-A₁))) ᵥ* (-A₁)⁻¹) j := vecMul_le_of_nonneg hstep_le hA₁inv j
      _ = α * ((w ᵥ* (-A₁)) ᵥ* (-A₁)⁻¹) j := by
          rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
      _ = α * w j := by
          rw [Matrix.vecMul_vecMul,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA₁u),
            Matrix.vecMul_one]

/-- Neuts' minimal nonnegative rate matrix $R = \sup_n R_n$. -/
noncomputable def neutsRateMatrix (A₀ A₁ A₂ : Matrix Φ Φ ℝ) : Matrix Φ Φ ℝ :=
  fun i j ↦ ⨆ n, neutsRateIter A₀ A₁ A₂ n i j

@[simp] theorem neutsRateMatrix_apply (A₀ A₁ A₂ : Matrix Φ Φ ℝ) (i j : Φ) :
    neutsRateMatrix A₀ A₁ A₂ i j = ⨆ n, neutsRateIter A₀ A₁ A₂ n i j := by
  rw [neutsRateMatrix]

/-- Entrywise and matrix convergence $R_n \to R$ whenever the iterates are entrywise bounded. -/
theorem tendsto_neutsRateIter {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hA₁inv : ∀ i j, 0 ≤ (-A₁)⁻¹ i j)
    (hbdd : ∀ i j, BddAbove (Set.range fun n ↦ neutsRateIter A₀ A₁ A₂ n i j)) :
    Tendsto (neutsRateIter A₀ A₁ A₂) atTop (𝓝 (neutsRateMatrix A₀ A₁ A₂)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa only [neutsRateMatrix_apply] using tendsto_atTop_ciSup
    (monotone_nat_of_le_succ fun n ↦ neutsRateIter_mono hA₀ hA₂ hA₁inv n i j) (hbdd i j)

/-- Cauchy operator-norm proximity $\exists n,\; \|R_{n+1} - R_n\| < \varepsilon$ under
convergence. -/
theorem exists_norm_neutsRateIter_sub_lt {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hA₁inv : ∀ i j, 0 ≤ (-A₁)⁻¹ i j)
    (hbdd : ∀ i j, BddAbove (Set.range fun n ↦ neutsRateIter A₀ A₁ A₂ n i j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (open scoped Matrix.Norms.Operator in
      ‖neutsRateIter A₀ A₁ A₂ (n + 1) - neutsRateIter A₀ A₁ A₂ n‖) < ε := by
  have ht := tendsto_neutsRateIter hA₀ hA₂ hA₁inv hbdd
  have ht1 : Tendsto (fun n ↦ neutsRateIter A₀ A₁ A₂ (n + 1)) atTop
      (𝓝 (neutsRateMatrix A₀ A₁ A₂)) := ht.comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun n ↦ neutsRateIter A₀ A₁ A₂ (n + 1) - neutsRateIter A₀ A₁ A₂ n)
      atTop (𝓝 0) := by
    simpa only [sub_self] using ht1.sub ht
  open scoped Matrix.Norms.Operator in
  have hnorm : Tendsto
      (fun n ↦ ‖neutsRateIter A₀ A₁ A₂ (n + 1) - neutsRateIter A₀ A₁ A₂ n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsub
  exact ((tendsto_order.mp hnorm).2 ε hε).exists

/-- Cauchy $\ell^\infty$ operator-norm proximity
$\exists n,\; \|R_{n+1} - R_n\|_\infty < \varepsilon$. -/
theorem exists_linftyOpNorm_neutsRateIter_sub_lt {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hA₁inv : ∀ i j, 0 ≤ (-A₁)⁻¹ i j)
    (hbdd : ∀ i j, BddAbove (Set.range fun n ↦ neutsRateIter A₀ A₁ A₂ n i j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (neutsRateIter A₀ A₁ A₂ (n + 1) - neutsRateIter A₀ A₁ A₂ n).linftyOpNorm < ε :=
  exists_norm_neutsRateIter_sub_lt hA₀ hA₂ hA₁inv hbdd hε

/-- Cauchy entrywise proximity
$\exists n,\; \forall i\, j,\; |R_{n+1}(i,j) - R_n(i,j)| < \varepsilon$ under convergence. -/
theorem exists_entrywise_neutsRateIter_sub_lt {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hA₁inv : ∀ i j, 0 ≤ (-A₁)⁻¹ i j)
    (hbdd : ∀ i j, BddAbove (Set.range fun n ↦ neutsRateIter A₀ A₁ A₂ n i j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ i j : Φ,
      |neutsRateIter A₀ A₁ A₂ (n + 1) i j - neutsRateIter A₀ A₁ A₂ n i j| < ε := by
  obtain ⟨n, hn⟩ := exists_norm_neutsRateIter_sub_lt hA₀ hA₂ hA₁inv hbdd hε
  refine ⟨n, fun i j ↦ lt_of_le_of_lt ?_ hn⟩
  simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
    (open scoped Matrix.Norms.Operator in
      Matrix.norm_apply_le_linfty_opNorm
        (neutsRateIter A₀ A₁ A₂ (n + 1) - neutsRateIter A₀ A₁ A₂ n) i j)

/-- Nonnegativity of `neutsRateMatrix` (directly from `R₀ = 0` and entrywise upper bounds). -/
theorem neutsRateMatrix_nonneg {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hbdd : ∀ i j, BddAbove (Set.range fun n ↦ neutsRateIter A₀ A₁ A₂ n i j)) (i j : Φ) :
    0 ≤ neutsRateMatrix A₀ A₁ A₂ i j := by
  have h0 : neutsRateIter A₀ A₁ A₂ 0 i j = 0 := by simp
  rw [← h0, neutsRateMatrix_apply]
  exact le_ciSup (hbdd i j) 0

/-- `neutsRateMatrix` solves the quadratic rate equation $A_0 + R A_1 + R^2 A_2 = 0$. -/
theorem isRateMatrix_neutsRateMatrix {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hA₁ : IsUnit (-A₁)) (hA₁inv : ∀ i j, 0 ≤ (-A₁)⁻¹ i j)
    (hbdd : ∀ i j, BddAbove (Set.range fun n ↦ neutsRateIter A₀ A₁ A₂ n i j)) :
    IsRateMatrix A₀ A₁ A₂ (neutsRateMatrix A₀ A₁ A₂) := by
  have ht := tendsto_neutsRateIter hA₀ hA₂ hA₁inv hbdd
  have ht1 : Tendsto (fun n ↦ neutsRateIter A₀ A₁ A₂ (n + 1)) atTop
      (𝓝 (neutsRateMatrix A₀ A₁ A₂)) := ht.comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun n ↦ (A₀ + neutsRateIter A₀ A₁ A₂ n ^ 2 * A₂) * (-A₁)⁻¹) atTop
      (𝓝 ((A₀ + neutsRateMatrix A₀ A₁ A₂ ^ 2 * A₂) * (-A₁)⁻¹)) :=
    (tendsto_const_nhds.add ((ht.pow 2).mul tendsto_const_nhds)).mul tendsto_const_nhds
  have hfix : neutsRateMatrix A₀ A₁ A₂ =
      (A₀ + neutsRateMatrix A₀ A₁ A₂ ^ 2 * A₂) * (-A₁)⁻¹ :=
    tendsto_nhds_unique ht1 ht2
  have hmul : neutsRateMatrix A₀ A₁ A₂ * (-A₁) = A₀ + neutsRateMatrix A₀ A₁ A₂ ^ 2 * A₂ := by
    calc neutsRateMatrix A₀ A₁ A₂ * (-A₁)
        = (A₀ + neutsRateMatrix A₀ A₁ A₂ ^ 2 * A₂) * ((-A₁)⁻¹ * (-A₁)) := by
            conv_lhs => rw [hfix]
            rw [Matrix.mul_assoc]
      _ = A₀ + neutsRateMatrix A₀ A₁ A₂ ^ 2 * A₂ := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA₁),
              Matrix.mul_one]
  rw [isRateMatrix_iff]
  rw [Matrix.mul_neg] at hmul
  calc A₀ + neutsRateMatrix A₀ A₁ A₂ * A₁ + neutsRateMatrix A₀ A₁ A₂ ^ 2 * A₂
      = (A₀ + neutsRateMatrix A₀ A₁ A₂ ^ 2 * A₂) - -(neutsRateMatrix A₀ A₁ A₂ * A₁) := by abel
    _ = 0 := by rw [hmul, sub_self]

/-- Minimality: `neutsRateMatrix` is entrywise $\le$ every nonnegative rate matrix. -/
theorem neutsRateMatrix_le_of_isRateMatrix {A₀ A₁ A₂ R : Matrix Φ Φ ℝ}
    (hR : IsRateMatrix A₀ A₁ A₂ R) (hRnn : ∀ i j, 0 ≤ R i j)
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hA₁ : IsUnit (-A₁)) (hA₁inv : ∀ i j, 0 ≤ (-A₁)⁻¹ i j) (i j : Φ) :
    neutsRateMatrix A₀ A₁ A₂ i j ≤ R i j := by
  rw [neutsRateMatrix_apply]
  exact ciSup_le fun n ↦ neutsRateIter_le_of_isRateMatrix hR hRnn hA₀ hA₂ hA₁ hA₁inv n i j

/-- Boundedness of `neutsRateIter` under subcritical level drift. -/
theorem bddAbove_neutsRateIter_of_subcritical {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible)
    {φ : Φ → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0)
    (hφ_sum : ∑ i, φ i = 1)
    (hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ)) (i j : Φ) :
    BddAbove (Set.range fun n ↦ neutsRateIter A₀ A₁ A₂ n i j) := by
  have hne := add_ne_zero_of_subcritical hA₀ hA₂ hφ_pos hdrift
  have hA₁inv := Matrix.inv_neg_nonneg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne
  obtain ⟨w, hw_pos, ε, _, hε1, hbound⟩ :=
    vecMul_neutsRateIter_le hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift
  refine ⟨((1 - ε) * w j) / w i, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hnn := neutsRateIter_nonneg hA₀ hA₂ hA₁inv n
  have hle : w i * neutsRateIter A₀ A₁ A₂ n i j ≤ (1 - ε) * w j := by
    have hsum := hbound n j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hsum
    exact le_trans (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hw_pos k).le (hnn k j))
      (Finset.mem_univ i)) hsum
  exact (le_div_iff₀' (hw_pos i)).mpr hle

/-- **Spectral contraction**: under subcritical drift, $\mathrm{sp}(R) < 1$. -/
theorem realSpectralRadius_neutsRateMatrix_lt_one {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible)
    {φ : Φ → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0)
    (hφ_sum : ∑ i, φ i = 1)
    (hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ)) :
    (neutsRateMatrix A₀ A₁ A₂).realSpectralRadius < 1 := by
  have hneΦ : Nonempty Φ := hirr.nonempty
  have hne := add_ne_zero_of_subcritical hA₀ hA₂ hφ_pos hdrift
  have hA₁inv := Matrix.inv_neg_nonneg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne
  have hbdd :=
    bddAbove_neutsRateIter_of_subcritical hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift
  obtain ⟨w, hw_pos, ε, hε0, hε1, hbound⟩ :=
    vecMul_neutsRateIter_le hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift
  let R := neutsRateMatrix A₀ A₁ A₂
  have hwR : ∀ j, (w ᵥ* R) j ≤ (1 - ε) * w j := by
    intro j
    have ht := tendsto_neutsRateIter hA₀ hA₂ hA₁inv hbdd
    have hlim : Tendsto (fun n ↦ (w ᵥ* neutsRateIter A₀ A₁ A₂ n) j) atTop (𝓝 ((w ᵥ* R) j)) := by
      simp only [Matrix.vecMul, dotProduct]
      exact tendsto_finset_sum' Finset.univ fun i _ ↦ tendsto_const_nhds.mul
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ht) i)) j)
    exact le_of_tendsto' hlim fun n ↦ hbound n j
  have hR_nn : ∀ i j, 0 ≤ R i j := fun i j ↦ neutsRateMatrix_nonneg hbdd i j
  obtain ⟨r, hr0, hspec, v, hv0, hvne, hRv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hR_nn
  have hwv_pos : 0 < w ⬝ᵥ v := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
    have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv0 i₀) (Ne.symm hi₀)
    simp only [dotProduct]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw_pos i).le (hv0 i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hw_pos i₀) hvi₀⟩
  have hdot_le : r * (w ⬝ᵥ v) ≤ (1 - ε) * (w ⬝ᵥ v) := by
    have h1 : r * (w ⬝ᵥ v) = w ⬝ᵥ (R *ᵥ v) := by
      rw [hRv, dotProduct_smul, smul_eq_mul]
    have h2 : w ⬝ᵥ (R *ᵥ v) = (w ᵥ* R) ⬝ᵥ v := Matrix.dotProduct_mulVec w R v
    rw [h1, h2]
    simp only [dotProduct]
    calc ∑ j : Φ, (w ᵥ* R) j * v j
        ≤ ∑ j : Φ, ((1 - ε) * w j) * v j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hwR j) (hv0 j)
      _ = (1 - ε) * ∑ j : Φ, w j * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hr_le : r ≤ 1 - ε := le_of_mul_le_mul_right hdot_le hwv_pos
  have hrho : R.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    have hmap : R.map Complex.ofRealHom = R.map (↑) := rfl
    rw [hmap, hspec, ENNReal.toReal_ofReal hr0]
  linarith

/-- Invertibility of $I - R$ when $\mathrm{sp}(R) < 1$. -/
theorem isUnit_one_sub_of_realSpectralRadius_lt_one {R : Matrix Φ Φ ℝ}
    (hr : R.realSpectralRadius < 1) : IsUnit (1 - R) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (1 - R).mulVecLin).mpr fun v hv ↦ ?_
  have hRv : R *ᵥ v = v := by
    ext i
    have hi := congr_fun hv i
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.zero_apply] at hi
    linarith
  have hRkv : ∀ k : ℕ, (R ^ k) *ᵥ v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hRv, ih]
  let RC : Matrix Φ Φ ℂ := R.map Complex.ofRealHom
  have hspecC : spectralRadius ℂ RC < 1 := by
    rw [← Matrix.ofReal_realSpectralRadius_eq]
    exact ENNReal.ofReal_lt_one.mpr hr
  have htC : Tendsto (fun k : ℕ ↦ RC ^ k) atTop (𝓝 0) :=
    (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one RC).mpr hspecC
  ext i
  have htv : Tendsto (fun k : ℕ ↦ ((R ^ k) *ᵥ v) i) atTop (𝓝 0) := by
    simp only [Matrix.mulVec, dotProduct]
    have hsum : Tendsto (fun k : ℕ ↦ ∑ j : Φ, (R ^ k) i j * v j) atTop (𝓝 (∑ _j : Φ,
      0 * v _j)) := by
      refine tendsto_finset_sum' Finset.univ fun j _ ↦ Tendsto.mul_const _ ?_
      have hj := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp htC) i)) j
      have hmap : ∀ k : ℕ, (RC ^ k) i j = Complex.ofReal ((R ^ k) i j) := fun k ↦ by
        have hm : RC ^ k = (R ^ k).map Complex.ofRealHom := by
          induction k with
          | zero => ext a b; simp [RC, Matrix.one_apply]
          | succ k ih =>
            rw [pow_succ, pow_succ, ih]
            ext a b; simp [RC, Matrix.mul_apply]
        rw [hm]; rfl
      simp only [hmap] at hj
      exact Complex.continuous_re.continuousAt.tendsto.comp hj
    simpa using hsum
  simp only [hRkv] at htv
  exact tendsto_nhds_unique tendsto_const_nhds htv

/-- Invertibility of $I - R$ for `R = neutsRateMatrix A₀ A₁ A₂` under subcritical drift. -/
theorem isUnit_one_sub_neutsRateMatrix {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible)
    {φ : Φ → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0)
    (hφ_sum : ∑ i, φ i = 1)
    (hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ)) :
    IsUnit (1 - neutsRateMatrix A₀ A₁ A₂) :=
  isUnit_one_sub_of_realSpectralRadius_lt_one
    (realSpectralRadius_neutsRateMatrix_lt_one hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift)

/-- Neumann series $\sum_{k=0}^\infty R^k = (I - R)^{-1}$ under subcritical drift. -/
theorem hasSum_pow_neutsRateMatrix {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible)
    {φ : Φ → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0)
    (hφ_sum : ∑ i, φ i = 1)
    (hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ)) :
    HasSum (fun k : ℕ ↦ neutsRateMatrix A₀ A₁ A₂ ^ k) (1 - neutsRateMatrix A₀ A₁ A₂)⁻¹ :=
  Matrix.hasSum_pow_inv_one_sub_of_realSpectralRadius_lt_one
    (realSpectralRadius_neutsRateMatrix_lt_one hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift)

/-- Entrywise nonnegativity of $(I - R)^{-1}$ when $R \ge 0$ and $\mathrm{sp}(R) < 1$. -/
theorem inv_one_sub_nonneg_of_realSpectralRadius_lt_one {R : Matrix Φ Φ ℝ}
    (hRnn : ∀ i j, 0 ≤ R i j) (hr : R.realSpectralRadius < 1) (i j : Φ) :
    0 ≤ (1 - R)⁻¹ i j :=
  Matrix.inv_one_sub_nonneg_of_realSpectralRadius_lt_one hRnn hr i j

/-- Entrywise nonnegativity of $(I - R)^{-1}$ for `R = neutsRateMatrix A₀ A₁ A₂`. -/
theorem inv_one_sub_neutsRateMatrix_nonneg {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible)
    {φ : Φ → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0)
    (hφ_sum : ∑ i, φ i = 1)
    (hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ)) (i j : Φ) :
    0 ≤ (1 - neutsRateMatrix A₀ A₁ A₂)⁻¹ i j := by
  have hbdd :=
    bddAbove_neutsRateIter_of_subcritical hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift
  exact inv_one_sub_nonneg_of_realSpectralRadius_lt_one
    (neutsRateMatrix_nonneg hbdd)
    (realSpectralRadius_neutsRateMatrix_lt_one hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift)
    i j

/-- **Rate-balance identity**: $R (A_2 \mathbf{1}) = A_0 \mathbf{1}$ whenever $R$ satisfies
$A_0 + R A_1 + R^2 A_2 = 0$, $(A_0 + A_1 + A_2)\mathbf{1} = 0$, and $I - R$ is invertible. -/
theorem mulVec_down_eq_up_of_isRateMatrix {A₀ A₁ A₂ R : Matrix Φ Φ ℝ}
    (hR : IsRateMatrix A₀ A₁ A₂ R) (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hu : IsUnit (1 - R)) :
    R *ᵥ (A₂ *ᵥ (1 : Φ → ℝ)) = A₀ *ᵥ (1 : Φ → ℝ) := by
  have hA1 : A₁ *ᵥ (1 : Φ → ℝ) = -(A₀ *ᵥ (1 : Φ → ℝ) + A₂ *ᵥ (1 : Φ → ℝ)) := by
    ext i
    have hi := congr_fun hrow i
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hfac : (1 - R) *ᵥ (A₀ *ᵥ (1 : Φ → ℝ) - R *ᵥ (A₂ *ᵥ (1 : Φ → ℝ))) = 0 := by
    have h0 : (A₀ + R * A₁ + R ^ 2 * A₂) *ᵥ (1 : Φ → ℝ) = 0 := by rw [hR, Matrix.zero_mulVec]
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, sq, hA1, Matrix.mulVec_neg,
      Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub] at h0 ⊢
    ext i
    have hi := congr_fun h0 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hinj := (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  have hdiff : A₀ *ᵥ (1 : Φ → ℝ) - R *ᵥ (A₂ *ᵥ (1 : Φ → ℝ)) = 0 := by
    apply hinj
    simpa [Matrix.mulVec_zero] using hfac
  exact (sub_eq_zero.mp hdiff).symm

/-- Rate-balance identity $R(A_2\mathbf{1}) = A_0\mathbf{1}$ for `R = neutsRateMatrix A₀ A₁ A₂`. -/
theorem neutsRateMatrix_mulVec_down_eq_up {A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible)
    {φ : Φ → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0)
    (hφ_sum : ∑ i, φ i = 1)
    (hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ)) :
    neutsRateMatrix A₀ A₁ A₂ *ᵥ (A₂ *ᵥ (1 : Φ → ℝ)) = A₀ *ᵥ (1 : Φ → ℝ) := by
  have hne := add_ne_zero_of_subcritical hA₀ hA₂ hφ_pos hdrift
  have hA₁u := Matrix.isUnit_neg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne
  have hA₁inv := Matrix.inv_neg_nonneg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne
  have hbdd :=
    bddAbove_neutsRateIter_of_subcritical hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift
  exact mulVec_down_eq_up_of_isRateMatrix
    (isRateMatrix_neutsRateMatrix hA₀ hA₂ hA₁u hA₁inv hbdd) hrow
    (isUnit_one_sub_neutsRateMatrix hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift)

/-- Censored boundary block generator
$\begin{pmatrix} B & A_0 \\ A_2 & A_1 + R A_2 \end{pmatrix}$ on $\Phi \oplus \Phi$. -/
def qbdBoundaryGen (B A₀ A₁ A₂ R : Matrix Φ Φ ℝ) : Matrix (Φ ⊕ Φ) (Φ ⊕ Φ) ℝ :=
  Matrix.fromBlocks B A₀ A₂ (A₁ + R * A₂)

omit [DecidableEq Φ] in
theorem qbdBoundaryGen_def (B A₀ A₁ A₂ R : Matrix Φ Φ ℝ) :
    qbdBoundaryGen B A₀ A₁ A₂ R = Matrix.fromBlocks B A₀ A₂ (A₁ + R * A₂) := by
  rw [qbdBoundaryGen]

omit [DecidableEq Φ] in
@[simp] theorem qbdBoundaryGen_inl_inl (B A₀ A₁ A₂ R : Matrix Φ Φ ℝ) (i j : Φ) :
    qbdBoundaryGen B A₀ A₁ A₂ R (Sum.inl i) (Sum.inl j) = B i j := by
  rw [qbdBoundaryGen_def]; rfl

omit [DecidableEq Φ] in
@[simp] theorem qbdBoundaryGen_inl_inr (B A₀ A₁ A₂ R : Matrix Φ Φ ℝ) (i j : Φ) :
    qbdBoundaryGen B A₀ A₁ A₂ R (Sum.inl i) (Sum.inr j) = A₀ i j := by
  rw [qbdBoundaryGen_def]; rfl

omit [DecidableEq Φ] in
@[simp] theorem qbdBoundaryGen_inr_inl (B A₀ A₁ A₂ R : Matrix Φ Φ ℝ) (i j : Φ) :
    qbdBoundaryGen B A₀ A₁ A₂ R (Sum.inr i) (Sum.inl j) = A₂ i j := by
  rw [qbdBoundaryGen_def]; rfl

omit [DecidableEq Φ] in
@[simp] theorem qbdBoundaryGen_inr_inr (B A₀ A₁ A₂ R : Matrix Φ Φ ℝ) (i j : Φ) :
    qbdBoundaryGen B A₀ A₁ A₂ R (Sum.inr i) (Sum.inr j) = (A₁ + R * A₂) i j := by
  rw [qbdBoundaryGen_def]; rfl

omit [DecidableEq Φ] in
/-- Conservativity of `qbdBoundaryGen` whenever $R(A_2 \mathbf{1}) = A_0 \mathbf{1}$. -/
theorem isMarkovGenerator_qbdBoundaryGen_of_mulVec_down_eq_up
    {B A₀ A₁ A₂ R : Matrix Φ Φ ℝ}
    (hB : B.IsMetzler) (hB_row : (B + A₀) *ᵥ (1 : Φ → ℝ) = 0)
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hRnn : ∀ i j, 0 ≤ R i j) (hbal : R *ᵥ (A₂ *ᵥ (1 : Φ → ℝ)) = A₀ *ᵥ (1 : Φ → ℝ)) :
    (qbdBoundaryGen B A₀ A₁ A₂ R).IsMarkovGenerator := by
  refine ⟨Matrix.isMetzler_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rcases x with i | i <;> rcases y with j | j
    · simp only [qbdBoundaryGen_inl_inl]
      exact hB.offDiag fun hij ↦ hxy (by subst hij; rfl)
    · simp only [qbdBoundaryGen_inl_inr]
      exact hA₀ i j
    · simp only [qbdBoundaryGen_inr_inl]
      exact hA₂ i j
    · simp only [qbdBoundaryGen_inr_inr, Matrix.add_apply]
      have hij : i ≠ j := fun h ↦ hxy (by subst h; rfl)
      exact add_nonneg (hA₁.offDiag hij) (mat_mul_nonneg hRnn hA₂ i j)
  · rcases x with i | i
    · have hi := congr_fun hB_row i
      rw [Matrix.add_mulVec] at hi
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.one_apply, mul_one,
        Pi.zero_apply] at hi
      simpa only [Fintype.sum_sum_type, qbdBoundaryGen_inl_inl, qbdBoundaryGen_inl_inr] using hi
    · have hi := congr_fun hrow i
      have hbi := congr_fun hbal i
      rw [Matrix.add_mulVec, Matrix.add_mulVec] at hi
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.one_apply, mul_one,
        Pi.zero_apply] at hi
      have hsum : ∑ j : Φ, A₂ i j + ∑ j : Φ, (A₁ + R * A₂) i j = 0 := by
        simp only [Matrix.add_apply, Finset.sum_add_distrib]
        have hRA2 : ∑ j : Φ, (R * A₂) i j = ((R * A₂) *ᵥ (1 : Φ → ℝ)) i := by
          simp [Matrix.mulVec, dotProduct]
        have hA0 : ((R * A₂) *ᵥ (1 : Φ → ℝ)) i = ∑ j : Φ, A₀ i j := by
          rw [← Matrix.mulVec_mulVec]
          simpa [Matrix.mulVec, dotProduct] using hbi
        linarith
      simpa only [Fintype.sum_sum_type, qbdBoundaryGen_inr_inl, qbdBoundaryGen_inr_inr] using hsum

/-- Censored boundary generator `(qbdBoundaryGen B A₀ A₁ A₂ (neutsRateMatrix A₀ A₁ A₂))` is a
conservative Markov generator on `Φ ⊕ Φ` under subcritical drift. -/
theorem isMarkovGenerator_qbdBoundaryGen {B A₀ A₁ A₂ : Matrix Φ Φ ℝ}
    (hB : B.IsMetzler) (hB_row : (B + A₀) *ᵥ (1 : Φ → ℝ) = 0)
    (hA₀ : ∀ i j, 0 ≤ A₀ i j) (hA₁ : A₁.IsMetzler) (hA₂ : ∀ i j, 0 ≤ A₂ i j)
    (hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Φ → ℝ) = 0)
    (hirr : (A₀ + A₁ + A₂).IsBlockIrreducible)
    {φ : Φ → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0)
    (hφ_sum : ∑ i, φ i = 1)
    (hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Φ → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Φ → ℝ)) :
    (qbdBoundaryGen B A₀ A₁ A₂ (neutsRateMatrix A₀ A₁ A₂)).IsMarkovGenerator := by
  have hbdd :=
    bddAbove_neutsRateIter_of_subcritical hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift
  exact isMarkovGenerator_qbdBoundaryGen_of_mulVec_down_eq_up hB hB_row hA₀ hA₁ hA₂ hrow
    (neutsRateMatrix_nonneg hbdd)
    (neutsRateMatrix_mulVec_down_eq_up hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift)

end NeutsRateIteration

section ConcreteWitnesses

private lemma isBlockIrreducible_of_offDiag_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (h : ∀ i j : ι, i ≠ j → A i j ≠ 0) : A.IsBlockIrreducible := by
  classical
  refine ⟨inferInstance, ?_⟩
  rintro ⟨s, ⟨j, hj⟩, hsne, hzero⟩
  have hcomp : sᶜ.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h0
    exact hsne h0
  obtain ⟨i, hi⟩ := hcomp
  rw [Finset.mem_compl] at hi
  exact h i j (fun hij ↦ hi (hij ▸ hj)) (hzero i hi j hj)

/-- Concrete 1-phase subcritical birth-death QBD witness (`λ = 1, μ = 2`) with exact minimal rate
matrix `R = diag(1/2)` and `sp(R) < 1`. -/
theorem exists_subcritical_qbd_fin1_witness :
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-1]
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-3]
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let R : Matrix (Fin 1) (Fin 1) ℝ := neutsRateMatrix A₀ A₁ A₂
    IsRateMatrix A₀ A₁ A₂ R ∧
      R.realSpectralRadius < 1 ∧
      IsUnit (1 - R) ∧
      (qbdBoundaryGen B A₀ A₁ A₂ R).IsMarkovGenerator ∧
      (∀ i j, R i j ≤ (Matrix.diagonal ![(1 : ℝ) / 2]) i j) := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-1]
  let A₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-3]
  let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
  have hB : B.IsMetzler :=
    Matrix.isMetzler_iff.mpr fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij
  have hB_row : (B + A₀) *ᵥ (1 : Fin 1 → ℝ) = 0 := by
    ext i; fin_cases i; simp [B, A₀, Matrix.mulVec, dotProduct]
  have hA₀ : ∀ i j, 0 ≤ A₀ i j := fun i j ↦ by
    fin_cases i; fin_cases j; simp [A₀]
  have hA₁ : A₁.IsMetzler :=
    Matrix.isMetzler_iff.mpr fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij
  have hA₂ : ∀ i j, 0 ≤ A₂ i j := fun i j ↦ by
    fin_cases i; fin_cases j; simp [A₂]
  have hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Fin 1 → ℝ) = 0 := by
    ext i; fin_cases i; simp [A₀, A₁, A₂, Matrix.mulVec, dotProduct]; norm_num
  have hirr : (A₀ + A₁ + A₂).IsBlockIrreducible :=
    isBlockIrreducible_of_offDiag_ne_zero fun i j hij ↦ by
      fin_cases i; fin_cases j; exact absurd rfl hij
  let φ : Fin 1 → ℝ := fun _ ↦ 1
  have hφ_pos : ∀ i, 0 < φ i := fun _ ↦ zero_lt_one
  have hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0 := by
    ext j; fin_cases j; simp [φ, A₀, A₁, A₂, Matrix.vecMul, dotProduct]; norm_num
  have hφ_sum : ∑ i : Fin 1, φ i = 1 := by simp [φ]
  have hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Fin 1 → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Fin 1 → ℝ) := by
    simp [φ, A₀, A₂, Matrix.vecMul, dotProduct]
  have hne : A₀ + A₂ ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h0
    simp [A₀, A₂] at h00
    norm_num at h00
  have hA₁u := Matrix.isUnit_neg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne
  have hA₁inv := Matrix.inv_neg_nonneg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne
  have hbdd :=
    bddAbove_neutsRateIter_of_subcritical hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift
  have hR_diag : IsRateMatrix A₀ A₁ A₂ (Matrix.diagonal ![(1 : ℝ) / 2]) := by
    rw [isRateMatrix_iff]
    ext i j; fin_cases i; fin_cases j
    simp [A₀, A₁, A₂, sq]; norm_num
  have hR_diag_nn : ∀ i j, 0 ≤ (Matrix.diagonal ![(1 : ℝ) / 2]) i j := fun i j ↦ by
    fin_cases i; fin_cases j; simp
  refine ⟨isRateMatrix_neutsRateMatrix hA₀ hA₂ hA₁u hA₁inv hbdd,
    realSpectralRadius_neutsRateMatrix_lt_one hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift,
    isUnit_one_sub_neutsRateMatrix hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift,
    isMarkovGenerator_qbdBoundaryGen hB hB_row hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift,
    fun i j ↦ neutsRateMatrix_le_of_isRateMatrix hR_diag hR_diag_nn hA₀ hA₂ hA₁u hA₁inv i j⟩

/-- Concrete non-diagonal 2-phase (`Fin 2`) irreducible subcritical QBD witness jointly
inhabiting all hypotheses of `isNonsingularMMatrix_neg_of_isBlockIrreducible`,
`realSpectralRadius_neutsRateMatrix_lt_one`, and `isMarkovGenerator_qbdBoundaryGen`. -/
theorem exists_subcritical_qbd_fin2_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 1], ![1, -2]]
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-4, 1], ![1, -4]]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
    (-A₁).IsNonsingularMMatrix ∧
      (neutsRateMatrix A₀ A₁ A₂).realSpectralRadius < 1 ∧
      IsUnit (1 - neutsRateMatrix A₀ A₁ A₂) ∧
      (qbdBoundaryGen B A₀ A₁ A₂ (neutsRateMatrix A₀ A₁ A₂)).IsMarkovGenerator := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 1], ![1, -2]]
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-4, 1], ![1, -4]]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
  have hB : B.IsMetzler := Matrix.isMetzler_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [B]
  have hB_row : (B + A₀) *ᵥ (1 : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp [B, A₀, Matrix.mulVec, dotProduct] <;> norm_num
  have hA₀ : ∀ i j, 0 ≤ A₀ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A₀]
  have hA₁ : A₁.IsMetzler := Matrix.isMetzler_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A₁]
  have hA₂ : ∀ i j, 0 ≤ A₂ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A₂]
  have hrow : (A₀ + A₁ + A₂) *ᵥ (1 : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp [A₀, A₁, A₂, Matrix.mulVec, dotProduct] <;> norm_num
  have hirr : (A₀ + A₁ + A₂).IsBlockIrreducible :=
    isBlockIrreducible_of_offDiag_ne_zero fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [A₀, A₁, A₂] at hij ⊢
  let φ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hφ_pos : ∀ i, 0 < φ i := fun i ↦ by fin_cases i <;> simp [φ]
  have hφ_stat : φ ᵥ* (A₀ + A₁ + A₂) = 0 := by
    ext j; fin_cases j <;> simp [φ, A₀, A₁, A₂, Matrix.vecMul, dotProduct] <;> norm_num
  have hφ_sum : ∑ i : Fin 2, φ i = 1 := by
    simp [Fin.sum_univ_two, φ]; norm_num
  have hdrift : (φ ᵥ* A₀) ⬝ᵥ (1 : Fin 2 → ℝ) < (φ ᵥ* A₂) ⬝ᵥ (1 : Fin 2 → ℝ) := by
    simp [Fin.sum_univ_two, φ, A₀, A₂, Matrix.vecMul, dotProduct]; norm_num
  have hne : A₀ + A₂ ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [A₀, A₂] at h00
    norm_num at h00
  exact ⟨Matrix.isNonsingularMMatrix_neg_of_isBlockIrreducible hA₀ hA₁ hA₂ hrow hirr hne,
    realSpectralRadius_neutsRateMatrix_lt_one hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift,
    isUnit_one_sub_neutsRateMatrix hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift,
    isMarkovGenerator_qbdBoundaryGen hB hB_row hA₀ hA₁ hA₂ hrow hirr hφ_pos hφ_stat hφ_sum hdrift⟩

/-- **Sharpness of `A₀ + A₂ ≠ 0`**: if `A₀ = A₂ = 0` and `A₁` is a 2-state Markov generator,
then `-A₁` is singular and fails to be a nonsingular M-matrix. -/
theorem exists_not_isNonsingularMMatrix_of_add_eq_zero_fin2 :
    ∃ A₁ : Matrix (Fin 2) (Fin 2) ℝ,
      A₁.IsMetzler ∧ A₁ *ᵥ (1 : Fin 2 → ℝ) = 0 ∧ A₁.IsBlockIrreducible ∧
      ¬ (-A₁).IsNonsingularMMatrix := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![1, -1]]
  refine ⟨A₁, ?_, ?_, ?_, ?_⟩
  · exact Matrix.isMetzler_iff.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [A₁]
  · ext i; fin_cases i <;> simp [A₁, Matrix.mulVec, dotProduct]
  · exact isBlockIrreducible_of_offDiag_ne_zero fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [A₁] at hij ⊢
  · intro hM
    have hunit : IsUnit (-A₁) := hM.isUnit
    have h0 : (-A₁) *ᵥ (1 : Fin 2 → ℝ) = 0 := by
      ext i; fin_cases i <;> simp [A₁, Matrix.mulVec, dotProduct]
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    have h10 : (1 : Fin 2 → ℝ) = 0 := hinj (by simpa [Matrix.mulVec_zero] using h0)
    have h00 := congr_fun h10 0
    norm_num at h00

/-- **Sharpness of strict subcriticality**: at critical drift `λ = μ = 1`, `R = 1` satisfies
`IsRateMatrix` with `sp(R) = 1` and `I - R = 0` is not a unit. -/
theorem exists_critical_isRateMatrix_not_isUnit_fin1 :
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-2]
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsRateMatrix A₀ A₁ A₂ R ∧ ¬ IsUnit (1 - R) := by
  refine ⟨?_, ?_⟩
  · rw [isRateMatrix_iff]
    ext i j; fin_cases i; fin_cases j
    simp; norm_num
  · simp

end ConcreteWitnesses

end ProbabilityTheory
