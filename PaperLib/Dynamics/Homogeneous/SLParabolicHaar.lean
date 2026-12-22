module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Group.ModularCharacter
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Unimodularity and Parabolic–Unipotent Haar Decomposition on $\mathrm{SL}(d, \mathbb{R})$

This module develops unimodularity of $\mathrm{SL}(d, \mathbb{R})$ and the parabolic–unipotent
Haar measure decomposition on the big Bruhat open cell of $\mathrm{SL}(m + n, \mathbb{R})$ under
standard Lean axioms.

## Main declarations

- `Dynamics.commutator_slReal_eq_top`: for $d \ge 2$, $\mathrm{SL}(d, \mathbb{R})$ is a perfect
  group ($[\mathrm{SL}(d, \mathbb{R}), \mathrm{SL}(d, \mathbb{R})] = \mathrm{SL}(d, \mathbb{R})$).
- `Dynamics.isMulRightInvariant_haar_slReal`, `Dynamics.isInvInvariant_haar_slReal`: every left
  Haar measure on $\mathrm{SL}(d, \mathbb{R})$ is right-invariant and inversion-invariant.
- `Dynamics.blockLowerParabolic`, `Dynamics.blockLowerParabolicAlpha`,
  `Dynamics.blockLowerParabolicBeta`, `Dynamics.blockLowerParabolicGamma`: the closed block
  lower-triangular parabolic subgroup $P_{m, n} \le \mathrm{SL}(m + n, \mathbb{R})$ and its
  block extractors.
- `Dynamics.blockUpperUnipotent`: the upper block-unipotent embedding
  $\vartheta \mapsto \begin{pmatrix} I_m & \vartheta \\ 0 & I_n \end{pmatrix}$ into
  $\mathrm{SL}(m + n, \mathbb{R})$.
- `Dynamics.bruhatOpenCell`, `Dynamics.parabolicUnipotentMap`,
  `Dynamics.parabolicUnipotentHomeomorph`, `Dynamics.isOpenEmbedding_parabolicUnipotentMap`:
  the open Bruhat cell $\{g \in \mathrm{SL}(m + n, \mathbb{R}) \mid \det g_{11} \ne 0\}$ and its
  explicit homeomorphism with $P_{m, n} \times \mathbb{R}^{m \times n}$.
- `Dynamics.parabolicUnipotent_haar_decomp`, `Dynamics.ae_parabolic_unipotent_of_ae_sl`:
  product-measure decomposition of Haar measure on the Bruhat cell via Haar uniqueness and
  Fubini pullback of almost-everywhere properties.

## References

* Mahbub Alam, Anish Ghosh, Shucheng Yu, *Quantitative Diophantine approximation with congruence
  conditions*, arXiv:2011.06360 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal MatrixGroups NNReal commutatorElement

namespace Dynamics

/-! ### 1. Unimodularity of $\mathrm{SL}(d, \mathbb{R})$ -/

section Unimodularity

private lemma locallyCompactSpace_matrix (m n : ℕ) :
    LocallyCompactSpace (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin n → ℝ))

private lemma locallyCompactSpace_slReal (d : ℕ) : LocallyCompactSpace SL(d, ℝ) := by
  have _ : LocallyCompactSpace (Matrix (Fin d) (Fin d) ℝ) := locallyCompactSpace_matrix d d
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- For $d \ge 2$, the special linear group $\mathrm{SL}(d, \mathbb{R})$ is perfect: every
element lies in the commutator subgroup. -/
theorem commutator_slReal_eq_top {d : ℕ} (hd : 2 ≤ d) : commutator SL(d, ℝ) = ⊤ := by
  by_cases hd2 : d = 2
  · subst hd2
    exact Matrix.SL2.commutator_eq_top (a := (2 : ℝ)) (by norm_num) (by norm_num)
  · have hd3 : 3 ≤ d := by omega
    refine le_antisymm le_top ?_
    rw [← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
      Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    rw [Matrix.TransvectionStruct.toSpecialLinearGroup_def]
    have hcard : ({t.i, t.j} : Finset (Fin d)).card < Fintype.card (Fin d) := by
      calc ({t.i, t.j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
        _ < d := by omega
        _ = Fintype.card (Fin d) := (Fintype.card_fin d).symm
    obtain ⟨k, hk⟩ : ∃ k : Fin d, k ∉ ({t.i, t.j} : Finset (Fin d)) := by
      by_contra h
      push Not at h
      have hle := Finset.card_le_card (s := Finset.univ) (t := ({t.i, t.j} : Finset (Fin d)))
        (fun x _ ↦ h x)
      rw [Finset.card_univ] at hle
      omega
    have hki : k ≠ t.i := fun h ↦ hk (by simp [h])
    have hkj : k ≠ t.j := fun h ↦ hk (by simp [h])
    have hcomm :=
      Matrix.SpecialLinearGroup.commutatorElement_transvection hki.symm hkj t.hij t.c (1 : ℝ)
    rw [mul_one] at hcomm
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma modularCharacter_slReal_eq_one (d : ℕ) [LocallyCompactSpace SL(d, ℝ)]
    (g : SL(d, ℝ)) : Measure.modularCharacter g = 1 := by
  by_cases hd : 2 ≤ d
  · have hker : commutator SL(d, ℝ) ≤ (Measure.modularCharacter (G := SL(d, ℝ))).ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul]
      have ha : Measure.modularCharacter a * Measure.modularCharacter a⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      have hb : Measure.modularCharacter b * Measure.modularCharacter b⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      calc Measure.modularCharacter a * Measure.modularCharacter b *
              Measure.modularCharacter a⁻¹ * Measure.modularCharacter b⁻¹
          = (Measure.modularCharacter a * Measure.modularCharacter a⁻¹) *
              (Measure.modularCharacter b * Measure.modularCharacter b⁻¹) := by ring
        _ = 1 := by rw [ha, hb, one_mul]
    rw [commutator_slReal_eq_top hd] at hker
    exact (MonoidHom.mem_ker).mp (hker (Subgroup.mem_top g))
  · have hsub : Subsingleton (Fin d) := ⟨fun i j ↦ Fin.ext (by omega)⟩
    rw [Subsingleton.elim g 1, map_one]

/-- Every left Haar measure on $\mathrm{SL}(d, \mathbb{R})$ is right-invariant (i.e.
$\mathrm{SL}(d, \mathbb{R})$ is unimodular). -/
theorem isMulRightInvariant_haar_slReal (d : ℕ) (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  have _ : LocallyCompactSpace SL(d, ℝ) := locallyCompactSpace_slReal d
  refine ⟨fun g ↦ ?_⟩
  have hmap : Measure.map (· * g) μ = Measure.haarScalarFactor (Measure.map (· * g) μ) μ • μ :=
    Measure.isMulLeftInvariant_eq_smul (Measure.map (· * g) μ) μ
  have hmod : Measure.haarScalarFactor (Measure.map (· * g) μ) μ = 1 := by
    rw [← Measure.modularCharacterFun_eq_haarScalarFactor μ g]
    exact modularCharacter_slReal_eq_one d g
  rw [hmap, hmod, one_smul]

/-- Every left Haar measure on $\mathrm{SL}(d, \mathbb{R})$ is inversion-invariant. -/
theorem isInvInvariant_haar_slReal (d : ℕ) (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    μ.IsInvInvariant := by
  have _ : LocallyCompactSpace SL(d, ℝ) := locallyCompactSpace_slReal d
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_haar_slReal d μ
  let c : ℝ≥0 := Measure.haarScalarFactor μ.inv μ
  have hinv : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  have hsmul_inv : (c • μ).inv = c • μ.inv :=
    Measure.ext fun s _ ↦ by simp [Measure.inv_apply]
  have hsq : μ = (c * c) • μ := by
    calc μ = μ.inv.inv := (Measure.inv_inv μ).symm
      _ = (c • μ).inv := by rw [hinv]
      _ = c • μ.inv := hsmul_inv
      _ = c • (c • μ) := by rw [hinv]
      _ = (c * c) • μ := by rw [smul_smul]
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : SL(d, ℝ))
  have hK_pos : 0 < μ K := μ.measure_pos_of_mem_nhds hK_nhds
  have hK_fin : μ K ≠ ∞ := hK_comp.measure_lt_top.ne
  have hK_eq : ((c * c : ℝ≥0) : ℝ≥0∞) * μ K = (1 : ℝ≥0) * μ K := by
    have h := congrArg (fun ν : Measure SL(d, ℝ) ↦ ν K) hsq
    simpa [smul_apply, smul_eq_mul, one_mul] using h.symm
  have hcc : c * c = 1 := ENNReal.coe_injective
    ((ENNReal.mul_left_inj hK_pos.ne' hK_fin).mp hK_eq)
  have hc : c = 1 := by
    apply NNReal.coe_injective
    have hreal : (c : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hcc
    simp only [NNReal.coe_one]
    nlinarith [c.coe_nonneg]
  exact ⟨by simpa [hc] using hinv⟩

end Unimodularity

/-! ### 2. Block lower parabolic and upper unipotent subgroups -/

section BlockParabolic

private def blockMat {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

private lemma blockMat_castAdd_castAdd {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin m) :
    blockMat A B C D (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by
  simp [blockMat, Matrix.reindex_apply]

private lemma blockMat_castAdd_natAdd {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    blockMat A B C D (Fin.castAdd n i) (Fin.natAdd m j) = B i j := by
  simp [blockMat, Matrix.reindex_apply]

private lemma blockMat_natAdd_castAdd {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin m) :
    blockMat A B C D (Fin.natAdd m i) (Fin.castAdd n j) = C i j := by
  simp [blockMat, Matrix.reindex_apply]

private lemma blockMat_natAdd_natAdd {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    blockMat A B C D (Fin.natAdd m i) (Fin.natAdd m j) = D i j := by
  simp [blockMat, Matrix.reindex_apply]

private lemma eq_blockMat {m n : ℕ} (M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    M = blockMat
      (M.submatrix (Fin.castAdd n) (Fin.castAdd n))
      (M.submatrix (Fin.castAdd n) (Fin.natAdd m))
      (M.submatrix (Fin.natAdd m) (Fin.castAdd n))
      (M.submatrix (Fin.natAdd m) (Fin.natAdd m)) := by
  ext i j
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rcases i' with i' | i' <;> rcases j' with j' | j' <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, blockMat_castAdd_castAdd,
      blockMat_castAdd_natAdd, blockMat_natAdd_castAdd, blockMat_natAdd_natAdd]

private lemma blockMat_mul {m n : ℕ}
    (A A' : Matrix (Fin m) (Fin m) ℝ) (B B' : Matrix (Fin m) (Fin n) ℝ)
    (C C' : Matrix (Fin n) (Fin m) ℝ) (D D' : Matrix (Fin n) (Fin n) ℝ) :
    blockMat A B C D * blockMat A' B' C' D' =
      blockMat (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  change Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A B C D) *
      Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A' B' C' D') =
    Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
      (Matrix.fromBlocks (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D'))
  rw [← map_mul, Matrix.fromBlocks_multiply]

private lemma blockMat_one (m n : ℕ) :
    blockMat (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [blockMat, Matrix.fromBlocks_one]

private lemma det_blockMat {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    (blockMat A B C D).det = (Matrix.fromBlocks A B C D).det := by
  simp [blockMat]

private lemma blockMat_mulVec_append {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (blockMat A B C D).mulVec (Fin.append x y) =
      Fin.append (A.mulVec x + B.mulVec y) (C.mulVec x + D.mulVec y) := by
  ext k
  obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
  rcases k' with i | i <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.mulVec, dotProduct,
      Fin.sum_univ_add, blockMat_castAdd_castAdd, blockMat_castAdd_natAdd,
      blockMat_natAdd_castAdd, blockMat_natAdd_natAdd, Fin.append_left, Fin.append_right,
      Pi.add_apply]

private lemma continuous_blockMat {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {A : X → Matrix (Fin m) (Fin m) ℝ} {B : X → Matrix (Fin m) (Fin n) ℝ}
    {C : X → Matrix (Fin n) (Fin m) ℝ} {D : X → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    Continuous (fun x ↦ blockMat (A x) (B x) (C x) (D x)) := by
  refine continuous_matrix fun i j ↦ ?_
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rcases i' with i' | i' <;> rcases j' with j' | j'
  · simp_rw [finSumFinEquiv_apply_left, blockMat_castAdd_castAdd]
    exact (continuous_apply_apply i' j').comp hA
  · simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, blockMat_castAdd_natAdd]
    exact (continuous_apply_apply i' j').comp hB
  · simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, blockMat_natAdd_castAdd]
    exact (continuous_apply_apply i' j').comp hC
  · simp_rw [finSumFinEquiv_apply_right, blockMat_natAdd_natAdd]
    exact (continuous_apply_apply i' j').comp hD

/-- The block lower-triangular parabolic subgroup $P_{m, n} \le \mathrm{SL}(m + n, \mathbb{R})$
consisting of matrices whose upper-right $m \times n$ block vanishes. -/
def blockLowerParabolic (m n : ℕ) : Subgroup SL(m + n, ℝ) where
  carrier := {g : SL(m + n, ℝ) |
    ∀ (i : Fin m) (j : Fin n), g.val (Fin.castAdd n i) (Fin.natAdd m j) = 0}
  one_mem' i j := by
    have hne : Fin.castAdd n i ≠ Fin.natAdd m j := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    simp [Matrix.one_apply_ne hne]
  mul_mem' {g h} hg hh i j := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_add]
    have h1 : ∑ k : Fin m, g.val (Fin.castAdd n i) (Fin.castAdd n k) *
        h.val (Fin.castAdd n k) (Fin.natAdd m j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hh k j, mul_zero]
    have h2 : ∑ k : Fin n, g.val (Fin.castAdd n i) (Fin.natAdd m k) *
        h.val (Fin.natAdd m k) (Fin.natAdd m j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hg i k, zero_mul]
    rw [h1, h2, add_zero]
  inv_mem' {g} hg := by
    let α := g.val.submatrix (Fin.castAdd n) (Fin.castAdd n)
    let β := g.val.submatrix (Fin.natAdd m) (Fin.castAdd n)
    let γ := g.val.submatrix (Fin.natAdd m) (Fin.natAdd m)
    have hzero : g.val.submatrix (Fin.castAdd n) (Fin.natAdd m) = 0 := by ext i j; exact hg i j
    have hg_eq : g.val = blockMat α 0 β γ := by simpa [α, β, γ, hzero] using eq_blockMat g.val
    have hdet : α.det * γ.det = 1 := by
      have h1 : g.val.det = 1 := g.property
      rw [hg_eq, det_blockMat, Matrix.det_fromBlocks_zero₁₂] at h1; exact h1
    have hαu : IsUnit α.det := IsUnit.of_mul_eq_one _ hdet
    have hγu : IsUnit γ.det := IsUnit.of_mul_eq_one_right _ hdet
    have hinv_mul : g.val * blockMat α⁻¹ 0 (-γ⁻¹ * β * α⁻¹) γ⁻¹ = 1 := by
      rw [hg_eq, blockMat_mul, Matrix.mul_nonsing_inv α hαu, Matrix.mul_nonsing_inv γ hγu]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      have hbot : β * α⁻¹ + γ * (-γ⁻¹ * β * α⁻¹) = 0 := by
        rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγu, Matrix.one_mul, add_neg_cancel]
      rw [hbot, blockMat_one]
    have hginv : g⁻¹.val = blockMat α⁻¹ 0 (-γ⁻¹ * β * α⁻¹) γ⁻¹ := by
      have hmul : g⁻¹.val * g.val = 1 := by
        have h := congrArg (fun x : SL(m + n, ℝ) ↦ x.val) (inv_mul_cancel g)
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h; exact h
      calc g⁻¹.val = g⁻¹.val * (g.val * blockMat α⁻¹ 0 (-γ⁻¹ * β * α⁻¹) γ⁻¹) := by
            rw [hinv_mul, Matrix.mul_one]
        _ = blockMat α⁻¹ 0 (-γ⁻¹ * β * α⁻¹) γ⁻¹ := by
            rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
    intro i j; rw [hginv, blockMat_castAdd_natAdd]; rfl

/-- Membership characterization of `Dynamics.blockLowerParabolic`. -/
@[simp, grind =]
theorem mem_blockLowerParabolic_iff {m n : ℕ} {g : SL(m + n, ℝ)} :
    g ∈ blockLowerParabolic m n ↔
      ∀ (i : Fin m) (j : Fin n), g.val (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by rfl

/-- The block lower-triangular parabolic subgroup is closed in
$\mathrm{SL}(m + n, \mathbb{R})$. -/
theorem isClosed_blockLowerParabolic (m n : ℕ) :
    IsClosed (blockLowerParabolic m n : Set SL(m + n, ℝ)) := by
  have hset : (blockLowerParabolic m n : Set SL(m + n, ℝ)) =
      ⋂ i : Fin m, ⋂ j : Fin n,
        (fun g : SL(m + n, ℝ) ↦ g.val (Fin.castAdd n i) (Fin.natAdd m j)) ⁻¹' {0} := by
    ext g; simp [mem_blockLowerParabolic_iff]
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_singleton.preimage ?_
  exact (continuous_apply_apply (Fin.castAdd n i) (Fin.natAdd m j)).comp
    (continuous_subtypeVal : Continuous (fun g : SL(m + n, ℝ) ↦ g.val))

/-- The block lower-triangular parabolic subgroup is locally compact. -/
theorem locallyCompactSpace_blockLowerParabolic (m n : ℕ) :
    LocallyCompactSpace (blockLowerParabolic m n) := by
  have _ : LocallyCompactSpace SL(m + n, ℝ) := locallyCompactSpace_slReal (m + n)
  exact (isClosed_blockLowerParabolic m n).locallyCompactSpace

/-- The block lower-triangular parabolic subgroup is $\sigma$-compact. -/
theorem sigmaCompactSpace_blockLowerParabolic (m n : ℕ) :
    SigmaCompactSpace (blockLowerParabolic m n) :=
  (isClosed_blockLowerParabolic m n).isClosedEmbedding_subtypeVal.sigmaCompactSpace

/-- Upper-left $m \times m$ diagonal block of an element of `Dynamics.blockLowerParabolic`. -/
def blockLowerParabolicAlpha {m n : ℕ} (h : blockLowerParabolic m n) :
    Matrix (Fin m) (Fin m) ℝ :=
  h.val.val.submatrix (Fin.castAdd n) (Fin.castAdd n)

/-- Definitional unfolding of `Dynamics.blockLowerParabolicAlpha`. -/
theorem blockLowerParabolicAlpha_def {m n : ℕ} :
    (blockLowerParabolicAlpha (m := m) (n := n)) =
      fun h ↦ h.val.val.submatrix (Fin.castAdd n) (Fin.castAdd n) := by rfl

/-- Entry evaluation of `Dynamics.blockLowerParabolicAlpha`. -/
@[simp, grind =]
theorem blockLowerParabolicAlpha_apply {m n : ℕ} (h : blockLowerParabolic m n) (i j : Fin m) :
    blockLowerParabolicAlpha h i j = h.val.val (Fin.castAdd n i) (Fin.castAdd n j) := by rfl

/-- Lower-left $n \times m$ block of an element of `Dynamics.blockLowerParabolic`. -/
def blockLowerParabolicBeta {m n : ℕ} (h : blockLowerParabolic m n) :
    Matrix (Fin n) (Fin m) ℝ :=
  h.val.val.submatrix (Fin.natAdd m) (Fin.castAdd n)

/-- Definitional unfolding of `Dynamics.blockLowerParabolicBeta`. -/
theorem blockLowerParabolicBeta_def {m n : ℕ} :
    (blockLowerParabolicBeta (m := m) (n := n)) =
      fun h ↦ h.val.val.submatrix (Fin.natAdd m) (Fin.castAdd n) := by rfl

/-- Entry evaluation of `Dynamics.blockLowerParabolicBeta`. -/
@[simp, grind =]
theorem blockLowerParabolicBeta_apply {m n : ℕ} (h : blockLowerParabolic m n)
    (i : Fin n) (j : Fin m) :
    blockLowerParabolicBeta h i j = h.val.val (Fin.natAdd m i) (Fin.castAdd n j) := by rfl

/-- Lower-right $n \times n$ diagonal block of an element of `Dynamics.blockLowerParabolic`. -/
def blockLowerParabolicGamma {m n : ℕ} (h : blockLowerParabolic m n) :
    Matrix (Fin n) (Fin n) ℝ :=
  h.val.val.submatrix (Fin.natAdd m) (Fin.natAdd m)

/-- Definitional unfolding of `Dynamics.blockLowerParabolicGamma`. -/
theorem blockLowerParabolicGamma_def {m n : ℕ} :
    (blockLowerParabolicGamma (m := m) (n := n)) =
      fun h ↦ h.val.val.submatrix (Fin.natAdd m) (Fin.natAdd m) := by rfl

/-- Entry evaluation of `Dynamics.blockLowerParabolicGamma`. -/
@[simp, grind =]
theorem blockLowerParabolicGamma_apply {m n : ℕ} (h : blockLowerParabolic m n) (i j : Fin n) :
    blockLowerParabolicGamma h i j = h.val.val (Fin.natAdd m i) (Fin.natAdd m j) := by rfl

private lemma blockLowerParabolic_val_eq_blockMat {m n : ℕ} (h : blockLowerParabolic m n) :
    h.val.val = blockMat (blockLowerParabolicAlpha h) 0
      (blockLowerParabolicBeta h) (blockLowerParabolicGamma h) := by
  have hzero : h.val.val.submatrix (Fin.castAdd n) (Fin.natAdd m) = 0 := by
      ext i j; exact h.property i j
  simpa [blockLowerParabolicAlpha, blockLowerParabolicBeta, blockLowerParabolicGamma, hzero] using
    eq_blockMat h.val.val

/-- For every $h \in P_{m, n}$, the determinants of its two diagonal blocks satisfy
$\det(\alpha) \det(\gamma) = 1$. -/
theorem det_blockLowerParabolicAlpha_mul_det_gamma {m n : ℕ} (h : blockLowerParabolic m n) :
    (blockLowerParabolicAlpha h).det * (blockLowerParabolicGamma h).det = 1 := by
  have hdet : h.val.val.det = 1 := h.val.property
  rw [blockLowerParabolic_val_eq_blockMat h, det_blockMat, Matrix.det_fromBlocks_zero₁₂] at hdet
  exact hdet

/-- The upper-left block of an element of `Dynamics.blockLowerParabolic` has unit determinant. -/
theorem isUnit_det_blockLowerParabolicAlpha {m n : ℕ} (h : blockLowerParabolic m n) :
    IsUnit (blockLowerParabolicAlpha h).det :=
  IsUnit.of_mul_eq_one _ (det_blockLowerParabolicAlpha_mul_det_gamma h)

/-- The lower-right block of an element of `Dynamics.blockLowerParabolic` has unit determinant. -/
theorem isUnit_det_blockLowerParabolicGamma {m n : ℕ} (h : blockLowerParabolic m n) :
    IsUnit (blockLowerParabolicGamma h).det :=
  IsUnit.of_mul_eq_one_right _ (det_blockLowerParabolicAlpha_mul_det_gamma h)

/-- Action of an element of `Dynamics.blockLowerParabolic` on concatenated vectors
`Fin.append x y`. -/
theorem blockLowerParabolic_mulVec_append {m n : ℕ} (h : blockLowerParabolic m n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    h.val.val.mulVec (Fin.append x y) =
      Fin.append ((blockLowerParabolicAlpha h).mulVec x)
        ((blockLowerParabolicBeta h).mulVec x + (blockLowerParabolicGamma h).mulVec y) := by
  rw [blockLowerParabolic_val_eq_blockMat h, blockMat_mulVec_append, Matrix.zero_mulVec, add_zero]

/-- The upper block-unipotent element
$\begin{pmatrix} I_m & \vartheta \\ 0 & I_n \end{pmatrix} \in \mathrm{SL}(m + n, \mathbb{R})$
associated to $\vartheta \in \mathbb{R}^{m \times n}$. -/
def blockUpperUnipotent (m n : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ) : SL(m + n, ℝ) :=
  ⟨blockMat 1 ϑ 0 1, by
    rw [det_blockMat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]⟩

/-- Definitional unfolding of `Dynamics.blockUpperUnipotent` at the matrix level. -/
theorem blockUpperUnipotent_def (m n : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ) :
    (blockUpperUnipotent m n ϑ).val =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 ϑ 0 1) := by rfl

/-- Upper-left block entry of `Dynamics.blockUpperUnipotent`. -/
@[simp, grind =]
theorem blockUpperUnipotent_castAdd_castAdd (m n : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin m) :
    (blockUpperUnipotent m n ϑ).val (Fin.castAdd n i) (Fin.castAdd n j) =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j :=
  blockMat_castAdd_castAdd 1 ϑ 0 1 i j

/-- Upper-right block entry of `Dynamics.blockUpperUnipotent`. -/
@[simp, grind =]
theorem blockUpperUnipotent_castAdd_natAdd (m n : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    (blockUpperUnipotent m n ϑ).val (Fin.castAdd n i) (Fin.natAdd m j) = ϑ i j :=
  blockMat_castAdd_natAdd 1 ϑ 0 1 i j

/-- Lower-left block entry of `Dynamics.blockUpperUnipotent`. -/
@[simp, grind =]
theorem blockUpperUnipotent_natAdd_castAdd (m n : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) (j : Fin m) :
    (blockUpperUnipotent m n ϑ).val (Fin.natAdd m i) (Fin.castAdd n j) = 0 :=
  blockMat_natAdd_castAdd 1 ϑ 0 1 i j

/-- Lower-right block entry of `Dynamics.blockUpperUnipotent`. -/
@[simp, grind =]
theorem blockUpperUnipotent_natAdd_natAdd (m n : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin n) :
    (blockUpperUnipotent m n ϑ).val (Fin.natAdd m i) (Fin.natAdd m j) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j :=
  blockMat_natAdd_natAdd 1 ϑ 0 1 i j

/-- `Dynamics.blockUpperUnipotent` sends $0$ to the identity matrix. -/
@[simp, grind =]
theorem blockUpperUnipotent_zero (m n : ℕ) : blockUpperUnipotent m n 0 = 1 :=
  Subtype.ext (blockMat_one m n)

/-- `Dynamics.blockUpperUnipotent` is an additive-to-multiplicative homomorphism. -/
theorem blockUpperUnipotent_add (m n : ℕ) (ϑ₁ ϑ₂ : Matrix (Fin m) (Fin n) ℝ) :
    blockUpperUnipotent m n (ϑ₁ + ϑ₂) =
      blockUpperUnipotent m n ϑ₁ * blockUpperUnipotent m n ϑ₂ := by
  apply Subtype.ext
  change blockMat 1 (ϑ₁ + ϑ₂) 0 1 = blockMat 1 ϑ₁ 0 1 * blockMat 1 ϑ₂ 0 1
  rw [blockMat_mul]; simp [add_comm]

/-- `Dynamics.blockUpperUnipotent` is continuous. -/
@[fun_prop]
theorem continuous_blockUpperUnipotent (m n : ℕ) : Continuous (blockUpperUnipotent m n) :=
  (continuous_blockMat continuous_const continuous_id
    continuous_const continuous_const).subtype_mk _

/-- Action of `Dynamics.blockUpperUnipotent` on concatenated vectors `Fin.append p q`. -/
theorem blockUpperUnipotent_mulVec_append (m n : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) :
    (blockUpperUnipotent m n ϑ).val.mulVec (Fin.append p q) =
      Fin.append (p + ϑ.mulVec q) q := by
  change (blockMat 1 ϑ 0 1).mulVec (Fin.append p q) = _
  rw [blockMat_mulVec_append, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]

/-- The big Bruhat open cell in $\mathrm{SL}(m + n, \mathbb{R})$, consisting of matrices whose
upper-left $m \times m$ submatrix is invertible. -/
def bruhatOpenCell (m n : ℕ) : Set SL(m + n, ℝ) :=
  {g : SL(m + n, ℝ) | (g.val.submatrix (Fin.castAdd n) (Fin.castAdd n)).det ≠ 0}

/-- Definitional unfolding of `Dynamics.bruhatOpenCell`. -/
theorem bruhatOpenCell_def (m n : ℕ) :
    bruhatOpenCell m n =
      {g : SL(m + n, ℝ) | (g.val.submatrix (Fin.castAdd n) (Fin.castAdd n)).det ≠ 0} := by rfl

/-- Membership characterization of `Dynamics.bruhatOpenCell`. -/
@[simp, grind =]
theorem mem_bruhatOpenCell_iff {m n : ℕ} {g : SL(m + n, ℝ)} :
    g ∈ bruhatOpenCell m n ↔ (g.val.submatrix (Fin.castAdd n) (Fin.castAdd n)).det ≠ 0 := by rfl

/-- The big Bruhat cell is open in $\mathrm{SL}(m + n, \mathbb{R})$. -/
theorem isOpen_bruhatOpenCell (m n : ℕ) : IsOpen (bruhatOpenCell m n) := by
  have hcont : Continuous (fun g : SL(m + n, ℝ) ↦
      (g.val.submatrix (Fin.castAdd n) (Fin.castAdd n)).det) :=
    Continuous.matrix_det (continuous_matrix fun i j ↦
      (continuous_apply_apply (Fin.castAdd n i) (Fin.castAdd n j)).comp
        (continuous_subtypeVal : Continuous (fun g : SL(m + n, ℝ) ↦ g.val)))
  exact isOpen_ne.preimage hcont

/-- The identity matrix lies in `Dynamics.bruhatOpenCell`. -/
theorem one_mem_bruhatOpenCell (m n : ℕ) : (1 : SL(m + n, ℝ)) ∈ bruhatOpenCell m n := by
  have hsub : ((1 : SL(m + n, ℝ)).val.submatrix (Fin.castAdd n) (Fin.castAdd n)) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [mem_bruhatOpenCell_iff, hsub, Matrix.det_one]
  exact one_ne_zero

/-- The big Bruhat cell is nonempty. -/
theorem nonempty_bruhatOpenCell (m n : ℕ) : (bruhatOpenCell m n).Nonempty :=
  ⟨1, one_mem_bruhatOpenCell m n⟩

/-- The parabolic–unipotent multiplication map
$(h, \vartheta) \mapsto h \cdot u(\vartheta)$ from $P_{m, n} \times \mathbb{R}^{m \times n}$ to
$\mathrm{SL}(m + n, \mathbb{R})$. -/
def parabolicUnipotentMap (m n : ℕ) :
    blockLowerParabolic m n × Matrix (Fin m) (Fin n) ℝ → SL(m + n, ℝ) :=
  fun p ↦ p.1.val * blockUpperUnipotent m n p.2

/-- Definitional unfolding of `Dynamics.parabolicUnipotentMap`. -/
theorem parabolicUnipotentMap_def (m n : ℕ) :
    parabolicUnipotentMap m n = fun p ↦ p.1.val * blockUpperUnipotent m n p.2 := by rfl

/-- Pointwise evaluation of `Dynamics.parabolicUnipotentMap`. -/
@[simp, grind =]
theorem parabolicUnipotentMap_apply (m n : ℕ)
    (h : blockLowerParabolic m n) (ϑ : Matrix (Fin m) (Fin n) ℝ) :
    parabolicUnipotentMap m n (h, ϑ) = h.val * blockUpperUnipotent m n ϑ := by rfl

/-- The parabolic–unipotent multiplication map is continuous. -/
@[fun_prop]
theorem continuous_parabolicUnipotentMap (m n : ℕ) :
    Continuous (parabolicUnipotentMap m n) :=
  (continuous_subtypeVal.comp continuous_fst).mul
    ((continuous_blockUpperUnipotent m n).comp continuous_snd)

private lemma parabolicUnipotentMap_val_eq_blockMat {m n : ℕ}
    (h : blockLowerParabolic m n) (ϑ : Matrix (Fin m) (Fin n) ℝ) :
    (parabolicUnipotentMap m n (h, ϑ)).val =
      blockMat (blockLowerParabolicAlpha h) (blockLowerParabolicAlpha h * ϑ)
        (blockLowerParabolicBeta h)
        (blockLowerParabolicBeta h * ϑ + blockLowerParabolicGamma h) := by
  change h.val.val * blockMat 1 ϑ 0 1 = _
  rw [blockLowerParabolic_val_eq_blockMat h, blockMat_mul]
  simp [Matrix.mul_one, Matrix.mul_zero]

private lemma parabolicUnipotentMap_mem_bruhatOpenCell (m n : ℕ)
    (p : blockLowerParabolic m n × Matrix (Fin m) (Fin n) ℝ) :
    parabolicUnipotentMap m n p ∈ bruhatOpenCell m n := by
  rcases p with ⟨h, ϑ⟩
  have hsub : (parabolicUnipotentMap m n (h, ϑ)).val.submatrix (Fin.castAdd n) (Fin.castAdd n) =
      blockLowerParabolicAlpha h := by
    ext i j
    rw [Matrix.submatrix_apply, parabolicUnipotentMap_val_eq_blockMat, blockMat_castAdd_castAdd]
  rw [mem_bruhatOpenCell_iff, hsub]
  exact (isUnit_det_blockLowerParabolicAlpha h).ne_zero

/-- Explicit homeomorphism $P_{m, n} \times \mathbb{R}^{m \times n} \simeq_t \Omega_{m, n}$ onto
the big Bruhat open cell $\Omega_{m, n} \subseteq \mathrm{SL}(m + n, \mathbb{R})$. -/
noncomputable def parabolicUnipotentHomeomorph (m n : ℕ) :
    blockLowerParabolic m n × Matrix (Fin m) (Fin n) ℝ ≃ₜ bruhatOpenCell m n where
  toFun p := ⟨parabolicUnipotentMap m n p, parabolicUnipotentMap_mem_bruhatOpenCell m n p⟩
  invFun g :=
    let α := g.val.val.submatrix (Fin.castAdd n) (Fin.castAdd n)
    let δ := g.val.val.submatrix (Fin.castAdd n) (Fin.natAdd m)
    let β := g.val.val.submatrix (Fin.natAdd m) (Fin.castAdd n)
    let γ := g.val.val.submatrix (Fin.natAdd m) (Fin.natAdd m)
    let hSL : SL(m + n, ℝ) := ⟨blockMat α 0 β (γ - β * α⁻¹ * δ), by
      have hαu : IsUnit α.det := isUnit_iff_ne_zero.mpr g.property
      let _ : Invertible α := Matrix.invertibleOfIsUnitDet α hαu
      have hdetg : g.val.val.det = 1 := g.val.property
      rw [eq_blockMat g.val.val, det_blockMat, Matrix.det_fromBlocks₁₁,
        Matrix.invOf_eq_nonsing_inv] at hdetg
      rw [det_blockMat, Matrix.det_fromBlocks_zero₁₂]; exact hdetg⟩
    (⟨hSL, fun i j ↦ blockMat_castAdd_natAdd α 0 β (γ - β * α⁻¹ * δ) i j⟩, α⁻¹ * δ)
  left_inv p := by
    rcases p with ⟨h, ϑ⟩
    have hmul := parabolicUnipotentMap_val_eq_blockMat h ϑ
    have hα : (parabolicUnipotentMap m n (h, ϑ)).val.submatrix (Fin.castAdd n) (Fin.castAdd n) =
        blockLowerParabolicAlpha h := by
      ext i j; rw [Matrix.submatrix_apply, hmul, blockMat_castAdd_castAdd]
    have hδ : (parabolicUnipotentMap m n (h, ϑ)).val.submatrix (Fin.castAdd n) (Fin.natAdd m) =
        blockLowerParabolicAlpha h * ϑ := by
      ext i j; rw [Matrix.submatrix_apply, hmul, blockMat_castAdd_natAdd]
    have hβ : (parabolicUnipotentMap m n (h, ϑ)).val.submatrix (Fin.natAdd m) (Fin.castAdd n) =
        blockLowerParabolicBeta h := by
      ext i j; rw [Matrix.submatrix_apply, hmul, blockMat_natAdd_castAdd]
    have hγ : (parabolicUnipotentMap m n (h, ϑ)).val.submatrix (Fin.natAdd m) (Fin.natAdd m) =
        blockLowerParabolicBeta h * ϑ + blockLowerParabolicGamma h := by
      ext i j; rw [Matrix.submatrix_apply, hmul, blockMat_natAdd_natAdd]
    have hϑ : (blockLowerParabolicAlpha h)⁻¹ * (blockLowerParabolicAlpha h * ϑ) = ϑ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_blockLowerParabolicAlpha h),
        Matrix.one_mul]
    have hγ' : (blockLowerParabolicBeta h * ϑ + blockLowerParabolicGamma h) -
        blockLowerParabolicBeta h * (blockLowerParabolicAlpha h)⁻¹ *
          (blockLowerParabolicAlpha h * ϑ) = blockLowerParabolicGamma h := by
      rw [Matrix.mul_assoc (blockLowerParabolicBeta h), hϑ, add_sub_cancel_left]
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · dsimp only; rw [hα, hδ, hβ, hγ, hγ', ← blockLowerParabolic_val_eq_blockMat h]
    · dsimp only; rw [hα, hδ, hϑ]
  right_inv g := by
    apply Subtype.ext; apply Subtype.ext
    dsimp only [parabolicUnipotentMap]
    change blockMat _ 0 _ _ * blockMat 1 _ 0 1 = g.val.val
    rw [blockMat_mul]
    have hαu : IsUnit (g.val.val.submatrix (Fin.castAdd n) (Fin.castAdd n)).det :=
      isUnit_iff_ne_zero.mpr g.property
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hαu, Matrix.one_mul,
      ← Matrix.mul_assoc, add_sub_cancel]
    exact (eq_blockMat g.val.val).symm
  continuous_toFun := (continuous_parabolicUnipotentMap m n).subtype_mk _
  continuous_invFun := by
    have hg : Continuous (fun g : bruhatOpenCell m n ↦ g.val.val) :=
      (continuous_subtypeVal : Continuous (fun x : SL(m + n, ℝ) ↦ x.val)).comp
        continuous_subtypeVal
    have hα : Continuous (fun g : bruhatOpenCell m n ↦
        g.val.val.submatrix (Fin.castAdd n) (Fin.castAdd n)) := continuous_matrix fun i j ↦
      (continuous_apply_apply (Fin.castAdd n i) (Fin.castAdd n j)).comp hg
    have hδ : Continuous (fun g : bruhatOpenCell m n ↦
        g.val.val.submatrix (Fin.castAdd n) (Fin.natAdd m)) := continuous_matrix fun i j ↦
      (continuous_apply_apply (Fin.castAdd n i) (Fin.natAdd m j)).comp hg
    have hβ : Continuous (fun g : bruhatOpenCell m n ↦
        g.val.val.submatrix (Fin.natAdd m) (Fin.castAdd n)) := continuous_matrix fun i j ↦
      (continuous_apply_apply (Fin.natAdd m i) (Fin.castAdd n j)).comp hg
    have hγ : Continuous (fun g : bruhatOpenCell m n ↦
        g.val.val.submatrix (Fin.natAdd m) (Fin.natAdd m)) := continuous_matrix fun i j ↦
      (continuous_apply_apply (Fin.natAdd m i) (Fin.natAdd m j)).comp hg
    have hαinv : Continuous (fun g : bruhatOpenCell m n ↦
        (g.val.val.submatrix (Fin.castAdd n) (Fin.castAdd n))⁻¹) := by
      have heq : (fun g : bruhatOpenCell m n ↦
          (g.val.val.submatrix (Fin.castAdd n) (Fin.castAdd n))⁻¹) =
          fun g ↦ ((g.val.val.submatrix (Fin.castAdd n) (Fin.castAdd n)).det)⁻¹ •
            (g.val.val.submatrix (Fin.castAdd n) (Fin.castAdd n)).adjugate := by
        ext g i j; simp [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq]; exact ((hα.matrix_det).inv₀ fun g ↦ g.property).smul hα.matrix_adjugate
    refine Continuous.prodMk ?_ (hαinv.matrix_mul hδ)
    exact ((continuous_blockMat hα continuous_const hβ
      (hγ.sub ((hβ.matrix_mul hαinv).matrix_mul hδ))).subtype_mk _).subtype_mk _

/-- Value coercion of `Dynamics.parabolicUnipotentHomeomorph`. -/
@[simp, grind =]
theorem parabolicUnipotentHomeomorph_apply_val (m n : ℕ)
    (p : blockLowerParabolic m n × Matrix (Fin m) (Fin n) ℝ) :
    (parabolicUnipotentHomeomorph m n p : SL(m + n, ℝ)) = parabolicUnipotentMap m n p := by rfl

/-- `Dynamics.parabolicUnipotentMap` is an open embedding into
$\mathrm{SL}(m + n, \mathbb{R})$. -/
theorem isOpenEmbedding_parabolicUnipotentMap (m n : ℕ) :
    Topology.IsOpenEmbedding (parabolicUnipotentMap m n) :=
  (isOpen_bruhatOpenCell m n).isOpenEmbedding_subtypeVal.comp
    (parabolicUnipotentHomeomorph m n).isOpenEmbedding

/-- The range of `Dynamics.parabolicUnipotentMap` is `Dynamics.bruhatOpenCell`. -/
theorem range_parabolicUnipotentMap (m n : ℕ) :
    Set.range (parabolicUnipotentMap m n) = bruhatOpenCell m n := by
  ext g
  refine ⟨by rintro ⟨p, rfl⟩; exact parabolicUnipotentMap_mem_bruhatOpenCell m n p, fun hg ↦ ?_⟩
  exact ⟨(parabolicUnipotentHomeomorph m n).symm ⟨g, hg⟩,
    congrArg Subtype.val ((parabolicUnipotentHomeomorph m n).apply_symm_apply ⟨g, hg⟩)⟩

end BlockParabolic

/-! ### 3. Parabolic Haar measure decomposition and Fubini pullback -/

section HaarDecomposition

private lemma isAddHaarMeasure_volume_matrix (m n : ℕ) :
    (volume : Measure (Matrix (Fin m) (Fin n) ℝ)).IsAddHaarMeasure := by
  let e : Matrix (Fin m) (Fin n) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
    { toFun := fun A ↦ WithLp.toLp 2 A.vec
      invFun := fun x ↦ Matrix.of fun i j ↦ x.ofLp (j, i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ continuous_apply_apply p.2 p.1)
      continuous_invFun := continuous_matrix fun i j ↦
        (continuous_apply (j, i)).comp (PiLp.continuous_ofLp 2 _) }
  have hmp := TauCeti.volume_preserving_matrixVecMeasurableEquiv (m := Fin m) (n := Fin n)
  have hfun : (e.symm : EuclideanSpace ℝ (Fin n × Fin m) → Matrix (Fin m) (Fin n) ℝ) =
      (TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin n) (α := ℝ) 2).symm := by
    funext x
    rw [TauCeti.matrixVecMeasurableEquiv_symm_apply]
    rfl
  have hvol : (volume : Measure (Matrix (Fin m) (Fin n) ℝ)) =
      Measure.map e.symm (volume : Measure (EuclideanSpace ℝ (Fin n × Fin m))) := by
    have hsym := hmp.symm (TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin n) (α := ℝ) 2)
    rw [hfun]; exact hsym.map_eq.symm
  rw [hvol]
  exact e.symm.isAddHaarMeasure_map (volume : Measure (EuclideanSpace ℝ (Fin n × Fin m)))

/-- Pushing forward the product of a left Haar measure on $P_{m, n}$ and Lebesgue measure on
$\mathbb{R}^{m \times n}$ along the parabolic–unipotent map yields a positive constant multiple of
the restriction of any Haar measure on $\mathrm{SL}(m + n, \mathbb{R})$ to the big Bruhat open
cell. -/
theorem parabolicUnipotent_haar_decomp (m n : ℕ)
    (μG : Measure SL(m + n, ℝ)) [μG.IsHaarMeasure]
    (μH : Measure (blockLowerParabolic m n)) [μH.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧
      Measure.map (parabolicUnipotentMap m n)
        (μH.prod (volume : Measure (Matrix (Fin m) (Fin n) ℝ))) =
        (c : ℝ≥0∞) • μG.restrict (bruhatOpenCell m n) := by
  let _ : MeasurableSpace (Multiplicative (Matrix (Fin m) (Fin n) ℝ)) := borel _
  have _ : BorelSpace (Multiplicative (Matrix (Fin m) (Fin n) ℝ)) := ⟨rfl⟩
  have _ : LocallyCompactSpace (Matrix (Fin m) (Fin n) ℝ) := locallyCompactSpace_matrix m n
  have _ : LocallyCompactSpace (blockLowerParabolic m n) :=
    locallyCompactSpace_blockLowerParabolic m n
  have _ : LocallyCompactSpace (Multiplicative (Matrix (Fin m) (Fin n) ℝ)) :=
    Homeomorph.ofAdd.symm.isClosedEmbedding.locallyCompactSpace
  have _ : T2Space (Multiplicative (Matrix (Fin m) (Fin n) ℝ)) :=
    Homeomorph.ofAdd.symm.isEmbedding.t2Space
  have _ : SecondCountableTopology (blockLowerParabolic m n) :=
    (isClosed_blockLowerParabolic m n).isClosedEmbedding_subtypeVal.isEmbedding
      |>.secondCountableTopology
  have _ : SecondCountableTopology (Multiplicative (Matrix (Fin m) (Fin n) ℝ)) :=
    Homeomorph.ofAdd.symm.isEmbedding.secondCountableTopology
  have _ : SigmaCompactSpace (blockLowerParabolic m n) :=
    sigmaCompactSpace_blockLowerParabolic m n
  have _ : (volume : Measure (Matrix (Fin m) (Fin n) ℝ)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_matrix m n
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_haar_slReal (m + n) μG
  let μU : Measure (Multiplicative (Matrix (Fin m) (Fin n) ℝ)) :=
    Measure.map Multiplicative.ofAdd (volume : Measure (Matrix (Fin m) (Fin n) ℝ))
  have hofAdd_meas : Measurable
      (Multiplicative.ofAdd : Matrix (Fin m) (Fin n) ℝ →
        Multiplicative (Matrix (Fin m) (Fin n) ℝ)) :=
    Homeomorph.ofAdd.continuous.measurable
  have _ : IsFiniteMeasureOnCompacts μU := ⟨fun K hK ↦ by
    rw [Measure.map_apply hofAdd_meas hK.measurableSet]
    exact (Homeomorph.ofAdd.isClosedEmbedding.isCompact_preimage hK).measure_lt_top⟩
  have _ : μU.IsOpenPosMeasure := ⟨fun V hVo hVne ↦ by
    rw [Measure.map_apply hofAdd_meas hVo.measurableSet]
    exact (hVo.preimage Homeomorph.ofAdd.continuous).measure_ne_zero volume
      (hVne.preimage Homeomorph.ofAdd.surjective)⟩
  have _ : μU.IsMulLeftInvariant := ⟨fun g ↦ by
    have hcomp : ((g * ·) ∘ (Multiplicative.ofAdd : Matrix (Fin m) (Fin n) ℝ →
        Multiplicative (Matrix (Fin m) (Fin n) ℝ))) =
        Multiplicative.ofAdd ∘ (Multiplicative.toAdd g + ·) := by ext x; simp [ofAdd_add]
    rw [Measure.map_map (continuous_const_mul g).measurable hofAdd_meas, hcomp,
      ← Measure.map_map hofAdd_meas (continuous_const_add _).measurable, map_add_left_eq_self]⟩
  have _ : μU.IsHaarMeasure := ⟨⟩
  have _ : SFinite μU := by
    have _ : SigmaCompactSpace (Multiplicative (Matrix (Fin m) (Fin n) ℝ)) :=
      Homeomorph.ofAdd.symm.isClosedEmbedding.sigmaCompactSpace
    infer_instance
  let μ₁ : Measure (blockLowerParabolic m n × Multiplicative (Matrix (Fin m) (Fin n) ℝ)) :=
    μH.prod μU
  let eProd : blockLowerParabolic m n × Multiplicative (Matrix (Fin m) (Fin n) ℝ) ≃ₜ
      blockLowerParabolic m n × Matrix (Fin m) (Fin n) ℝ :=
    Homeomorph.prodCongr (Homeomorph.refl _) Homeomorph.ofAdd.symm
  let ψ : blockLowerParabolic m n × Multiplicative (Matrix (Fin m) (Fin n) ℝ) → SL(m + n, ℝ) :=
    parabolicUnipotentMap m n ∘ eProd
  have hψ_open : Topology.IsOpenEmbedding ψ :=
    (isOpenEmbedding_parabolicUnipotentMap m n).comp eProd.isOpenEmbedding
  have hψ_measEmb : MeasurableEmbedding ψ := hψ_open.measurableEmbedding
  have hψ_range : Set.range ψ = bruhatOpenCell m n := by
    rw [Set.range_comp, eProd.surjective.range_eq, Set.image_univ, range_parabolicUnipotentMap]
  let ν : Measure (blockLowerParabolic m n × Multiplicative (Matrix (Fin m) (Fin n) ℝ)) :=
    Measure.comap ψ μG
  have _ : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [hψ_measEmb.comap_apply]
    exact (hK.image hψ_open.continuous).measure_lt_top⟩
  have _ : ν.IsOpenPosMeasure := ⟨fun V hVo hVne ↦ by
    rw [hψ_measEmb.comap_apply]
    exact (hψ_open.isOpenMap V hVo).measure_ne_zero μG (hVne.image ψ)⟩
  have hψ_mul : ∀ (g₀ x : blockLowerParabolic m n × Multiplicative (Matrix (Fin m) (Fin n) ℝ)),
      ψ (g₀ * x) = g₀.1.val * ψ x * blockUpperUnipotent m n (Multiplicative.toAdd g₀.2) := by
    intro g₀ x
    change (g₀.1 * x.1).val *
        blockUpperUnipotent m n (Multiplicative.toAdd (g₀.2 * x.2)) =
      g₀.1.val * (x.1.val * blockUpperUnipotent m n (Multiplicative.toAdd x.2)) *
        blockUpperUnipotent m n (Multiplicative.toAdd g₀.2)
    rw [Subgroup.coe_mul, toAdd_mul, add_comm (Multiplicative.toAdd g₀.2),
      blockUpperUnipotent_add, mul_assoc, mul_assoc, mul_assoc]
  have _ : ν.IsMulLeftInvariant := by
    refine (forall_measure_preimage_mul_iff ν).mp fun g₀ A _ ↦ ?_
    rw [hψ_measEmb.comap_apply, hψ_measEmb.comap_apply]
    let v₀ : SL(m + n, ℝ) := blockUpperUnipotent m n (Multiplicative.toAdd g₀.2)
    have himg : ψ '' ((fun x ↦ g₀ * x) ⁻¹' A) =
        (fun z : SL(m + n, ℝ) ↦ z * v₀) ⁻¹' ((fun z ↦ g₀.1.val * z) ⁻¹' (ψ '' A)) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hxA, rfl⟩
        exact ⟨g₀ * x, hxA, by rw [hψ_mul g₀ x, mul_assoc]⟩
      · rintro ⟨y, hyA, hyz⟩
        refine ⟨g₀⁻¹ * y, by simpa using hyA, ?_⟩
        have h1 : g₀.1.val * ψ (g₀⁻¹ * y) * v₀ = ψ y := by
          simpa [v₀] using (hψ_mul g₀ (g₀⁻¹ * y)).symm
        have h2 : g₀.1.val * (ψ (g₀⁻¹ * y) * v₀) = g₀.1.val * (z * v₀) := by
          rw [← mul_assoc, h1, ← hyz]
        exact mul_right_cancel (mul_left_cancel h2)
    rw [himg, measure_preimage_mul_right μG v₀, measure_preimage_mul μG g₀.1.val]
  have _ : ν.IsHaarMeasure := ⟨⟩
  let c : ℝ≥0 := Measure.haarScalarFactor μ₁ ν
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure μ₁ ν
  have hμ₁_eq : μ₁ = c • ν := Measure.isMulLeftInvariant_eq_smul μ₁ ν
  refine ⟨c, hc_pos, ?_⟩
  have hμ₁_map : Measure.map ψ μ₁ =
      Measure.map (parabolicUnipotentMap m n)
        (μH.prod (volume : Measure (Matrix (Fin m) (Fin n) ℝ))) := by
    have hprod : μ₁ = Measure.map (Prod.map id Multiplicative.ofAdd)
        (μH.prod (volume : Measure (Matrix (Fin m) (Fin n) ℝ))) := by
      simpa [μ₁, μU, Measure.map_id] using
        Measure.map_prod_map μH (volume : Measure (Matrix (Fin m) (Fin n) ℝ))
          measurable_id hofAdd_meas
    rw [hprod, Measure.map_map hψ_open.continuous.measurable (measurable_id.prodMap hofAdd_meas)]
    rfl
  rw [← hμ₁_map, hμ₁_eq, Measure.map_smul c hψ_open.continuous.measurable.aemeasurable,
    hψ_measEmb.map_comap, hψ_range]
  rfl

/-- Almost-everywhere Fubini pullback along the parabolic–unipotent decomposition: any property
holding for Haar-almost every $g \in \mathrm{SL}(m + n, \mathbb{R})$ holds for $\mu_H$-almost
every $h \in P_{m, n}$ and Lebesgue-almost every $\vartheta \in \mathbb{R}^{m \times n}$. -/
theorem ae_parabolic_unipotent_of_ae_sl {m n : ℕ}
    {μG : Measure SL(m + n, ℝ)} [μG.IsHaarMeasure]
    {μH : Measure (blockLowerParabolic m n)} [μH.IsHaarMeasure]
    {P : SL(m + n, ℝ) → Prop} (hP : ∀ᵐ g ∂μG, P g) :
    ∀ᵐ h ∂μH, ∀ᵐ ϑ ∂(volume : Measure (Matrix (Fin m) (Fin n) ℝ)),
      P (h.val * blockUpperUnipotent m n ϑ) := by
  obtain ⟨c, _, hmap⟩ := parabolicUnipotent_haar_decomp m n μG μH
  have hPc : ∀ᵐ g ∂((c : ℝ≥0∞) • μG.restrict (bruhatOpenCell m n)), P g :=
    Measure.ae_smul_measure (ae_restrict_of_ae hP) (c : ℝ≥0∞)
  rw [← hmap] at hPc
  have hprod : ∀ᵐ p ∂(μH.prod (volume : Measure (Matrix (Fin m) (Fin n) ℝ))),
      P (parabolicUnipotentMap m n p) :=
    ae_of_ae_map (continuous_parabolicUnipotentMap m n).measurable.aemeasurable hPc
  simpa only [parabolicUnipotentMap_apply] using Measure.ae_ae_of_ae_prod hprod

end HaarDecomposition

end Dynamics
