module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.CornerBlock
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

import PaperLib.LinearAlgebra.Quaternion.RealEmbedding
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Analysis.Quaternion.UnitaryMatrix
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.Reflector
import TauCeti.Topology.Algebra.Group.Quotient.LocalSection
import TauCeti.Topology.Homotopy.SerreFibration.Exact
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# Quaternionic Gram--Schmidt Retraction and Symplectic Sphere Bundles

This module establishes two topological building blocks for the compact symplectic groups
$\mathrm{Sp}(d) = \{U \in M_d(\mathbb{H}) \mid U^* U = I_d = U U^*\}$ over the real division
algebra $\mathbb{H} = \mathbb{H}[\mathbb{R}]$ under standard Lean axioms:

1. **Continuous right Gram--Schmidt retraction**: orthonormalizing the columns of an invertible
   quaternionic matrix $G \in M_d(\mathbb{H})^{\times}$ with respect to the right-linear Hermitian
   inner product $\langle u, v \rangle = u^* v$ defines a continuous retraction
   `Matrix.quatGramSchmidtRetract` onto `unitary (Matrix (Fin d) (Fin d) ℍ[ℝ])`.
2. **Symplectic sphere evaluation fibration**: for every $k \ge 1$, evaluating $G \in
   \mathrm{Sp}(k + 1)$ at the first standard basis vector $e_0 \in S^{4k + 3} \subseteq
   \mathbb{H}^{k + 1}$ yields a locally trivial fiber bundle (hence a Serre fibration) with fiber
   isomorphic to $\mathrm{Sp}(k)$ via the corner block stabilization homomorphism
   `Matrix.quatUnitaryBlockSuccHom`. Because $\pi_4(S^{4k + 3}) = 0$ for $k \ge 1$, the induced
   homomorphism on $\pi_3$ is injective.

## Main declarations

* `Matrix.quatGramSchmidtRetract`: continuous right Gram--Schmidt retraction from invertible
  $d \times d$ quaternionic matrices onto `unitary (Matrix (Fin d) (Fin d) ℍ[ℝ])`, with
  `Matrix.continuous_quatGramSchmidtRetract`, `Matrix.quatGramSchmidtRetract_of_mem_unitary`, and
  `Matrix.quatGramSchmidtRetract_one`.
* `Matrix.quatUnitaryBlockSuccHom`: corner block stabilization homomorphism
  $\mathrm{Sp}(k) \to \mathrm{Sp}(k + 1)$, $B \mapsto \mathrm{diag}(1, B)$, with
  `Matrix.continuous_quatUnitaryBlockSuccHom` and
  `Matrix.injective_homotopyGroupMap_quatUnitaryBlockSuccHom`.

## References

* Michael Sebek, *Computing Left Eigenvalues of Quaternion Matrices*, arXiv:2603.00018 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion Matrix Topology Topology.Homotopy
open Topology.Homotopy

namespace Matrix

noncomputable section

private abbrev SpGroup (d : ℕ) := unitary (Matrix (Fin d) (Fin d) ℍ[ℝ])

private abbrev S3 := Metric.sphere (0 : ℍ[ℝ]) 1

private abbrev SQuat (k : ℕ) := Metric.sphere (0 : PiLp 2 fun _ : Fin k ↦ ℍ[ℝ]) 1

private theorem mulVec_op_smul_quat {m n : Type*} [Fintype n] (A : Matrix m n ℍ[ℝ])
    (x : n → ℍ[ℝ]) (q : ℍ[ℝ]) :
    A *ᵥ (MulOpposite.op q • x) = MulOpposite.op q • (A *ᵥ x) := funext fun i ↦ by
  simp [mulVec, dotProduct, MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc]

private theorem quat_coe_mul_local (r s : ℝ) : ((r * s : ℝ) : ℍ[ℝ]) = (r : ℍ[ℝ]) * (s : ℍ[ℝ]) :=
  map_mul (algebraMap ℝ ℍ[ℝ]) r s

private theorem spGroup_coe_inv {d : ℕ} (U : SpGroup d) : (U⁻¹).val = star U.val := by
  have h1 : (U⁻¹).val * U.val = 1 := Subtype.ext_iff.mp (inv_mul_cancel U)
  calc (U⁻¹).val = (U⁻¹).val * (U.val * star U.val) := by rw [U.property.2, mul_one]
    _ = ((U⁻¹).val * U.val) * star U.val := (Matrix.mul_assoc _ _ _).symm
    _ = star U.val := by rw [h1, one_mul]

private theorem continuousInv_spGroup (d : ℕ) : ContinuousInv (SpGroup d) where
  continuous_inv := by
    rw [continuous_induced_rng]
    exact (continuous_star.comp continuous_subtypeVal).congr fun U ↦ (spGroup_coe_inv U).symm

private theorem continuous_finset_sum_local {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem s3_star_mul_self (q : S3) : star (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, ← Quaternion.coe_one, Quaternion.coe_inj,
    Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.mp q.property, one_mul]

private theorem s3_mul_star_self (q : S3) : (q : ℍ[ℝ]) * star (q : ℍ[ℝ]) = 1 := by
  simpa using s3_star_mul_self ⟨star (q : ℍ[ℝ]), by
    rw [mem_sphere_zero_iff_norm, norm_star]; exact mem_sphere_zero_iff_norm.mp q.property⟩

private theorem diagonal_mem_spGroup {d : ℕ} {f : Fin d → ℍ[ℝ]} (hf : ∀ i, ‖f i‖ = 1) :
    Matrix.diagonal f ∈ SpGroup d := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  have hconj : (Matrix.diagonal f)ᴴ = Matrix.diagonal (star f) :=
    Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hconj, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩ <;>
    (by_cases hij : i = j
     · subst hij
       have hq : f i ∈ S3 := mem_sphere_zero_iff_norm.mpr (hf i)
       simp [s3_star_mul_self ⟨f i, hq⟩, s3_mul_star_self ⟨f i, hq⟩, Matrix.one_apply_eq]
     · simp [hij, Matrix.one_apply_ne hij])

/-! ### Continuous right Gram--Schmidt retraction onto $\mathrm{Sp}(d)$ -/

private theorem rightDot_op_smul_right {d : ℕ} (u v : Fin d → ℍ[ℝ]) (q : ℍ[ℝ]) :
    star u ⬝ᵥ (MulOpposite.op q • v) = (star u ⬝ᵥ v) * q := by
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Finset.sum_mul, mul_assoc]

private theorem rightDot_smul_real_right {d : ℕ} (u v : Fin d → ℍ[ℝ]) (r : ℝ) :
    star u ⬝ᵥ (r • v) = (r : ℍ[ℝ]) * (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, Algebra.smul_def,
    Quaternion.algebraMap_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← mul_assoc, ← mul_assoc, ← Quaternion.algebraMap_def, Algebra.commutes]

private theorem norm_toLp_eq_one_iff_rightDot {d : ℕ} (u : Fin d → ℍ[ℝ]) :
    ‖WithLp.toLp 2 u‖ = 1 ↔ star u ⬝ᵥ u = 1 := by
  rw [← WithLp.ofLp_toLp 2 u, TauCeti.star_dotProduct_self_ofLp, WithLp.ofLp_toLp,
    ← Quaternion.coe_one, Quaternion.coe_inj, sq_eq_one_iff]
  exact ⟨Or.inl, fun h ↦ h.resolve_right (by linarith [norm_nonneg (WithLp.toLp 2 u)])⟩

private def InFirstCols {d : ℕ} (G : Matrix (Fin d) (Fin d) ℍ[ℝ]) (k : ℕ)
    (v : Fin d → ℍ[ℝ]) : Prop :=
  ∃ c : Fin d → ℍ[ℝ], (∀ m : Fin d, k ≤ m.val → c m = 0) ∧ v = G *ᵥ c

private theorem inFirstCols_sum {d : ℕ} {G : Matrix (Fin d) (Fin d) ℍ[ℝ]} {k : ℕ}
    {ι : Type*} (s : Finset ι) {f : ι → Fin d → ℍ[ℝ]}
    (hf : ∀ i ∈ s, InFirstCols G k (f i)) : InFirstCols G k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ ↦ rfl, (mulVec_zero G).symm⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases hf a (Finset.mem_insert_self a s) with ⟨ca, hca, hfa⟩
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨cs, hcs, hfs⟩
    exact ⟨ca + cs, fun m hm ↦ by simp [hca m hm, hcs m hm], by rw [mulVec_add, ← hfa, ← hfs]⟩

private def gsStepVec {d : ℕ} (G : Matrix (Fin d) (Fin d) ℍ[ℝ]) (k : ℕ) (hk : k < d)
    (prev : Fin k → Fin d → ℍ[ℝ]) : Fin d → ℍ[ℝ] :=
  G.col ⟨k, hk⟩ - ∑ j : Fin k, MulOpposite.op (star (prev j) ⬝ᵥ G.col ⟨k, hk⟩) • prev j

private def gsPrefix {d : ℕ} (G : Matrix (Fin d) (Fin d) ℍ[ℝ]) :
    (k : ℕ) → k ≤ d → Fin k → Fin d → ℍ[ℝ]
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := gsPrefix G k (Nat.le_of_succ_le hk)
    let w := gsStepVec G k hk prev
    Fin.snoc prev (‖WithLp.toLp 2 w‖⁻¹ • w)

private theorem gsStepVec_ne_zero {d : ℕ} {G : Matrix (Fin d) (Fin d) ℍ[ℝ]} (hG : IsUnit G)
    (k : ℕ) (hk : k < d) (prev : Fin k → Fin d → ℍ[ℝ])
    (hprev : ∀ j : Fin k, InFirstCols G k (prev j)) : gsStepVec G k hk prev ≠ 0 := by
  intro hw0
  have hspan : InFirstCols G k (G.col ⟨k, hk⟩) := by
    rw [sub_eq_zero.mp hw0]
    exact inFirstCols_sum Finset.univ fun j _ ↦ by
      rcases hprev j with ⟨c, hc, hvc⟩; rw [hvc]
      exact ⟨MulOpposite.op _ • c, fun m hm ↦ by simp [hc m hm],
        (mulVec_op_smul_quat G c _).symm⟩
  rcases hspan with ⟨c, hc, hGc⟩
  obtain ⟨u, rfl⟩ := hG
  let e : Fin d → ℍ[ℝ] := fun i ↦ if i = ⟨k, hk⟩ then 1 else 0
  have he_col : u.val *ᵥ e = u.val.col ⟨k, hk⟩ := funext fun i ↦ by
    simp only [mulVec, dotProduct, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, col_apply]
  have hinv : (↑u⁻¹ : Matrix (Fin d) (Fin d) ℍ[ℝ]) * u.val = 1 := Units.inv_mul u
  have h2 : e = c := by
    calc e = ((↑u⁻¹ : Matrix (Fin d) (Fin d) ℍ[ℝ]) * u.val) *ᵥ e := by rw [hinv, one_mulVec]
      _ = (↑u⁻¹ : Matrix (Fin d) (Fin d) ℍ[ℝ]) *ᵥ (u.val *ᵥ c) := by
          rw [← mulVec_mulVec, he_col, hGc]
      _ = c := by rw [mulVec_mulVec, hinv, one_mulVec]
  have hk0 := congr_fun h2 ⟨k, hk⟩
  simp only [e, ↓reduceIte, hc ⟨k, hk⟩ le_rfl] at hk0
  exact one_ne_zero hk0

private theorem gsPrefix_inFirstCols {d : ℕ} {G : Matrix (Fin d) (Fin d) ℍ[ℝ]} (hG : IsUnit G) :
    ∀ (k : ℕ) (hk : k ≤ d) (j : Fin k), InFirstCols G k (gsPrefix G k hk j)
  | 0, _, j => Fin.elim0 j
  | k + 1, hk, j => by
    have ih := gsPrefix_inFirstCols hG k (Nat.le_of_succ_le hk)
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [gsPrefix, Fin.snoc_last]
      have hcol : InFirstCols G (k + 1) (G.col ⟨k, hk⟩) :=
        ⟨fun i ↦ if i = ⟨k, hk⟩ then 1 else 0,
          fun m hm ↦ by
            have hne : m ≠ ⟨k, hk⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
            simp [hne],
          funext fun i ↦ by simp [mulVec, dotProduct, col_apply]⟩
      have hsum : InFirstCols G (k + 1)
          (∑ m : Fin k, MulOpposite.op (star (gsPrefix G k (Nat.le_of_succ_le hk) m) ⬝ᵥ
            G.col ⟨k, hk⟩) • gsPrefix G k (Nat.le_of_succ_le hk) m) :=
        inFirstCols_sum Finset.univ fun m _ ↦ by
          rcases ih m with ⟨c, hc, hmc⟩; rw [hmc]
          exact ⟨MulOpposite.op _ • c, fun r hr ↦ by simp [hc r (by omega)],
            (mulVec_op_smul_quat G c _).symm⟩
      rcases hcol with ⟨c1, hc1, h1⟩; rcases hsum with ⟨c2, hc2, h2⟩
      set r := ‖WithLp.toLp 2 (gsStepVec G k hk (gsPrefix G k (Nat.le_of_succ_le hk)))‖⁻¹
      refine ⟨r • (c1 - c2), fun m hm ↦ by simp [hc1 m hm, hc2 m hm], funext fun i ↦ ?_⟩
      have hw : gsStepVec G k hk (gsPrefix G k (Nat.le_of_succ_le hk)) = G *ᵥ (c1 - c2) := by
        dsimp [gsStepVec]; rw [mulVec_sub, ← h1, ← h2]
      rw [hw]
      simp only [mulVec, dotProduct, Pi.smul_apply, Algebra.smul_def, Quaternion.algebraMap_def,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [← mul_assoc, ← mul_assoc, ← Quaternion.algebraMap_def, Algebra.commutes]
    · simp only [gsPrefix, Fin.snoc_castSucc]
      rcases ih i with ⟨c, hc, hci⟩
      exact ⟨c, fun m hm ↦ hc m (Nat.le_of_succ_le hm), hci⟩

private theorem gsPrefix_orthonormal {d : ℕ} {G : Matrix (Fin d) (Fin d) ℍ[ℝ]} (hG : IsUnit G) :
    ∀ (k : ℕ) (hk : k ≤ d) (i j : Fin k),
      star (gsPrefix G k hk i) ⬝ᵥ gsPrefix G k hk j = if i = j then 1 else 0
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, hk, i, j => by
    have ih := gsPrefix_orthonormal hG k (Nat.le_of_succ_le hk)
    set prev := gsPrefix G k (Nat.le_of_succ_le hk)
    set w := gsStepVec G k hk prev
    have hw_ne : w ≠ 0 :=
      gsStepVec_ne_zero hG k hk prev (gsPrefix_inFirstCols hG k (Nat.le_of_succ_le hk))
    have hnorm_pos : 0 < ‖WithLp.toLp 2 w‖ :=
      norm_pos_iff.mpr fun h ↦ hw_ne (WithLp.toLp_injective 2 h)
    have horth : ∀ m : Fin k, star (prev m) ⬝ᵥ w = 0 := fun m ↦ by
      dsimp [w, gsStepVec]; rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single m]
      · rw [rightDot_op_smul_right, ih m m]; simp
      · intro r _ hrm; rw [rightDot_op_smul_right, ih m r]; simp [hrm.symm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    have hunit : star (‖WithLp.toLp 2 w‖⁻¹ • w) ⬝ᵥ (‖WithLp.toLp 2 w‖⁻¹ • w) = 1 := by
      rw [← norm_toLp_eq_one_iff_rightDot]
      change ‖‖WithLp.toLp 2 w‖⁻¹ • WithLp.toLp 2 w‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [gsPrefix, Fin.snoc_last]; simpa using hunit
    · simp only [gsPrefix, Fin.snoc_last, Fin.snoc_castSucc]
      have h0 : star (prev j') ⬝ᵥ (‖WithLp.toLp 2 w‖⁻¹ • w) = 0 := by
        rw [rightDot_smul_real_right, horth j', mul_zero]
      have h1 := congr_arg star h0; rw [star_dotProduct, star_star, star_zero] at h1
      simpa [(Fin.castSucc_lt_last j').ne.symm] using h1
    · simp only [gsPrefix, Fin.snoc_last, Fin.snoc_castSucc]
      rw [rightDot_smul_real_right, horth i', mul_zero]; simp [(Fin.castSucc_lt_last i').ne]
    · simp only [gsPrefix, Fin.snoc_castSucc]
      by_cases hij : i' = j'
      · subst hij; simpa [Fin.castSucc_inj] using ih i' i'
      · simpa [hij, Fin.castSucc_inj] using ih i' j'

private theorem gsPrefix_of_mem_unitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℍ[ℝ]}
    (hU : U ∈ SpGroup d) :
    ∀ (k : ℕ) (hk : k ≤ d) (j : Fin k), gsPrefix U k hk j = U.col (Fin.castLE hk j)
  | 0, _, j => Fin.elim0 j
  | k + 1, hk, j => by
    have ih := gsPrefix_of_mem_unitary hU k (Nat.le_of_succ_le hk)
    have horth_col : ∀ m : Fin k, star (U.col (Fin.castLE (Nat.le_of_succ_le hk) m)) ⬝ᵥ
        U.col ⟨k, hk⟩ = 0 := fun m ↦ by
      have h := congr_fun (congr_fun hU.1 (Fin.castLE (Nat.le_of_succ_le hk) m)) ⟨k, hk⟩
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply] at h
      have hne : Fin.castLE (Nat.le_of_succ_le hk) m ≠ (⟨k, hk⟩ : Fin d) := fun heq ↦ by
        have := congr_arg Fin.val heq; dsimp at this; omega
      rw [Matrix.one_apply_ne hne] at h; simpa [dotProduct, Matrix.conjTranspose_apply] using h
    have hnorm_col : ‖WithLp.toLp 2 (U.col ⟨k, hk⟩)‖ = 1 := by
      rw [norm_toLp_eq_one_iff_rightDot]
      have h := congr_fun (congr_fun hU.1 ⟨k, hk⟩) ⟨k, hk⟩
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at h
      simpa [dotProduct, Matrix.conjTranspose_apply] using h
    have hw_eq : gsStepVec U k hk (gsPrefix U k (Nat.le_of_succ_le hk)) = U.col ⟨k, hk⟩ := by
      dsimp [gsStepVec]
      rw [Finset.sum_eq_zero fun m _ ↦ by
        rw [ih m, horth_col m, MulOpposite.op_zero, zero_smul], sub_zero]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [gsPrefix, Fin.snoc_last]; rw [hw_eq, hnorm_col, inv_one, one_smul]; rfl
    · simp only [gsPrefix, Fin.snoc_castSucc]; exact ih i

private theorem continuous_gsPrefix (d : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ d),
      Continuous fun G : { G : Matrix (Fin d) (Fin d) ℍ[ℝ] // IsUnit G } ↦ gsPrefix G.val k hk
  | 0, _ => continuous_pi fun j ↦ Fin.elim0 j
  | k + 1, hk => by
    have ih := continuous_gsPrefix d k (Nat.le_of_succ_le hk)
    have hcol : Continuous fun G : { G : Matrix (Fin d) (Fin d) ℍ[ℝ] // IsUnit G } ↦
        G.val.col ⟨k, hk⟩ :=
      continuous_pi fun i ↦
        (continuous_apply_apply i (⟨k, hk⟩ : Fin d)).comp continuous_subtypeVal
    have hw : Continuous fun G : { G : Matrix (Fin d) (Fin d) ℍ[ℝ] // IsUnit G } ↦
        gsStepVec G.val k hk (gsPrefix G.val k (Nat.le_of_succ_le hk)) := by
      dsimp [gsStepVec]
      refine hcol.sub (continuous_finset_sum_local Finset.univ fun m _ ↦ ?_)
      have hm := (continuous_apply m).comp ih
      have hdot : Continuous fun G : { G : Matrix (Fin d) (Fin d) ℍ[ℝ] // IsUnit G } ↦
          star (gsPrefix G.val k (Nat.le_of_succ_le hk) m) ⬝ᵥ G.val.col ⟨k, hk⟩ :=
        continuous_finset_sum_local Finset.univ fun r _ ↦
          (continuous_star.comp ((continuous_apply r).comp hm)).mul
            ((continuous_apply r).comp hcol)
      refine continuous_pi fun i ↦ ?_
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      exact ((continuous_apply i).comp hm).mul hdot
    have hinv : Continuous fun G : { G : Matrix (Fin d) (Fin d) ℍ[ℝ] // IsUnit G } ↦
        ‖WithLp.toLp 2 (gsStepVec G.val k hk (gsPrefix G.val k (Nat.le_of_succ_le hk)))‖⁻¹ :=
      ((PiLp.continuous_toLp 2 _).comp hw).norm.inv₀ fun G ↦ norm_ne_zero_iff.mpr fun h ↦
        gsStepVec_ne_zero G.property k hk _ (gsPrefix_inFirstCols G.property k
            (Nat.le_of_succ_le hk))
          (WithLp.toLp_injective 2 h)
    refine continuous_pi fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact (hinv.smul hw).congr fun G ↦ by simp [gsPrefix]
    · exact ((continuous_apply i).comp ih).congr fun G ↦ by simp [gsPrefix]

/-- Continuous right Gram--Schmidt retraction from invertible $d \times d$ real quaternion
matrices onto the compact symplectic group `unitary (Matrix (Fin d) (Fin d) ℍ[ℝ])`. -/
def quatGramSchmidtRetract (d : ℕ) (G : { G : Matrix (Fin d) (Fin d) ℍ[ℝ] // IsUnit G }) :
    unitary (Matrix (Fin d) (Fin d) ℍ[ℝ]) := by
  let U : Matrix (Fin d) (Fin d) ℍ[ℝ] := Matrix.of fun i j ↦ gsPrefix G.val d le_rfl j i
  have hU1 : Uᴴ * U = 1 := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [U, dotProduct, Matrix.conjTranspose_apply] using gsPrefix_orthonormal G.property d
        le_rfl i j
  have hR1 : U.quatToRealᵀ * U.quatToReal = 1 := by
    rw [← quatToReal_conjTranspose, ← quatToReal_mul, hU1, quatToReal_one]
  have hU2 : U * Uᴴ = 1 := quatToReal_injective
    (by rw [quatToReal_mul, quatToReal_conjTranspose, mul_eq_one_comm.mp hR1, quatToReal_one])
  exact ⟨U, by rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]; exact ⟨hU1, hU2⟩⟩

/-- Right Gram--Schmidt orthonormalization varies continuously on invertible $d \times d$
quaternionic matrices. -/
theorem continuous_quatGramSchmidtRetract (d : ℕ) : Continuous (quatGramSchmidtRetract d) :=
  Continuous.subtype_mk (continuous_matrix fun i j ↦
    (continuous_apply i).comp ((continuous_apply j).comp (continuous_gsPrefix d d le_rfl))) _

/-- `Matrix.quatGramSchmidtRetract` fixes every quaternionic unitary matrix $U \in \mathrm{Sp}(d)$.
-/
theorem quatGramSchmidtRetract_of_mem_unitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℍ[ℝ])) (hUnit : IsUnit U) :
    quatGramSchmidtRetract d ⟨U, hUnit⟩ = ⟨U, hU⟩ := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change gsPrefix U d le_rfl j i = U i j; rw [gsPrefix_of_mem_unitary hU d le_rfl j]; rfl

@[simp, grind =]
theorem quatGramSchmidtRetract_one (d : ℕ) :
    quatGramSchmidtRetract d ⟨1, isUnit_one⟩ = 1 :=
  quatGramSchmidtRetract_of_mem_unitary (OneMemClass.one_mem _) isUnit_one

/-! ### Symplectic sphere evaluation bundle and $\pi_3$-injectivity of block stabilization -/

private def e0SQuat (k : ℕ) : SQuat (k + 1) :=
  ⟨WithLp.toLp 2 (Pi.single 0 1), mem_sphere_zero_iff_norm.mpr (by
    rw [PiLp.norm_eq_of_L2, Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact (h (Finset.mem_univ 0)).elim)⟩

private def spAct (k : ℕ) (G : SpGroup (k + 1)) (y : SQuat (k + 1)) : SQuat (k + 1) :=
  ⟨TauCeti.quaternionUnitaryIsometry (Fin (k + 1)) G y.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp
        y.property]⟩

private theorem ofLp_spAct (k : ℕ) (G : SpGroup (k + 1)) (y : SQuat (k + 1)) :
    WithLp.ofLp (spAct k G y).val = G.val *ᵥ WithLp.ofLp y.val := by
  change WithLp.ofLp (TauCeti.quaternionUnitaryIsometry (Fin (k + 1)) G y.val) = _
  rw [TauCeti.quaternionUnitaryIsometry_apply, WithLp.ofLp_toLp]

private def spEval (k : ℕ) (G : SpGroup (k + 1)) : SQuat (k + 1) := spAct k G (e0SQuat k)

private theorem spEval_one (k : ℕ) : spEval k 1 = e0SQuat k := by
  apply Subtype.ext; apply WithLp.ofLp_injective
  change WithLp.ofLp (spAct k 1 (e0SQuat k)).val = _; rw [ofLp_spAct]; simp

private theorem spEval_mul (k : ℕ) (A B : SpGroup (k + 1)) :
    spEval k (A * B) = spAct k A (spEval k B) := by
  apply Subtype.ext; apply WithLp.ofLp_injective
  change WithLp.ofLp (spAct k (A * B) (e0SQuat k)).val =
    WithLp.ofLp (spAct k A (spAct k B (e0SQuat k))).val
  rw [ofLp_spAct, ofLp_spAct, ofLp_spAct, Submonoid.coe_mul, mulVec_mulVec]

private theorem continuous_spAct (k : ℕ) :
    Continuous fun p : SpGroup (k + 1) × SQuat (k + 1) ↦ spAct k p.1 p.2 :=
  Continuous.subtype_mk (TauCeti.continuous_quaternionUnitaryIsometry_apply.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))) _

private theorem continuous_spEval (k : ℕ) : Continuous (spEval k) :=
  (continuous_spAct k).comp (continuous_id.prodMk continuous_const)

/-- Corner block stabilization homomorphism $\mathrm{Sp}(k) \to \mathrm{Sp}(k + 1)$ sending
$B \mapsto \mathrm{diag}(1, B)$. -/
def quatUnitaryBlockSuccHom (k : ℕ) :
    unitary (Matrix (Fin k) (Fin k) ℍ[ℝ]) →*
      unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) where
  toFun B := Matrix.unitaryProdBlockSucc ℍ[ℝ] k (1, B)
  map_one' := map_one (Matrix.unitaryProdBlockSucc ℍ[ℝ] k)
  map_mul' B₁ B₂ := by rw [← map_mul]; simp

theorem quatUnitaryBlockSuccHom_def (k : ℕ) :
    ⇑(quatUnitaryBlockSuccHom k) = fun B ↦ Matrix.unitaryProdBlockSucc ℍ[ℝ] k (1, B) := (rfl)

@[simp, grind =]
theorem quatUnitaryBlockSuccHom_apply (k : ℕ) (B : unitary (Matrix (Fin k) (Fin k) ℍ[ℝ])) :
    quatUnitaryBlockSuccHom k B = Matrix.unitaryProdBlockSucc ℍ[ℝ] k (1, B) := (rfl)

/-- Continuity of the corner block stabilization homomorphism `Matrix.quatUnitaryBlockSuccHom`. -/
theorem continuous_quatUnitaryBlockSuccHom (k : ℕ) : Continuous (quatUnitaryBlockSuccHom k) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have hval : Continuous fun B : SpGroup k ↦ B.val := continuous_subtypeVal
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simpa [quatUnitaryBlockSuccHom, Matrix.unitaryProdBlockSucc_apply_zero_zero] using
      continuous_const
  · simpa [quatUnitaryBlockSuccHom, Matrix.unitaryProdBlockSucc_apply_zero_succ] using
      continuous_const
  · simpa [quatUnitaryBlockSuccHom, Matrix.unitaryProdBlockSucc_apply_succ_zero] using
      continuous_const
  · exact ((continuous_apply_apply i' j').comp hval).congr fun B ↦
      (Matrix.unitaryProdBlockSucc_apply_succ_succ (1, B) i' j').symm

private theorem spEval_eq_e0_iff (k : ℕ) {G : SpGroup (k + 1)} :
    spEval k G = e0SQuat k ↔ G ∈ (quatUnitaryBlockSuccHom k).range := by
  constructor
  · intro hG
    have hvec : G.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      have h1 := congr_arg (fun y : SQuat (k + 1) ↦ WithLp.ofLp y.val) hG
      change WithLp.ofLp (spAct k G (e0SQuat k)).val = _ at h1; rwa [ofLp_spAct] at h1
    have hcol : ∀ j : Fin k, G.val j.succ 0 = 0 := fun j ↦ by
      have hj := congr_fun hvec j.succ; rw [mulVec_single_one] at hj; simpa using hj
    obtain ⟨⟨c, B⟩, hcB⟩ :=
      (Matrix.mem_range_unitaryProdBlockSucc_iff (α := ℍ[ℝ]) (m := k)).mpr hcol
    have hc1 : c = 1 := Subtype.ext (by
      have h0 := congr_fun hvec 0; rw [mulVec_single_one] at h0
      have h0' : (Matrix.unitaryProdBlockSucc ℍ[ℝ] k (c, B)).val 0 0 = 1 := by
        rw [hcB]; simpa using h0
      rwa [Matrix.unitaryProdBlockSucc_apply_zero_zero] at h0')
    subst hc1; exact ⟨B, hcB⟩
  · rintro ⟨B, rfl⟩
    apply Subtype.ext; apply WithLp.ofLp_injective
    change WithLp.ofLp (spAct k (quatUnitaryBlockSuccHom k B) (e0SQuat k)).val = _
    rw [ofLp_spAct]; change (quatUnitaryBlockSuccHom k B).val *ᵥ Pi.single 0 1 = Pi.single 0 1
    funext i; rw [mulVec_single_one]
    exact Fin.cases (by simp) (fun _ ↦ by simp) i

private theorem spEval_eq_iff (k : ℕ) (A B : SpGroup (k + 1)) :
    spEval k A = spEval k B ↔ A⁻¹ * B ∈ (quatUnitaryBlockSuccHom k).range := by
  rw [← spEval_eq_e0_iff k]
  refine ⟨fun h ↦ by rw [spEval_mul, ← h, ← spEval_mul, inv_mul_cancel, spEval_one], fun h ↦ ?_⟩
  calc spEval k A = spAct k A (spEval k (A⁻¹ * B)) := by rw [h]; rfl
    _ = spEval k B := by rw [← spEval_mul, mul_inv_cancel_left]

private def sec0U (k : ℕ) (y : SQuat (k + 1)) : ℍ[ℝ] :=
  ‖WithLp.ofLp y.val 0‖⁻¹ • star (WithLp.ofLp y.val 0)

private def sec0V (k : ℕ) (y : SQuat (k + 1)) : Fin (k + 1) → ℍ[ℝ] :=
  Pi.single 0 1 + MulOpposite.op (sec0U k y) • WithLp.ofLp y.val

private def sec0Mat (k : ℕ) (y : SQuat (k + 1)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] :=
  (1 - (1 + ‖WithLp.ofLp y.val 0‖)⁻¹ • Matrix.vecMulVec (sec0V k y) (star (sec0V k y))) *
    Matrix.diagonal (Fin.cases (-star (sec0U k y)) fun _ ↦ 1)

private theorem sec0U_norm {k : ℕ} {y : SQuat (k + 1)} (hy : WithLp.ofLp y.val 0 ≠ 0) :
    ‖sec0U k y‖ = 1 := by
  have hr : 0 < ‖WithLp.ofLp y.val 0‖ := norm_pos_iff.mpr hy
  rw [sec0U, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), norm_star,
    inv_mul_cancel₀ hr.ne']

private theorem sec0Z0 {k : ℕ} {y : SQuat (k + 1)} (hy : WithLp.ofLp y.val 0 ≠ 0) :
    WithLp.ofLp y.val 0 * sec0U k y = (‖WithLp.ofLp y.val 0‖ : ℍ[ℝ]) := by
  have hr : 0 < ‖WithLp.ofLp y.val 0‖ := norm_pos_iff.mpr hy
  rw [sec0U, mul_smul_comm, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
    Algebra.smul_def, Quaternion.algebraMap_def, ← quat_coe_mul_local, ← mul_assoc,
    inv_mul_cancel₀ hr.ne', one_mul]

private theorem sec0Mat_mem_spGroup {k : ℕ} {y : SQuat (k + 1)} (hy : WithLp.ofLp y.val 0 ≠ 0) :
    sec0Mat k y ∈ SpGroup (k + 1) := by
  set r : ℝ := ‖WithLp.ofLp y.val 0‖
  have hr : 0 < r := norm_pos_iff.mpr hy
  have hu : ‖sec0U k y‖ = 1 := sec0U_norm hy
  set z : Fin (k + 1) → ℍ[ℝ] := MulOpposite.op (sec0U k y) • WithLp.ofLp y.val
  have hz_sum : ∑ i : Fin (k + 1), Quaternion.normSq (z i) = 1 := by
    have hy1 := mem_sphere_zero_iff_norm.mp y.property; rw [PiLp.norm_eq_of_L2] at hy1
    have hsq := congr_arg (· ^ 2) hy1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    calc ∑ i, Quaternion.normSq (z i) = ∑ i, ‖WithLp.ofLp y.val i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp [z, MulOpposite.smul_eq_mul_unop, Quaternion.normSq_eq_norm_mul_self, sq,
              norm_mul, hu]
      _ = 1 := hsq
  have hz0 : z 0 = (r : ℍ[ℝ]) := sec0Z0 hy
  have hv_dot : star (sec0V k y) ⬝ᵥ sec0V k y = algebraMap ℝ ℍ[ℝ] (2 * (1 + r)) := by
    rw [TauCeti.star_dotProduct_self_quaternion, Quaternion.algebraMap_def, Quaternion.coe_inj]
    have hv0 : Quaternion.normSq (sec0V k y 0) = (1 + r) ^ 2 := by
      have h0 : sec0V k y 0 = ((1 + r : ℝ) : ℍ[ℝ]) := by simp [sec0V, z, hz0]
      rw [h0, Quaternion.normSq_coe, sq]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ Quaternion.normSq (z i))
      (Finset.mem_univ (0 : Fin (k + 1)))
    rw [hz0, Quaternion.normSq_coe, hz_sum] at hsplit
    have htail : ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), Quaternion.normSq (sec0V k y i) =
        ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), Quaternion.normSq (z i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [sec0V, z, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Quaternion.normSq (sec0V k y i))
      (Finset.mem_univ (0 : Fin (k + 1))), hv0, htail]; linarith
  have h1r : 1 + r ≠ 0 := by linarith
  have hc : (1 + r)⁻¹ * (1 + r)⁻¹ * (2 * (1 + r)) = 2 * (1 + r)⁻¹ := by field_simp [h1r]
  have : StarModule ℝ ℍ[ℝ] := ⟨Quaternion.star_smul⟩
  exact Submonoid.mul_mem _
    (Matrix.one_sub_smul_vecMulVec_mem_unitary (R := ℝ) (α := ℍ[ℝ]) hv_dot hc)
    (diagonal_mem_spGroup fun i ↦ Fin.cases (by simp [hu]) (fun _ ↦ by simp) i)

private def spLocalSec0 (k : ℕ) (y : SQuat (k + 1)) : SpGroup (k + 1) := by
  classical
  exact if hy : WithLp.ofLp y.val 0 = 0 then 1 else ⟨sec0Mat k y, sec0Mat_mem_spGroup hy⟩

private theorem continuousOn_spLocalSec0 (k : ℕ) :
    ContinuousOn (spLocalSec0 k) { y : SQuat (k + 1) | WithLp.ofLp y.val 0 ≠ 0 } := by
  let U : Set (SQuat (k + 1)) := { y | WithLp.ofLp y.val 0 ≠ 0 }
  have hy0 : Continuous fun y : SQuat (k + 1) ↦ WithLp.ofLp y.val 0 :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)
  have hu : ContinuousOn (sec0U k) U :=
    (hy0.norm.continuousOn.inv₀ fun y hy ↦ norm_ne_zero_iff.mpr hy).smul
      (continuous_star.comp hy0).continuousOn
  have hv : ContinuousOn (sec0V k) U :=
    continuousOn_const.add (continuousOn_pi.mpr fun i ↦ by
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      exact (((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
        continuous_subtypeVal)).continuousOn).mul hu)
  have hc : ContinuousOn (fun y : SQuat (k + 1) ↦ (1 + ‖WithLp.ofLp y.val 0‖)⁻¹) U :=
    (continuousOn_const.add hy0.norm.continuousOn).inv₀ fun y _ ↦ by
      dsimp only [Pi.add_apply]; linarith [norm_nonneg (WithLp.ofLp y.val 0)]
  have hH : ContinuousOn (fun y : SQuat (k + 1) ↦
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) -
        (1 + ‖WithLp.ofLp y.val 0‖)⁻¹ • Matrix.vecMulVec (sec0V k y) (star (sec0V k y))) U :=
    continuousOn_const.sub (hc.smul (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((continuous_apply i).comp_continuousOn hv).mul
        (continuous_star.comp_continuousOn ((continuous_apply j).comp_continuousOn hv))))
  have hD : ContinuousOn (fun y : SQuat (k + 1) ↦
      Matrix.diagonal (Fin.cases (-star (sec0U k y)) fun _ : Fin k ↦ (1 : ℍ[ℝ]))) U :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      by_cases hij : i = j
      · subst hij; refine Fin.cases ?_ (fun _ ↦ by simpa using continuousOn_const) i
        exact ((continuous_star.comp_continuousOn hu).neg).congr fun y _ ↦ by simp
      · simpa [diagonal_apply_ne _ hij] using continuousOn_const
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  exact continuousOn_iff_continuous_domRestrict.mp ((hH.mul hD).congr fun y hy ↦ by
    change (spLocalSec0 k y).val = sec0Mat k y; dsimp only [spLocalSec0]; rw [dite_eq_right hy])

private theorem spEval_spLocalSec0 (k : ℕ) {y : SQuat (k + 1)} (hy : WithLp.ofLp y.val 0 ≠ 0) :
    spEval k (spLocalSec0 k y) = y := by
  apply Subtype.ext; apply WithLp.ofLp_injective
  change WithLp.ofLp (spAct k (spLocalSec0 k y) (e0SQuat k)).val = _; rw [ofLp_spAct]
  have hsec : (spLocalSec0 k y).val = sec0Mat k y := by
    dsimp only [spLocalSec0]; rw [dite_eq_right hy]
  change (spLocalSec0 k y).val *ᵥ Pi.single 0 1 = WithLp.ofLp y.val
  rw [hsec, sec0Mat, ← mulVec_mulVec]
  have hD : Matrix.diagonal (Fin.cases (-star (sec0U k y)) fun _ : Fin k ↦ (1 : ℍ[ℝ])) *ᵥ
      Pi.single 0 1 = MulOpposite.op (-star (sec0U k y)) • Pi.single 0 1 := funext fun i ↦ by
    rw [mulVec_diagonal]; exact Fin.cases (by simp) (fun _ ↦ by simp) i
  rw [hD, mulVec_op_smul_quat]
  have h1r : 1 + ‖WithLp.ofLp y.val 0‖ ≠ 0 := by linarith [norm_nonneg (WithLp.ofLp y.val 0)]
  have hv0 : star (sec0V k y 0) = ((1 + ‖WithLp.ofLp y.val 0‖ : ℝ) : ℍ[ℝ]) := by
    have h0 : sec0V k y 0 = ((1 + ‖WithLp.ofLp y.val 0‖ : ℝ) : ℍ[ℝ]) := by
      simp [sec0V, sec0Z0 hy]
    rw [h0, Quaternion.star_coe]
  have hH : (1 - (1 + ‖WithLp.ofLp y.val 0‖)⁻¹ • Matrix.vecMulVec (sec0V k y) (star (sec0V k y))) *ᵥ
      Pi.single 0 1 = -(MulOpposite.op (sec0U k y) • WithLp.ofLp y.val) := funext fun i ↦ by
    rw [sub_mulVec, one_mulVec, smul_mulVec, mulVec_single_one]
    dsimp [Matrix.vecMulVec, Function.swap]
    rw [hv0, ← Quaternion.algebraMap_def, ← Algebra.commutes, ← Algebra.smul_def, smul_smul,
      inv_mul_cancel₀ h1r, one_smul]; simp [sec0V]
  rw [hH]
  have hu_star : sec0U k y * star (sec0U k y) = 1 :=
    s3_mul_star_self ⟨sec0U k y, mem_sphere_zero_iff_norm.mpr (sec0U_norm hy)⟩
  funext i; simp [MulOpposite.smul_eq_mul_unop, mul_assoc, hu_star]

private theorem exists_trivialization_spEval (k : ℕ) (b : SQuat (k + 1)) :
    ∃ e : Bundle.Trivialization ((quatUnitaryBlockSuccHom k).range) (spEval k), b ∈ e.baseSet := by
  have : ContinuousInv (SpGroup (k + 1)) := continuousInv_spGroup (k + 1)
  obtain ⟨g, hg⟩ := TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (k + 1))
    (mem_sphere_zero_iff_norm.mp b.property)
  have hgb : spEval k g = b := Subtype.ext hg
  let U0 : Set (SQuat (k + 1)) := { y | WithLp.ofLp y.val 0 ≠ 0 }
  have hU0 : IsOpen U0 := isOpen_ne.preimage
    ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))
  let Ub : Set (SQuat (k + 1)) := (fun y ↦ spAct k g⁻¹ y) ⁻¹' U0
  have hUb : IsOpen Ub :=
    hU0.preimage ((continuous_spAct k).comp (continuous_const.prodMk continuous_id))
  have hb_mem : b ∈ Ub := by
    change WithLp.ofLp (spAct k g⁻¹ b).val 0 ≠ 0
    rw [← hgb, ← spEval_mul, inv_mul_cancel, spEval_one]; simp [e0SQuat]
  let sb : SQuat (k + 1) → SpGroup (k + 1) := fun y ↦ g * spLocalSec0 k (spAct k g⁻¹ y)
  have hsb_cont : ContinuousOn sb Ub :=
    continuousOn_const.mul ((continuousOn_spLocalSec0 k).comp
      ((continuous_spAct k).comp (continuous_const.prodMk continuous_id)).continuousOn
      fun _ hy ↦ hy)
  have hsb_sec : ∀ y ∈ Ub, spEval k (sb y) = y := fun y hy ↦ by
    change spEval k (g * spLocalSec0 k (spAct k g⁻¹ y)) = y
    rw [spEval_mul, spEval_spLocalSec0 k hy]
    apply Subtype.ext; apply WithLp.ofLp_injective
    rw [ofLp_spAct, ofLp_spAct, spGroup_coe_inv, mulVec_mulVec (WithLp.ofLp y.val), g.property.2,
      one_mulVec]
  refine ⟨Subgroup.localSectionTrivializationOfCosetFibers (quatUnitaryBlockSuccHom k).range
    (continuous_spEval k) (spEval_eq_iff k) Ub hUb sb hsb_cont hsb_sec, ?_⟩
  rwa [Subgroup.localSectionTrivializationOfCosetFibers_baseSet]

private def spFiberHomeomorph (k : ℕ) :
    ((_root_.TopCat.ofHom ⟨spEval k, continuous_spEval k⟩).fiber (e0SQuat k)) ≃ₜ SpGroup k where
  toFun A :=
    ⟨A.val.val.submatrix Fin.succ Fin.succ, by
      obtain ⟨B, hB⟩ := (spEval_eq_e0_iff k).mp A.property
      have hsub : A.val.val.submatrix Fin.succ Fin.succ = B.val := Matrix.ext fun i j ↦ by
        rw [submatrix_apply, ← hB]; exact Matrix.unitaryProdBlockSucc_apply_succ_succ (1, B) i j
      rw [hsub]; exact B.property⟩
  invFun B := ⟨quatUnitaryBlockSuccHom k B, (spEval_eq_e0_iff k).mpr ⟨B, rfl⟩⟩
  left_inv A := by
    obtain ⟨B, hB⟩ := (spEval_eq_e0_iff k).mp A.property
    apply Subtype.ext; rw [← hB]
    exact congr_arg (quatUnitaryBlockSuccHom k) (Subtype.ext (Matrix.ext fun a b ↦ by
      change A.val.val a.succ b.succ = B.val a b
      rw [← hB]; exact Matrix.unitaryProdBlockSucc_apply_succ_succ (1, B) a b))
  right_inv B := Subtype.ext (Matrix.ext fun i j ↦
    Matrix.unitaryProdBlockSucc_apply_succ_succ (1, B) i j)
  continuous_toFun := Continuous.subtype_mk
    (Continuous.matrix_submatrix (continuous_subtypeVal.comp continuous_subtypeVal) _ _) _
  continuous_invFun := Continuous.subtype_mk (continuous_quatUnitaryBlockSuccHom k) _

/-- For every $k \ge 1$, the corner block stabilization homomorphism
$\mathrm{Sp}(k) \to \mathrm{Sp}(k + 1)$ induces an injective homomorphism on $\pi_3$. -/
theorem injective_homotopyGroupMap_quatUnitaryBlockSuccHom (k : ℕ) [NeZero k] :
    Function.Injective
      (HomotopyGroup.map (N := Fin 3)
        ⟨quatUnitaryBlockSuccHom k, continuous_quatUnitaryBlockSuccHom k⟩
        (map_one (quatUnitaryBlockSuccHom k))) := by
  let p : _root_.TopCat.of (SpGroup (k + 1)) ⟶ _root_.TopCat.of (SQuat (k + 1)) :=
    _root_.TopCat.ofHom ⟨spEval k, continuous_spEval k⟩
  have hp : _root_.TauCeti.TopCat.serreFibrations p :=
    _root_.TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
      (exists_trivialization_spEval k)
  let e : p.fiber (e0SQuat k) := ⟨1, spEval_one k⟩
  let φ := spFiberHomeomorph k
  have hφ : φ e = 1 := Subtype.ext (Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [φ, spFiberHomeomorph, e, Matrix.one_apply_eq]
    · simp [φ, spFiberHomeomorph, e, Matrix.one_apply_ne hij,
        Matrix.one_apply_ne (Fin.succ_inj.ne.mpr hij)])
  have hfin : Module.finrank ℝ (PiLp 2 fun _ : Fin (k + 1) ↦ ℍ[ℝ]) = (4 * k + 3) + 1 := by
    rw [TauCeti.finrank_piLp_quaternion, Fintype.card_fin]; omega
  have hcard : Nat.card (Option (Fin 3)) < 4 * k + 3 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k); omega
  have : Subsingleton (HomotopyGroup (Option (Fin 3)) (SQuat (k + 1)) (e0SQuat k)) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt hfin hcard (e0SQuat k)
  let incl : C(SpGroup k, _root_.TopCat.of (SpGroup (k + 1))) :=
    ⟨quatUnitaryBlockSuccHom k, continuous_quatUnitaryBlockSuccHom k⟩
  let fHom := HomotopyGroup.mapHom (N := Fin 3) incl (map_one (quatUnitaryBlockSuccHom k))
  refine (injective_iff_map_eq_one fHom).mpr fun c hc ↦ ?_
  have hmem : c ∈ Set.range
      (_root_.TauCeti.TopCat.fibrationBoundaryOfHomeomorph (Fin 3) hp φ hφ) := by
    rw [_root_.TauCeti.TopCat.mem_range_fibrationBoundaryOfHomeomorph_iff hp hφ (i := incl)
      (fun _ ↦ rfl) (map_one (quatUnitaryBlockSuccHom k))]
    simpa [fHom, HomotopyGroup.mapHom_apply, HomotopyGroup.mk_const_eq_one] using hc
  obtain ⟨γ, rfl⟩ := hmem
  have hγ : γ = (⟦GenLoop.const⟧ : HomotopyGroup (Option (Fin 3)) (SQuat (k + 1)) (e0SQuat k)) :=
    Subsingleton.elim _ _
  rw [hγ, _root_.TauCeti.TopCat.fibrationBoundaryOfHomeomorph_const]
  exact HomotopyGroup.mk_const_eq_one

end

end Matrix
