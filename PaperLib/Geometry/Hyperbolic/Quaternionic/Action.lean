module

public import PaperLib.Geometry.Hyperbolic.Quaternionic.Space
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Symplectic Isometry Group $\mathrm{Sp}(n, 1)$, Generators, and Stabilizers

This module constructs the quaternionic symplectic group $\mathrm{Sp}(n, 1)$ preserving the
signature-$(n, 1)$ Siegel Hermitian form `QuaternionicHyperbolic.hermForm` on $\mathbb{H}^{n+1}$,
its projective quotient $\mathrm{PSp}(n, 1) = \mathrm{Sp}(n, 1) / \{\pm I_{n+1}\}$, its continuous
isometric actions on $\mathbf{H}_{\mathbb{H}}^n$, $\partial\mathbf{H}_{\mathbb{H}}^n$, and
$\overline{\mathbf{H}_{\mathbb{H}}^n}$, and explicit block generators and boundary stabilizers for
$n \ge 1$.

## Main declarations

- `QuaternionicHyperbolic.Sp`, `QuaternionicHyperbolic.Sp.inv_val_mul_val`,
  `QuaternionicHyperbolic.Sp.val_mul_inv_val`,
  `QuaternionicHyperbolic.Sp.mul_siegelJ_mul_conjTranspose`,
  `QuaternionicHyperbolic.Sp.conjTranspose`, `QuaternionicHyperbolic.Sp.instGroup`,
  `QuaternionicHyperbolic.Sp.instIsTopologicalGroup`, `QuaternionicHyperbolic.Sp.toGL`,
  `QuaternionicHyperbolic.Sp.toGL_injective`, and the nine `Sp.inv_val_*` block inverse formulas.
- `QuaternionicHyperbolic.hermForm_mulVec`, `QuaternionicHyperbolic.hermQuad_mulVec`,
  `QuaternionicHyperbolic.mulVec_ne_zero`, `QuaternionicHyperbolic.isNegative_mulVec_iff`,
  `QuaternionicHyperbolic.isNull_mulVec_iff`, `QuaternionicHyperbolic.isNonPos_mulVec_iff`.
- `QuaternionicHyperbolic.Sp.instMulActionClosedSpace`,
  `QuaternionicHyperbolic.Sp.instMulActionSpace`,
  `QuaternionicHyperbolic.Sp.instMulActionBoundary`,
  `QuaternionicHyperbolic.Sp.instContinuousSMulClosedSpace`,
  `QuaternionicHyperbolic.Sp.instContinuousSMulSpace`,
  `QuaternionicHyperbolic.Sp.instContinuousSMulBoundary`, `QuaternionicHyperbolic.IsLift.smul`,
  `QuaternionicHyperbolic.bergmanDist_smul`, `QuaternionicHyperbolic.bergmanInfDist_smul`.
- `QuaternionicHyperbolic.centerSignSubgroup`, `QuaternionicHyperbolic.PSp`,
  `QuaternionicHyperbolic.PSp.instMulActionClosedSpace`,
  `QuaternionicHyperbolic.PSp.instMulActionSpace`,
  `QuaternionicHyperbolic.PSp.instMulActionBoundary`,
  `QuaternionicHyperbolic.PSp.instContinuousSMulClosedSpace`,
  `QuaternionicHyperbolic.PSp.instContinuousSMulSpace`,
  `QuaternionicHyperbolic.PSp.instContinuousSMulBoundary`,
  `QuaternionicHyperbolic.exists_psp_smul_eq_iff_closedSpace`,
  `QuaternionicHyperbolic.exists_psp_smul_eq_iff_space`,
  `QuaternionicHyperbolic.exists_psp_smul_eq_iff_boundary`.
- `QuaternionicHyperbolic.siegelJSp`, `QuaternionicHyperbolic.diagSp`,
  `QuaternionicHyperbolic.dilationSp`, `QuaternionicHyperbolic.bergmanDist_verticalGeodesic`,
  `QuaternionicHyperbolic.rotationSp`, `QuaternionicHyperbolic.heisenbergSp`,
  `QuaternionicHyperbolic.mem_stabilizer_origin_infty_iff`,
  `QuaternionicHyperbolic.mem_stabilizer_origin_infty_base_iff`.

## References

* Wensheng Cao, *Congruence classes of points in quaternionic hyperbolic spaces*,
  arXiv:1505.01240 (2015) (source licensed under CC BY 4.0).
-/

public section

open Metric Matrix Set Topology
open scoped Quaternion RightActions

namespace QuaternionicHyperbolic

private lemma fzl {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega

private lemma flz {n : ℕ} (hn : 1 ≤ n) : Fin.last n ≠ (0 : Fin (n + 1)) := (fzl hn).symm

private lemma q_sm (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_ms (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_cs {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) := map_sum (algebraMap ℝ ℍ[ℝ]) f s

private lemma q_rs {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (R := ℝ) (-1) 0 (-1)) f s

private lemma siegelJ_sq (n : ℕ) : siegelJ n * siegelJ n = 1 := by
  by_cases hn : 1 ≤ n
  · exact siegelJ_mul_siegelJ hn
  · obtain rfl : n = 0 := by omega
    refine Matrix.ext fun i j ↦ ?_
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Matrix.mul_apply, Fin.sum_univ_one]
    simp [siegelJ_apply]

private lemma mul_eq_one_comm {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (h : B * A = 1) : A * B = 1 := by
  let f : (Fin m → ℍ[ℝ]) →ₗ[ℝ] (Fin m → ℍ[ℝ]) :=
    ⟨⟨(A *ᵥ ·), Matrix.mulVec_add A⟩, Matrix.mulVec_smul A⟩
  let g : (Fin m → ℍ[ℝ]) →ₗ[ℝ] (Fin m → ℍ[ℝ]) :=
    ⟨⟨(B *ᵥ ·), Matrix.mulVec_add B⟩, Matrix.mulVec_smul B⟩
  have hgf : ∀ v, g (f v) = v := fun v ↦ by
    change B *ᵥ (A *ᵥ v) = v; rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have hfg : ∀ v, f (g v) = v := fun v ↦ by
    obtain ⟨u, rfl⟩ := LinearMap.surjective_of_injective (Function.LeftInverse.injective hgf) v
    rw [hgf]
  refine Matrix.ext fun i j ↦ ?_
  have hc := hfg (Pi.single j (1 : ℍ[ℝ]))
  change A *ᵥ (B *ᵥ Pi.single j (1 : ℍ[ℝ])) = Pi.single j (1 : ℍ[ℝ]) at hc
  rw [Matrix.mulVec_mulVec] at hc
  have hci := congrFun hc i
  rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one] at hci
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hci

private lemma cases_zlm {n : ℕ} {P : Fin (n + 1) → Prop}
    (h0 : P 0) (hl : P (Fin.last n)) (hm : ∀ k : Fin (n - 1), P (midIdx k))
    (i : Fin (n + 1)) : P i := by
  by_cases hi0 : i = 0
  · subst hi0; exact h0
  · by_cases hil : i = Fin.last n
    · subst hil; exact hl
    · have hp : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
      have ht : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hil (Fin.ext h)
      have hx : midIdx ⟨i.val - 1, by omega⟩ = i := Fin.ext (by simp [val_midIdx]; omega)
      rw [← hx]; exact hm ⟨i.val - 1, by omega⟩

private lemma mat_ext {n : ℕ} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]}
    (h00 : M 0 0 = N 0 0) (h0l : M 0 (Fin.last n) = N 0 (Fin.last n))
    (h0m : ∀ k, M 0 (midIdx k) = N 0 (midIdx k)) (hl0 : M (Fin.last n) 0 = N (Fin.last n) 0)
    (hll : M (Fin.last n) (Fin.last n) = N (Fin.last n) (Fin.last n))
    (hlm : ∀ k, M (Fin.last n) (midIdx k) = N (Fin.last n) (midIdx k))
    (hm0 : ∀ k, M (midIdx k) 0 = N (midIdx k) 0)
    (hml : ∀ k, M (midIdx k) (Fin.last n) = N (midIdx k) (Fin.last n))
    (hmm : ∀ j k, M (midIdx j) (midIdx k) = N (midIdx j) (midIdx k)) : M = N :=
  Matrix.ext fun i j ↦
    cases_zlm (P := fun r ↦ M r j = N r j)
      (cases_zlm (P := fun c ↦ M 0 c = N 0 c) h00 h0l h0m j)
      (cases_zlm (P := fun c ↦ M (Fin.last n) c = N (Fin.last n) c) hl0 hll hlm j)
      (fun a ↦ cases_zlm (P := fun c ↦ M (midIdx a) c = N (midIdx a) c)
        (hm0 a) (hml a) (hmm a) j) i

private lemma sum_zlm {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin (n + 1) → α) :
    ∑ i : Fin (n + 1), f i = f 0 + (∑ k : Fin (n - 1), f (midIdx k)) + f (Fin.last n) := by
  have h0 : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  have hl : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨flz hn, Finset.mem_univ _⟩
  have hm : ∑ i ∈ midFinset n, f i = ∑ k : Fin (n - 1), f (midIdx k) := by
    symm; refine Finset.sum_nbij midIdx
      (fun k _ ↦ mem_midFinset_iff.mpr ⟨midIdx_ne_zero k, midIdx_ne_last k⟩)
      (fun _ _ _ _ h ↦ midIdx_injective n h) ?_ (fun _ _ ↦ rfl)
    intro i hi; rcases mem_midFinset_iff.mp (Finset.mem_coe.mp hi) with ⟨hi0, hil⟩
    have hp : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
    have ht : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hil (Fin.ext h)
    exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      Fin.ext (by simp [val_midIdx]; omega)⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hl, ← midFinset_def, hm]; abel

private lemma jmul0 {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (j : Fin (n + 1)) :
    (siegelJ n * M) 0 j = M (Fin.last n) j := siegelJ_mulVec_zero (fun i ↦ M i j)

private lemma jmull {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (j : Fin (n + 1)) :
    (siegelJ n * M) (Fin.last n) j = M 0 j := siegelJ_mulVec_last (fun i ↦ M i j)

private lemma jmulm {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (k : Fin (n - 1))
    (j : Fin (n + 1)) : (siegelJ n * M) (midIdx k) j = M (midIdx k) j :=
  siegelJ_mulVec_midIdx (fun i ↦ M i j) k

private lemma mulj0 {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (i : Fin (n + 1)) :
    (M * siegelJ n) i 0 = M i (Fin.last n) := by
  have h := congrArg star (jmul0 Mᴴ i)
  rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, siegelJ_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h
  simpa [Matrix.conjTranspose_apply] using h

private lemma muljl {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (i : Fin (n + 1)) :
    (M * siegelJ n) i (Fin.last n) = M i 0 := by
  have h := congrArg star (jmull Mᴴ i)
  rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, siegelJ_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h
  simpa [Matrix.conjTranspose_apply] using h

private lemma muljm {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (i : Fin (n + 1))
    (k : Fin (n - 1)) : (M * siegelJ n) i (midIdx k) = M i (midIdx k) := by
  have h := congrArg star (jmulm Mᴴ k i)
  rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, siegelJ_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h
  simpa [Matrix.conjTranspose_apply] using h

private def mkB {n : ℕ} (a b c d : ℍ[ℝ]) (r β δ α : Fin (n - 1) → ℍ[ℝ])
    (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a
    else if i = 0 ∧ j = Fin.last n then b
    else if i = Fin.last n ∧ j = 0 then c
    else if i = Fin.last n ∧ j = Fin.last n then d
    else if hj : i = 0 ∧ 0 < j.val ∧ j.val < n then r ⟨j.val - 1, by omega⟩
    else if hi : 0 < i.val ∧ i.val < n ∧ j = Fin.last n then β ⟨i.val - 1, by omega⟩
    else if hj : i = Fin.last n ∧ 0 < j.val ∧ j.val < n then δ ⟨j.val - 1, by omega⟩
    else if hi : 0 < i.val ∧ i.val < n ∧ j = 0 then α ⟨i.val - 1, by omega⟩
    else if hi : 0 < i.val ∧ i.val < n then
      if hj : 0 < j.val ∧ j.val < n then A ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 0
    else 0

private lemma mkB00 {n : ℕ} (a b c d r β δ α A) :
    mkB (n := n) a b c d r β δ α A 0 0 = a := by simp [mkB]

private lemma mkB0l {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) :
    mkB (n := n) a b c d r β δ α A 0 (Fin.last n) = b := by simp [mkB, flz hn]

private lemma mkBl0 {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) :
    mkB (n := n) a b c d r β δ α A (Fin.last n) 0 = c := by simp [mkB, flz hn]

private lemma mkBll {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) :
    mkB (n := n) a b c d r β δ α A (Fin.last n) (Fin.last n) = d := by simp [mkB, flz hn]

private lemma mkB0m {n : ℕ} (a b c d r β δ α A) (k : Fin (n - 1)) :
    mkB (n := n) a b c d r β δ α A 0 (midIdx k) = r k := by
  have hk : k.val + 1 < n := by omega
  simp [mkB, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]

private lemma mkBml {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) (k : Fin (n - 1)) :
    mkB (n := n) a b c d r β δ α A (midIdx k) (Fin.last n) = β k := by
  have hk : k.val + 1 < n := by omega
  simp [mkB, midIdx_ne_zero, midIdx_ne_last, flz hn, val_midIdx, hk]

private lemma mkBlm {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) (k : Fin (n - 1)) :
    mkB (n := n) a b c d r β δ α A (Fin.last n) (midIdx k) = δ k := by
  have hk : k.val + 1 < n := by omega
  simp [mkB, flz hn, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]

private lemma mkBm0 {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) (k : Fin (n - 1)) :
    mkB (n := n) a b c d r β δ α A (midIdx k) 0 = α k := by
  have hk : k.val + 1 < n := by omega
  simp [mkB, midIdx_ne_zero, midIdx_ne_last, fzl hn, val_midIdx, hk]

private lemma mkBmm {n : ℕ} (a b c d r β δ α A) (j k : Fin (n - 1)) :
    mkB (n := n) a b c d r β δ α A (midIdx j) (midIdx k) = A j k := by
  have hj : j.val + 1 < n := by omega
  have hk : k.val + 1 < n := by omega
  have hj0 : 0 < midIdx j := by change (0 : Fin (n + 1)).val < (midIdx j).val; simp [val_midIdx]
  have hk0 : 0 < midIdx k := by change (0 : Fin (n + 1)).val < (midIdx k).val; simp [val_midIdx]
  simp [mkB, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hj, hk, hj0, hk0]

private lemma mkB_mv0 {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) (z : Fin (n + 1) → ℍ[ℝ]) :
    (mkB (n := n) a b c d r β δ α A *ᵥ z) 0 =
      a * z 0 + (∑ k : Fin (n - 1), r k * z (midIdx k)) + b * z (Fin.last n) := by
  rw [mulVec, dotProduct, sum_zlm hn]; simp [mkB00, mkB0m, mkB0l hn]

private lemma mkB_mvl {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) (z : Fin (n + 1) → ℍ[ℝ]) :
    (mkB (n := n) a b c d r β δ α A *ᵥ z) (Fin.last n) =
      c * z 0 + (∑ k : Fin (n - 1), δ k * z (midIdx k)) + d * z (Fin.last n) := by
  rw [mulVec, dotProduct, sum_zlm hn]; simp [mkBl0 hn, mkBlm hn, mkBll hn]

private lemma mkB_mvm {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) (z : Fin (n + 1) → ℍ[ℝ])
    (j : Fin (n - 1)) : (mkB (n := n) a b c d r β δ α A *ᵥ z) (midIdx j) =
      α j * z 0 + (A *ᵥ fun k ↦ z (midIdx k)) j + β j * z (Fin.last n) := by
  rw [mulVec, dotProduct, sum_zlm hn]; simp [mkBm0 hn, mkBmm, mkBml hn, mulVec, dotProduct]

private lemma mkB_ct {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) :
    (mkB (n := n) a b c d r β δ α A)ᴴ =
      mkB (star a) (star c) (star b) (star d) (star α) (star δ) (star β) (star r) Aᴴ :=
  mat_ext (by simp [Matrix.conjTranspose_apply, mkB00])
    (by simp [Matrix.conjTranspose_apply, mkB0l hn, mkBl0 hn])
    (fun k ↦ by simp [Matrix.conjTranspose_apply, mkB0m, mkBm0 hn])
    (by simp [Matrix.conjTranspose_apply, mkB0l hn, mkBl0 hn])
    (by simp [Matrix.conjTranspose_apply, mkBll hn])
    (fun k ↦ by simp [Matrix.conjTranspose_apply, mkBlm hn, mkBml hn])
    (fun k ↦ by simp [Matrix.conjTranspose_apply, mkBm0 hn, mkB0m])
    (fun k ↦ by simp [Matrix.conjTranspose_apply, mkBml hn, mkBlm hn])
    (fun j k ↦ by simp [Matrix.conjTranspose_apply, mkBmm])

private lemma jmul_mkB {n : ℕ} (hn : 1 ≤ n) (a b c d r β δ α A) :
    siegelJ n * mkB (n := n) a b c d r β δ α A = mkB c d a b δ β r α A :=
  mat_ext (by simp [jmul0, mkB00, mkBl0 hn]) (by simp [jmul0, mkB0l hn, mkBll hn])
    (fun k ↦ by simp [jmul0, mkB0m, mkBlm hn]) (by simp [jmull, mkBl0 hn, mkB00])
    (by simp [jmull, mkBll hn, mkB0l hn]) (fun k ↦ by simp [jmull, mkBlm hn, mkB0m])
    (fun k ↦ by simp [jmulm, mkBm0 hn]) (fun k ↦ by simp [jmulm, mkBml hn])
    (fun j k ↦ by simp [jmulm, mkBmm])

private lemma mkB_mul {n : ℕ} (hn : 1 ≤ n) (a₁ b₁ c₁ d₁ r₁ β₁ δ₁ α₁ A₁ a₂ b₂ c₂ d₂ r₂ β₂ δ₂ α₂ A₂) :
    mkB (n := n) a₁ b₁ c₁ d₁ r₁ β₁ δ₁ α₁ A₁ * mkB a₂ b₂ c₂ d₂ r₂ β₂ δ₂ α₂ A₂ =
      mkB (a₁ * a₂ + r₁ ⬝ᵥ α₂ + b₁ * c₂) (a₁ * b₂ + r₁ ⬝ᵥ β₂ + b₁ * d₂)
        (c₁ * a₂ + δ₁ ⬝ᵥ α₂ + d₁ * c₂) (c₁ * b₂ + δ₁ ⬝ᵥ β₂ + d₁ * d₂)
        (fun k ↦ a₁ * r₂ k + (r₁ ᵥ* A₂) k + b₁ * δ₂ k)
        (fun j ↦ α₁ j * b₂ + (A₁ *ᵥ β₂) j + β₁ j * d₂)
        (fun k ↦ c₁ * r₂ k + (δ₁ ᵥ* A₂) k + d₁ * δ₂ k)
        (fun j ↦ α₁ j * a₂ + (A₁ *ᵥ α₂) j + β₁ j * c₂)
        (Matrix.of fun j k ↦ α₁ j * r₂ k + (A₁ * A₂) j k + β₁ j * δ₂ k) := by
  refine mat_ext ?_ ?_ (fun k ↦ ?_) ?_ ?_ (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) (fun j k ↦ ?_) <;>
    rw [Matrix.mul_apply, sum_zlm hn] <;>
    simp [mkB00, mkB0l hn, mkBl0 hn, mkBll hn, mkB0m, mkBml hn, mkBlm hn, mkBm0 hn, mkBmm,
      dotProduct, mulVec, vecMul, Matrix.mul_apply]

private lemma siegelJ_mkB {n : ℕ} (hn : 1 ≤ n) : siegelJ n = mkB 0 1 1 0 0 0 0 0 1 :=
  mat_ext (by simp [siegelJ_apply, mkB00, fzl hn]) (by simp [siegelJ_apply, mkB0l hn])
    (fun k ↦ by simp [siegelJ_apply, mkB0m, midIdx_ne_zero, midIdx_ne_last])
    (by simp [siegelJ_apply, mkBl0 hn, flz hn]) (by simp [siegelJ_apply, mkBll hn, flz hn])
    (fun k ↦ by simp [siegelJ_apply, mkBlm hn, flz hn, midIdx_ne_zero])
    (fun k ↦ by simp [siegelJ_apply, mkBm0 hn, midIdx_ne_zero, midIdx_ne_last])
    (fun k ↦ by simp [siegelJ_apply, mkBml hn, midIdx_ne_zero, midIdx_ne_last])
    (fun j k ↦ by simp [siegelJ_apply, mkBmm, midIdx_ne_zero, midIdx_ne_last, Matrix.one_apply,
      (midIdx_injective n).eq_iff])

private lemma one_mkB {n : ℕ} (hn : 1 ≤ n) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) = mkB 1 0 0 1 0 0 0 0 1 :=
  mat_ext (by simp [mkB00]) (by simp [mkB0l hn, fzl hn])
    (fun k ↦ by simp [mkB0m, (midIdx_ne_zero k).symm]) (by simp [mkBl0 hn, flz hn])
    (by simp [mkBll hn]) (fun k ↦ by simp [mkBlm hn, (midIdx_ne_last k).symm])
    (fun k ↦ by simp [mkBm0 hn, midIdx_ne_zero k]) (fun k ↦ by simp [mkBml hn, midIdx_ne_last k])
    (fun j k ↦ by simp [mkBmm, Matrix.one_apply, (midIdx_injective n).eq_iff])

private lemma mkB_congr {n : ℕ} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℍ[ℝ]}
    {r₁ r₂ β₁ β₂ δ₁ δ₂ α₁ α₂ : Fin (n - 1) → ℍ[ℝ]}
    {A₁ A₂ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ]}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) (hr : ∀ k, r₁ k = r₂ k)
    (hβ : ∀ k, β₁ k = β₂ k) (hδ : ∀ k, δ₁ k = δ₂ k) (hα : ∀ k, α₁ k = α₂ k)
    (hA : ∀ j k, A₁ j k = A₂ j k) :
    mkB a₁ b₁ c₁ d₁ r₁ β₁ δ₁ α₁ A₁ = mkB a₂ b₂ c₂ d₂ r₂ β₂ δ₂ α₂ A₂ := by
  subst ha hb hc hd; rw [funext hr, funext hβ, funext hδ, funext hα, Matrix.ext hA]

section SpGroup

/-- The quaternionic symplectic group $\mathrm{Sp}(n, 1) = \{g \in M_{n+1}(\mathbb{H}) \mid
g^* J g = J\}$ preserving the Siegel Hermitian form `siegelJ n`. -/
@[ext]
structure Sp (n : ℕ) where
  /-- Underlying $(n + 1) \times (n + 1)$ quaternionic matrix. -/
  val : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]
  /-- Preservation of the Siegel Gram matrix: $g^* J g = J$. -/
  conjTranspose_mul_siegelJ_mul : valᴴ * siegelJ n * val = siegelJ n

namespace Sp

/-- Left inverse identity $(J g^* J) g = I_{n+1}$ for $g \in \mathrm{Sp}(n, 1)$. -/
theorem inv_val_mul_val {n : ℕ} (g : Sp n) :
    (siegelJ n * g.valᴴ * siegelJ n) * g.val = 1 := by
  calc (siegelJ n * g.valᴴ * siegelJ n) * g.val
    _ = siegelJ n * (g.valᴴ * siegelJ n * g.val) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [g.conjTranspose_mul_siegelJ_mul, siegelJ_sq]

/-- Right inverse identity $g (J g^* J) = I_{n+1}$ for $g \in \mathrm{Sp}(n, 1)$. -/
theorem val_mul_inv_val {n : ℕ} (g : Sp n) : g.val * (siegelJ n * g.valᴴ * siegelJ n) = 1 :=
  mul_eq_one_comm (inv_val_mul_val g)

/-- Right Siegel form identity $g J g^* = J$ for every $g \in \mathrm{Sp}(n, 1)$. -/
theorem mul_siegelJ_mul_conjTranspose {n : ℕ} (g : Sp n) :
    g.val * siegelJ n * g.valᴴ = siegelJ n := by
  calc g.val * siegelJ n * g.valᴴ
    _ = (g.val * (siegelJ n * g.valᴴ * siegelJ n)) * siegelJ n := by
        simp only [Matrix.mul_assoc, siegelJ_sq, Matrix.mul_one]
    _ = siegelJ n := by rw [val_mul_inv_val g, Matrix.one_mul]

/-- The conjugate transpose $g^*$ of $g \in \mathrm{Sp}(n, 1)$ again belongs to
$\mathrm{Sp}(n, 1)$. -/
def conjTranspose {n : ℕ} (g : Sp n) : Sp n :=
  ⟨g.valᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact g.mul_siegelJ_mul_conjTranspose⟩

@[simp] theorem val_conjTranspose {n : ℕ} (g : Sp n) : g.conjTranspose.val = g.valᴴ := (rfl)

/-- Group structure on `Sp n` with matrix multiplication and inverse $g^{-1} = J g^* J$. -/
instance instGroup (n : ℕ) : Group (Sp n) where
  one := ⟨1, by simp⟩
  mul g h := ⟨g.val * h.val, by
    calc (g.val * h.val)ᴴ * siegelJ n * (g.val * h.val)
      _ = h.valᴴ * (g.valᴴ * siegelJ n * g.val) * h.val := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = siegelJ n := by rw [g.conjTranspose_mul_siegelJ_mul, h.conjTranspose_mul_siegelJ_mul]⟩
  inv g := ⟨siegelJ n * g.valᴴ * siegelJ n, by
    calc (siegelJ n * g.valᴴ * siegelJ n)ᴴ * siegelJ n * (siegelJ n * g.valᴴ * siegelJ n)
      _ = siegelJ n * (g.val * (siegelJ n * siegelJ n) * (siegelJ n * g.valᴴ)) * siegelJ n := by
          simp only [Matrix.conjTranspose_mul, siegelJ_conjTranspose,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = siegelJ n * (g.val * siegelJ n * g.valᴴ) * siegelJ n := by
          rw [siegelJ_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = siegelJ n := by rw [g.mul_siegelJ_mul_conjTranspose, siegelJ_sq, Matrix.one_mul]⟩
  mul_assoc a b c := Sp.ext (Matrix.mul_assoc a.val b.val c.val)
  one_mul a := Sp.ext (Matrix.one_mul a.val)
  mul_one a := Sp.ext (Matrix.mul_one a.val)
  inv_mul_cancel a := Sp.ext (inv_val_mul_val a)

@[simp] theorem val_one (n : ℕ) : (1 : Sp n).val = 1 := (rfl)

@[simp] theorem val_mul {n : ℕ} (g h : Sp n) : (g * h).val = g.val * h.val := (rfl)

@[simp] theorem val_inv {n : ℕ} (g : Sp n) : (g⁻¹).val = siegelJ n * g.valᴴ * siegelJ n := (rfl)

/-- Negation $g \mapsto -g$ on `Sp n`. -/
instance instNeg (n : ℕ) : Neg (Sp n) where
  neg g := ⟨-g.val, by simp [g.conjTranspose_mul_siegelJ_mul]⟩

@[simp] theorem val_neg {n : ℕ} (g : Sp n) : (-g).val = -g.val := (rfl)

/-- Distributivity of negation over multiplication in `Sp n`. -/
instance instHasDistribNeg (n : ℕ) : HasDistribNeg (Sp n) where
  neg_neg g := Sp.ext (neg_neg g.val)
  neg_mul g h := Sp.ext (Matrix.neg_mul g.val h.val)
  mul_neg g h := Sp.ext (Matrix.mul_neg g.val h.val)

/-- Canonical group embedding $\mathrm{Sp}(n, 1) \hookrightarrow \mathrm{GL}_{n+1}(\mathbb{H})$. -/
def toGL (n : ℕ) : Sp n →* (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ])ˣ where
  toFun g := ⟨g.val, (g⁻¹).val, val_mul_inv_val g, inv_val_mul_val g⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

@[simp] theorem val_toGL {n : ℕ} (g : Sp n) : ((toGL n g : _) : Matrix _ _ _) = g.val := (rfl)

/-- The embedding `Sp.toGL` into $\mathrm{GL}_{n+1}(\mathbb{H})$ is injective. -/
theorem toGL_injective (n : ℕ) : Function.Injective (toGL n) :=
  fun _ _ h ↦ Sp.ext (congrArg Units.val h)

/-- Subspace topology on `Sp n` induced by `Sp.val`. -/
noncomputable instance instTopologicalSpace (n : ℕ) : TopologicalSpace (Sp n) :=
  TopologicalSpace.induced Sp.val inferInstance

/-- `Sp n` is Hausdorff as a subspace of $M_{n+1}(\mathbb{H})$. -/
instance instT2Space (n : ℕ) : T2Space (Sp n) :=
  (IsEmbedding.mk (f := Sp.val) ⟨rfl⟩ fun _ _ h ↦ Sp.ext h).t2Space

@[fun_prop] theorem continuous_val (n : ℕ) : Continuous (@Sp.val n) := continuous_induced_dom

/-- `Sp n` is a topological group under matrix multiplication and $g^{-1} = J g^* J$. -/
instance instIsTopologicalGroup (n : ℕ) : IsTopologicalGroup (Sp n) where
  continuous_mul := continuous_induced_rng.mpr <|
    ((continuous_val n).comp continuous_fst).matrix_mul ((continuous_val n).comp continuous_snd)
  continuous_inv := continuous_induced_rng.mpr <|
    (continuous_const.matrix_mul (continuous_val n).matrix_conjTranspose).matrix_mul
      continuous_const

/-- Explicit $(0, 0)$ entry of $g^{-1} = J g^* J$. -/
@[simp] theorem inv_val_zero_zero {n : ℕ} (g : Sp n) :
    (g⁻¹).val 0 0 = star (g.val (Fin.last n) (Fin.last n)) := by
  rw [val_inv, mulj0, jmul0, Matrix.conjTranspose_apply]

/-- Explicit $(0, \mathrm{last}\; n)$ entry of $g^{-1} = J g^* J$. -/
@[simp] theorem inv_val_zero_last {n : ℕ} (g : Sp n) :
    (g⁻¹).val 0 (Fin.last n) = star (g.val 0 (Fin.last n)) := by
  rw [val_inv, muljl, jmul0, Matrix.conjTranspose_apply]

/-- Explicit $(\mathrm{last}\; n, 0)$ entry of $g^{-1} = J g^* J$. -/
@[simp] theorem inv_val_last_zero {n : ℕ} (g : Sp n) :
    (g⁻¹).val (Fin.last n) 0 = star (g.val (Fin.last n) 0) := by
  rw [val_inv, mulj0, jmull, Matrix.conjTranspose_apply]

/-- Explicit $(\mathrm{last}\; n, \mathrm{last}\; n)$ entry of $g^{-1} = J g^* J$. -/
@[simp] theorem inv_val_last_last {n : ℕ} (g : Sp n) :
    (g⁻¹).val (Fin.last n) (Fin.last n) = star (g.val 0 0) := by
  rw [val_inv, muljl, jmull, Matrix.conjTranspose_apply]

/-- Explicit $(0, \mathrm{midIdx}\; k)$ entry of $g^{-1} = J g^* J$. -/
@[simp] theorem inv_val_zero_midIdx {n : ℕ} (g : Sp n) (k : Fin (n - 1)) :
    (g⁻¹).val 0 (midIdx k) = star (g.val (midIdx k) (Fin.last n)) := by
  rw [val_inv, muljm, jmul0, Matrix.conjTranspose_apply]

/-- Explicit $(\mathrm{midIdx}\; k, 0)$ entry of $g^{-1} = J g^* J$. -/
@[simp] theorem inv_val_midIdx_zero {n : ℕ} (g : Sp n) (k : Fin (n - 1)) :
    (g⁻¹).val (midIdx k) 0 = star (g.val (Fin.last n) (midIdx k)) := by
  rw [val_inv, mulj0, jmulm, Matrix.conjTranspose_apply]

/-- Explicit $(\mathrm{midIdx}\; k, \mathrm{last}\; n)$ entry of $g^{-1} = J g^* J$. -/
@[simp] theorem inv_val_midIdx_last {n : ℕ} (g : Sp n) (k : Fin (n - 1)) :
    (g⁻¹).val (midIdx k) (Fin.last n) = star (g.val 0 (midIdx k)) := by
  rw [val_inv, muljl, jmulm, Matrix.conjTranspose_apply]

/-- Explicit $(\mathrm{last}\; n, \mathrm{midIdx}\; k)$ entry of $g^{-1} = J g^* J$. -/
@[simp] theorem inv_val_last_midIdx {n : ℕ} (g : Sp n) (k : Fin (n - 1)) :
    (g⁻¹).val (Fin.last n) (midIdx k) = star (g.val (midIdx k) 0) := by
  rw [val_inv, muljm, jmull, Matrix.conjTranspose_apply]

/-- Explicit $(\mathrm{midIdx}\; j, \mathrm{midIdx}\; k)$ entry of $g^{-1} = J g^* J$. -/
@[simp] theorem inv_val_midIdx_midIdx {n : ℕ} (g : Sp n) (j k : Fin (n - 1)) :
    (g⁻¹).val (midIdx j) (midIdx k) = star (g.val (midIdx k) (midIdx j)) := by
  rw [val_inv, muljm, jmulm, Matrix.conjTranspose_apply]

end Sp

/-- Every $g \in \mathrm{Sp}(n, 1)$ preserves the Siegel Hermitian form `hermForm`. -/
@[simp] theorem hermForm_mulVec {n : ℕ} (g : Sp n) (z w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm (g.val *ᵥ z) (g.val *ᵥ w) = hermForm z w := by
  calc hermForm (g.val *ᵥ z) (g.val *ᵥ w)
    _ = star w ᵥ* (g.valᴴ * siegelJ n * g.val) ⬝ᵥ z := by
        rw [hermForm_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = hermForm z w := by
        rw [g.conjTranspose_mul_siegelJ_mul, ← Matrix.dotProduct_mulVec, hermForm_def]

/-- Every $g \in \mathrm{Sp}(n, 1)$ preserves the Siegel quadratic form `hermQuad`. -/
@[simp] theorem hermQuad_mulVec {n : ℕ} (g : Sp n) (z : Fin (n + 1) → ℍ[ℝ]) :
    hermQuad (g.val *ᵥ z) = hermQuad z := by rw [hermQuad_def, hermQuad_def, hermForm_mulVec]

/-- Left multiplication by $g \in \mathrm{Sp}(n, 1)$ is injective on $\mathbb{H}^{n+1}$. -/
theorem mulVec_injective {n : ℕ} (g : Sp n) : Function.Injective (g.val *ᵥ ·) := fun _ _ h ↦ by
  have h' := congrArg ((g⁻¹).val *ᵥ ·) h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Sp.val_inv, Sp.inv_val_mul_val,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'

/-- Every $g \in \mathrm{Sp}(n, 1)$ maps nonzero vectors to nonzero vectors. -/
theorem mulVec_ne_zero {n : ℕ} (g : Sp n) {z : Fin (n + 1) → ℍ[ℝ]} (hz : z ≠ 0) :
    g.val *ᵥ z ≠ 0 := fun h ↦ hz (mulVec_injective g (h.trans (Matrix.mulVec_zero g.val).symm))

theorem isNegative_mulVec_iff {n : ℕ} (g : Sp n) {z : Fin (n + 1) → ℍ[ℝ]} :
    IsNegative (g.val *ᵥ z) ↔ IsNegative z := by
  rw [isNegative_iff, isNegative_iff, hermQuad_mulVec]

theorem isNull_mulVec_iff {n : ℕ} (g : Sp n) {z : Fin (n + 1) → ℍ[ℝ]} :
    IsNull (g.val *ᵥ z) ↔ IsNull z := by
  rw [isNull_iff, isNull_iff, hermQuad_mulVec]
  exact and_congr_left fun _ ↦ ⟨fun h hz ↦ h (by rw [hz, Matrix.mulVec_zero]), mulVec_ne_zero g⟩

theorem isNonPos_mulVec_iff {n : ℕ} (g : Sp n) {z : Fin (n + 1) → ℍ[ℝ]} :
    IsNonPos (g.val *ᵥ z) ↔ IsNonPos z := by
  rw [isNonPos_iff, isNonPos_iff, hermQuad_mulVec]
  exact and_congr_left fun _ ↦ ⟨fun h hz ↦ h (by rw [hz, Matrix.mulVec_zero]), mulVec_ne_zero g⟩

/-- Every $g \in \mathrm{Sp}(n, 1)$ preserves the negative cone $V_-$. -/
theorem IsNegative.mulVec {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNegative z) (g : Sp n) :
    IsNegative (g.val *ᵥ z) := (isNegative_mulVec_iff g).mpr hz

/-- Every $g \in \mathrm{Sp}(n, 1)$ preserves the null cone $V_0$. -/
theorem IsNull.mulVec {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNull z) (g : Sp n) :
    IsNull (g.val *ᵥ z) := (isNull_mulVec_iff g).mpr hz

/-- Every $g \in \mathrm{Sp}(n, 1)$ preserves the nonpositive cone $V_- \cup V_0$. -/
theorem IsNonPos.mulVec {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNonPos z) (g : Sp n) :
    IsNonPos (g.val *ᵥ z) := (isNonPos_mulVec_iff g).mpr hz

end SpGroup

section ProjectiveAction

/-- Projective scalar multiplication of `Sp n` on `TauCeti.QuaternionicProjectiveSpace n`. -/
noncomputable instance Sp.instSMulProjectiveSpace (n : ℕ) :
    SMul (Sp n) (TauCeti.QuaternionicProjectiveSpace n) where
  smul g := TauCeti.QuaternionicProjectiveSpace.lift n
    (fun x ↦ project (g.val *ᵥ WithLp.ofLp x.val) (mulVec_ne_zero g fun h ↦ by
      have hx : x.val = 0 := PiLp.ext fun i ↦ congrFun h i
      have hnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      rw [hx, norm_zero] at hnorm; exact zero_ne_one hnorm))
    fun q x ↦ by
      have hq : (q : ℍ[ℝ]) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp q.property]; exact one_ne_zero)
      have hv : WithLp.ofLp (x <• q).val = vecScale (WithLp.ofLp x.val) q.val := funext fun i ↦ by
        simp [TauCeti.Sphere.coe_op_sphere_smul, PiLp.smul_apply, vecScale_apply]
      exact ((project_eq_iff _ _).mpr ⟨q.val, hq, by rw [hv, mulVec_vecScale]⟩).symm

/-- Projective action of `Sp n` on a projected vector: $g \cdot \mathbb{P}(z) = \mathbb{P}(g z)$. -/
@[simp] theorem sp_smul_project {n : ℕ} (g : Sp n) {z : Fin (n + 1) → ℍ[ℝ]} (hz : z ≠ 0) :
    g • project z hz = project (g.val *ᵥ z) (mulVec_ne_zero g hz) := by
  have hnorm : ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦
      hz (funext fun i ↦ congrArg (fun v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ] ↦ v i) h)
  let r : ℍ[ℝ] := ((‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖⁻¹ : ℝ) : ℍ[ℝ])
  have hr : r ≠ 0 := fun h ↦ by
    have hre := congrArg QuaternionAlgebra.re h
    rw [Quaternion.re_coe, Quaternion.re_zero] at hre
    exact inv_ne_zero hnorm hre
  let x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ]) 1 :=
    ⟨NormedSpace.normalize (WithLp.toLp 2 z),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize fun h ↦
        hz (funext fun i ↦ congrArg (fun v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ] ↦ v i) h))⟩
  have hx : WithLp.ofLp x.val = vecScale z r := funext fun i ↦ by
    simp only [x, r, NormedSpace.normalize, PiLp.smul_apply, vecScale_apply,
      ← Quaternion.coe_mul_eq_smul, Quaternion.coe_commutes]
  rw [project_def]
  have hl : g • TauCeti.QuaternionicProjectiveSpace.mk n x =
      project (g.val *ᵥ WithLp.ofLp x.val) (mulVec_ne_zero g fun h ↦ by
        have h0 : x.val = 0 := PiLp.ext fun i ↦ congrFun h i
        have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
        rw [h0, norm_zero] at hn; exact zero_ne_one hn) :=
    TauCeti.QuaternionicProjectiveSpace.lift_mk n _ _ x
  rw [hl]
  exact ((project_eq_iff (mulVec_ne_zero g hz) _).mpr ⟨r, hr, by rw [hx, mulVec_vecScale]⟩).symm

/-- Group action of `Sp n` on `TauCeti.QuaternionicProjectiveSpace n`. -/
noncomputable instance Sp.instMulActionProjectiveSpace (n : ℕ) :
    MulAction (Sp n) (TauCeti.QuaternionicProjectiveSpace n) where
  one_smul p := by obtain ⟨z, hz, rfl⟩ := project_surjective n p; rw [sp_smul_project]; simp
  mul_smul g h p := by
    obtain ⟨z, hz, rfl⟩ := project_surjective n p; simp [sp_smul_project, Matrix.mulVec_mulVec]

/-- The projective action of `Sp n` on $\mathbb{H}\mathrm{P}^n$ is jointly continuous. -/
instance Sp.instContinuousSMulProjectiveSpace (n : ℕ) :
    ContinuousSMul (Sp n) (TauCeti.QuaternionicProjectiveSpace n) where
  continuous_smul := by
    have hq := ((IsOpenQuotientMap.id (X := Sp n)).prodMap
      (TauCeti.QuaternionicProjectiveSpace.isOpenQuotientMap_mk n)).isQuotientMap
    rw [hq.continuous_iff]
    have hne : ∀ p : Sp n × sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ]) 1,
        p.1.val *ᵥ WithLp.ofLp p.2.val ≠ 0 := fun p ↦ mulVec_ne_zero p.1 fun h ↦ by
      have h0 : p.2.val = 0 := PiLp.ext fun i ↦ congrFun h i
      have hn : ‖p.2.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hmv : Continuous fun p : Sp n × sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ]) 1 ↦
        (⟨p.1.val *ᵥ WithLp.ofLp p.2.val, hne p⟩ : {z : Fin (n + 1) → ℍ[ℝ] // z ≠ 0}) :=
      (((Sp.continuous_val n).comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtypeVal.comp continuous_snd))).subtype_mk
        hne
    exact ((continuous_project n).comp hmv).congr fun p ↦ by
      symm; exact TauCeti.QuaternionicProjectiveSpace.lift_mk n _ _ p.2

/-- `Sp n` preserves `interiorSet n`. -/
theorem smul_mem_interiorSet {n : ℕ} (g : Sp n) {p : TauCeti.QuaternionicProjectiveSpace n}
    (hp : p ∈ interiorSet n) : g • p ∈ interiorSet n := by
  rw [interiorSet_def] at hp; obtain ⟨z, hz, rfl, hneg⟩ := hp; rw [sp_smul_project]
  exact (project_mem_interiorSet_iff _).mpr (hneg.mulVec g)

/-- `Sp n` preserves `boundarySet n`. -/
theorem smul_mem_boundarySet {n : ℕ} (g : Sp n) {p : TauCeti.QuaternionicProjectiveSpace n}
    (hp : p ∈ boundarySet n) : g • p ∈ boundarySet n := by
  rw [boundarySet_def] at hp; obtain ⟨z, hz, rfl, hnull⟩ := hp; rw [sp_smul_project]
  exact (project_mem_boundarySet_iff _).mpr (hnull.mulVec g)

/-- `Sp n` preserves `closureSet n`. -/
theorem smul_mem_closureSet {n : ℕ} (g : Sp n) {p : TauCeti.QuaternionicProjectiveSpace n}
    (hp : p ∈ closureSet n) : g • p ∈ closureSet n := by
  rw [closureSet_def] at hp; obtain ⟨z, hz, rfl, hnp⟩ := hp; rw [sp_smul_project]
  exact (project_mem_closureSet_iff _).mpr (hnp.mulVec g)

/-- Group action of `Sp n` on `ClosedSpace n`. -/
noncomputable instance Sp.instMulActionClosedSpace (n : ℕ) : MulAction (Sp n) (ClosedSpace n) where
  smul g p := ⟨g • p.val, smul_mem_closureSet g p.mem⟩
  one_smul p := ClosedSpace.ext (one_smul (Sp n) p.val)
  mul_smul g h p := ClosedSpace.ext (mul_smul g h p.val)

/-- Group action of `Sp n` on `Space n`. -/
noncomputable instance Sp.instMulActionSpace (n : ℕ) : MulAction (Sp n) (Space n) where
  smul g p := ⟨g • p.val, smul_mem_interiorSet g p.mem⟩
  one_smul p := Space.ext (one_smul (Sp n) p.val)
  mul_smul g h p := Space.ext (mul_smul g h p.val)

/-- Group action of `Sp n` on `Boundary n`. -/
noncomputable instance Sp.instMulActionBoundary (n : ℕ) : MulAction (Sp n) (Boundary n) where
  smul g p := ⟨g • p.val, smul_mem_boundarySet g p.mem⟩
  one_smul p := Boundary.ext (one_smul (Sp n) p.val)
  mul_smul g h p := Boundary.ext (mul_smul g h p.val)

@[simp] theorem val_smul_closedSpace {n : ℕ} (g : Sp n) (p : ClosedSpace n) :
    (g • p).val = g • p.val := (rfl)

@[simp] theorem val_smul_space {n : ℕ} (g : Sp n) (p : Space n) : (g • p).val = g • p.val := (rfl)

@[simp] theorem val_smul_boundary {n : ℕ} (g : Sp n) (p : Boundary n) :
    (g • p).val = g • p.val := (rfl)

@[simp] theorem smul_mkClosedSpace {n : ℕ} (g : Sp n) (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNonPos z) :
    g • mkClosedSpace z hz = mkClosedSpace (g.val *ᵥ z) (hz.mulVec g) :=
  ClosedSpace.ext (by simp [sp_smul_project])

@[simp] theorem smul_mkSpace {n : ℕ} (g : Sp n) (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNegative z) :
    g • mkSpace z hz = mkSpace (g.val *ᵥ z) (hz.mulVec g) :=
  Space.ext (by simp [sp_smul_project])

@[simp] theorem smul_mkBoundary {n : ℕ} (g : Sp n) (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNull z) :
    g • mkBoundary z hz = mkBoundary (g.val *ᵥ z) (hz.mulVec g) :=
  Boundary.ext (by simp [sp_smul_project])

@[simp] theorem coeInterior_smul {n : ℕ} (g : Sp n) (p : Space n) :
    coeInterior (g • p) = g • coeInterior p := ClosedSpace.ext (by simp)

@[simp] theorem coeBoundary_smul {n : ℕ} (g : Sp n) (p : Boundary n) :
    coeBoundary (g • p) = g • coeBoundary p := ClosedSpace.ext (by simp)

/-- If $z$ lifts $p \in \overline{\mathbf{H}_{\mathbb{H}}^n}$, then $g z$ lifts $g \cdot p$. -/
theorem IsLift.smul {n : ℕ} {p : ClosedSpace n} {z : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsLift p z) (g : Sp n) : IsLift (g • p) (g.val *ᵥ z) :=
  isLift_iff.mpr ⟨mulVec_ne_zero g hz.ne_zero, by
    rw [← sp_smul_project g hz.ne_zero, hz.project_eq]; rfl⟩

/-- The action of `Sp n` on `ClosedSpace n` is jointly continuous. -/
instance Sp.instContinuousSMulClosedSpace (n : ℕ) : ContinuousSMul (Sp n) (ClosedSpace n) where
  continuous_smul :=
    continuous_induced_rng.mpr (continuous_fst.smul (continuous_induced_dom.comp continuous_snd))

/-- The action of `Sp n` on `Space n` is jointly continuous. -/
instance Sp.instContinuousSMulSpace (n : ℕ) : ContinuousSMul (Sp n) (Space n) where
  continuous_smul :=
    continuous_induced_rng.mpr (continuous_fst.smul (continuous_induced_dom.comp continuous_snd))

/-- The action of `Sp n` on `Boundary n` is jointly continuous. -/
instance Sp.instContinuousSMulBoundary (n : ℕ) : ContinuousSMul (Sp n) (Boundary n) where
  continuous_smul :=
    continuous_induced_rng.mpr (continuous_fst.smul (continuous_induced_dom.comp continuous_snd))

/-- Every $g \in \mathrm{Sp}(n, 1)$ is an isometry of `bergmanDist`. -/
@[simp] theorem bergmanDist_smul {n : ℕ} (hn : 1 ≤ n) (g : Sp n) (p q : Space n) :
    bergmanDist hn (g • p) (g • q) = bergmanDist hn p q := by
  have hp := isLift_stdLift hn (coeInterior p); have hq := isLift_stdLift hn (coeInterior q)
  have hc : Real.cosh (bergmanDist hn (g • p) (g • q) / 2) =
      Real.cosh (bergmanDist hn p q / 2) := by
    rw [cosh_half_bergmanDist hn (coeInterior_smul g p ▸ hp.smul g)
      (coeInterior_smul g q ▸ hq.smul g), cosh_half_bergmanDist hn hp hq,
      hermForm_mulVec, hermQuad_mulVec, hermQuad_mulVec]
  linarith [Real.cosh_injOn (div_nonneg (bergmanDist_nonneg hn (g • p) (g • q)) zero_le_two)
    (div_nonneg (bergmanDist_nonneg hn p q) zero_le_two) hc]

/-- Every $g \in \mathrm{Sp}(n, 1)$ preserves Bergman infimum distance to subsets. -/
@[simp] theorem bergmanInfDist_smul {n : ℕ} (hn : 1 ≤ n) (g : Sp n) (S : Set (Space n))
    (z : Space n) : bergmanInfDist hn ((g • ·) '' S) (g • z) = bergmanInfDist hn S z := by
  rw [bergmanInfDist_def, bergmanInfDist_def, Set.image_image]
  congr 1; ext r; simp [bergmanDist_smul]

/-- The central sign subgroup $\{\pm I_{n+1}\} \le \mathrm{Sp}(n, 1)$. -/
def centerSignSubgroup (n : ℕ) : Subgroup (Sp n) where
  carrier := {g | g = 1 ∨ g = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro a (rfl | rfl)
    exacts [Or.inl inv_one, Or.inr (inv_eq_of_mul_eq_one_left (by simp))]

@[simp] theorem mem_centerSignSubgroup_iff {n : ℕ} {g : Sp n} :
    g ∈ centerSignSubgroup n ↔ g = 1 ∨ g = -1 := Iff.rfl

/-- The subgroup $\{\pm I_{n+1}\}$ lies in the center of $\mathrm{Sp}(n, 1)$. -/
theorem centerSignSubgroup_le_center (n : ℕ) : centerSignSubgroup n ≤ Subgroup.center (Sp n) := by
  rintro g (rfl | rfl)
  · exact one_mem _
  · rw [Subgroup.mem_center_iff]; intro h; simp

/-- The central sign subgroup $\{\pm I_{n+1}\}$ is normal in $\mathrm{Sp}(n, 1)$. -/
instance centerSignSubgroup.instNormal (n : ℕ) : (centerSignSubgroup n).Normal where
  conj_mem g hg h := by
    have hc : h * g = g * h := Subgroup.mem_center_iff.mp (centerSignSubgroup_le_center n hg) h
    have he : h * g * h⁻¹ = g := by rw [hc, mul_inv_cancel_right]
    rwa [he]

@[simp] theorem neg_one_smul_projectiveSpace {n : ℕ}
    (p : TauCeti.QuaternionicProjectiveSpace n) : (-1 : Sp n) • p = p := by
  obtain ⟨z, hz, rfl⟩ := project_surjective n p; rw [sp_smul_project]
  exact ((project_eq_iff hz (mulVec_ne_zero (-1 : Sp n) hz)).mpr
    ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [Matrix.neg_mulVec, vecScale_neg_right]⟩).symm

@[simp] theorem neg_one_smul_closedSpace {n : ℕ} (p : ClosedSpace n) : (-1 : Sp n) • p = p :=
  ClosedSpace.ext (neg_one_smul_projectiveSpace p.val)

@[simp] theorem neg_one_smul_space {n : ℕ} (p : Space n) : (-1 : Sp n) • p = p :=
  Space.ext (neg_one_smul_projectiveSpace p.val)

@[simp] theorem neg_one_smul_boundary {n : ℕ} (p : Boundary n) : (-1 : Sp n) • p = p :=
  Boundary.ext (neg_one_smul_projectiveSpace p.val)

/-- The projective symplectic group $\mathrm{PSp}(n, 1) = \mathrm{Sp}(n, 1) / \{\pm I_{n+1}\}$. -/
abbrev PSp (n : ℕ) : Type := Sp n ⧸ centerSignSubgroup n

/-- `PSp n` is Hausdorff because $\{\pm I_{n+1}\}$ is closed in `Sp n`. -/
instance PSp.instT2Space (n : ℕ) : T2Space (PSp n) := by
  have : IsClosed (centerSignSubgroup n : Set (Sp n)) := by
    rw [show (centerSignSubgroup n : Set (Sp n)) = {1} ∪ {-1} by ext g; simp [or_comm]]
    exact isClosed_singleton.union isClosed_singleton
  infer_instance

/-- Group action of `PSp n` on `TauCeti.QuaternionicProjectiveSpace n`. -/
noncomputable instance PSp.instMulActionProjectiveSpace (n : ℕ) :
    MulAction (PSp n) (TauCeti.QuaternionicProjectiveSpace n) where
  smul q x := Quotient.liftOn' q (fun g ↦ g • x) fun g h hr ↦ by
    have he := QuotientGroup.eq.mp (Quotient.sound' hr : (QuotientGroup.mk g : PSp n) = _)
    rcases mem_centerSignSubgroup_iff.mp he with h1 | h2
    · rw [show g = h by rw [← mul_one g, ← h1, mul_inv_cancel_left]]
    · rw [show h = g * (-1 : Sp n) by rw [← mul_inv_cancel_left g h, h2], mul_smul,
        neg_one_smul_projectiveSpace]
  one_smul x := one_smul (Sp n) x
  mul_smul q₁ q₂ x := by
    induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ => exact mul_smul g₁ g₂ x

/-- Group action of `PSp n` on `ClosedSpace n`. -/
noncomputable instance PSp.instMulActionClosedSpace (n : ℕ) :
    MulAction (PSp n) (ClosedSpace n) where
  smul q p := ⟨q • p.val, by
    induction q using QuotientGroup.induction_on with | H g => exact smul_mem_closureSet g p.mem⟩
  one_smul p := ClosedSpace.ext (one_smul (PSp n) p.val)
  mul_smul q₁ q₂ p := ClosedSpace.ext (mul_smul q₁ q₂ p.val)

/-- Group action of `PSp n` on `Space n`. -/
noncomputable instance PSp.instMulActionSpace (n : ℕ) : MulAction (PSp n) (Space n) where
  smul q p := ⟨q • p.val, by
    induction q using QuotientGroup.induction_on with | H g => exact smul_mem_interiorSet g p.mem⟩
  one_smul p := Space.ext (one_smul (PSp n) p.val)
  mul_smul q₁ q₂ p := Space.ext (mul_smul q₁ q₂ p.val)

/-- Group action of `PSp n` on `Boundary n`. -/
noncomputable instance PSp.instMulActionBoundary (n : ℕ) : MulAction (PSp n) (Boundary n) where
  smul q p := ⟨q • p.val, by
    induction q using QuotientGroup.induction_on with | H g => exact smul_mem_boundarySet g p.mem⟩
  one_smul p := Boundary.ext (one_smul (PSp n) p.val)
  mul_smul q₁ q₂ p := Boundary.ext (mul_smul q₁ q₂ p.val)

@[simp] theorem quotient_mk_smul_closedSpace {n : ℕ} (g : Sp n) (p : ClosedSpace n) :
    (QuotientGroup.mk g : PSp n) • p = g • p := ClosedSpace.ext rfl

@[simp] theorem quotient_mk_smul_space {n : ℕ} (g : Sp n) (p : Space n) :
    (QuotientGroup.mk g : PSp n) • p = g • p := Space.ext rfl

@[simp] theorem quotient_mk_smul_boundary {n : ℕ} (g : Sp n) (p : Boundary n) :
    (QuotientGroup.mk g : PSp n) • p = g • p := Boundary.ext rfl

@[simp] theorem coeInterior_smul_psp {n : ℕ} (g : PSp n) (p : Space n) :
    coeInterior (g • p) = g • coeInterior p := by
  induction g using QuotientGroup.induction_on with | H h => exact coeInterior_smul h p

@[simp] theorem coeBoundary_smul_psp {n : ℕ} (g : PSp n) (p : Boundary n) :
    coeBoundary (g • p) = g • coeBoundary p := by
  induction g using QuotientGroup.induction_on with | H h => exact coeBoundary_smul h p

/-- Every $g \in \mathrm{PSp}(n, 1)$ is an isometry of `bergmanDist`. -/
@[simp] theorem bergmanDist_smul_psp {n : ℕ} (hn : 1 ≤ n) (g : PSp n) (p q : Space n) :
    bergmanDist hn (g • p) (g • q) = bergmanDist hn p q := by
  induction g using QuotientGroup.induction_on with | H h => exact bergmanDist_smul hn h p q

private lemma pspContSMul {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Sp n) X] [ContinuousSMul (Sp n) X] [SMul (PSp n) X]
    (hmk : ∀ (g : Sp n) (x : X), (QuotientGroup.mk g : PSp n) • x = g • x) :
    ContinuousSMul (PSp n) X where
  continuous_smul := by
    have hq := (QuotientGroup.isOpenQuotientMap_mk (N := centerSignSubgroup n)).prodMap
      (IsOpenQuotientMap.id (X := X))
    rw [← hq.continuous_comp_iff]; exact continuous_smul.congr fun p ↦ (hmk p.1 p.2).symm

/-- The action of `PSp n` on `ClosedSpace n` is jointly continuous. -/
instance PSp.instContinuousSMulClosedSpace (n : ℕ) : ContinuousSMul (PSp n) (ClosedSpace n) :=
  pspContSMul quotient_mk_smul_closedSpace

/-- The action of `PSp n` on `Space n` is jointly continuous. -/
instance PSp.instContinuousSMulSpace (n : ℕ) : ContinuousSMul (PSp n) (Space n) :=
  pspContSMul quotient_mk_smul_space

/-- The action of `PSp n` on `Boundary n` is jointly continuous. -/
instance PSp.instContinuousSMulBoundary (n : ℕ) : ContinuousSMul (PSp n) (Boundary n) :=
  pspContSMul quotient_mk_smul_boundary

/-- Two points of `ClosedSpace n` lie in the same `PSp n`-orbit iff they lie in the same
`Sp n`-orbit. -/
theorem exists_psp_smul_eq_iff_closedSpace {n : ℕ} (p q : ClosedSpace n) :
    (∃ g : PSp n, g • p = q) ↔ (∃ g : Sp n, g • p = q) :=
  ⟨fun ⟨g, hg⟩ ↦ by induction g using QuotientGroup.induction_on with | H h => exact ⟨h, hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨QuotientGroup.mk g, hg⟩⟩

/-- Two points of `Space n` lie in the same `PSp n`-orbit iff they lie in the same
`Sp n`-orbit. -/
theorem exists_psp_smul_eq_iff_space {n : ℕ} (p q : Space n) :
    (∃ g : PSp n, g • p = q) ↔ (∃ g : Sp n, g • p = q) :=
  ⟨fun ⟨g, hg⟩ ↦ by induction g using QuotientGroup.induction_on with | H h => exact ⟨h, hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨QuotientGroup.mk g, hg⟩⟩

/-- Two points of `Boundary n` lie in the same `PSp n`-orbit iff they lie in the same
`Sp n`-orbit. -/
theorem exists_psp_smul_eq_iff_boundary {n : ℕ} (p q : Boundary n) :
    (∃ g : PSp n, g • p = q) ↔ (∃ g : Sp n, g • p = q) :=
  ⟨fun ⟨g, hg⟩ ↦ by induction g using QuotientGroup.induction_on with | H h => exact ⟨h, hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨QuotientGroup.mk g, hg⟩⟩

end ProjectiveAction

section GeneratorsAndStabilizers

private lemma isLift_o {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeBoundary (originPoint hn)) (originLift n) :=
  stdLift_origin hn ▸ isLift_stdLift hn (coeBoundary (originPoint hn))

private lemma isLift_inf {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeBoundary (inftyPoint hn)) (inftyLift n) :=
  stdLift_infty hn ▸ isLift_stdLift hn (coeBoundary (inftyPoint hn))

private lemma isLift_b {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeInterior (basePoint hn)) (baseLift n) :=
  stdLift_base hn ▸ isLift_stdLift hn (coeInterior (basePoint hn))

private lemma vg_zero {n : ℕ} (hn : 1 ≤ n) : verticalGeodesic hn 0 = basePoint hn :=
  (bergmanDist_eq_zero_iff hn).mp (by simpa using bergmanDist_geodesic_points hn 0)

/-- The inversion element $J \in \mathrm{Sp}(n, 1)$. -/
def siegelJSp (n : ℕ) : Sp n :=
  ⟨siegelJ n, by rw [siegelJ_conjTranspose, siegelJ_sq, Matrix.one_mul]⟩

@[simp] theorem val_siegelJSp (n : ℕ) : (siegelJSp n).val = siegelJ n := (rfl)

@[simp] theorem siegelJSp_mul_self (n : ℕ) : siegelJSp n * siegelJSp n = 1 :=
  Sp.ext (siegelJ_sq n)

@[simp] theorem siegelJSp_inv (n : ℕ) : (siegelJSp n)⁻¹ = siegelJSp n :=
  inv_eq_of_mul_eq_one_left (siegelJSp_mul_self n)

/-- The inversion $J$ maps the boundary origin $o$ to $\infty$. -/
@[simp] theorem siegelJSp_smul_origin {n : ℕ} (hn : 1 ≤ n) :
    siegelJSp n • originPoint hn = inftyPoint hn := by
  apply coeBoundary_injective n
  have hv : siegelJ n *ᵥ originLift n = vecScale (inftyLift n) (-1) :=
    funext (cases_zlm (by simp) (by simp [fzl hn, flz hn])
      (fun k ↦ by simp [midIdx_ne_last k, midIdx_ne_zero k]))
  have hl := (isLift_o hn).smul (siegelJSp n)
  rw [← coeBoundary_smul, val_siegelJSp, hv] at hl
  exact hl.eq_point ((isLift_inf hn).vecScale (neg_ne_zero.mpr one_ne_zero))

/-- The inversion $J$ maps $\infty$ to the boundary origin $o$. -/
@[simp] theorem siegelJSp_smul_infty {n : ℕ} (hn : 1 ≤ n) :
    siegelJSp n • inftyPoint hn = originPoint hn := by
  rw [← siegelJSp_smul_origin hn, ← mul_smul, siegelJSp_mul_self, one_smul]

/-- The inversion $J$ fixes the canonical basepoint $p_0 \in \mathbf{H}_{\mathbb{H}}^n$. -/
@[simp] theorem siegelJSp_smul_base {n : ℕ} (hn : 1 ≤ n) :
    siegelJSp n • basePoint hn = basePoint hn := by
  apply coeInterior_injective n
  have hv : siegelJ n *ᵥ baseLift n = vecScale (baseLift n) (-1) :=
    funext (cases_zlm (by simp [baseLift_def, fzl hn, flz hn])
      (by simp [baseLift_def, fzl hn, flz hn])
      (fun k ↦ by simp [baseLift_def, midIdx_ne_zero k, midIdx_ne_last k]))
  have hl := (isLift_b hn).smul (siegelJSp n)
  rw [← coeInterior_smul, val_siegelJSp, hv] at hl
  exact hl.eq_point ((isLift_b hn).vecScale (neg_ne_zero.mpr one_ne_zero))

/-- Block-diagonal element $\mathrm{diag}(\mu, A, \bar{\mu}^{-1}) \in \mathrm{Sp}(n, 1)$ for
$\mu \in \mathbb{H}^\times$ and $A \in \mathrm{Sp}(n - 1)$ ($n \ge 1$). -/
noncomputable def diagSp {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) : Sp n where
  val := mkB μ 0 0 (star μ)⁻¹ 0 0 0 0 A.val
  conjTranspose_mul_siegelJ_mul := by
    have hA : A.valᴴ * A.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using A.property.1
    rw [Matrix.mul_assoc, mkB_ct hn, jmul_mkB hn, mkB_mul hn, siegelJ_mkB hn]
    exact mkB_congr (by simp) (by simp [mul_inv_cancel₀ (star_ne_zero.mpr hμ)])
      (by simp [star_inv₀, inv_mul_cancel₀ hμ]) (by simp) (fun _ ↦ by simp)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun j k ↦ by simp [hA])

@[simp] theorem diagSp_mulVec_zero {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) (z : Fin (n + 1) → ℍ[ℝ]) :
    ((diagSp hn μ hμ A).val *ᵥ z) 0 = μ * z 0 := by rw [diagSp, mkB_mv0 hn]; simp

@[simp] theorem diagSp_mulVec_last {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) (z : Fin (n + 1) → ℍ[ℝ]) :
    ((diagSp hn μ hμ A).val *ᵥ z) (Fin.last n) = (star μ)⁻¹ * z (Fin.last n) := by
  rw [diagSp, mkB_mvl hn]; simp

@[simp] theorem diagSp_mulVec_midIdx {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) (z : Fin (n + 1) → ℍ[ℝ])
    (j : Fin (n - 1)) :
    ((diagSp hn μ hμ A).val *ᵥ z) (midIdx j) = (A.val *ᵥ fun k ↦ z (midIdx k)) j := by
  rw [diagSp, mkB_mvm hn]; simp

@[simp] theorem diagSp_one {n : ℕ} (hn : 1 ≤ n) : diagSp hn 1 one_ne_zero 1 = 1 :=
  Sp.ext <| by rw [Sp.val_one, one_mkB hn]; simp [diagSp]

/-- Multiplication law for block-diagonal elements `diagSp`. -/
theorem diagSp_mul {n : ℕ} (hn : 1 ≤ n) {μ₁ μ₂ : ℍ[ℝ]} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (A₁ A₂ : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) :
    diagSp hn μ₁ hμ₁ A₁ * diagSp hn μ₂ hμ₂ A₂ =
      diagSp hn (μ₁ * μ₂) (mul_ne_zero hμ₁ hμ₂) (A₁ * A₂) :=
  Sp.ext <| by
    rw [Sp.val_mul, diagSp, diagSp, diagSp, mkB_mul hn]
    exact mkB_congr (by simp) (by simp) (by simp) (by simp [star_mul, _root_.mul_inv_rev])
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Inverse of a block-diagonal element `diagSp`. -/
theorem diagSp_inv {n : ℕ} (hn : 1 ≤ n) {μ : ℍ[ℝ]} (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) :
    (diagSp hn μ hμ A)⁻¹ = diagSp hn μ⁻¹ (inv_ne_zero hμ) A⁻¹ := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [diagSp_mul hn (inv_ne_zero hμ) hμ A⁻¹ A]
  refine Sp.ext ?_; rw [Sp.val_one, one_mkB hn]; simp [diagSp, hμ]

/-- Every block-diagonal element fixes the boundary origin $o$. -/
@[simp] theorem diagSp_smul_origin {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) :
    diagSp hn μ hμ A • originPoint hn = originPoint hn := by
  apply coeBoundary_injective n
  have hv : (diagSp hn μ hμ A).val *ᵥ originLift n = vecScale (originLift n) (star μ)⁻¹ :=
    funext (cases_zlm (by simp [fzl hn]) (by simp) (fun k ↦ by
      rw [diagSp_mulVec_midIdx, vecScale_apply, originLift_of_ne_last (midIdx_ne_last k), zero_mul]
      simp [midIdx_ne_last, mulVec, dotProduct]))
  have hl := (isLift_o hn).smul (diagSp hn μ hμ A)
  rw [← coeBoundary_smul, hv] at hl
  exact hl.eq_point ((isLift_o hn).vecScale (inv_ne_zero (star_ne_zero.mpr hμ)))

/-- Every block-diagonal element fixes $\infty$. -/
@[simp] theorem diagSp_smul_infty {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) :
    diagSp hn μ hμ A • inftyPoint hn = inftyPoint hn := by
  apply coeBoundary_injective n
  have hv : (diagSp hn μ hμ A).val *ᵥ inftyLift n = vecScale (inftyLift n) μ :=
    funext (cases_zlm (by simp) (by simp [flz hn]) (fun k ↦ by
      rw [diagSp_mulVec_midIdx, vecScale_apply, inftyLift_of_ne_zero (midIdx_ne_zero k), zero_mul]
      simp [midIdx_ne_zero, mulVec, dotProduct]))
  have hl := (isLift_inf hn).smul (diagSp hn μ hμ A)
  rw [← coeBoundary_smul, hv] at hl; exact hl.eq_point ((isLift_inf hn).vecScale hμ)

/-- Action of `diagSp` on standard lifts of finite points $p \ne \infty$:
$\mathrm{diag}(\mu, A, \bar{\mu}^{-1})(z_1, z', 1) \sim (\mu z_1 \bar{\mu}, (A z')\bar{\mu}, 1)$. -/
theorem stdLift_diagSp_smul {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) {p : ClosedSpace n}
    (hp : p ≠ coeBoundary (inftyPoint hn)) :
    stdLift hn (diagSp hn μ hμ A • p) =
      vecScale ((diagSp hn μ hμ A).val *ᵥ stdLift hn p) (star μ) := by
  symm
  refine eq_stdLift_of_isLift_of_last_eq_one hn
    (((isLift_stdLift hn p).smul (diagSp hn μ hμ A)).vecScale (star_ne_zero.mpr hμ)) ?_
  rw [vecScale_apply, diagSp_mulVec_last, stdLift_last_eq_one_of_ne_infty hn hp, mul_one,
    inv_mul_cancel₀ (star_ne_zero.mpr hμ)]

/-- Action of `diagSp` on the vertical geodesic:
$\mathrm{diag}(\mu, A, \bar{\mu}^{-1}) \cdot \gamma(t) = \gamma(t + 2\log\|\mu\|)$. -/
theorem diagSp_smul_verticalGeodesic {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) (t : ℝ) :
    diagSp hn μ hμ A • verticalGeodesic hn t = verticalGeodesic hn (t + 2 * Real.log ‖μ‖) := by
  apply coeInterior_injective n
  have hexp : Real.exp (t + 2 * Real.log ‖μ‖) = Real.exp t * ‖μ‖ ^ 2 := by
    rw [Real.exp_add, show 2 * Real.log ‖μ‖ = Real.log (‖μ‖ ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos (norm_pos_iff.mpr hμ))]
  have hv : vecScale ((diagSp hn μ hμ A).val *ᵥ verticalGeodesicLift n t) (star μ) =
      verticalGeodesicLift n (t + 2 * Real.log ‖μ‖) :=
    funext (cases_zlm
      (by
        simp only [vecScale_apply, diagSp_mulVec_zero, verticalGeodesicLift_def, Pi.add_apply,
          Pi.single_eq_same, originLift_of_ne_last (fzl hn), add_zero, hexp, Quaternion.coe_mul]
        calc μ * -(Real.exp t : ℍ[ℝ]) * star μ
          _ = -((Real.exp t : ℍ[ℝ]) * (μ * star μ)) := by
              rw [mul_neg, neg_mul, ← Quaternion.coe_commutes (Real.exp t) μ, mul_assoc]
          _ = -((Real.exp t : ℍ[ℝ]) * ((‖μ‖ ^ 2 : ℝ) : ℍ[ℝ])) := by rw [q_ms])
      (by simp [vecScale_apply, verticalGeodesicLift_def, flz hn,
        inv_mul_cancel₀ (star_ne_zero.mpr hμ)])
      (fun k ↦ by
        rw [vecScale_apply, diagSp_mulVec_midIdx]
        simp [verticalGeodesicLift_def, midIdx_ne_zero, midIdx_ne_last, mulVec, dotProduct]))
  have hl :=
    ((isLift_verticalGeodesic hn t).smul (diagSp hn μ hμ A)).vecScale (star_ne_zero.mpr hμ)
  rw [← coeInterior_smul, hv] at hl
  exact hl.eq_point (isLift_verticalGeodesic hn (t + 2 * Real.log ‖μ‖))

/-- A block-diagonal element fixes `basePoint hn` iff $\|\mu\| = 1$. -/
theorem diagSp_smul_basePoint_eq_iff {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) :
    diagSp hn μ hμ A • basePoint hn = basePoint hn ↔ ‖μ‖ = 1 := by
  rw [← vg_zero hn, diagSp_smul_verticalGeodesic]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.log_one, mul_zero, add_zero]⟩
  have hd : bergmanDist hn (verticalGeodesic hn (0 + 2 * Real.log ‖μ‖)) (basePoint hn) = 0 := by
    rw [h, vg_zero hn, bergmanDist_self]
  rw [bergmanDist_geodesic_points hn, zero_add, abs_eq_zero, mul_eq_zero] at hd
  exact (Real.log_eq_zero.mp (hd.resolve_left two_ne_zero)).resolve_left
    (norm_pos_iff.mpr hμ).ne' |>.resolve_right (by linarith [norm_pos_iff.mpr hμ])

/-- Dilation $D_r = \mathrm{diag}(r, I_{n-1}, r^{-1}) \in \mathrm{Sp}(n, 1)$ for $r > 0$. -/
noncomputable def dilationSp {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) : Sp n :=
  diagSp hn (r : ℍ[ℝ]) (fun h ↦ hr.ne' (by simpa using congrArg QuaternionAlgebra.re h)) 1

theorem dilationSp_def {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) :
    dilationSp hn r hr =
      diagSp hn (r : ℍ[ℝ]) (fun h ↦ hr.ne' (by simpa using congrArg QuaternionAlgebra.re h)) 1 :=
  (rfl)

/-- Two-point Bergman distance along the vertical geodesic:
$\rho(\gamma(s), \gamma(t)) = |s - t|$. -/
theorem bergmanDist_verticalGeodesic {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    bergmanDist hn (verticalGeodesic hn s) (verticalGeodesic hn t) = |s - t| := by
  let g : Sp n := dilationSp hn (Real.exp (-t / 2)) (Real.exp_pos (-t / 2))
  have hlog : 2 * Real.log ‖(Real.exp (-t / 2) : ℍ[ℝ])‖ = -t := by
    rw [Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t / 2)), Real.log_exp]
    ring
  have hgs : g • verticalGeodesic hn s = verticalGeodesic hn (s - t) := by
    dsimp only [g]
    rw [dilationSp_def, diagSp_smul_verticalGeodesic, hlog, ← sub_eq_add_neg]
  have hgt : g • verticalGeodesic hn t = basePoint hn := by
    dsimp only [g]
    rw [dilationSp_def, diagSp_smul_verticalGeodesic, hlog, add_neg_cancel, vg_zero hn]
  rw [← bergmanDist_smul hn g, hgs, hgt, bergmanDist_geodesic_points]

/-- Block rotation $R_{(u, A)} = \mathrm{diag}(u, A, u) \in \mathrm{Sp}(n, 1)$ for
$u \in \mathrm{Sp}(1)$ ($\|u\| = 1$) and $A \in \mathrm{Sp}(n - 1)$. -/
noncomputable def rotationSp {n : ℕ} (hn : 1 ≤ n) (u : ℍ[ℝ]) (hu : ‖u‖ = 1)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) : Sp n :=
  diagSp hn u (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) A

theorem rotationSp_def {n : ℕ} (hn : 1 ≤ n) (u : ℍ[ℝ]) (hu : ‖u‖ = 1)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) :
    rotationSp hn u hu A =
      diagSp hn u (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) A := (rfl)

/-- Polar factorization
$\mathrm{diag}(\mu, A, \bar{\mu}^{-1}) = D_{\|\mu\|} R_{(\mu/\|\mu\|, A)}$. -/
theorem diagSp_eq_dilationSp_mul_rotationSp {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) :
    diagSp hn μ hμ A =
      dilationSp hn ‖μ‖ (norm_pos_iff.mpr hμ) *
        rotationSp hn ((‖μ‖⁻¹ : ℝ) • μ)
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hμ)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hμ)]) A := by
  rw [dilationSp_def, rotationSp_def, diagSp_mul]
  have hm : (‖μ‖ : ℍ[ℝ]) * ((‖μ‖⁻¹ : ℝ) • μ) = μ := by
    rw [← Quaternion.coe_mul_eq_smul, ← mul_assoc, ← Quaternion.coe_mul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hμ), Quaternion.coe_one, one_mul]
  exact Sp.ext (by simp [diagSp, hm])

/-- Every block rotation $R_{(u, A)}$ fixes the entire vertical geodesic $\gamma(t)$ pointwise. -/
@[simp] theorem rotationSp_smul_verticalGeodesic {n : ℕ} (hn : 1 ≤ n) (u : ℍ[ℝ]) (hu : ‖u‖ = 1)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) (t : ℝ) :
    rotationSp hn u hu A • verticalGeodesic hn t = verticalGeodesic hn t := by
  rw [rotationSp_def, diagSp_smul_verticalGeodesic, hu, Real.log_one, mul_zero, add_zero]

/-- Exact characterization of the two-point boundary stabilizer $G_{o, \infty}$:
$g \in \mathrm{Sp}(n, 1)$ fixes both $o$ and $\infty$ iff
$g = \mathrm{diag}(\mu, A, \bar{\mu}^{-1})$ for some $\mu \in \mathbb{H}^\times$ and
$A \in \mathrm{Sp}(n - 1)$. -/
theorem mem_stabilizer_origin_infty_iff {n : ℕ} (hn : 1 ≤ n) (g : Sp n) :
    (g • originPoint hn = originPoint hn ∧ g • inftyPoint hn = inftyPoint hn) ↔
      ∃ (μ : ℍ[ℝ]) (hμ : μ ≠ 0) (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])),
        g = diagSp hn μ hμ A := by
  refine ⟨fun ⟨ho, hinf⟩ ↦ ?_,
    fun ⟨μ, hμ, A, h⟩ ↦ h ▸ ⟨diagSp_smul_origin .., diagSp_smul_infty ..⟩⟩
  have hlo : IsLift (coeBoundary (originPoint hn)) (g.val *ᵥ originLift n) := by
    have h := (isLift_o hn).smul g; rwa [← coeBoundary_smul, ho] at h
  have hlinf : IsLift (coeBoundary (inftyPoint hn)) (g.val *ᵥ inftyLift n) := by
    have h := (isLift_inf hn).smul g; rwa [← coeBoundary_smul, hinf] at h
  obtain ⟨d, hd, hdo⟩ := (isLift_o hn).eq_vecScale hlo
  obtain ⟨a, ha, hainf⟩ := (isLift_inf hn).eq_vecScale hlinf
  have hcl : ∀ i, g.val i (Fin.last n) = originLift n i * d := fun i ↦ by
    simpa [originLift_def, Matrix.mulVec_single, vecScale_apply] using congrFun hdo i
  have hc0 : ∀ i, g.val i 0 = -(inftyLift n i * a) := fun i ↦ by
    have hi := congrFun hainf i
    rw [inftyLift_def, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply,
      mul_neg_one, vecScale_apply, ← inftyLift_def] at hi
    exact neg_eq_iff_eq_neg.mp hi
  have hg00 : g.val 0 0 = a := by simp [hc0 0]
  have hgl0 : g.val (Fin.last n) 0 = 0 := by simp [hc0, flz hn]
  have hgm0 : ∀ k, g.val (midIdx k) 0 = 0 := fun k ↦ by simp [hc0, midIdx_ne_zero]
  have hg0l : g.val 0 (Fin.last n) = 0 := by simp [hcl, fzl hn]
  have hgll : g.val (Fin.last n) (Fin.last n) = d := by simp [hcl]
  have hgml : ∀ k, g.val (midIdx k) (Fin.last n) = 0 := fun k ↦ by simp [hcl, midIdx_ne_last]
  have he : ∀ i j, (g.valᴴ * (siegelJ n * g.val)) i j = siegelJ n i j := fun i j ↦ by
    rw [← Matrix.mul_assoc, g.conjTranspose_mul_siegelJ_mul]
  have had : star a * d = 1 := by
    have h := he 0 (Fin.last n); rw [Matrix.mul_apply, sum_zlm hn] at h
    simpa [Matrix.conjTranspose_apply, jmul0, jmull, jmulm, hg00, hgl0, hgm0, hgll,
      siegelJ_apply] using h
  have hd_eq : d = (star a)⁻¹ := by
    rw [← inv_mul_cancel_left₀ (star_ne_zero.mpr ha) d, had, mul_one]
  have hglm : ∀ k, g.val (Fin.last n) (midIdx k) = 0 := fun k ↦ by
    have h := he 0 (midIdx k); rw [Matrix.mul_apply, sum_zlm hn] at h
    simp only [Matrix.conjTranspose_apply, jmul0, jmull, jmulm, hg00, hgl0, hgm0, star_zero,
      zero_mul, Finset.sum_const_zero, add_zero, siegelJ_apply, midIdx_ne_last, and_false,
      ↓reduceIte, fzl hn, false_and, ne_eq, not_true_eq_false] at h
    exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr ha)
  have hg0m : ∀ k, g.val 0 (midIdx k) = 0 := fun k ↦ by
    have h := he (Fin.last n) (midIdx k); rw [Matrix.mul_apply, sum_zlm hn] at h
    simp only [Matrix.conjTranspose_apply, jmul0, jmull, jmulm, hg0l, hgll, hgml, star_zero,
      zero_mul, Finset.sum_const_zero, zero_add, siegelJ_apply, flz hn, false_and, ↓reduceIte,
      midIdx_ne_zero, and_false, ne_eq, not_true_eq_false] at h
    exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr hd)
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ] := Matrix.of fun j k ↦ g.val (midIdx j) (midIdx k)
  have hA : Aᴴ * A = 1 := Matrix.ext fun j k ↦ by
    have h := he (midIdx j) (midIdx k); rw [Matrix.mul_apply, sum_zlm hn] at h
    have hr : siegelJ n (midIdx j) (midIdx k) = if j = k then 1 else 0 := by
      simp [siegelJ_apply, midIdx_ne_zero, midIdx_ne_last, (midIdx_injective n).eq_iff]
    have h0term : g.valᴴ (midIdx j) 0 * (siegelJ n * g.val) 0 (midIdx k) = 0 := by
      rw [Matrix.conjTranspose_apply, hg0m, star_zero, zero_mul]
    have hlterm :
        g.valᴴ (midIdx j) (Fin.last n) * (siegelJ n * g.val) (Fin.last n) (midIdx k) = 0 := by
      rw [Matrix.conjTranspose_apply, hglm, star_zero, zero_mul]
    rw [hr, h0term, hlterm, zero_add, add_zero] at h
    have hsum : ∑ l : Fin (n - 1), g.valᴴ (midIdx j) (midIdx l) *
        (siegelJ n * g.val) (midIdx l) (midIdx k) = (Aᴴ * A) j k := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [jmulm, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]; rfl
    rwa [hsum, ← Matrix.one_apply] at h
  refine ⟨a, ha, ⟨A, by rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]; exact ⟨hA,
    mul_eq_one_comm hA⟩⟩, Sp.ext ?_⟩
  exact mat_ext (by simp [diagSp, mkB00, hg00]) (by simp [diagSp, mkB0l hn, hg0l])
    (fun k ↦ by simp [diagSp, mkB0m, hg0m]) (by simp [diagSp, mkBl0 hn, hgl0])
    (by simp [diagSp, mkBll hn, hgll, hd_eq]) (fun k ↦ by simp [diagSp, mkBlm hn, hglm])
    (fun k ↦ by simp [diagSp, mkBm0 hn, hgm0]) (fun k ↦ by simp [diagSp, mkBml hn, hgml])
    (fun j k ↦ by simp [diagSp, mkBmm, A])

/-- Exact characterization of the boundary-elliptic stabilizer fixing $o$, $\infty$, and $p_0$
(equivalently fixing the vertical geodesic pointwise). -/
theorem mem_stabilizer_origin_infty_base_iff {n : ℕ} (hn : 1 ≤ n) (g : Sp n) :
    (g • originPoint hn = originPoint hn ∧ g • inftyPoint hn = inftyPoint hn ∧
        g • basePoint hn = basePoint hn) ↔
      ∃ (μ : ℍ[ℝ]) (hμ : ‖μ‖ = 1) (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])),
        g = rotationSp hn μ hμ A := by
  refine ⟨fun ⟨ho, hinf, hb⟩ ↦ ?_, fun ⟨μ, hμ, A, h⟩ ↦ h ▸ ⟨diagSp_smul_origin ..,
    diagSp_smul_infty .., by rw [← vg_zero hn, rotationSp_smul_verticalGeodesic]⟩⟩
  obtain ⟨μ, hμ, A, rfl⟩ := (mem_stabilizer_origin_infty_iff hn g).mp ⟨ho, hinf⟩
  exact ⟨μ, (diagSp_smul_basePoint_eq_iff hn μ hμ A).mp hb, A, rfl⟩

/-- Heisenberg translation $T_{(v, \tau)} \in \mathrm{Sp}(n, 1)$ for $v \in \mathbb{H}^{n-1}$ and
pure imaginary $\tau \in \mathrm{Im}(\mathbb{H})$ ($\mathrm{Re}(\tau) = 0$, $n \ge 1$). -/
noncomputable def heisenbergSp {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1) → ℍ[ℝ]) (τ : ℍ[ℝ])
    (hτ : τ.re = 0) : Sp n where
  val := mkB 1 (-(((∑ k : Fin (n - 1), ‖v k‖ ^ 2) / 2 : ℝ) : ℍ[ℝ]) + τ) 0 1 (-star v) v 0 0 1
  conjTranspose_mul_siegelJ_mul := by
    rw [Matrix.mul_assoc, mkB_ct hn, jmul_mkB hn, mkB_mul hn, siegelJ_mkB hn]
    have hsum : star v ⬝ᵥ v = ((∑ k : Fin (n - 1), ‖v k‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      rw [dotProduct, q_cs]; exact Finset.sum_congr rfl fun k _ ↦ q_sm (v k)
    have hhalf : (((∑ k : Fin (n - 1), ‖v k‖ ^ 2) / 2 : ℝ) : ℍ[ℝ]) +
        (((∑ k : Fin (n - 1), ‖v k‖ ^ 2) / 2 : ℝ) : ℍ[ℝ]) =
        ((∑ k : Fin (n - 1), ‖v k‖ ^ 2 : ℝ) : ℍ[ℝ]) := by rw [← Quaternion.coe_add, add_halves]
    have hst : star τ = -τ := QuaternionAlgebra.ext (by simp [hτ]) (by simp) (by simp) (by simp)
    exact mkB_congr (by simp) (by simp) (by simp)
      (by
        simp only [star_one, one_mul, mul_one]
        rw [hsum, star_add, star_neg, Quaternion.star_coe, hst, ← hhalf]; abel)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp)

@[simp] theorem heisenbergSp_mulVec_zero {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1) → ℍ[ℝ])
    (τ : ℍ[ℝ]) (hτ : τ.re = 0) (z : Fin (n + 1) → ℍ[ℝ]) :
    ((heisenbergSp hn v τ hτ).val *ᵥ z) 0 =
      z 0 - (∑ k : Fin (n - 1), star (v k) * z (midIdx k)) +
        (-(((∑ k : Fin (n - 1), ‖v k‖ ^ 2) / 2 : ℝ) : ℍ[ℝ]) + τ) * z (Fin.last n) := by
  rw [heisenbergSp, mkB_mv0 hn]; simp [sub_eq_add_neg, Finset.sum_neg_distrib]

@[simp] theorem heisenbergSp_mulVec_midIdx {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1) → ℍ[ℝ])
    (τ : ℍ[ℝ]) (hτ : τ.re = 0) (z : Fin (n + 1) → ℍ[ℝ]) (j : Fin (n - 1)) :
    ((heisenbergSp hn v τ hτ).val *ᵥ z) (midIdx j) = z (midIdx j) + v j * z (Fin.last n) := by
  rw [heisenbergSp, mkB_mvm hn]; simp

@[simp] theorem heisenbergSp_mulVec_last {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1) → ℍ[ℝ])
    (τ : ℍ[ℝ]) (hτ : τ.re = 0) (z : Fin (n + 1) → ℍ[ℝ]) :
    ((heisenbergSp hn v τ hτ).val *ᵥ z) (Fin.last n) = z (Fin.last n) := by
  rw [heisenbergSp, mkB_mvl hn]; simp

@[simp] theorem heisenbergSp_zero {n : ℕ} (hn : 1 ≤ n) :
    heisenbergSp hn 0 0 Quaternion.re_zero = 1 :=
  Sp.ext <| by rw [Sp.val_one, one_mkB hn]; simp [heisenbergSp]

/-- Group law of Heisenberg translations:
$T_{(v_1, \tau_1)} T_{(v_2, \tau_2)} =
T_{(v_1 + v_2,\, \tau_1 + \tau_2 - \mathrm{Im}(v_1^* v_2))}$. -/
theorem heisenbergSp_mul {n : ℕ} (hn : 1 ≤ n) (v₁ v₂ : Fin (n - 1) → ℍ[ℝ])
    (τ₁ τ₂ : ℍ[ℝ]) (hτ₁ : τ₁.re = 0) (hτ₂ : τ₂.re = 0) :
    heisenbergSp hn v₁ τ₁ hτ₁ * heisenbergSp hn v₂ τ₂ hτ₂ =
      heisenbergSp hn (v₁ + v₂)
        (τ₁ + τ₂ - ((∑ k : Fin (n - 1), star (v₁ k) * v₂ k) -
          (((∑ k : Fin (n - 1), star (v₁ k) * v₂ k).re : ℝ) : ℍ[ℝ])))
        (by simp [hτ₁, hτ₂]) := by
  refine Sp.ext ?_; rw [Sp.val_mul, heisenbergSp, heisenbergSp, heisenbergSp, mkB_mul hn]
  have hnorm : ∑ k : Fin (n - 1), ‖v₁ k + v₂ k‖ ^ 2 =
      (∑ k : Fin (n - 1), ‖v₁ k‖ ^ 2) + (∑ k : Fin (n - 1), ‖v₂ k‖ ^ 2) +
        2 * (∑ k : Fin (n - 1), star (v₁ k) * v₂ k).re := by
    have ht : ∀ k, ‖v₁ k + v₂ k‖ ^ 2 =
        ‖v₁ k‖ ^ 2 + ‖v₂ k‖ ^ 2 + 2 * (star (v₁ k) * v₂ k).re := fun k ↦ by
      have hre : (star (v₁ k + v₂ k) * (v₁ k + v₂ k)).re = ‖v₁ k + v₂ k‖ ^ 2 := by
        rw [q_sm, Quaternion.re_coe]
      rw [← hre, star_add, add_mul, mul_add, mul_add]
      simp only [Quaternion.re_add, q_sm, Quaternion.re_coe]
      have hs : (star (v₂ k) * v₁ k).re = (star (v₁ k) * v₂ k).re := by
        rw [← Quaternion.re_star (star (v₁ k) * v₂ k), star_mul, star_star]
      rw [hs]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, q_rs]
  have hdiv : ((∑ k : Fin (n - 1), ‖v₁ k + v₂ k‖ ^ 2) / 2 : ℝ) =
      (∑ k : Fin (n - 1), ‖v₁ k‖ ^ 2) / 2 + (∑ k : Fin (n - 1), ‖v₂ k‖ ^ 2) / 2 +
        (∑ k : Fin (n - 1), star (v₁ k) * v₂ k).re := by rw [hnorm]; ring
  have hdot : (-star v₁) ⬝ᵥ v₂ = -(∑ k : Fin (n - 1), star (v₁ k) * v₂ k) := by
    simp [dotProduct, Finset.sum_neg_distrib]
  exact mkB_congr (by simp)
    (by
      simp only [one_mul, mul_one, Pi.add_apply, hdiv, Quaternion.coe_add, hdot]; abel)
    (by simp) (by simp) (fun _ ↦ by simp [add_comm]) (fun _ ↦ by simp [add_comm])
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Inverse of a Heisenberg translation: $T_{(v, \tau)}^{-1} = T_{(-v, -\tau)}$. -/
theorem heisenbergSp_inv {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1) → ℍ[ℝ])
    (τ : ℍ[ℝ]) (hτ : τ.re = 0) :
    (heisenbergSp hn v τ hτ)⁻¹ = heisenbergSp hn (-v) (-τ) (by simp [hτ]) := by
  refine inv_eq_of_mul_eq_one_left ?_; rw [heisenbergSp_mul hn (-v) v (-τ) τ]
  have hsum : ∑ k : Fin (n - 1), star (v k) * v k =
      ((∑ k : Fin (n - 1), ‖v k‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [q_cs]; exact Finset.sum_congr rfl fun k _ ↦ q_sm (v k)
  have hneg : ∑ k : Fin (n - 1), star ((-v) k) * v k =
      -((∑ k : Fin (n - 1), ‖v k‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [← hsum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hreal : ∑ k : Fin (n - 1), star ((-v) k) * v k =
      (((∑ k : Fin (n - 1), star ((-v) k) * v k).re : ℝ) : ℍ[ℝ]) := by
    rw [hneg, Quaternion.re_neg, Quaternion.re_coe, Quaternion.coe_neg]
  refine Sp.ext ?_; rw [Sp.val_one, one_mkB hn]
  simp only [heisenbergSp, neg_add_cancel, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
    Finset.sum_const_zero, zero_div, Quaternion.coe_zero, neg_zero, zero_add, sub_eq_zero.mpr hreal,
    sub_zero, star_zero]

/-- Every Heisenberg translation fixes $\infty$. -/
@[simp] theorem heisenbergSp_smul_infty {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1) → ℍ[ℝ])
    (τ : ℍ[ℝ]) (hτ : τ.re = 0) :
    heisenbergSp hn v τ hτ • inftyPoint hn = inftyPoint hn := by
  apply coeBoundary_injective n
  have hv : (heisenbergSp hn v τ hτ).val *ᵥ inftyLift n = inftyLift n :=
    funext (cases_zlm (by simp [flz hn, midIdx_ne_zero]) (by simp [flz hn])
      (fun k ↦ by simp [flz hn, midIdx_ne_zero]))
  have hl := (isLift_inf hn).smul (heisenbergSp hn v τ hτ)
  rw [← coeBoundary_smul, hv] at hl; exact hl.eq_point (isLift_inf hn)

/-- Standard lift of $T_{(v, \tau)} \cdot o$. -/
theorem stdLift_heisenbergSp_smul_origin {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1) → ℍ[ℝ])
    (τ : ℍ[ℝ]) (hτ : τ.re = 0) :
    stdLift hn (coeBoundary (heisenbergSp hn v τ hτ • originPoint hn)) =
      (heisenbergSp hn v τ hτ).val *ᵥ originLift n :=
  (eq_stdLift_of_isLift_of_last_eq_one hn
    (by rw [coeBoundary_smul]; exact (isLift_o hn).smul (heisenbergSp hn v τ hτ)) (by simp)).symm

/-- Every finite boundary point $p \in \partial\mathbf{H}_{\mathbb{H}}^n \setminus \{\infty\}$ is
the image of $o$ under a Heisenberg translation. -/
theorem exists_heisenbergSp_smul_origin_eq {n : ℕ} (hn : 1 ≤ n) {p : Boundary n}
    (hp : p ≠ inftyPoint hn) :
    ∃ (v : Fin (n - 1) → ℍ[ℝ]) (τ : ℍ[ℝ]) (hτ : τ.re = 0),
      heisenbergSp hn v τ hτ • originPoint hn = p := by
  have hp' : coeBoundary p ≠ coeBoundary (inftyPoint hn) := fun h ↦ hp (coeBoundary_injective n h)
  let z := stdLift hn (coeBoundary p)
  let v : Fin (n - 1) → ℍ[ℝ] := fun k ↦ z (midIdx k)
  let τ : ℍ[ℝ] := z 0 - ((z 0).re : ℍ[ℝ])
  have hq : hermQuad z = 0 :=
    (isLift_stdLift hn (coeBoundary p)).isNull_of_boundary.hermQuad_eq_zero
  rw [hermQuad_stdLift_eq hn hp'] at hq
  have hz0_re : (z 0).re = -(∑ k : Fin (n - 1), ‖v k‖ ^ 2) / 2 := by dsimp only [v]; linarith
  refine ⟨v, τ, by simp [τ], coeBoundary_injective n ?_⟩
  have hv : (heisenbergSp hn v τ (by simp [τ])).val *ᵥ originLift n = z :=
    funext (cases_zlm
      (by
        simp only [heisenbergSp_mulVec_zero, originLift_of_ne_last (fzl hn),
          originLift_of_ne_last (midIdx_ne_last _), mul_zero, Finset.sum_const_zero, sub_zero,
          originLift_last, mul_one, zero_add]
        dsimp only [τ]; rw [hz0_re, neg_div, Quaternion.coe_neg]; abel)
      (by simp [z, stdLift_last_eq_one_of_ne_infty hn hp'])
      (fun k ↦ by simp [v, originLift_of_ne_last (midIdx_ne_last k)]))
  have hl := (isLift_o hn).smul (heisenbergSp hn v τ (by simp [τ]))
  rw [← coeBoundary_smul, hv] at hl; exact hl.eq_point (isLift_stdLift hn (coeBoundary p))

/-- Heisenberg translations act freely on the boundary origin $o$:
$T_{(v_1, \tau_1)} \cdot o = T_{(v_2, \tau_2)} \cdot o$ implies $v_1 = v_2$ and
$\tau_1 = \tau_2$. -/
theorem heisenbergSp_smul_origin_inj {n : ℕ} (hn : 1 ≤ n)
    {v₁ v₂ : Fin (n - 1) → ℍ[ℝ]} {τ₁ τ₂ : ℍ[ℝ]} (hτ₁ : τ₁.re = 0) (hτ₂ : τ₂.re = 0)
    (heq : heisenbergSp hn v₁ τ₁ hτ₁ • originPoint hn =
      heisenbergSp hn v₂ τ₂ hτ₂ • originPoint hn) : v₁ = v₂ ∧ τ₁ = τ₂ := by
  have hstd := congrArg (fun p ↦ stdLift hn (coeBoundary p)) heq
  rw [stdLift_heisenbergSp_smul_origin, stdLift_heisenbergSp_smul_origin] at hstd
  have hv : v₁ = v₂ := funext fun k ↦ by
    simpa [originLift_of_ne_last (midIdx_ne_last k)] using congrFun hstd (midIdx k)
  subst hv
  have h0 := congrFun hstd 0
  simp only [heisenbergSp_mulVec_zero, originLift_of_ne_last (fzl hn),
    originLift_of_ne_last (midIdx_ne_last _), mul_zero, Finset.sum_const_zero, sub_zero,
    originLift_last, mul_one, zero_add] at h0
  exact ⟨rfl, add_left_cancel h0⟩

end GeneratorsAndStabilizers

end QuaternionicHyperbolic
