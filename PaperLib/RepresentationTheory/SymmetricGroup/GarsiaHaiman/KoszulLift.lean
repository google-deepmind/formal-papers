/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.DunklOpdam
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.Exterior
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.KoszulTrace
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Lifting the Jucys–Murphy action through the Koszul complex

Write `D` for the Koszul differential and put `Eᵢ = Y i ⊗ₖ creation i`.
The operator `Jᵢ + D Eᵢ + Eᵢ D` induces the diagonal Jucys–Murphy action
on homology. It is block triangular in the wedge basis. Its diagonal blocks
are Dunkl–Opdam operators in orders depending on the wedge. The power sums
are independent of these orders.

This is a type A calculation in the spirit of Ciubotaru's Dirac morphism for
rational Cherednik algebras.

## References

* D. Ciubotaru, *Dirac cohomology for symplectic reflection algebras*,
  arXiv:1502.05671, §§3 and 5.6.
-/

public section

open Equiv Finset Matrix
open scoped Kronecker

namespace PaperLib.GarsiaHaiman

section Homology

variable {b : Type*} [Fintype b] {D M N : Matrix b b ℝ} {v : b → ℝ} {c e : ℝ}

/-- The operator `M` acts by `c` on the homology class represented by `v`. -/
private def ActsBy (D : Matrix b b ℝ) (v : b → ℝ) (M : Matrix b b ℝ) (c : ℝ) : Prop :=
  Commute M D ∧ ∃ w, M *ᵥ v = c • v + D *ᵥ w

private theorem ActsBy.of_homotopy (hd : D * D = 0) (hv : D *ᵥ v = 0)
    (hm : Commute M D) (he : M *ᵥ v = c • v) (E : Matrix b b ℝ) :
    ActsBy D v (M + D * E + E * D) c := by
  constructor
  · rw [Commute, SemiconjBy, add_mul, add_mul, mul_add, mul_add, hm.eq,
      Matrix.mul_assoc E, ← Matrix.mul_assoc D D, hd, mul_zero, zero_mul, Matrix.mul_assoc]
    abel
  · exact ⟨E *ᵥ v, by rw [add_mulVec, add_mulVec, he, ← mulVec_mulVec v E, hv,
      mulVec_zero, add_zero, mulVec_mulVec]⟩

private theorem ActsBy.pow [DecidableEq b] (h : ActsBy D v M c) (k : ℕ) :
    ActsBy D v (M ^ k) (c ^ k) := by
  refine ⟨h.1.pow_left k, ?_⟩
  obtain ⟨hm, w, hw⟩ := h
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨c ^ k • w + M *ᵥ u, ?_⟩
    rw [pow_succ', pow_succ, ← mulVec_mulVec, hu, mulVec_add, mulVec_smul, hw,
      smul_add, smul_smul, mulVec_mulVec, hm.eq, mulVec_add, mulVec_smul, mulVec_mulVec,
      add_assoc]

private theorem ActsBy.sum {ι : Type*} [Fintype ι] {A : ι → Matrix b b ℝ} {a : ι → ℝ}
    (h : ∀ i, ActsBy D v (A i) (a i)) : ActsBy D v (∑ i, A i) (∑ i, a i) := by
  choose w hw using fun i ↦ (h i).2
  exact ⟨Commute.sum_left _ _ _ (fun i _ ↦ (h i).1), ∑ i, w i, by
    simp only [sum_mulVec, hw, sum_add_distrib, Finset.sum_smul, mulVec_sum]⟩

private theorem ActsBy.sub_scalar [DecidableEq b] (h : ActsBy D v M c) (e : ℝ) :
    ActsBy D v (M - e • 1) (c - e) := by
  obtain ⟨hm, w, hw⟩ := h
  refine ⟨hm.sub_left ((Commute.one_left _).smul_left _), w, ?_⟩
  rw [sub_mulVec, hw, smul_mulVec, one_mulVec, sub_smul]
  abel

private theorem ActsBy.eq_zero [DecidableEq b] (h : ActsBy D v M c)
    (hn : IsNilpotent M) (hv : v ≠ 0) (ht : Dᵀ *ᵥ v = 0) : c = 0 := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨w, hw⟩ := (h.pow k).2
  have he := congrArg (v ⬝ᵥ ·) hw
  rw [hk, zero_mulVec, dotProduct_zero, dotProduct_add, dotProduct_smul,
    dotProduct_mulVec, ← mulVec_transpose, ht, zero_dotProduct, add_zero, smul_eq_mul] at he
  exact eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp he.symm).resolve_right (mt dotProduct_self_eq_zero.mp hv))

end Homology

section Triangular

variable {b : Type*} [Fintype b] [DecidableEq b] {r : b → ℕ} {M N : Matrix b b ℝ}

private theorem strict_pow (hb : N.BlockTriangular r) (h : (M - N).StrictBlockTriangular r)
    (k : ℕ) : (M ^ k - N ^ k).StrictBlockTriangular r := by
  have hm : M.BlockTriangular r := by
    simpa only [sub_add_cancel] using h.blockTriangular.add hb
  induction k with
  | zero => simp
  | succ k ih =>
    have he := ((hm.pow k).mul_strictBlockTriangular h).add (ih.mul_blockTriangular hb)
    rwa [pow_succ, pow_succ, show M ^ k * M - N ^ k * N =
      M ^ k * (M - N) + (M ^ k - N ^ k) * N by rw [mul_sub, sub_mul]; abel]

end Triangular

section Lift

variable {ι b : Type*} [LinearOrder ι] [Fintype b] [DecidableEq b] {n : ℕ}

private def wedgeWeight (r : ι ≃ Fin n) (s : Finset ι) : ℕ :=
  ∑ i ∈ s, (r i).val

/-- Order first the unoccupied positions from left to right, then the occupied
positions from right to left. -/
private def wedgeRank (r : ι ≃ Fin n) (s : Finset ι) (i : ι) : ℕ :=
  if i ∈ s then 2 * n - (r i).val else (r i).val

private lemma wedgeRank_injective (r : ι ≃ Fin n) (s : Finset ι) :
    Function.Injective (wedgeRank r s) := by
  intro i j h
  apply r.injective
  simp only [wedgeRank] at h
  split_ifs at h <;> omega

private lemma wedgeRank_lt (r : ι ≃ Fin n) (s : Finset ι) {i j : ι} (h : i ≠ j) :
    wedgeRank r s j < wedgeRank r s i ↔ (if r j < r i then j ∉ s else i ∈ s) := by
  have he := r.injective.ne h
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> by_cases hlt : r j < r i <;>
    simp only [wedgeRank, hi, hj, hlt, ite_true, ite_false, not_true_eq_false, not_false_eq_true,
      iff_true, iff_false] <;> omega

variable [Fintype ι]

private lemma creation_replace {r : ι ≃ Fin n} {s t : Finset ι}
    (h : wedgeWeight r t ≤ wedgeWeight r s) {i j : ι} (hij : r i < r j) :
    (creation i * (creation j)ᵀ) s t = 0 := by
  by_contra hn
  rcases creation_mul_transpose_ne_zero hn with ⟨rfl, _⟩ | ⟨_, rfl, hi, hj⟩
  · exact lt_irrefl _ hij
  rw [wedgeWeight, wedgeWeight, sum_insert (fun h ↦ hi (mem_of_mem_erase h))] at h
  have he := add_sum_erase t (fun k ↦ (r k).val) hj
  omega

/-- The contribution from a single transposition to the lifted operator. -/
private noncomputable def wedgeStep (r : ι ≃ Fin n) (i j : ι) :
    Matrix (Finset ι) (Finset ι) ℝ :=
  if r j < r i then
    1 + creation j * ((creation i)ᵀ - (creation j)ᵀ)
  else
    creation i * ((creation i)ᵀ - (creation j)ᵀ)

private theorem wedgeStep_apply {r : ι ≃ Fin n} {s t : Finset ι}
    (h : wedgeWeight r t ≤ wedgeWeight r s) (i j : ι) :
    wedgeStep r i j s t = if s = t ∧ wedgeRank r s j < wedgeRank r s i then 1 else 0 := by
  by_cases hij : i = j
  · simp [wedgeStep, hij]
  simp only [wedgeStep, wedgeRank_lt r s hij]
  rcases lt_or_gt_of_ne (r.injective.ne hij) with hl | hl
  · simp only [ite_eq_right hl.not_gt, mul_sub, Matrix.sub_apply,
      creation_replace h hl, creation_mul_transpose_self]
    by_cases hs : s = t <;> simp [hs]
  · simp only [ite_eq_left hl, mul_sub, Matrix.add_apply, Matrix.sub_apply,
      creation_replace h hl, creation_mul_transpose_self]
    by_cases hs : s = t
    · subst t
      by_cases hj : j ∈ s <;> simp [hj]
    · simp [hs]

variable (ρ : Perm ι →* Matrix b b ℝ) (X Y : ι → Matrix b b ℝ) (r : ι ≃ Fin n)

private noncomputable def liftOp (i : ι) : Matrix (b × Finset ι) (b × Finset ι) ℝ :=
  (X i * Y i) ⊗ₖ (1 : Matrix (Finset ι) (Finset ι) ℝ) +
    ∑ j, ρ (swap i j) ⊗ₖ wedgeStep r i j

private noncomputable def diagOp (i : ι) (s : Finset ι) : Matrix b b ℝ :=
  dunklOpdam ρ X Y i (univ.filter fun j ↦ wedgeRank r s j < wedgeRank r s i)

private theorem liftOp_strict (i : ι) :
    (liftOp ρ X Y r i - blockDiagonal (diagOp ρ X Y r i)).StrictBlockTriangular
      (fun p ↦ wedgeWeight r p.2) := by
  rintro ⟨a, s⟩ ⟨c, t⟩ (h : wedgeWeight r t ≤ wedgeWeight r s)
  simp only [liftOp, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, kronecker_apply,
    blockDiagonal_apply', wedgeStep_apply h, Matrix.one_apply, diagOp, dunklOpdam_eq, sum_filter]
  by_cases he : s = t
  · subst t
    simp only [ite_true, true_and, mul_one, sub_eq_zero, add_right_inj]
    exact sum_congr rfl fun j _ ↦ by split <;> simp
  · simp [he]

private theorem liftOp_power (i : ι) (k : ℕ) :
    (liftOp ρ X Y r i ^ k - blockDiagonal (diagOp ρ X Y r i ^ k)).StrictBlockTriangular
      (fun p ↦ wedgeWeight r p.2) := by
  rw [blockDiagonal_pow]
  apply strict_pow _ (liftOp_strict ρ X Y r i)
  rintro ⟨a, s⟩ ⟨c, t⟩ (h : wedgeWeight r t < wedgeWeight r s)
  exact blockDiagonal_apply_ne _ _ _ (fun he ↦ h.ne (congrArg (wedgeWeight r) he.symm))

private theorem liftOp_nilpotent (k : ℕ) (c : ℝ)
    (hc : ∀ t : ι → ℕ, Function.Injective t →
      (∑ i, dunklOpdam ρ X Y i (univ.filter fun j ↦ t j < t i) ^ k) = c • 1) :
    IsNilpotent ((∑ i, liftOp ρ X Y r i ^ k) - c • 1) := by
  have he : (∑ i, blockDiagonal (diagOp ρ X Y r i ^ k)) =
      c • (1 : Matrix (b × Finset ι) (b × Finset ι) ℝ) := by
    change (∑ i, blockDiagonalRingHom b (Finset ι) ℝ (diagOp ρ X Y r i ^ k)) = _
    rw [← map_sum]
    have hd : (∑ i, diagOp ρ X Y r i ^ k) = c • 1 := by
      funext s
      rw [Finset.sum_apply]
      exact hc _ (wedgeRank_injective r s)
    rw [hd]
    exact (blockDiagonal_smul c _).trans (congrArg (c • ·) blockDiagonal_one)
  rw [← he, ← sum_sub_distrib]
  apply Matrix.isNilpotent_of_apply_eq_zero_of_le (b := fun p ↦ wedgeWeight r p.2)
  intro x y h
  rw [Matrix.sum_apply]
  exact sum_eq_zero fun i _ ↦ liftOp_power ρ X Y r i k h

private theorem bracket_sum (h : CherednikPair ρ X Y) (i : ι) :
    (∑ j, (Y i * X j - X j * Y i) ⊗ₖ (creation i * (creation j)ᵀ)) =
      ∑ j, ρ (swap i j) ⊗ₖ (creation i * ((creation i)ᵀ - (creation j)ᵀ)) := by
  rw [← add_sum_erase _ (fun j ↦ (Y i * X j - X j * Y i) ⊗ₖ
      (creation i * (creation j)ᵀ)) (mem_univ i),
    ← add_sum_erase _ (fun j ↦ ρ (swap i j) ⊗ₖ
      (creation i * ((creation i)ᵀ - (creation j)ᵀ))) (mem_univ i),
    h.diag, sub_self, mul_zero, kronecker_zero, zero_add]
  ext ⟨a,s⟩ ⟨c,t⟩
  simp only [Matrix.add_apply, Matrix.sum_apply, kronecker_apply, Finset.sum_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hji := (mem_erase.mp hj).1
  rw [← neg_sub, h.off j i hji, swap_comm j i, Matrix.neg_apply, mul_sub, Matrix.sub_apply,
    mul_sub, neg_mul, sub_eq_add_neg]

private theorem liftOp_homotopy (h : CherednikPair ρ X Y) (i : ι) :
    let D := ∑ j, X j ⊗ₖ (creation j)ᵀ
    let J := ∑ j ∈ univ.filter (fun j ↦ r j < r i), ρ (swap i j) ⊗ₖ exteriorPerm (swap i j)
    let E := Y i ⊗ₖ creation i
    liftOp ρ X Y r i = J + D * E + E * D := by
  dsimp only
  rw [add_assoc, Finset.sum_mul, Finset.mul_sum, ← sum_add_distrib]
  have hneg (A : Matrix b b ℝ) (B : Matrix (Finset ι) (Finset ι) ℝ) :
      (-A) ⊗ₖ B = -(A ⊗ₖ B) := LinearMap.map_neg₂ (kroneckerBilinear (R := ℝ)) A B
  simp_rw [koszul_anticommutator]
  rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ i), sub_eq_add_neg,
    ← sum_neg_distrib]
  simp only [← hneg, Ring.lie_def, neg_sub]
  rw [bracket_sum ρ X Y h i,
    add_left_comm, liftOp, sum_filter, ← sum_add_distrib]
  rw [add_right_inj]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [wedgeStep]
  split
  · rw [← kronecker_add, exteriorPerm_swap, transpose_sub, sub_mul]
    congr 1
    abel
  · rw [zero_add]

end Lift

/-- On a harmonic vector for the Koszul complex of the first family, the
Jucys–Murphy eigenvalues recover all the central power sums. -/
theorem CherednikPair.harmonic_powerSum {ι b : Type*} [LinearOrder ι] [Fintype ι]
    [Fintype b] [DecidableEq b] {n : ℕ} {ρ : Perm ι →* Matrix b b ℝ}
    {X Y : ι → Matrix b b ℝ} (h : CherednikPair ρ X Y)
    {v : b × Finset ι → ℝ} (hv : v ≠ 0)
    (hd : (∑ i, X i ⊗ₖ (creation i)ᵀ) *ᵥ v = 0)
    (ht : (∑ i, X i ⊗ₖ (creation i)ᵀ)ᵀ *ᵥ v = 0)
    (r : ι ≃ Fin n) (a : ι → ℝ)
    (ha : ∀ i, (∑ j ∈ univ.filter (fun j ↦ r j < r i),
      ρ (swap i j) ⊗ₖ exteriorPerm (swap i j)) *ᵥ v = a i • v)
    (k : ℕ) {c : ℝ} (hc : ∀ t : ι → ℕ, Function.Injective t →
      (∑ i, dunklOpdam ρ X Y i (univ.filter fun j ↦ t j < t i) ^ k) = c • 1) :
    ∑ i, a i ^ k = c := by
  let D := ∑ i, X i ⊗ₖ (creation i)ᵀ
  have he (i : ι) : ActsBy D v (liftOp ρ X Y r i) (a i) := by
    rw [liftOp_homotopy ρ X Y r h]
    exact ActsBy.of_homotopy (koszul_mul_self X h.commuteX) hd
      (Commute.sum_left _ _ _ fun j _ ↦ commute_koszul X ρ h.permX (swap i j)) (ha i) _
  exact sub_eq_zero.mp (((ActsBy.sum fun i ↦ (he i).pow k).sub_scalar c).eq_zero
    (liftOp_nilpotent ρ X Y r k c hc) hv ht)

end PaperLib.GarsiaHaiman
