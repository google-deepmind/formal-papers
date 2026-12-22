module

public import PaperLib.Optimization.Control.MimoRelativeDegree
public import PaperLib.Optimization.Control.StronglyControllable

import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing

/-!
# MIMO Invertibility Criterion, Geometric Subspace Drop, and Feedback Invariance

Monotonicity and stabilization of invertibility indices, the exact relation between the
`(k + 1)`-th invertibility index and the weakly unobservable subspace `weaklyUnobservableStep`,
transpose invariance, the Sain–Massey invertibility criterion
`IsInvertibleMimoSystem A B C ↔ invertibilityIndex A B C n = m` over arbitrary infinite fields,
invertibility of systems possessing a regular relative degree, and invariance of regular relative
degree under state feedback `A ↦ A + B * Kf`.

## Main declarations

- `Matrix.invertibilityIndex_mono`: monotonicity of `i ↦ invertibilityIndex A B C i`.
- `Matrix.finrank_comap_weaklyUnobservableStep`:
  `invertibilityIndex A B C (k + 1) = m - Module.finrank K (Submodule.comap B.mulVecLin
  (weaklyUnobservableStep A B C 0 (k + 1)))`.
- `Matrix.invertibilityIndex_eq_of_le`: stabilization `invertibilityIndex A B C k =
  invertibilityIndex A B C n` for `n ≤ k`.
- `Matrix.isInvertibleMimoSystem_transpose_iff`: invariance of `IsInvertibleMimoSystem` under
  duality `(A, B, C) ↦ (Aᵀ, Cᵀ, Bᵀ)`.
- `Matrix.isInvertibleMimoSystem_iff_invertibilityIndex_eq`: Sain–Massey criterion over any infinite
  field `K`.
- `Matrix.invertibilityIndex_eq_of_hasRegularRelativeDegree`: every system with regular relative
  degree satisfies `invertibilityIndex A B C n = m`.
- `Matrix.hasMimoRowRelativeDegree_add_mul_left_iff`,
  `Matrix.hasMimoRelativeDegree_add_mul_left_iff`, `Matrix.mimoCouplingMatrix_add_mul_left`,
  `Matrix.hasRegularRelativeDegreeWith_add_mul_left_iff`,
  `Matrix.hasRegularRelativeDegree_add_mul_left_iff`: invariance of relative degrees and regular
  relative degree under state feedback `A ↦ A + B * Kf`.

## References

* Shida Cao, Bin Zhou, Guang-Ren Duan, *Determination of the output injection of invertible
  linear systems for guaranteeing a regular relative degree*, arXiv:2609.20018 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Polynomial

/-! ### Part 1: Monotonicity and Geometric Weakly-Unobservable Characterization -/

section WeaklyUnobservableDrop

/-- Monotonicity of the invertibility index sequence `i ↦ invertibilityIndex A B C i`. -/
theorem invertibilityIndex_mono {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    Monotone (invertibilityIndex A B C) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases k with _ | j
  · rw [invertibilityIndex_zero]; exact Nat.zero_le _
  · simp only [invertibilityIndex_succ, invertibilityMatrix_def]
    exact rank_sub_skewLowerBlockHankel_mono (fun t ↦ C * A ^ t * B) (Nat.le_succ j)

private lemma mem_weaklyUnobservableStep_iff_exists_traj {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (t : ℕ) (x : Fin n → K) :
    x ∈ weaklyUnobservableStep A B C 0 t ↔
      ∃ (u : ℕ → Fin m → K) (y : ℕ → Fin n → K),
        y 0 = x ∧ (∀ s < t, C *ᵥ y s = 0) ∧
          (∀ s < t - 1, y (s + 1) = A *ᵥ y s + B *ᵥ u s) := by
  induction t generalizing x with
  | zero =>
    simp only [weaklyUnobservableStep_zero, Submodule.mem_top, Nat.not_lt_zero, Nat.zero_sub,
      false_implies, implies_true, true_and, true_iff]
    exact ⟨fun _ ↦ 0, fun _ ↦ x, rfl, trivial⟩
  | succ t ih =>
    rw [weaklyUnobservableStep_succ, mem_outputNullingPreimage_iff]
    simp only [Matrix.zero_mulVec, add_zero]
    rcases t with _ | t'
    · simp only [weaklyUnobservableStep_zero, Submodule.mem_top, true_and, Nat.add_sub_cancel,
        Nat.not_lt_zero, false_implies, implies_true, and_true]
      constructor
      · rintro ⟨_, hCx⟩
        exact ⟨fun _ ↦ 0, fun _ ↦ x, rfl, fun s hs ↦ by
          obtain rfl : s = 0 := by omega
          exact hCx⟩
      · rintro ⟨u, y, rfl, hCy⟩
        exact ⟨0, hCy 0 Nat.zero_lt_one⟩
    · constructor
      · rintro ⟨u₀, hx', hCx⟩
        obtain ⟨u', y', hy'0, hCy', hy'step⟩ := (ih (A *ᵥ x + B *ᵥ u₀)).mp hx'
        let u : ℕ → Fin m → K := fun s ↦ Nat.casesOn s u₀ u'
        let y : ℕ → Fin n → K := fun s ↦ Nat.casesOn s x y'
        refine ⟨u, y, rfl, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · rcases s with _ | s'
          · exact hCx
          · exact hCy' s' (by omega)
        · rcases s with _ | s'
          · exact hy'0
          · exact hy'step s' (by omega)
      · rintro ⟨u, y, rfl, hCy, hystep⟩
        refine ⟨u 0, (ih (A *ᵥ y 0 + B *ᵥ u 0)).mpr ?_, hCy 0 (Nat.zero_lt_succ _)⟩
        refine ⟨fun s ↦ u (s + 1), fun s ↦ y (s + 1), hystep 0 (by omega),
          fun s hs ↦ hCy (s + 1) (by omega), fun s hs ↦ hystep (s + 1) (by omega)⟩

private lemma traj_eval_eq_sum {n m : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    {t : ℕ} {v₀ : Fin m → K} {u : ℕ → Fin m → K} {y : ℕ → Fin n → K}
    (hy0 : y 0 = B *ᵥ v₀) (hstep : ∀ r < t, y (r + 1) = A *ᵥ y r + B *ᵥ u r)
    {s : ℕ} (hs : s ≤ t) :
    y s = (A ^ s * B) *ᵥ v₀ + ∑ r ∈ Finset.range s, (A ^ (s - 1 - r) * B) *ᵥ u r := by
  induction s with
  | zero => simp [hy0]
  | succ s ih =>
    have ihs := ih (Nat.le_of_succ_le hs)
    rw [hstep s (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) hs), ihs, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', Matrix.mulVec_sum,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul,
      add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
      show s - 1 - r + 1 = s - r by omega]

private lemma invertibilityMatrix_mulVec_eq_traj {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ) (v : Fin (k + 1) × Fin m → K) (p : Fin (k + 1)) :
    (fun a ↦ (invertibilityMatrix A B C (k + 1) *ᵥ v) (p, a)) =
      (C * A ^ p.val * B) *ᵥ (fun j ↦ v (Fin.last k, j)) +
        ∑ r ∈ Finset.range p.val,
          (C * A ^ (p.val - 1 - r) * B) *ᵥ (fun j ↦ v (⟨k - 1 - r, by omega⟩, j)) := by
  ext a
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have hlast :
      (∑ c : Fin m,
          invertibilityMatrix A B C (k + 1) (p, a) (Fin.last k, c) * v (Fin.last k, c)) =
        ((C * A ^ p.val * B) *ᵥ (fun j ↦ v (Fin.last k, j))) a := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hnotlt : ¬ p.val + (Fin.last k).val < k + 1 - 1 := by simp
    have hexp : p.val + (Fin.last k).val + 1 - (k + 1) = p.val := by simp
    simp [invertibilityMatrix_apply]
  have hcast :
      (∑ q : Fin k, ∑ c : Fin m,
        invertibilityMatrix A B C (k + 1) (p, a) (q.castSucc, c) * v (q.castSucc, c)) =
      (∑ r ∈ Finset.range p.val,
        (C * A ^ (p.val - 1 - r) * B) *ᵥ (fun j ↦ v (⟨k - 1 - r, by omega⟩, j))) a := by
    have hfilt :
        (∑ q : Fin k, ∑ c : Fin m,
          invertibilityMatrix A B C (k + 1) (p, a) (q.castSucc, c) * v (q.castSucc, c)) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin k ↦ k ≤ p.val + q.val),
          ((C * A ^ (p.val + q.val - k) * B) *ᵥ (fun j ↦ v (q.castSucc, j))) a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hle : k ≤ p.val + q.val
      · have hnotlt : ¬ p.val + q.val < k + 1 - 1 := by omega
        have hexp : p.val + q.val + 1 - (k + 1) = p.val + q.val - k := by omega
        simp only [hle, ↓reduceIte, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [invertibilityMatrix_apply, Fin.val_castSucc, hnotlt, ↓reduceIte, hexp]
      · simp only [hle, ↓reduceIte]
        exact Finset.sum_eq_zero fun c _ ↦ by
          have hlt : p.val + q.val < k + 1 - 1 := by omega
          simp only [invertibilityMatrix_apply, Fin.val_castSucc, hlt, ↓reduceIte, zero_mul]
    rw [hfilt, Finset.sum_apply]
    refine Finset.sum_bij (fun q _ ↦ k - 1 - q.val)
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact Finset.mem_range.mpr (by have := q.isLt; omega))
      (fun q₁ _ q₂ _ h ↦ Fin.ext (by have := q₁.isLt; have := q₂.isLt; omega))
      (fun r hr ↦ ?_) (fun q _ ↦ ?_)
    · rw [Finset.mem_range] at hr
      have hq_lt : k - 1 - r < k := by have := p.isLt; omega
      refine ⟨⟨k - 1 - r, hq_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp; have := p.isLt; omega⟩, ?_⟩
      dsimp; have := p.isLt; omega
    · have hexp : p.val - 1 - (k - 1 - q.val) = p.val + q.val - k := by have := q.isLt; omega
      have hidx :
          (⟨k - 1 - (k - 1 - q.val), by have := q.isLt; omega⟩ : Fin (k + 1)) = q.castSucc :=
        Fin.ext (by dsimp; have := q.isLt; omega)
      congr 2
      · rw [hexp]
      · ext j; exact congrArg (fun idx : Fin (k + 1) ↦ v (idx, j)) hidx.symm
  rw [hcast, hlast, add_comm, Pi.add_apply]

private lemma matrix_rank_add_finrank_ker {r c : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin r) (Fin c) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = c := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrange : LinearMap.range M.mulVecLin = Submodule.span K (Set.range M.col) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : M.mulVecLin v = ∑ j : Fin c, v j • M.col j := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [hrange, finrank_span_range_col M, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h1
  exact h1

/-- Exact dimension formula for the `(k + 1)`-th invertibility index in terms of the weakly
unobservable subspace iterate `weaklyUnobservableStep A B C 0 (k + 1)`. -/
theorem finrank_comap_weaklyUnobservableStep {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    invertibilityIndex A B C (k + 1) =
      m - Module.finrank K
        (Submodule.comap B.mulVecLin (weaklyUnobservableStep A B C 0 (k + 1))) := by
  let D1 := invertibilityMatrix A B C (k + 1)
  let D0 := invertibilityMatrix A B C k
  let e1 : Fin (k + 1) × Fin m ≃ Fin ((k + 1) * m) := finProdFinEquiv
  let e0 : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  have hker_eq : ∀ (r : ℕ) (e : Fin r × Fin m ≃ Fin (r * m))
      (M : Matrix (Fin r × Fin m) (Fin r × Fin m) K),
      M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = r * m := by
    intro r e M
    let M' := M.reindex e e
    have h1 := matrix_rank_add_finrank_ker M'
    rw [Matrix.rank_reindex] at h1
    let eqv : LinearMap.ker M.mulVecLin ≃ₗ[K] LinearMap.ker M'.mulVecLin :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v ∘ e.symm, by
          rw [LinearMap.mem_ker] at hv ⊢
          ext x
          have hxv := congr_fun hv (e.symm x)
          simpa [M', Matrix.mulVec, dotProduct, ← e.sum_comp] using hxv⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w ∘ e, by
          rw [LinearMap.mem_ker] at hw ⊢
          ext p
          have hpw := congr_fun hw (e p)
          simpa [M', Matrix.mulVec, dotProduct, ← e.sum_comp] using hpw⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext p; simp
        right_inv := fun ⟨_, _⟩ ↦ by ext x; simp
        map_add' := fun _ _ ↦ by ext x; rfl
        map_smul' := fun _ _ ↦ by ext x; rfl }
    rw [← LinearEquiv.finrank_eq eqv] at h1
    exact h1
  have hr1 := hker_eq (k + 1) e1 D1
  have hr0 := hker_eq k e0 D0
  let π : LinearMap.ker D1.mulVecLin →ₗ[K] (Fin m → K) :=
    { toFun := fun v j ↦ v.val (Fin.last k, j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrange : LinearMap.range π =
      Submodule.comap B.mulVecLin (weaklyUnobservableStep A B C 0 (k + 1)) := by
    ext v₀
    rw [LinearMap.mem_range, Submodule.mem_comap, Matrix.mulVecLin_apply,
      mem_weaklyUnobservableStep_iff_exists_traj]
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      let u : ℕ → Fin m → K := fun r ↦
        if hr : r < k then fun j ↦ v (⟨k - 1 - r, by omega⟩, j) else 0
      let y : ℕ → Fin n → K := fun s ↦
        (A ^ s * B) *ᵥ (fun j ↦ v (Fin.last k, j)) +
          ∑ r ∈ Finset.range s, (A ^ (s - 1 - r) * B) *ᵥ u r
      refine ⟨u, y, by simp [y, π], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have hs' : s < k + 1 := hs
        have hzero : (fun a ↦ (D1 *ᵥ v) (⟨s, hs'⟩, a)) = 0 := by
          ext a; exact congr_fun hv (⟨s, hs'⟩, a)
        have hy_eq : C *ᵥ y s = (fun a ↦ (D1 *ᵥ v) (⟨s, hs'⟩, a)) := by
          rw [invertibilityMatrix_mulVec_eq_traj A B C k v ⟨s, hs'⟩]
          simp only [y, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
            ← Matrix.mul_assoc]
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hrk : r < k := lt_of_lt_of_le hr (Nat.le_of_lt_succ hs')
          simp only [u, hrk, ↓reduceDIte]
        rw [hy_eq, hzero]
      · simp only [y]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
          Matrix.mulVec_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
          Matrix.one_mul, add_assoc]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
          show s - r = s - 1 - r + 1 by omega]
    · rintro ⟨u, y, hy0, hCy, hystep⟩
      let v : Fin (k + 1) × Fin m → K := fun (q, j) ↦
        if hq : q.val < k then u (k - 1 - q.val) j else v₀ j
      have hv_last : (fun j ↦ v (Fin.last k, j)) = v₀ := by
        ext j; simp [v]
      have hv : v ∈ LinearMap.ker D1.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext ⟨p, a⟩
        have hstep_full : ∀ r < k, y (r + 1) = A *ᵥ y r + B *ᵥ u r :=
          fun r hr ↦ hystep r (by omega)
        have htr := traj_eval_eq_sum A B hy0 hstep_full (s := p.val) (Nat.le_of_lt_succ p.isLt)
        have hp_zero : C *ᵥ y p.val = 0 := hCy p.val p.isLt
        have htraj := invertibilityMatrix_mulVec_eq_traj A B C k v p
        have hcomp : (fun a ↦ (D1 *ᵥ v) (p, a)) = C *ᵥ y p.val := by
          rw [htraj, htr, hv_last, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
            ← Matrix.mul_assoc]
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hrk : r < k := lt_of_lt_of_le hr (Nat.le_of_lt_succ p.isLt)
          have hsub : k - 1 - (k - 1 - r) = r := by omega
          have hcond : (⟨k - 1 - r, by omega⟩ : Fin (k + 1)).val < k := by dsimp; omega
          simp only [v, hcond, ↓reduceDIte, hsub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        exact congr_fun (hcomp.trans hp_zero) a
      exact ⟨⟨v, hv⟩, hv_last⟩
  have hker : LinearMap.ker π ≃ₗ[K] LinearMap.ker D0.mulVecLin :=
    { toFun := fun ⟨⟨v, hv⟩, hπ⟩ ↦
        ⟨fun (q, c) ↦ v (q.castSucc, c), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
          have hlast0 : ∀ c : Fin m, v (Fin.last k, c) = 0 := fun c ↦ congr_fun hπ c
          ext ⟨p, a⟩
          have hpa := congr_fun hv (p.succ, a)
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_castSucc] at hpa
          have hlast_sum :
              (∑ c : Fin m, D1 (p.succ, a) (Fin.last k, c) * v (Fin.last k, c)) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ by rw [hlast0 c, mul_zero]
          rw [hlast_sum, add_zero] at hpa
          simpa only [D1, D0, invertibilityMatrix_def,
            skewLowerBlockHankel_succ_succ_castSucc, Matrix.mulVec, dotProduct,
            Fintype.sum_prod_type, Pi.zero_apply] using hpa⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨⟨fun (q, c) ↦ if hq : q.val < k then w (⟨q.val, hq⟩, c) else 0, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
          ext ⟨p, a⟩
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
          have hlast_sum :
              (∑ c : Fin m, D1 (p, a) (Fin.last k, c) *
                (if hq : (Fin.last k).val < k then w (⟨(Fin.last k).val, hq⟩, c) else 0)) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ by simp
          rw [hlast_sum, add_zero]
          refine Fin.cases ?_ (fun p' ↦ ?_) p
          · exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun c _ ↦ by
              simp only [D1, invertibilityMatrix_def, skewLowerBlockHankel_succ_zero_castSucc,
                zero_mul]
          · have hp' := congr_fun hw (p', a)
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hp'
            simpa only [D1, D0, invertibilityMatrix_def, skewLowerBlockHankel_succ_succ_castSucc,
              Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Pi.zero_apply] using hp'⟩, by
          ext c; simp [π]⟩
      left_inv := fun ⟨⟨v, hv⟩, hπ⟩ ↦ by
        ext ⟨q, c⟩
        refine Fin.lastCases ?_ (fun q' ↦ ?_) q
        · simpa [π] using (congr_fun hπ c).symm
        · simp
      right_inv := fun ⟨w, _⟩ ↦ by ext ⟨q, c⟩; simp
      map_add' := fun _ _ ↦ by ext ⟨q, c⟩; rfl
      map_smul' := fun _ _ ↦ by ext ⟨q, c⟩; rfl }
  have hfn := LinearMap.finrank_range_add_finrank_ker π
  rw [hrange, LinearEquiv.finrank_eq hker] at hfn
  have hle_m :
      Module.finrank K (Submodule.comap B.mulVecLin (weaklyUnobservableStep A B C 0 (k + 1))) ≤
        m :=
    (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  rw [invertibilityIndex_succ]
  change D1.rank - D0.rank =
    m - Module.finrank K (Submodule.comap B.mulVecLin (weaklyUnobservableStep A B C 0 (k + 1)))
  have hm_mul : (k + 1) * m = k * m + m := by ring
  omega

/-- Stabilization of invertibility indices: `invertibilityIndex A B C k` equals
`invertibilityIndex A B C n` for every `n ≤ k`. -/
theorem invertibilityIndex_eq_of_le {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) {k : ℕ} (hnk : n ≤ k) :
    invertibilityIndex A B C k = invertibilityIndex A B C n := by
  rcases n with _ | n'
  · have hzero : ∀ r : ℕ, invertibilityMatrix A B C r = 0 := by
      intro r
      ext p q
      simp only [invertibilityMatrix_apply, Matrix.zero_apply]
      split_ifs with hlt
      · rfl
      · simp [Matrix.mul_apply]
    rcases k with _ | k'
    · rfl
    · simp only [invertibilityIndex_succ, invertibilityIndex_zero, hzero, Matrix.rank_zero,
        Nat.sub_self]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [finrank_comap_weaklyUnobservableStep A B C k',
      finrank_comap_weaklyUnobservableStep A B C n']
    have hcard : Fintype.card (Fin (n' + 1)) ≤ k' + 1 := by simpa using hnk
    rw [weaklyUnobservableStep_eq_of_card_le hcard, Fintype.card_fin]

end WeaklyUnobservableDrop

/-! ### Part 2: Transpose Duality and the Sain–Massey Invertibility Criterion -/

section SainMassey

private lemma transpose_mimoTransferFunction {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (s : K)
    (hs : IsUnit (s • (1 : Matrix (Fin n) (Fin n) K) - A).det) :
    mimoTransferFunction Aᵀ Cᵀ Bᵀ s = (mimoTransferFunction A B C s)ᵀ := by
  have htr : s • (1 : Matrix (Fin n) (Fin n) K) - Aᵀ =
      (s • (1 : Matrix (Fin n) (Fin n) K) - A)ᵀ := by
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  have hinv : ((s • (1 : Matrix (Fin n) (Fin n) K) - A)ᵀ)⁻¹ =
      ((s • (1 : Matrix (Fin n) (Fin n) K) - A)⁻¹)ᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hs, Matrix.transpose_one]
  rw [mimoTransferFunction_def, mimoTransferFunction_def, htr, hinv, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc]

/-- Invertibility of a square MIMO system is preserved under system transposition
`(A, B, C) ↦ (Aᵀ, Cᵀ, Bᵀ)`. -/
theorem isInvertibleMimoSystem_transpose_iff {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    IsInvertibleMimoSystem Aᵀ Cᵀ Bᵀ ↔ IsInvertibleMimoSystem A B C := by
  rw [isInvertibleMimoSystem_iff, isInvertibleMimoSystem_iff]
  refine exists_congr fun s ↦ ?_
  have hdet : (s • (1 : Matrix (Fin n) (Fin n) K) - Aᵀ).det =
      (s • (1 : Matrix (Fin n) (Fin n) K) - A).det := by
    rw [← Matrix.det_transpose (s • (1 : Matrix (Fin n) (Fin n) K) - A),
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  rw [hdet]
  refine and_congr_right fun hs ↦ ?_
  rw [transpose_mimoTransferFunction A B C s hs, Matrix.det_transpose]

private lemma inv_eq_inv_det_smul_adjugate {n : ℕ} {R : Type*} [Field R]
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0) :
    M⁻¹ = M.det⁻¹ • M.adjugate := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hM, one_smul]

private lemma map_det_eq {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map φ).det = φ M.det :=
  (RingHom.map_det φ M).symm

private lemma map_adjugate_eq {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    M.adjugate.map φ = (M.map φ).adjugate :=
  RingHom.map_adjugate φ M

private lemma charmatrix_eq_X_smul_one_sub {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) :
    Matrix.charmatrix A =
      (Polynomial.X : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X]) - A.map Polynomial.C := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · simp [hij]

private lemma eval_charmatrix {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (s : K) :
    (Matrix.charmatrix A).map (Polynomial.evalRingHom s) =
      s • (1 : Matrix (Fin n) (Fin n) K) - A := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · simp [hij]

private lemma pow_one_sub_map_eq_charmatrix_mul {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    (Polynomial.X ^ d : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X]) - (A ^ d).map Polynomial.C =
      Matrix.charmatrix A *
        ∑ j ∈ Finset.range d,
          (Polynomial.X ^ (d - 1 - j) : K[X]) • ((A ^ j).map Polynomial.C) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul,
      Matrix.mul_add]
    have hmul :
        Matrix.charmatrix A * (A ^ d).map Polynomial.C =
          (Polynomial.X : K[X]) • (A ^ d).map Polynomial.C - (A ^ (d + 1)).map Polynomial.C := by
      rw [charmatrix_eq_X_smul_one_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        ← Matrix.map_mul, ← pow_succ']
    have h1 :
        Matrix.charmatrix A *
            ∑ j ∈ Finset.range d,
              (Polynomial.X ^ (d - j) : K[X]) • ((A ^ j).map Polynomial.C) =
          (Polynomial.X : K[X]) •
            ((Polynomial.X ^ d : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X]) -
              (A ^ d).map Polynomial.C) := by
      have heq :
          (∑ j ∈ Finset.range d,
            (Polynomial.X ^ (d - j) : K[X]) • ((A ^ j).map Polynomial.C)) =
            (Polynomial.X : K[X]) •
              ∑ j ∈ Finset.range d,
                (Polynomial.X ^ (d - 1 - j) : K[X]) • ((A ^ j).map Polynomial.C) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [show d - j = d - 1 - j + 1 by omega, pow_succ', smul_smul]
      rw [heq, Matrix.mul_smul, ih]
    rw [h1, hmul, smul_sub, smul_smul, ← pow_succ']
    abel

private lemma charpoly_smul_one_eq_charmatrix_mul {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) :
    A.charpoly • (1 : Matrix (Fin n) (Fin n) K[X]) =
      Matrix.charmatrix A *
        ∑ d ∈ Finset.range (A.charpoly.natDegree + 1),
          Polynomial.C (A.charpoly.coeff d) •
            ∑ j ∈ Finset.range d,
              (Polynomial.X ^ (d - 1 - j) : K[X]) • ((A ^ j).map Polynomial.C) := by
  have hsum :
      (∑ d ∈ Finset.range (A.charpoly.natDegree + 1),
        Polynomial.C (A.charpoly.coeff d) •
          ((Polynomial.X ^ d : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X]) -
            (A ^ d).map Polynomial.C)) =
        A.charpoly • (1 : Matrix (Fin n) (Fin n) K[X]) := by
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    have hp : (∑ d ∈ Finset.range (A.charpoly.natDegree + 1),
        Polynomial.C (A.charpoly.coeff d) * Polynomial.X ^ d) = A.charpoly := by
      conv_rhs => rw [A.charpoly.as_sum_range]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    have hA : (∑ d ∈ Finset.range (A.charpoly.natDegree + 1),
        Polynomial.C (A.charpoly.coeff d) • ((A ^ d).map Polynomial.C)) = 0 := by
      have hae : (∑ d ∈ Finset.range (A.charpoly.natDegree + 1),
          A.charpoly.coeff d • A ^ d) = 0 := by
        simpa [Polynomial.aeval_eq_sum_range, smul_eq_mul, Algebra.algebraMap_eq_smul_one] using
          Matrix.aeval_self_charpoly A
      have hmap :
          (∑ d ∈ Finset.range (A.charpoly.natDegree + 1),
            Polynomial.C (A.charpoly.coeff d) • ((A ^ d).map Polynomial.C)) =
            (∑ d ∈ Finset.range (A.charpoly.natDegree + 1),
              A.charpoly.coeff d • A ^ d).map Polynomial.C := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum,
          map_mul]
      rw [hmap, hae]
      ext i j; simp
    rw [hp, hA, sub_zero]
  rw [← hsum]
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.mul_smul, ← pow_one_sub_map_eq_charmatrix_mul A d]

private noncomputable def transferNumerator {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin m) K[X] :=
  C.map Polynomial.C * Matrix.adjugate (Matrix.charmatrix A) * B.map Polynomial.C

private lemma map_transferNumerator_eval {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (s : K)
    (hs : (s • (1 : Matrix (Fin n) (Fin n) K) - A).det ≠ 0) :
    ((transferNumerator A B C).map (Polynomial.evalRingHom s)).det =
      (s • (1 : Matrix (Fin n) (Fin n) K) - A).det ^ m *
        (mimoTransferFunction A B C s).det := by
  have hmap : (transferNumerator A B C).map (Polynomial.evalRingHom s) =
      (s • (1 : Matrix (Fin n) (Fin n) K) - A).det • mimoTransferFunction A B C s := by
    have hcomp : ∀ r c : ℕ, ∀ (M : Matrix (Fin r) (Fin c) K),
        (M.map Polynomial.C).map (Polynomial.evalRingHom s) = M := by
      intro r c M; ext i j; simp
    rw [transferNumerator, Matrix.map_mul, Matrix.map_mul, hcomp, hcomp, map_adjugate_eq,
      eval_charmatrix]
    rw [mimoTransferFunction_def]
    simp only [inv_eq_inv_det_smul_adjugate _ hs, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ hs, one_smul]
  rw [hmap, Matrix.det_smul, Fintype.card_fin]

private lemma isInvertibleMimoSystem_iff_transferNumerator_det_ne_zero {n m : ℕ} {K : Type*}
    [Field K] [Infinite K] (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    IsInvertibleMimoSystem A B C ↔ (transferNumerator A B C).det ≠ 0 := by
  classical
  rw [isInvertibleMimoSystem_iff]
  constructor
  · rintro ⟨s, hs, hGs⟩
    have hdet : ((transferNumerator A B C).map (Polynomial.evalRingHom s)).det ≠ 0 := by
      rw [map_transferNumerator_eval A B C s hs.ne_zero]
      exact mul_ne_zero (pow_ne_zero m hs.ne_zero) hGs.ne_zero
    rw [map_det_eq] at hdet
    intro h0
    rw [h0, map_zero] at hdet
    exact hdet rfl
  · intro hdet
    have hp : A.charpoly * (transferNumerator A B C).det ≠ 0 :=
      mul_ne_zero (Matrix.charpoly_monic A).ne_zero hdet
    obtain ⟨s, hs_not_root⟩ := Infinite.exists_notMem_finset
      (A.charpoly * (transferNumerator A B C).det).roots.toFinset
    have hs_eval : (A.charpoly * (transferNumerator A B C).det).eval s ≠ 0 := by
      intro h0
      exact hs_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0))
    rw [Polynomial.eval_mul, mul_ne_zero_iff] at hs_eval
    have hchar_s : (s • (1 : Matrix (Fin n) (Fin n) K) - A).det = A.charpoly.eval s := by
      rw [← eval_charmatrix A s, map_det_eq]
      rfl
    have hs_det : IsUnit (s • (1 : Matrix (Fin n) (Fin n) K) - A).det :=
      Ne.isUnit (hchar_s.symm ▸ hs_eval.1)
    have hNs : ((transferNumerator A B C).map (Polynomial.evalRingHom s)).det ≠ 0 := by
      rw [map_det_eq]
      exact hs_eval.2
    rw [map_transferNumerator_eval A B C s hs_det.ne_zero] at hNs
    exact ⟨s, hs_det, Ne.isUnit (right_ne_zero_of_mul hNs)⟩

private lemma exists_poly_kernel_of_det_eq_zero {m : ℕ} {K : Type*} [Field K]
    (N : Matrix (Fin m) (Fin m) K[X]) (hdet : N.det = 0) :
    ∃ v : Fin m → K[X], v ≠ 0 ∧ N *ᵥ v = 0 := by
  classical
  let R := FractionRing K[X]
  let toR : K[X] →+* R := algebraMap K[X] R
  have hdetR : (N.map toR).det = 0 := by rw [map_det_eq, hdet, map_zero]
  have hnotinj : ¬ Function.Injective (N.map toR).mulVecLin := by
    intro hinj
    have hsurj : Function.Surjective (N.map toR).mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    choose B_col hB using fun j : Fin m ↦ hsurj (Pi.single j (1 : R))
    let B_mat : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ B_col j i
    have hmul : (N.map toR) * B_mat = 1 := by
      ext i j
      have hij := congr_fun (hB j) i
      simpa [B_mat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hij
    have hdet1 := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, hdetR, zero_mul, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  obtain ⟨w, hne0⟩ : ∃ w : Fin m → R, w ≠ 0 ∧ (N.map toR) *ᵥ w = 0 := by
    by_contra hnone
    push Not at hnone
    apply hnotinj
    intro w₁ w₂ heq
    by_contra hne
    have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmul0 : (N.map toR) *ᵥ (w₁ - w₂) = 0 := by
      rw [Matrix.mulVec_sub]
      change (N.map toR).mulVecLin w₁ - (N.map toR).mulVecLin w₂ = 0
      rw [heq, sub_self]
    exact hnone (w₁ - w₂) hsub hmul0
  rcases hne0 with ⟨hw_ne0, hw_mul⟩
  choose pair hden using fun i : Fin m ↦
    IsLocalization.mk'_surjective (nonZeroDivisors K[X]) (w i)
  let num : Fin m → K[X] := fun i ↦ (pair i).1
  let den : Fin m → nonZeroDivisors K[X] := fun i ↦ (pair i).2
  let D : K[X] := ∏ i : Fin m, (den i : K[X])
  have hD_ne0 : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ mem_nonZeroDivisors_iff_ne_zero.mp (den i).property
  let v : Fin m → K[X] := fun i ↦ num i * ∏ j ∈ Finset.univ.erase i, (den j : K[X])
  have hv_rel : ∀ i : Fin m, toR (v i) = toR D * w i := by
    intro i
    rw [← hden i]
    dsimp only
    rw [IsFractionRing.mk'_eq_div]
    have hden_i : toR (den i : K[X]) ≠ 0 := by
      intro h0
      exact (mem_nonZeroDivisors_iff_ne_zero.mp (den i).property)
        (IsFractionRing.injective K[X] R (h0.trans (map_zero toR).symm))
    have hD_split : D = (den i : K[X]) * ∏ j ∈ Finset.univ.erase i, (den j : K[X]) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (den j : K[X])) (Finset.mem_univ i)).symm
    rw [hD_split, map_mul, map_mul]
    field_simp [hden_i]
    dsimp only [toR, num, den]
    ring
  refine ⟨v, fun hv0 ↦ hw_ne0 ?_, ?_⟩
  · funext i
    have h0 := hv_rel i
    rw [hv0, Pi.zero_apply, map_zero] at h0
    have htoRD : toR D ≠ 0 := by
      intro hd
      exact hD_ne0 (IsFractionRing.injective K[X] R (hd.trans (map_zero toR).symm))
    exact (mul_eq_zero.mp h0.symm).resolve_left htoRD
  · funext i
    apply IsFractionRing.injective K[X] R
    have h1 : toR ((N *ᵥ v) i) = ((N.map toR) *ᵥ (fun j ↦ toR (v j))) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [h1, Pi.zero_apply, map_zero]
    have h2 : (fun j ↦ toR (v j)) = toR D • w := by
      funext j; exact hv_rel j
    rw [h2, Matrix.mulVec_smul, hw_mul, Pi.smul_apply, Pi.zero_apply, smul_zero]

private lemma comap_weaklyUnobservableSubspace_eq_bot_of_det_ne_zero {n m : ℕ} {K : Type*}
    [Field K] (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (hdet : (transferNumerator A B C).det ≠ 0) :
    Submodule.comap B.mulVecLin (weaklyUnobservableSubspace A B C 0) = ⊥ := by
  rw [eq_bot_iff]
  intro u₀ hu₀
  rw [Submodule.mem_comap, Matrix.mulVecLin_apply] at hu₀
  have hinvV : weaklyUnobservableSubspace A B C 0 ≤
      outputNullingPreimage A B C 0 (weaklyUnobservableSubspace A B C 0) :=
    (outputNullingPreimage_weaklyUnobservableSubspace A B C 0).symm.le
  obtain ⟨F, hF⟩ := isOutputNullingControlledInvariant_iff_exists_friend.mp hinvV
  let A_F := A + B * F
  have hAF_pow : ∀ k : ℕ, (A_F ^ k) *ᵥ (B *ᵥ u₀) ∈ weaklyUnobservableSubspace A B C 0 ∧
      C *ᵥ ((A_F ^ k) *ᵥ (B *ᵥ u₀)) = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.one_mulVec]
      exact ⟨hu₀, by simpa using (hF _ hu₀).2⟩
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hx := hF _ ih.1
      have hx1 : A_F *ᵥ ((A_F ^ k) *ᵥ (B *ᵥ u₀)) ∈ weaklyUnobservableSubspace A B C 0 := hx.1
      exact ⟨hx1, by simpa using (hF _ hx1).2⟩
  let R := FractionRing K[X]
  let toR : K[X] →+* R := algebraMap K[X] R
  let f : K →+* R := toR.comp Polynomial.C
  let xR : R := toR Polynomial.X
  let A_R := A.map f
  let B_R := B.map f
  let C_R := C.map f
  let F_R := F.map f
  let AF_R := A_F.map f
  let M_R : Matrix (Fin n) (Fin n) R := xR • 1 - A_R
  let MF_R : Matrix (Fin n) (Fin n) R := xR • 1 - AF_R
  have hMR_det : M_R.det ≠ 0 := by
    have heq : M_R = (Matrix.charmatrix A).map toR := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [M_R, A_R, xR, f, Matrix.charmatrix_apply_eq]
      · simp [M_R, A_R, f, hij]
    rw [heq, map_det_eq]
    intro h0
    exact (Matrix.charpoly_monic A).ne_zero
      (IsFractionRing.injective K[X] R (h0.trans (map_zero toR).symm))
  have hMFR_det : MF_R.det ≠ 0 := by
    have heq : MF_R = (Matrix.charmatrix A_F).map toR := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [MF_R, AF_R, xR, f, Matrix.charmatrix_apply_eq]
      · simp [MF_R, AF_R, f, hij]
    rw [heq, map_det_eq]
    intro h0
    exact (Matrix.charpoly_monic A_F).ne_zero
      (IsFractionRing.injective K[X] R (h0.trans (map_zero toR).symm))
  let x_vecR : Fin n → R := MF_R⁻¹ *ᵥ (B_R *ᵥ (f ∘ u₀))
  have hCR_x : C_R *ᵥ x_vecR = 0 := by
    let H_poly : Matrix (Fin n) (Fin n) K[X] :=
      ∑ d ∈ Finset.range (A_F.charpoly.natDegree + 1),
        Polynomial.C (A_F.charpoly.coeff d) •
          ∑ j ∈ Finset.range d,
            (Polynomial.X ^ (d - 1 - j) : K[X]) • ((A_F ^ j).map Polynomial.C)
    have hMFR_map : (Matrix.charmatrix A_F).map toR = MF_R := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [MF_R, AF_R, xR, f, Matrix.charmatrix_apply_eq]
      · simp [MF_R, AF_R, f, hij]
    have hmul : toR A_F.charpoly • (1 : Matrix (Fin n) (Fin n) R) = MF_R * H_poly.map toR := by
      have h1 := congrArg (Matrix.map · toR) (charpoly_smul_one_eq_charmatrix_mul A_F)
      rw [Matrix.map_mul, hMFR_map] at h1
      rw [← h1]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hchar_ne0 : toR A_F.charpoly ≠ 0 := by
      intro h0
      exact (Matrix.charpoly_monic A_F).ne_zero
        (IsFractionRing.injective K[X] R (h0.trans (map_zero toR).symm))
    have hinv_eq : MF_R⁻¹ = (toR A_F.charpoly)⁻¹ • H_poly.map toR := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_smul, ← hmul, smul_smul, inv_mul_cancel₀ hchar_ne0, one_smul]
    rw [show x_vecR = (toR A_F.charpoly)⁻¹ • (H_poly.map toR *ᵥ (B_R *ᵥ (f ∘ u₀))) by
      simp only [x_vecR, hinv_eq, Matrix.smul_mulVec]]
    rw [Matrix.mulVec_smul]
    suffices h : C_R *ᵥ (H_poly.map toR *ᵥ (B_R *ᵥ (f ∘ u₀))) = 0 by
      rw [h, smul_zero]
    have hH_eq : H_poly.map toR =
        ∑ d ∈ Finset.range (A_F.charpoly.natDegree + 1),
          f (A_F.charpoly.coeff d) •
            ∑ j ∈ Finset.range d, xR ^ (d - 1 - j) • ((A_F ^ j).map f) := by
      ext a b
      simp only [H_poly, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [f, xR, RingHom.comp_apply]
    rw [hH_eq, Matrix.sum_mulVec, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.sum_mulVec, Matrix.mulVec_sum,
      Finset.sum_eq_zero fun j _ ↦ ?_, smul_zero]
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
    have hstep0 :
        C_R *ᵥ (((A_F ^ j).map f) *ᵥ (B_R *ᵥ (f ∘ u₀))) = 0 := by
      have heq :
          C_R *ᵥ (((A_F ^ j).map f) *ᵥ (B_R *ᵥ (f ∘ u₀))) =
            f ∘ (C *ᵥ ((A_F ^ j) *ᵥ (B *ᵥ u₀))) := by
        calc C_R *ᵥ (((A_F ^ j).map f) *ᵥ (B_R *ᵥ (f ∘ u₀)))
            = (C_R * (A_F ^ j).map f * B_R) *ᵥ (f ∘ u₀) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = ((C * A_F ^ j * B).map f) *ᵥ (f ∘ u₀) := by
              simp only [C_R, B_R, Matrix.map_mul]
          _ = f ∘ ((C * A_F ^ j * B) *ᵥ u₀) := by
              ext a
              simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
          _ = f ∘ (C *ᵥ ((A_F ^ j) *ᵥ (B *ᵥ u₀))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [heq, (hAF_pow j).2]
      ext a; simp
    rw [hstep0, smul_zero]
  have hrel : M_R *ᵥ x_vecR = B_R *ᵥ (f ∘ u₀ + F_R *ᵥ x_vecR) := by
    have h1 : MF_R *ᵥ x_vecR = B_R *ᵥ (f ∘ u₀) := by
      calc MF_R *ᵥ x_vecR
          = (MF_R * MF_R⁻¹) *ᵥ (B_R *ᵥ (f ∘ u₀)) := by
            simp only [x_vecR, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = B_R *ᵥ (f ∘ u₀) := by
            rw [Matrix.mul_nonsing_inv _ (Ne.isUnit hMFR_det), Matrix.one_mulVec]
    have hMF_split : MF_R = M_R - B_R * F_R := by
      ext i j
      simp only [MF_R, M_R, AF_R, A_F, A_R, B_R, F_R, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum, map_mul]
      ring
    rw [hMF_split, Matrix.sub_mulVec, sub_eq_iff_eq_add] at h1
    rw [h1, Matrix.mulVec_add]
    congr 1
    rw [← Matrix.mulVec_mulVec]
  let G_R := C_R * M_R⁻¹ * B_R
  have hGR_det : G_R.det ≠ 0 := by
    have hNR_eq : (transferNumerator A B C).map toR = M_R.det • G_R := by
      have hMR_map : (Matrix.charmatrix A).map toR = M_R := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [M_R, A_R, xR, f, Matrix.charmatrix_apply_eq]
        · simp [M_R, A_R, f, hij]
      have hc : ∀ r c : ℕ, ∀ (X : Matrix (Fin r) (Fin c) K),
          (X.map Polynomial.C).map toR = X.map f := by
        intro r c X; ext i j; rfl
      rw [transferNumerator, Matrix.map_mul, Matrix.map_mul, hc, hc, map_adjugate_eq, hMR_map]
      dsimp only [G_R]
      rw [inv_eq_inv_det_smul_adjugate _ hMR_det]
      simp [C_R, B_R, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hMR_det]
    have hdetNR : ((transferNumerator A B C).map toR).det ≠ 0 := by
      rw [map_det_eq]
      intro h0
      exact hdet (IsFractionRing.injective K[X] R (h0.trans (map_zero toR).symm))
    rw [hNR_eq, Matrix.det_smul] at hdetNR
    exact right_ne_zero_of_mul hdetNR
  have hG_mul : G_R *ᵥ (f ∘ u₀ + F_R *ᵥ x_vecR) = 0 := by
    calc
      G_R *ᵥ (f ∘ u₀ + F_R *ᵥ x_vecR)
          = C_R *ᵥ (M_R⁻¹ *ᵥ (B_R *ᵥ (f ∘ u₀ + F_R *ᵥ x_vecR))) := by
            simp only [G_R, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = C_R *ᵥ (M_R⁻¹ *ᵥ (M_R *ᵥ x_vecR)) := by rw [← hrel]
      _ = C_R *ᵥ x_vecR := by
            have hinv : M_R⁻¹ *ᵥ (M_R *ᵥ x_vecR) = x_vecR := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hMR_det),
                Matrix.one_mulVec]
            rw [hinv]
      _ = 0 := hCR_x
  have hzero_vec : f ∘ u₀ + F_R *ᵥ x_vecR = 0 := by
    have hinj : Function.Injective G_R.mulVec :=
      Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det (A := G_R)).mpr (Ne.isUnit hGR_det))
    exact hinj (hG_mul.trans (Matrix.mulVec_zero G_R).symm)
  have hx0 : x_vecR = 0 := by
    have hMx : M_R *ᵥ x_vecR = 0 := by
      rw [hrel, hzero_vec, Matrix.mulVec_zero]
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det (A := M_R)).mpr (Ne.isUnit hMR_det))
      (hMx.trans (Matrix.mulVec_zero M_R).symm)
  rw [hx0, Matrix.mulVec_zero, add_zero] at hzero_vec
  ext i
  have hf_inj : Function.Injective f :=
    (IsFractionRing.injective K[X] R).comp Polynomial.C_injective
  exact hf_inj (by simpa using congr_fun hzero_vec i)

private lemma coeff_finset_sum {ι K : Type*} [Semiring K]
    (s : Finset ι) (g : ι → K[X]) (k : ℕ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ _ => simp [Finset.sum_cons]

private lemma coeff_X_mul_of_pos {K : Type*} [Semiring K] (p : K[X]) {k : ℕ} (hk : 0 < k) :
    (Polynomial.X * p).coeff k = p.coeff (k - 1) := by
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k' => simp [Polynomial.coeff_X_mul]

private lemma transferNumerator_det_ne_zero_of_comap_eq_bot {n m : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K)
    (hbot : Submodule.comap B.mulVecLin (weaklyUnobservableSubspace A B C 0) = ⊥) :
    (transferNumerator A B C).det ≠ 0 := by
  classical
  by_contra hdet
  obtain ⟨v, hv_ne0, hv_mul⟩ := exists_poly_kernel_of_det_eq_zero (transferNumerator A B C) hdet
  let x_vec : Fin n → K[X] :=
    Matrix.adjugate (Matrix.charmatrix A) *ᵥ ((B.map Polynomial.C) *ᵥ v)
  have hCx : (C.map Polynomial.C) *ᵥ x_vec = 0 := by
    simp only [x_vec, transferNumerator, Matrix.mul_assoc, Matrix.mulVec_mulVec] at hv_mul ⊢
    exact hv_mul
  have hcharm : Matrix.charmatrix A *ᵥ x_vec = A.charpoly • ((B.map Polynomial.C) *ᵥ v) := by
    rw [show x_vec = Matrix.adjugate (Matrix.charmatrix A) *ᵥ ((B.map Polynomial.C) *ᵥ v) from rfl,
      Matrix.mulVec_mulVec, Matrix.mul_adjugate]
    change (A.charpoly • (1 : Matrix (Fin n) (Fin n) K[X])) *ᵥ ((B.map Polynomial.C) *ᵥ v) = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  let d : ℕ := Finset.univ.sup fun i : Fin m ↦ (v i).natDegree
  have hv_coeff_gt : ∀ (i : Fin m) (k : ℕ), d < k → (v i).coeff k = 0 := by
    intro i k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin m ↦ (v j).natDegree) (Finset.mem_univ i)) hk)
  let u₀ : Fin m → K := fun i ↦ (v i).coeff d
  have hu₀_ne0 : u₀ ≠ 0 := by
    intro hu0
    apply hv_ne0
    funext i
    rw [Pi.zero_apply]
    by_contra hvi
    have hmem : Finset.Nonempty (Finset.univ : Finset (Fin m)) := ⟨i, Finset.mem_univ i⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m)) hmem
      (fun j ↦ (v j).natDegree)
    have hvi₀ : v i₀ ≠ 0 := by
      intro h0
      have hdeg0 : (v i₀).natDegree = 0 := by simp [h0]
      have hdeg_i : (v i).natDegree ≤ 0 := by
        rw [← hdeg0, ← hi₀]
        exact Finset.le_sup (f := fun j : Fin m ↦ (v j).natDegree) (Finset.mem_univ i)
      have hc0 := congr_fun hu0 i
      simp only [u₀, Pi.zero_apply] at hc0
      have hd0 : d = 0 := by dsimp only [d]; rw [hi₀, hdeg0]
      rw [hd0] at hc0
      apply hvi
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      rcases k with _ | k'
      · exact hc0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hlead : (v i₀).coeff d = (v i₀).leadingCoeff := by
      dsimp only [d]; rw [hi₀]; rfl
    exact (Polynomial.leadingCoeff_ne_zero.mpr hvi₀) (hlead.symm.trans (congr_fun hu0 i₀))
  have hBv_gt : ∀ (i : Fin n) (k : ℕ), d < k → (((B.map Polynomial.C) *ᵥ v) i).coeff k = 0 := by
    intro i k hk
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, coeff_finset_sum,
      Polynomial.coeff_C_mul]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hv_coeff_gt j k hk, mul_zero]
  have hrhs_gt : ∀ (i : Fin n) (k : ℕ), n + d < k →
      ((A.charpoly • ((B.map Polynomial.C) *ᵥ v)) i).coeff k = 0 := by
    intro i k hk
    change (A.charpoly * ((B.map Polynomial.C) *ᵥ v) i).coeff k = 0
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : n < p.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact h1), zero_mul]
    · have h2 : d < p.2 := by omega
      rw [hBv_gt i p.2 h2, mul_zero]
  have hx_ge : ∀ (i : Fin n) (k : ℕ), n + d ≤ k → (x_vec i).coeff k = 0 := by
    by_contra hne
    push Not at hne
    let Nmax : ℕ := Finset.univ.sup fun i : Fin n ↦ (x_vec i).natDegree
    have hge_N : ∃ i : Fin n, n + d ≤ (x_vec i).natDegree := by
      rcases hne with ⟨i, k, hk, hcoeff⟩
      exact ⟨i, hk.trans (Polynomial.le_natDegree_of_ne_zero hcoeff)⟩
    obtain ⟨i₀, hi₀⟩ := hge_N
    have hN_ge : n + d ≤ Nmax :=
      hi₀.trans (Finset.le_sup (f := fun j : Fin n ↦ (x_vec j).natDegree) (Finset.mem_univ i₀))
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) hne_univ
      (fun j ↦ (x_vec j).natDegree)
    have hxj0 : x_vec j₀ ≠ 0 := by
      intro h0
      simp only [h0, Polynomial.natDegree_zero] at hj₀
      omega
    have hlhs := congr_fun hcharm j₀
    have hcoeff_lhs := congr_arg (fun p : K[X] ↦ p.coeff (Nmax + 1)) hlhs
    have hLHS_val :
        ((Matrix.charmatrix A *ᵥ x_vec) j₀).coeff (Nmax + 1) = (x_vec j₀).coeff Nmax := by
      rw [charmatrix_eq_X_smul_one_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Polynomial.coeff_sub, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_X_mul]
      have hA_coeff : ((A.map Polynomial.C *ᵥ x_vec) j₀).coeff (Nmax + 1) = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, coeff_finset_sum,
          Polynomial.coeff_C_mul]
        exact Finset.sum_eq_zero fun r _ ↦ by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt
              (Finset.le_sup (f := fun j : Fin n ↦ (x_vec j).natDegree) (Finset.mem_univ r))
              (Nat.lt_succ_self Nmax)),
            mul_zero]
      rw [hA_coeff, sub_zero]
    rw [hLHS_val, hrhs_gt j₀ (Nmax + 1) (by omega)] at hcoeff_lhs
    have hlead : (x_vec j₀).coeff Nmax = (x_vec j₀).leadingCoeff := by
      dsimp only [Nmax]; rw [hj₀]; rfl
    exact (Polynomial.leadingCoeff_ne_zero.mpr hxj0) (hlead.symm.trans hcoeff_lhs)
  have hchar_coeff_top : ∀ j : Fin m, (A.charpoly * v j).coeff (n + d) = u₀ j := by
    intro j
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (n, d)]
    · have hdeg : A.charpoly.natDegree = n :=
        (Matrix.charpoly_natDegree_eq_dim A).trans (Fintype.card_fin n)
      have hmon : A.charpoly.coeff n = 1 := by
        conv_lhs => arg 2; rw [← hdeg]
        exact (Matrix.charpoly_monic A).leadingCoeff
      rw [hmon, one_mul]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : n < p.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact h1), zero_mul]
      · have h2 : d < p.2 := by
          by_contra hle
          have hp1 : p.1 = n := by omega
          have hp2 : p.2 = d := by omega
          exact hne (Prod.ext hp1 hp2)
        rw [hv_coeff_gt j p.2 h2, mul_zero]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (rfl : n + d = n + d)) hmem
  let y : ℕ → Fin n → K := fun t i ↦
    if t < n + d then (x_vec i).coeff (n + d - 1 - t) else 0
  let u_step : ℕ → Fin m → K := fun t j ↦
    if t < n + d - 1 then (A.charpoly * v j).coeff (n + d - 1 - t) else 0
  have hy0 : y 0 = B *ᵥ u₀ := by
    ext i
    have h1 := congr_arg (fun p : K[X] ↦ p.coeff (n + d)) (congr_fun hcharm i)
    have hLHS : ((Matrix.charmatrix A *ᵥ x_vec) i).coeff (n + d) = y 0 i := by
      rw [charmatrix_eq_X_smul_one_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Polynomial.coeff_sub, Pi.smul_apply, smul_eq_mul,
        coeff_X_mul_of_pos _ (by omega)]
      have hA_coeff : ((A.map Polynomial.C *ᵥ x_vec) i).coeff (n + d) = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, coeff_finset_sum,
          Polynomial.coeff_C_mul]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [hx_ge r (n + d) le_rfl, mul_zero]
      simp [y, hA_coeff, show n + d - 1 - 0 = n + d - 1 by omega, show 0 < n + d by omega]
    have hRHS : ((A.charpoly • ((B.map Polynomial.C) *ᵥ v)) i).coeff (n + d) = (B *ᵥ u₀) i := by
      change (A.charpoly * ((B.map Polynomial.C) *ᵥ v) i).coeff (n + d) = (B *ᵥ u₀) i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, coeff_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, Polynomial.coeff_C_mul, hchar_coeff_top]
    rw [hLHS, hRHS] at h1
    exact h1
  have hCy : ∀ t : ℕ, C *ᵥ y t = 0 := by
    intro t
    ext a
    by_cases ht : t < n + d
    · have hc := congr_arg (fun p : K[X] ↦ p.coeff (n + d - 1 - t)) (congr_fun hCx a)
      simpa only [y, ht, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.map_apply,
        coeff_finset_sum, Polynomial.coeff_C_mul, Pi.zero_apply, Polynomial.coeff_zero] using hc
    · simp only [y, ht, ↓reduceIte, Matrix.mulVec, dotProduct, mul_zero, Finset.sum_const_zero,
        Pi.zero_apply]
  have hystep : ∀ t < n - 1, y (t + 1) = A *ᵥ y t + B *ᵥ u_step t := by
    intro t ht
    have ht_nd : t < n + d - 1 := by omega
    have hc := fun i : Fin n ↦
      congr_arg (fun p : K[X] ↦ p.coeff (n + d - 1 - t)) (congr_fun hcharm i)
    ext i
    have hci := hc i
    have hLHS : ((Matrix.charmatrix A *ᵥ x_vec) i).coeff (n + d - 1 - t) =
        y (t + 1) i - (A *ᵥ y t) i := by
      rw [charmatrix_eq_X_smul_one_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Polynomial.coeff_sub, Pi.smul_apply, smul_eq_mul,
        coeff_X_mul_of_pos _ (by omega)]
      have hy_succ : (x_vec i).coeff (n + d - 1 - t - 1) = y (t + 1) i := by
        have hlt1 : t + 1 < n + d := by omega
        simp only [y, hlt1, ↓reduceIte, show n + d - 1 - (t + 1) = n + d - 1 - t - 1 by omega]
      have hA_val : ((A.map Polynomial.C *ᵥ x_vec) i).coeff (n + d - 1 - t) = (A *ᵥ y t) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, coeff_finset_sum,
          Polynomial.coeff_C_mul, y, show t < n + d by omega, ↓reduceIte]
      rw [hy_succ, hA_val]
    have hRHS : ((A.charpoly • ((B.map Polynomial.C) *ᵥ v)) i).coeff (n + d - 1 - t) =
        (B *ᵥ u_step t) i := by
      change (A.charpoly * ((B.map Polynomial.C) *ᵥ v) i).coeff (n + d - 1 - t) = (B *ᵥ u_step t) i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, coeff_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      simp [u_step, ht_nd]
    rw [hLHS, hRHS, sub_eq_iff_eq_add, add_comm ((B *ᵥ u_step t) i) ((A *ᵥ y t) i)] at hci
    exact hci
  have hmem_step : B *ᵥ u₀ ∈ weaklyUnobservableStep A B C 0 n :=
    (mem_weaklyUnobservableStep_iff_exists_traj A B C n (B *ᵥ u₀)).mpr
      ⟨u_step, y, hy0, fun s _ ↦ hCy s, fun s hs ↦ hystep s hs⟩
  have hcard : weaklyUnobservableStep A B C 0 n = weaklyUnobservableSubspace A B C 0 := by
    simpa [Fintype.card_fin] using weaklyUnobservableStep_card A B C 0
  rw [hcard] at hmem_step
  have hu₀_mem : u₀ ∈ Submodule.comap B.mulVecLin (weaklyUnobservableSubspace A B C 0) :=
    hmem_step
  rw [hbot, Submodule.mem_bot] at hu₀_mem
  exact hu₀_ne0 hu₀_mem

/-- **Sain–Massey criterion**: over any infinite field `K`, a square MIMO system `(A, B, C)` is
invertible if and only if its `n`-th invertibility index equals `m`. -/
theorem isInvertibleMimoSystem_iff_invertibilityIndex_eq {n m : ℕ} {K : Type*} [Field K]
    [Infinite K] (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    IsInvertibleMimoSystem A B C ↔ invertibilityIndex A B C n = m := by
  rw [isInvertibleMimoSystem_iff_transferNumerator_det_ne_zero]
  rcases n with _ | n'
  · have hzero : invertibilityIndex A B C 0 = 0 := invertibilityIndex_zero A B C
    rcases m with _ | m'
    · simp only [hzero, ne_eq, Matrix.det_isEmpty, one_ne_zero, not_false_eq_true]
    · have hN0 : transferNumerator A B C = 0 := by
        ext i j; simp [transferNumerator, Matrix.mul_apply]
      have : Nonempty (Fin (m' + 1)) := ⟨0⟩
      rw [hN0, Matrix.det_zero]
      simp [hzero]
  · have hcard : weaklyUnobservableStep A B C 0 (n' + 1) = weaklyUnobservableSubspace A B C 0 := by
      simpa [Fintype.card_fin] using weaklyUnobservableStep_card A B C 0
    rw [finrank_comap_weaklyUnobservableStep A B C n', hcard]
    have hle :
        Module.finrank K (Submodule.comap B.mulVecLin (weaklyUnobservableSubspace A B C 0)) ≤ m :=
      (Submodule.finrank_le _).trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    have hsub_iff :
        m - Module.finrank K (Submodule.comap B.mulVecLin (weaklyUnobservableSubspace A B C 0)) =
            m ↔ Submodule.comap B.mulVecLin (weaklyUnobservableSubspace A B C 0) = ⊥ := by
      rw [← Submodule.finrank_eq_zero (R := K)]
      omega
    rw [hsub_iff]
    exact ⟨comap_weaklyUnobservableSubspace_eq_bot_of_det_ne_zero A B C,
      transferNumerator_det_ne_zero_of_comap_eq_bot (Nat.succ_pos n') A B C⟩

end SainMassey

/-! ### Part 3: Regular Relative Degree Implies Maximal Invertibility Index & Feedback Invariance -/

section RegularAndFeedback

private lemma linearIndependent_row_of_isUnit_det {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) :
    LinearIndependent K M.row :=
  linearIndependent_iff_card_eq_finrank_span.mpr
    (by
      change Fintype.card (Fin m) = Module.finrank K (Submodule.span K (Set.range M.row))
      rw [Fintype.card_fin, Matrix.finrank_span_range_row,
        Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det (A := M)).mpr hM),
        Fintype.card_fin])

/-- Any system possessing a regular relative degree satisfies `invertibilityIndex A B C n = m`. -/
theorem invertibilityIndex_eq_of_hasRegularRelativeDegree {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hreg : HasRegularRelativeDegree A B C) :
    invertibilityIndex A B C n = m := by
  rw [hasRegularRelativeDegree_iff] at hreg
  rcases hreg with ⟨r, hr⟩
  rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff] at hr
  rcases hr with ⟨hrdeg, hdet⟩
  rcases n with _ | k
  · rcases m with _ | m'
    · exact invertibilityIndex_zero A B C
    · have hr0 := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hrdeg 0)
      omega
  · let D1 := invertibilityMatrix A B C (k + 1)
    let D0 := invertibilityMatrix A B C k
    let V := Submodule.span K (Set.range D1.row)
    let π : V →ₗ[K] (Fin k × Fin m → K) :=
      { toFun := fun w (q, c) ↦ w.val (q.castSucc, c)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrange : LinearMap.range π = Submodule.span K (Set.range D0.row) := by
      apply le_antisymm
      · rintro _ ⟨⟨w, hw⟩, rfl⟩
        change w ∈ Submodule.span K (Set.range D1.row) at hw
        rw [Submodule.mem_span_range_iff_exists_fun] at hw
        obtain ⟨α, rfl⟩ := hw
        have hproj :
            (fun (p : Fin k × Fin m) ↦
              (∑ x : Fin (k + 1) × Fin m, α x • D1.row x) (p.1.castSucc, p.2)) =
            ∑ p' : Fin k × Fin m, α (p'.1.succ, p'.2) • D0.row p' := by
          ext ⟨q, c⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
          have h0 :
              (∑ a : Fin m, α (0, a) * D1 (0, a) (q.castSucc, c)) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by
              simp only [D1, invertibilityMatrix_def, skewLowerBlockHankel_succ_zero_castSucc,
                mul_zero]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [D1, D0, invertibilityMatrix_def, skewLowerBlockHankel_succ_succ_castSucc]
        rw [show π ⟨∑ x : Fin (k + 1) × Fin m, α x • D1.row x, _⟩ =
          fun (p : Fin k × Fin m) ↦
            (∑ x : Fin (k + 1) × Fin m, α x • D1.row x) (p.1.castSucc, p.2) from rfl, hproj]
        exact Submodule.sum_mem _ fun p' _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨p', rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨p, a⟩, rfl⟩
        refine ⟨⟨D1.row (p.succ, a), Submodule.subset_span ⟨(p.succ, a), rfl⟩⟩, ?_⟩
        ext ⟨q, c⟩
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Matrix.row_apply, D1, D0,
          invertibilityMatrix_def, skewLowerBlockHankel_succ_succ_castSucc]
    let rowIdx : Fin m → Fin (k + 1) × Fin m := fun i ↦
      (⟨r i - 1, by
        have hi := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hrdeg i)
        omega⟩, i)
    let kerVec : Fin m → V := fun i ↦ ⟨D1.row (rowIdx i), Submodule.subset_span ⟨rowIdx i, rfl⟩⟩
    have hmem_ker : ∀ i : Fin m, kerVec i ∈ LinearMap.ker π := by
      intro i
      rw [LinearMap.mem_ker]
      ext ⟨q, c⟩
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, kerVec, Matrix.row_apply, Pi.zero_apply]
      have hi := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hrdeg i)
      simp only [D1, invertibilityMatrix_apply, rowIdx, Fin.val_castSucc, Nat.add_sub_cancel]
      split_ifs with hlt
      · rfl
      · have hexp : r i - 1 + q.val + 1 - (k + 1) < r i - 1 := by
          have hq := q.isLt; omega
        exact congr_fun (hi.2.2.1 _ hexp) c
    have hli : LinearIndependent K kerVec := by
      rw [Fintype.linearIndependent_iff]
      intro β hβ
      have hcoupl : ∑ i : Fin m, β i • (mimoCouplingMatrix A B C r).row i = 0 := by
        ext c
        have hc := congr_fun (congrArg Subtype.val hβ) (Fin.last k, c)
        rw [Submodule.coe_sum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hc
        rw [Finset.sum_apply, Pi.zero_apply, ← hc]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [SetLike.val_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        congr 1
        have hi := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hrdeg i)
        rw [Matrix.row_apply, mimoCouplingMatrix_apply]
        dsimp only [kerVec, rowIdx, D1]
        rw [Matrix.row_apply, invertibilityMatrix_apply]
        have hnotlt : ¬ (r i - 1) + (Fin.last k).val < k + 1 - 1 := by
          simp only [Fin.val_last, Nat.add_sub_cancel]; omega
        have hexp : r i - 1 + (Fin.last k).val + 1 - (k + 1) = r i - 1 := by
          simp only [Fin.val_last]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt, hexp]
      have hli_coupl : LinearIndependent K (mimoCouplingMatrix A B C r).row :=
        linearIndependent_row_of_isUnit_det (mimoCouplingMatrix A B C r) hdet
      exact Fintype.linearIndependent_iff.mp hli_coupl β hcoupl
    have hle_ker : m ≤ Module.finrank K (LinearMap.ker π) := by
      have hli' : LinearIndependent K fun i : Fin m ↦ (⟨kerVec i, hmem_ker i⟩ : LinearMap.ker π) :=
        (LinearIndependent.of_comp (LinearMap.ker π).subtype hli)
      simpa [Fintype.card_fin] using hli'.fintype_card_le_finrank
    have hfn := LinearMap.finrank_range_add_finrank_ker π
    rw [hrange, Matrix.finrank_span_range_row, Matrix.finrank_span_range_row] at hfn
    have hle_idx : invertibilityIndex A B C (k + 1) ≤ m := by
      rw [finrank_comap_weaklyUnobservableStep]
      exact Nat.sub_le _ _
    rw [invertibilityIndex_succ] at hle_idx ⊢
    change D1.rank - D0.rank = m
    change D1.rank - D0.rank ≤ m at hle_idx
    change D0.rank + Module.finrank K (LinearMap.ker π) = D1.rank at hfn
    omega

private def fbSeries {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (Kf : Matrix (Fin m) (Fin n) K) : ℕ → Matrix (Fin m) (Fin m) K
  | 0 => 1
  | d + 1 => ∑ j ∈ Finset.range (d + 1), Kf * A ^ j * B * fbSeries A B Kf (d - j)

private lemma add_mul_pow_mul_eq_sum_fbSeries {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (Kf : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    (A + B * Kf) ^ k * B =
      ∑ j ∈ Finset.range (k + 1), A ^ j * B * fbSeries A B Kf (k - j) := by
  induction k with
  | zero => simp [fbSeries]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.add_mul, Matrix.mul_sum (M := A)]
    conv_rhs =>
      rw [Finset.sum_range_succ' (n := k + 1), Nat.sub_zero, pow_zero, Matrix.one_mul]
    have hsum1 :
        (∑ j ∈ Finset.range (k + 1), A * (A ^ j * B * fbSeries A B Kf (k - j))) =
        ∑ j ∈ Finset.range (k + 1),
          A ^ (j + 1) * B * fbSeries A B Kf (k + 1 - (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ',
        show k + 1 - (j + 1) = k - j by omega]
    have hsum2 :
        (B * Kf) * (∑ j ∈ Finset.range (k + 1), A ^ j * B * fbSeries A B Kf (k - j)) =
        B * fbSeries A B Kf (k + 1) := by
      simp only [fbSeries, Matrix.mul_sum (M := B * Kf), Matrix.mul_sum (M := B)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.mul_assoc]
    exact congrArg₂ (· + ·) hsum1 hsum2

private lemma markov_add_mul_left_eq_sum {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    C * (A + B * Kf) ^ k * B =
      ∑ j ∈ Finset.range (k + 1), (C * A ^ j * B) * fbSeries A B Kf (k - j) := by
  rw [Matrix.mul_assoc, add_mul_pow_mul_eq_sum_fbSeries, Matrix.mul_sum (M := C)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_assoc]

private lemma row_markov_add_mul_left_eq_zero {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K)
    {i : Fin m} {k : ℕ} (h0 : ∀ j ≤ k, (C * A ^ j * B) i = 0) :
    (C * (A + B * Kf) ^ k * B) i = 0 := by
  rw [markov_add_mul_left_eq_sum]
  ext c
  simp only [Matrix.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hij := congr_fun (h0 j hj') l
  rw [hij, Pi.zero_apply, zero_mul]

private lemma row_markov_add_mul_left_eq_of_lt {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K)
    {i : Fin m} {r : ℕ} (h0 : ∀ j < r, (C * A ^ j * B) i = 0) :
    (C * (A + B * Kf) ^ r * B) i = (C * A ^ r * B) i := by
  rw [markov_add_mul_left_eq_sum]
  ext c
  simp only [Matrix.sum_apply]
  rw [Finset.sum_range_succ, Nat.sub_self, fbSeries, Matrix.mul_one]
  have hpref : (∑ j ∈ Finset.range r, ((C * A ^ j * B) * fbSeries A B Kf (r - j)) i c) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hij := congr_fun (h0 j (Finset.mem_range.mp hj)) l
    rw [hij, Pi.zero_apply, zero_mul]
  rw [hpref, zero_add]

private lemma hasMimoRowRelativeDegree_add_mul_left {n m : ℕ} {K : Type*} [Semiring K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (Kf : Matrix (Fin m) (Fin n) K) {i : Fin m} {r : ℕ}
    (hr : HasMimoRowRelativeDegree A B C i r) :
    HasMimoRowRelativeDegree (A + B * Kf) B C i r := by
  rw [hasMimoRowRelativeDegree_iff] at hr ⊢
  rcases hr with ⟨hr1, hrn, hzero, hne⟩
  refine ⟨hr1, hrn, fun j hj ↦ row_markov_add_mul_left_eq_zero A B C Kf
    fun l hl ↦ hzero l (lt_of_le_of_lt hl hj), ?_⟩
  rwa [row_markov_add_mul_left_eq_of_lt A B C Kf hzero]

/-- Row relative degree is invariant under state feedback `A ↦ A + B * Kf`. -/
theorem hasMimoRowRelativeDegree_add_mul_left_iff {n m : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) (i : Fin m) (r : ℕ) :
    HasMimoRowRelativeDegree (A + B * Kf) B C i r ↔ HasMimoRowRelativeDegree A B C i r := by
  refine ⟨fun h ↦ ?_, hasMimoRowRelativeDegree_add_mul_left Kf⟩
  have hA : (A + B * Kf) + B * (-Kf) = A := by simp [Matrix.mul_neg]
  simpa only [hA] using hasMimoRowRelativeDegree_add_mul_left (-Kf) h

/-- Vector relative degree is invariant under state feedback `A ↦ A + B * Kf`. -/
theorem hasMimoRelativeDegree_add_mul_left_iff {n m : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) :
    HasMimoRelativeDegree (A + B * Kf) B C r ↔ HasMimoRelativeDegree A B C r := by
  simp only [hasMimoRelativeDegree_iff, hasMimoRowRelativeDegree_add_mul_left_iff]

/-- When `(A, B, C)` has vector relative degree `r`, the coupling matrix is preserved under state
feedback `A ↦ A + B * Kf`. -/
theorem mimoCouplingMatrix_add_mul_left {n m : ℕ} {K : Type*} [Semiring K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (Kf : Matrix (Fin m) (Fin n) K) {r : Fin m → ℕ}
    (hr : HasMimoRelativeDegree A B C r) :
    mimoCouplingMatrix (A + B * Kf) B C r = mimoCouplingMatrix A B C r := by
  rw [hasMimoRelativeDegree_iff] at hr
  ext i c
  rw [mimoCouplingMatrix_apply, mimoCouplingMatrix_apply]
  exact congr_fun (row_markov_add_mul_left_eq_of_lt A B C Kf
    ((hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hr i)).2.2.1) c

/-- `HasRegularRelativeDegreeWith` is invariant under state feedback `A ↦ A + B * Kf`. -/
theorem hasRegularRelativeDegreeWith_add_mul_left_iff {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) :
    HasRegularRelativeDegreeWith (A + B * Kf) B C r ↔ HasRegularRelativeDegreeWith A B C r := by
  rw [hasRegularRelativeDegreeWith_iff, hasRegularRelativeDegreeWith_iff,
    hasMimoRelativeDegree_add_mul_left_iff]
  constructor
  · rintro ⟨hrel, hdet⟩
    rw [mimoCouplingMatrix_add_mul_left Kf hrel] at hdet
    exact ⟨hrel, hdet⟩
  · rintro ⟨hrel, hdet⟩
    exact ⟨hrel, by rwa [mimoCouplingMatrix_add_mul_left Kf hrel]⟩

/-- Regular relative degree is invariant under state feedback `A ↦ A + B * Kf`. -/
theorem hasRegularRelativeDegree_add_mul_left_iff {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) :
    HasRegularRelativeDegree (A + B * Kf) B C ↔ HasRegularRelativeDegree A B C := by
  simp only [hasRegularRelativeDegree_iff, hasRegularRelativeDegreeWith_add_mul_left_iff]

end RegularAndFeedback

end Matrix
end
