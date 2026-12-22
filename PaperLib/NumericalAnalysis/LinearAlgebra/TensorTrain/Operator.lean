module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Matrix Product Operators, Composite Tensor-Product Bridges, and Mixed-Canonical Schmidt Spectra

Finite-dimensional matrix product operators (`TTOperator`), composite `PiTensorProduct` state-space
isomorphisms, MPO-to-TT Kronecker contractions, algebraic and spatial concatenation laws, canonical
core forms, and mixed-canonical Frobenius and Schmidt singular-value invariance.

## Main declarations
* `TensorTrain.piTensorKet`, `TensorTrain.piTensorEquiv`, `TensorTrain.TTOperator`,
  `TensorTrain.TTOperator.eval`, `TensorTrain.TTOperator.toLinearMap`,
  `TensorTrain.TTOperator.toPiTensorLinearMap`, `TensorTrain.TTOperator.applyTT`,
  `TensorTrain.TTOperator.idOp`, `TensorTrain.TTOperator.smul`, `TensorTrain.TTOperator.add`,
  `TensorTrain.TTOperator.comp`, `TensorTrain.appendMode`, `TensorTrain.splitModeEquiv`,
  `TensorTrain.appendRank`, `TensorTrain.TTDecomposition.append`, `TensorTrain.TTOperator.append`.
* `TensorTrain.TTDecomposition.IsLeftCanonicalAt`, `TensorTrain.TTDecomposition.IsRightCanonicalAt`,
  `TensorTrain.TTDecomposition.leftBlockMat`, `TensorTrain.TTDecomposition.rightBlockMat`,
  `TensorTrain.sum_sq_mul_center_mul_eq`, `TensorTrain.posSingularValueSet_mul_center_mul`.

## References

* Nahid Binandeh Dehaghani, Rafal Wisniewski, A. Pedro Aguiar, *Tensor Network Methods for
  Advection-Diffusion-Reaction Systems Using Quantum-Inspired Representations*, arXiv:2607.14150
  (2026) (source licensed under CC BY 4.0).
-/
@[expose] public section
open scoped Kronecker Matrix TensorProduct
namespace TensorTrain
private lemma suffix_induction {d : ℕ} (P : (k : ℕ) → k ≤ d → Prop) (hd : P d le_rfl)
    (hstep : ∀ k (hk : k < d), P (k + 1) hk → P k hk.le) (k : ℕ) (hk : k ≤ d) : P k hk := by
  generalize hm : d - k = m; induction m generalizing k with
  | zero => exact (by omega : k = d) ▸ hd
  | succ _ ih => exact hstep k (by omega) (ih (k + 1) (by omega) (by omega))

private lemma finProdFinEquiv_symm_zero {m n : ℕ} [NeZero m] [NeZero n] :
    finProdFinEquiv.symm (⟨0, NeZero.pos (m * n)⟩ : Fin (m * n)) =
      (⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos n⟩) :=
  Equiv.symm_apply_eq _ |>.mpr (Fin.ext (by simp)).symm

private lemma tt_cores_congr {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    (T : TTDecomposition d n r R) {q₁ q₂ : Fin d} (hq : q₁ = q₂)
    {a₁ : Fin (r q₁.castSucc)} {a₂ : Fin (r q₂.castSucc)} (ha : a₁.val = a₂.val)
    {s₁ : Fin (n q₁)} {s₂ : Fin (n q₂)} (hs : s₁.val = s₂.val)
    {b₁ : Fin (r q₁.succ)} {b₂ : Fin (r q₂.succ)} (hb : b₁.val = b₂.val) :
    T.cores q₁ a₁ s₁ b₁ = T.cores q₂ a₂ s₂ b₂ := by
  subst hq; rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]

private def prefixStepIdxEquiv {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k + 1 ≤ d) :
    ((q : {q : Fin d // q.val < k}) → Fin (n q.val)) × Fin (n ⟨k, hk⟩) ≃
      ((q : {q : Fin d // q.val < k + 1}) → Fin (n q.val)) where
  toFun us q := if hlt : q.val.val < k then us.1 ⟨q.val, hlt⟩
    else Fin.cast (congr_arg n (Fin.ext
      (by dsimp; have hq2 : q.val.val < k + 1 := q.property; omega))) us.2
  invFun u := (fun q ↦ u ⟨q.val, Nat.lt_succ_of_lt q.property⟩, u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun ⟨_, hq⟩ ↦ dite_eq_left hq) (by simp)
  right_inv u := funext fun ⟨q, hq⟩ ↦ by
    dsimp only; by_cases hlt : q.val < k; · exact dite_eq_left hlt
    · rw [dite_eq_right hlt]; obtain rfl : (⟨k, hk⟩ : Fin d) = q := Fin.ext (by dsimp; omega); rfl

private lemma prefixStepIdxEquiv_fst {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k + 1 ≤ d)
    (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val)) (s : Fin (n ⟨k, hk⟩)) :
    (fun q : {q : Fin d // q.val < k} ↦
      prefixStepIdxEquiv hk (u, s) ⟨q.val, Nat.lt_succ_of_lt q.property⟩) =
      u := congr_arg Prod.fst ((prefixStepIdxEquiv hk).left_inv (u, s))

private lemma prefixStepIdxEquiv_snd {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k + 1 ≤ d)
    (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val)) (s : Fin (n ⟨k, hk⟩)) :
    prefixStepIdxEquiv hk (u, s) ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ = s :=
  congr_arg Prod.snd ((prefixStepIdxEquiv hk).left_inv (u, s))

private def suffixStepIdxEquiv {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k < d) :
    Fin (n ⟨k, hk⟩) × ((q : {q : Fin d // k + 1 ≤ q.val}) → Fin (n q.val)) ≃
      ((q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) where
  toFun sv q := if hgt : k + 1 ≤ q.val.val then sv.2 ⟨q.val, hgt⟩
    else Fin.cast (congr_arg n (Fin.ext
      (by dsimp; have hq2 : k ≤ q.val.val := q.property; omega))) sv.1
  invFun v := (v ⟨⟨k, hk⟩, le_rfl⟩, fun q ↦ v ⟨q.val, Nat.le_of_succ_le q.property⟩)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun ⟨_, hq⟩ ↦ dite_eq_left hq)
  right_inv v := funext fun ⟨q, hq⟩ ↦ by
    dsimp only; by_cases hgt : k + 1 ≤ q.val; · exact dite_eq_left hgt
    · rw [dite_eq_right hgt]; obtain rfl : (⟨k, hk⟩ : Fin d) = q := Fin.ext (by dsimp; omega); rfl

private lemma suffixStepIdxEquiv_fst {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k < d)
    (s : Fin (n ⟨k, hk⟩)) (v : (q : {q : Fin d // k + 1 ≤ q.val}) → Fin (n q.val)) :
    suffixStepIdxEquiv hk (s, v) ⟨⟨k, hk⟩, le_rfl⟩ = s :=
  congr_arg Prod.fst ((suffixStepIdxEquiv hk).left_inv (s, v))

private lemma suffixStepIdxEquiv_snd {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k < d)
    (s : Fin (n ⟨k, hk⟩)) (v : (q : {q : Fin d // k + 1 ≤ q.val}) → Fin (n q.val)) :
    (fun q : {q : Fin d // k + 1 ≤ q.val} ↦
      suffixStepIdxEquiv hk (s, v) ⟨q.val, Nat.le_of_succ_le q.property⟩)
      = v := congr_arg Prod.snd ((suffixStepIdxEquiv hk).left_inv (s, v))
/-! ### 1. Composite `PiTensorProduct` state-space bridge -/
section PiTensorBridge
/-- Canonical `R`-linear equivalence between coordinate arrays and `PiTensorProduct`. -/
noncomputable def piTensorEquiv (d : ℕ) (n : Fin d → ℕ) (R : Type*) [CommSemiring R] :
    (((p : Fin d) → Fin (n p)) → R) ≃ₗ[R] ⨂[R] (p : Fin d), (Fin (n p) → R) :=
  (_root_.Basis.piTensorProduct (fun p : Fin d ↦ Pi.basisFun R (Fin (n p)))).equivFun.symm

/-- Definitional expansion of `TensorTrain.piTensorEquiv`. -/
theorem piTensorEquiv_def (d : ℕ) (n : Fin d → ℕ) (R : Type*) [CommSemiring R] :
    piTensorEquiv d n R =
      (_root_.Basis.piTensorProduct (fun p : Fin d ↦ Pi.basisFun R (Fin (n p)))).equivFun.symm :=
  rfl
variable {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
/-- Computational basis ket `⨂ₜ[R] p, e_{s p}` in `⨂[R] (p : Fin d), (Fin (n p) → R)`. -/
def piTensorKet (s : (p : Fin d) → Fin (n p)) : ⨂[R] (p : Fin d), (Fin (n p) → R) :=
  PiTensorProduct.tprod R (fun p ↦ Pi.single (s p) 1)

/-- Definitional expansion of `TensorTrain.piTensorKet`. -/
theorem piTensorKet_def (s : (p : Fin d) → Fin (n p)) :
    piTensorKet s = PiTensorProduct.tprod R (fun p ↦ Pi.single (s p) 1) := rfl

/-- Expansion of `TensorTrain.piTensorEquiv` in the computational basis kets `piTensorKet`. -/
@[grind =] theorem piTensorEquiv_apply (X : ((p : Fin d) → Fin (n p)) → R) :
    piTensorEquiv d n R X = ∑ s, X s • piTensorKet s := by
  rw [piTensorEquiv_def, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun s _ ↦ congr_arg (X s • ·) ?_
  rw [_root_.Basis.piTensorProduct_apply, piTensorKet_def]
  congr 1; funext p; exact Pi.basisFun_apply R (Fin (n p)) (s p)

/-- Action of `TensorTrain.piTensorEquiv` on `Pi.single s c`. -/
@[simp, grind =] theorem piTensorEquiv_single (s : (p : Fin d) → Fin (n p)) (c : R) :
    piTensorEquiv d n R (Pi.single s c) = c • piTensorKet s := by
  rw [piTensorEquiv_apply, Finset.sum_eq_single s
    (fun t _ hts ↦ by rw [Pi.single_eq_of_ne hts, zero_smul])
    (fun h ↦ False.elim (h (Finset.mem_univ s))), Pi.single_eq_same]

/-- Inverse action of `TensorTrain.piTensorEquiv` on `piTensorKet s`. -/
@[simp, grind =] theorem piTensorEquiv_symm_piTensorKet (s : (p : Fin d) → Fin (n p)) :
    (piTensorEquiv d n R).symm (piTensorKet s) = Pi.single s 1 :=
  (piTensorEquiv d n R).injective
    (by rw [LinearEquiv.apply_symm_apply, piTensorEquiv_single, one_smul])
end PiTensorBridge
/-! ### 2. Restricted prefix/suffix chains on `TTDecomposition` -/
namespace TTDecomposition
section SubChains
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
/-- Restricted `k`-prefix matrix chain depending solely on prefix coordinates `q < k`. -/
def prefixSubMat (T : TTDecomposition d n r R) :
    (k : ℕ) → (hk : k ≤ d) → ((q : {q : Fin d // q.val < k}) → Fin (n q.val)) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _, _ => 1
  | k + 1, hk, u => T.prefixSubMat k (Nat.le_of_succ_le hk)
      (fun q ↦ u ⟨q.val, Nat.lt_succ_of_lt q.property⟩) *
        T.slice ⟨k, hk⟩ (u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)

private lemma prefixSubMat_eq_prefixMat (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (n p)) : T.prefixSubMat k hk (fun q ↦ i q.val) = T.prefixMat k hk i := by
  induction k with
  | zero => rw [prefixSubMat, prefixMat_zero]
  | succ k ih => rw [prefixSubMat, ih (Nat.le_of_succ_le hk), prefixMat_succ]

/-- Restricted `k`-suffix matrix chain depending solely on suffix coordinates `k ≤ q`. -/
def suffixSubMat (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (v : (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨d, Nat.lt_succ_self d⟩)) R :=
  if hlt : k < d then T.slice ⟨k, hlt⟩ (v ⟨⟨k, hlt⟩, le_rfl⟩) *
    T.suffixSubMat (k + 1) hlt (fun q ↦ v ⟨q.val, Nat.le_of_succ_le q.property⟩)
  else Matrix.of fun α β ↦ if α.val = β.val then 1 else 0
termination_by d - k
decreasing_by omega

private lemma suffixSubMat_eq_suffixMat (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (n p)) : T.suffixSubMat k hk (fun q ↦ i q.val) = T.suffixMat k hk i :=
  suffix_induction (fun k hk ↦ T.suffixSubMat k hk (fun q ↦ i q.val) = T.suffixMat k hk i)
    (by rw [suffixSubMat, dite_eq_right (Nat.lt_irrefl d), suffixMat_last]; ext α β
        simp [Matrix.one_apply, Fin.ext_iff])
    (fun k hlt ih ↦ by rw [suffixSubMat, dite_eq_left hlt, T.suffixMat_eq_slice_mul k hlt, ih]) k hk
end SubChains
end TTDecomposition
/-! ### 3. Matrix product operators (`TTOperator`) and contraction algebra -/
/-- A `d`-mode matrix product operator (MPO) mapping input modes `n` to output modes `m` with
bond-rank profile `b : Fin (d + 1) → ℕ` and entries in `R`. -/
@[ext]
structure TTOperator (d : ℕ) (m n : Fin d → ℕ) (b : Fin (d + 1) → ℕ) (R : Type*) where
  /-- The `d` four-way operator cores `W_p` of shape `b_p × m_p × n_p × b_{p + 1}`. -/
  cores : (p : Fin d) → Fin (b p.castSucc) → Fin (m p) → Fin (n p) → Fin (b p.succ) → R
namespace TTOperator
section Contractions
variable {d : ℕ} {m n : Fin d → ℕ} {b : Fin (d + 1) → ℕ} {R : Type*}
/-- The `b_p × b_{p + 1}` slice matrix `W_p[:, s, s', :]` of core `p` at indices `(s, s')`. -/
def slice (W : TTOperator d m n b R) (p : Fin d) (s : Fin (m p)) (s' : Fin (n p)) :
    Matrix (Fin (b ⟨p.val, Nat.lt_succ_of_le p.isLt.le⟩))
      (Fin (b ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩)) R := Matrix.of fun α β ↦ W.cores p α s s' β

/-- Definitional expansion of `TensorTrain.TTOperator.slice`. -/
theorem slice_def (W : TTOperator d m n b R) (p : Fin d) (s : Fin (m p)) (s' : Fin (n p)) :
    W.slice p s s' = Matrix.of fun α β ↦ W.cores p α s s' β := rfl

/-- Entrywise evaluation of an MPO core slice `W.slice p s s'`. -/
@[simp, grind =] theorem slice_apply (W : TTOperator d m n b R) (p : Fin d) (s : Fin (m p))
    (s' : Fin (n p)) (α : Fin (b ⟨p.val, Nat.lt_succ_of_le p.isLt.le⟩))
    (β : Fin (b ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩)) :
    W.slice p s s' α β = W.cores p α s s' β := rfl
section Semiring
variable [Semiring R]
/-- Left-prefix MPO matrix chain up to cut `k ≤ d`. -/
def prefixMat (W : TTOperator d m n b R) :
    (k : ℕ) → (hk : k ≤ d) → ((p : Fin d) → Fin (m p)) → ((p : Fin d) → Fin (n p)) →
      Matrix (Fin (b ⟨0, Nat.zero_lt_succ d⟩)) (Fin (b ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _, _, _ => 1
  | k + 1, hk, s, s' =>
    W.prefixMat k (Nat.le_of_succ_le hk) s s' * W.slice ⟨k, hk⟩ (s ⟨k, hk⟩) (s' ⟨k, hk⟩)

/-- Base case `k = 0` of `TensorTrain.TTOperator.prefixMat`. -/
@[simp, grind =] theorem prefixMat_zero (W : TTOperator d m n b R) (h₀ : 0 ≤ d)
    (s : (p : Fin d) → Fin (m p)) (s' : (p : Fin d) → Fin (n p)) : W.prefixMat 0 h₀ s s' = 1 := rfl

/-- Step equation `k + 1` of `TensorTrain.TTOperator.prefixMat`. -/
@[simp, grind =] theorem prefixMat_succ (W : TTOperator d m n b R) (k : ℕ) (hk : k + 1 ≤ d)
    (s : (p : Fin d) → Fin (m p)) (s' : (p : Fin d) → Fin (n p)) : W.prefixMat (k + 1) hk s s' =
      W.prefixMat k (Nat.le_of_succ_le hk) s s' * W.slice ⟨k, hk⟩ (s ⟨k, hk⟩) (s' ⟨k, hk⟩) := rfl

/-- Right-suffix MPO matrix chain from cut `k ≤ d`. -/
def suffixMat (W : TTOperator d m n b R) (k : ℕ) (hk : k ≤ d)
    (s : (p : Fin d) → Fin (m p)) (s' : (p : Fin d) → Fin (n p)) :
    Matrix (Fin (b ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (b ⟨d, Nat.lt_succ_self d⟩)) R :=
  if hlt : k < d then W.slice ⟨k, hlt⟩ (s ⟨k, hlt⟩) (s' ⟨k, hlt⟩) * W.suffixMat (k + 1) hlt s s'
  else Matrix.of fun α β ↦ if α.val = β.val then 1 else 0
termination_by d - k
decreasing_by omega
variable (W : TTOperator d m n b R)
/-- Base case `k = d` of `TensorTrain.TTOperator.suffixMat`. -/
@[simp, grind =] theorem suffixMat_last (s : (p : Fin d) → Fin (m p))
    (s' : (p : Fin d) → Fin (n p)) : W.suffixMat d le_rfl s s' = 1 := by
  rw [suffixMat]; ext α β; simp [Matrix.one_apply, Fin.ext_iff]

/-- Step equation of `TensorTrain.TTOperator.suffixMat` for `k < d`. -/
theorem suffixMat_eq_slice_mul (k : ℕ) (hk : k < d) (s : (p : Fin d) → Fin (m p))
    (s' : (p : Fin d) → Fin (n p)) :
    W.suffixMat k hk.le s s' = W.slice ⟨k, hk⟩ (s ⟨k, hk⟩) (s' ⟨k, hk⟩) *
      W.suffixMat (k + 1) hk s s' := by rw [suffixMat]; simp [hk]

/-- Split contraction identity `prefixMat k * suffixMat k = prefixMat d` for an MPO. -/
theorem prefixMat_mul_suffixMat (k : ℕ) (hk : k ≤ d) (s : (p : Fin d) → Fin (m p))
    (s' : (p : Fin d) → Fin (n p)) :
    W.prefixMat k hk s s' * W.suffixMat k hk s s' = W.prefixMat d le_rfl s s' :=
  suffix_induction (fun k hk ↦ W.prefixMat k hk s s' * W.suffixMat k hk s s' =
      W.prefixMat d le_rfl s s') (by rw [suffixMat_last, Matrix.mul_one])
    (fun k hlt ih ↦ by
      rw [W.suffixMat_eq_slice_mul k hlt s s', ← Matrix.mul_assoc, ← W.prefixMat_succ k hlt s s',
        ih]) k hk

/-- Scalar matrix-element evaluation of an MPO `W` at `(s, s')`. -/
def eval [NeZero (b 0)] [NeZero (b (Fin.last d))] (s : (p : Fin d) → Fin (m p))
    (s' : (p : Fin d) → Fin (n p)) : R :=
  W.prefixMat d le_rfl s s' ⟨0, NeZero.pos (b 0)⟩ ⟨0, NeZero.pos (b (Fin.last d))⟩

/-- Definitional expansion of `TensorTrain.TTOperator.eval`. -/
theorem eval_def [NeZero (b 0)] [NeZero (b (Fin.last d))] (s : (p : Fin d) → Fin (m p))
    (s' : (p : Fin d) → Fin (n p)) : W.eval s s' =
      W.prefixMat d le_rfl s s' ⟨0, NeZero.pos (b 0)⟩ ⟨0, NeZero.pos (b (Fin.last d))⟩ := rfl

/-- Evaluating an MPO via any split `k ≤ d` into prefix and suffix matrix chains. -/
theorem eval_eq_prefixMat_mul_suffixMat [NeZero (b 0)] [NeZero (b (Fin.last d))] (k : ℕ)
    (hk : k ≤ d) (s : (p : Fin d) → Fin (m p)) (s' : (p : Fin d) → Fin (n p)) :
    W.eval s s' = (W.prefixMat k hk s s' * W.suffixMat k hk s s')
      ⟨0, NeZero.pos (b 0)⟩ ⟨0, NeZero.pos (b (Fin.last d))⟩ := by
  rw [eval_def, W.prefixMat_mul_suffixMat k hk s s']
end Semiring
section LinearMaps
variable [CommSemiring R] [NeZero (b 0)] [NeZero (b (Fin.last d))] (W : TTOperator d m n b R)
/-- Linear map on multiway coordinate arrays induced by contracting against `W.eval`. -/
def toLinearMap : (((p : Fin d) → Fin (n p)) → R) →ₗ[R] (((p : Fin d) → Fin (m p)) → R) where
  toFun X s := ∑ s', W.eval s s' * X s'
  map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Entrywise evaluation of `TensorTrain.TTOperator.toLinearMap`. -/
@[simp, grind =] theorem toLinearMap_apply (X : ((p : Fin d) → Fin (n p)) → R)
    (s : (p : Fin d) → Fin (m p)) : W.toLinearMap X s = ∑ s', W.eval s s' * X s' := rfl

/-- Linear map on composite `PiTensorProduct` state spaces induced by `W` via `piTensorEquiv`. -/
noncomputable def toPiTensorLinearMap :
    (⨂[R] (p : Fin d), (Fin (n p) → R)) →ₗ[R] (⨂[R] (p : Fin d), (Fin (m p) → R)) :=
  (piTensorEquiv d m R).toLinearMap ∘ₗ W.toLinearMap ∘ₗ (piTensorEquiv d n R).symm.toLinearMap

/-- Definitional expansion of `TensorTrain.TTOperator.toPiTensorLinearMap`. -/
theorem toPiTensorLinearMap_def : W.toPiTensorLinearMap =
    (piTensorEquiv d m R).toLinearMap ∘ₗ W.toLinearMap ∘ₗ (piTensorEquiv d n R).symm.toLinearMap :=
  rfl

/-- Action of `W.toPiTensorLinearMap` on a computational basis ket `piTensorKet s'`. -/
@[simp, grind =] theorem toPiTensorLinearMap_piTensorKet (s' : (p : Fin d) → Fin (n p)) :
    W.toPiTensorLinearMap (piTensorKet s') =
      ∑ s : (p : Fin d) → Fin (m p), W.eval s s' • piTensorKet s := by
  rw [toPiTensorLinearMap_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, piTensorEquiv_symm_piTensorKet,
    piTensorEquiv_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [toLinearMap_apply, Finset.sum_eq_single s'
    (fun t _ hts' ↦ by rw [Pi.single_eq_of_ne hts', mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ s'))), Pi.single_eq_same, mul_one]
end LinearMaps
/-! ### 4. MPO-to-TT Kronecker contraction -/
section ApplyTT
variable {r : Fin (d + 1) → ℕ}
/-- Modewise Kronecker contraction applying `W` to `T`, with bond rank `fun k ↦ b k * r k`. -/
def applyTT [Semiring R] (W : TTOperator d m n b R) (T : TTDecomposition d n r R) :
    TTDecomposition d m (fun k ↦ b k * r k) R where
  cores p α s β :=
    ∑ s' : Fin (n p), W.cores p (finProdFinEquiv.symm α).1 s s' (finProdFinEquiv.symm β).1 *
      T.cores p (finProdFinEquiv.symm α).2 s' (finProdFinEquiv.symm β).2

/-- Kronecker slice identity for `W.applyTT T`. -/
theorem slice_applyTT [Semiring R] (W : TTOperator d m n b R) (T : TTDecomposition d n r R)
    (p : Fin d) (s : Fin (m p)) : (W.applyTT T).slice p s =
      Matrix.submatrix (∑ s' : Fin (n p), W.slice p s s' ⊗ₖ T.slice p s')
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext α β; simp [applyTT, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]

private def prefixSubChainW [Semiring R] (W : TTOperator d m n b R) :
    (k : ℕ) → (hk : k ≤ d) → ((p : Fin d) → Fin (m p)) →
      ((q : {q : Fin d // q.val < k}) → Fin (n q.val)) →
      Matrix (Fin (b ⟨0, Nat.zero_lt_succ d⟩)) (Fin (b ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _, _, _ => 1
  | k + 1, hk, s, u => prefixSubChainW W k (Nat.le_of_succ_le hk) s
      (fun q ↦ u ⟨q.val, Nat.lt_succ_of_lt q.property⟩) *
      W.slice ⟨k, hk⟩ (s ⟨k, hk⟩) (u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)

private lemma prefixSubChainW_eq_prefixMat [Semiring R] (W : TTOperator d m n b R) (k : ℕ)
    (hk : k ≤ d) (s : (p : Fin d) → Fin (m p)) (s' : (p : Fin d) → Fin (n p)) :
    prefixSubChainW W k hk s (fun q ↦ s' q.val) = W.prefixMat k hk s s' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixSubChainW, ih (Nat.le_of_succ_le hk), prefixMat_succ]

/-- Exact evaluation identity `(W.applyTT T).eval s = ∑ s', W.eval s s' * T.eval s'`. -/
theorem eval_applyTT [CommSemiring R] [NeZero (b 0)] [NeZero (b (Fin.last d))] [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (W : TTOperator d m n b R) (T : TTDecomposition d n r R)
    (s : (p : Fin d) → Fin (m p)) :
    (W.applyTT T).eval s = ∑ s' : (p : Fin d) → Fin (n p), W.eval s s' * T.eval s' := by
  have : NeZero (b ⟨0, Nat.zero_lt_succ d⟩) := ‹NeZero (b 0)›
  have : NeZero (r ⟨0, Nat.zero_lt_succ d⟩) := ‹NeZero (r 0)›
  have : NeZero (b ⟨d, Nat.lt_succ_self d⟩) := ‹NeZero (b (Fin.last d))›
  have : NeZero (r ⟨d, Nat.lt_succ_self d⟩) := ‹NeZero (r (Fin.last d))›
  have hpref : ∀ (k : ℕ) (hk : k ≤ d), (W.applyTT T).prefixMat k hk s =
      Matrix.submatrix (∑ u : (q : {q : Fin d // q.val < k}) → Fin (n q.val),
        prefixSubChainW W k hk s u ⊗ₖ T.prefixSubMat k hk u)
        finProdFinEquiv.symm finProdFinEquiv.symm := by
    intro k hk; induction k with
    | zero =>
      have : IsEmpty {q : Fin d // q.val < 0} := ⟨fun q ↦ Nat.not_lt_zero _ q.property⟩
      rw [TTDecomposition.prefixMat_zero, Fintype.sum_unique, prefixSubChainW,
        TTDecomposition.prefixSubMat, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    | succ k ih =>
      rw [TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hk), slice_applyTT,
        Matrix.submatrix_mul_equiv]; congr 1
      rw [Matrix.sum_mul, ← (prefixStepIdxEquiv hk).sum_comp]; simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ by
        rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Matrix.mul_kronecker_mul, prefixSubChainW, TTDecomposition.prefixSubMat,
          prefixStepIdxEquiv_fst, prefixStepIdxEquiv_snd]
  let fullEquiv : ((p : Fin d) → Fin (n p)) ≃ ((q : {q : Fin d // q.val < d}) → Fin (n q.val)) :=
    ⟨fun s' q ↦ s' q.val, fun u p ↦ u ⟨p, p.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [TTDecomposition.eval_def, hpref d le_rfl, Matrix.submatrix_apply, ← fullEquiv.sum_comp,
    Matrix.sum_apply, finProdFinEquiv_symm_zero, finProdFinEquiv_symm_zero]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  simp only [fullEquiv, Equiv.coe_fn_mk, prefixSubChainW_eq_prefixMat,
    TTDecomposition.prefixSubMat_eq_prefixMat, Matrix.kroneckerMap_apply, eval_def,
    TTDecomposition.eval_def]

/-- Function-level equality `(W.applyTT T).eval = W.toLinearMap T.eval`. -/
theorem eval_applyTT_eq_toLinearMap [CommSemiring R] [NeZero (b 0)] [NeZero (b (Fin.last d))]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (W : TTOperator d m n b R)
    (T : TTDecomposition d n r R) : (W.applyTT T).eval = W.toLinearMap T.eval :=
  funext (W.eval_applyTT T)
end ApplyTT
/-! ### 5. Algebraic MPO operations: identity, scaling, direct sum, and composition -/
/-- Rank-one identity MPO `I_{d, n}` with Kronecker-delta slices `δ_{s, s'}`. -/
def idOp (d : ℕ) (n : Fin d → ℕ) (R : Type*) [Semiring R] :
    TTOperator d n n (fun _ ↦ 1) R where cores _ _ s s' _ := if s = s' then 1 else 0

/-- Evaluating `TTOperator.idOp d n R` produces the multi-index Kronecker delta. -/
@[simp, grind =] theorem eval_idOp (s s' : (p : Fin d) → Fin (n p)) [Semiring R] :
    (idOp d n R).eval s s' = if s = s' then 1 else 0 := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d), (idOp d n R).prefixMat k hk s s' 0 0 =
      if ∀ p : Fin d, p.val < k → s p = s' p then 1 else 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [prefixMat_succ, Matrix.mul_apply, Fin.sum_univ_one, ih (Nat.le_of_succ_le hk),
        slice_apply]; dsimp only [idOp]
      have hiff : (∀ p : Fin d, p.val < k + 1 → s p = s' p) ↔
          (∀ p : Fin d, p.val < k → s p = s' p) ∧ s ⟨k, hk⟩ = s' ⟨k, hk⟩ :=
        ⟨fun h ↦ ⟨fun p hp ↦ h p (Nat.lt_succ_of_lt hp), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩,
         fun ⟨h1, h2⟩ p hp ↦ if hlt : p.val < k then h1 p hlt
           else by rwa [show p = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]⟩
      rw [if_congr hiff rfl rfl]
      by_cases h1 : ∀ p : Fin d, p.val < k → s p = s' p <;>
        by_cases h2 : s ⟨k, hk⟩ = s' ⟨k, hk⟩ <;> simp [h1, h2]
  rw [eval_def, show (⟨0, NeZero.pos 1⟩ : Fin 1) = 0 from rfl, hpref d le_rfl]
  exact if_congr ⟨fun h ↦ funext fun p ↦ h p p.isLt, fun h p _ ↦ congr_fun h p⟩ rfl rfl

/-- The linear map on coordinate arrays induced by `TTOperator.idOp` is the identity. -/
@[simp, grind =] theorem toLinearMap_idOp [CommSemiring R] :
    (idOp d n R).toLinearMap = LinearMap.id := by
  apply LinearMap.ext; intro X; ext s
  rw [toLinearMap_apply, LinearMap.id_apply, Finset.sum_eq_single s
    (fun t _ hts ↦ by rw [eval_idOp, ite_eq_right (Ne.symm hts), zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ s))), eval_idOp, ite_eq_left rfl, one_mul]

/-- Choi-space reshape of `W` into a `d`-mode `TTDecomposition` of mode sizes `m p * n p`. -/
def toTT (W : TTOperator d m n b R) : TTDecomposition d (fun p ↦ m p * n p) b R where
  cores p α idx β := W.cores p α (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 β

/-- Inverse Choi-space reshape from a `d`-mode `TTDecomposition` to an MPO. -/
def ofTT (T : TTDecomposition d (fun p ↦ m p * n p) b R) : TTOperator d m n b R where
  cores p α s s' β := T.cores p α (finProdFinEquiv (s, s')) β

private lemma eval_ofTT [Semiring R] [NeZero (b 0)] [NeZero (b (Fin.last d))]
    (T : TTDecomposition d (fun p ↦ m p * n p) b R)
    (s : (p : Fin d) → Fin (m p)) (s' : (p : Fin d) → Fin (n p)) :
    (ofTT T).eval s s' = T.eval (fun p ↦ finProdFinEquiv (s p, s' p)) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d),
      (ofTT T).prefixMat k hk s s' = T.prefixMat k hk (fun p ↦ finProdFinEquiv (s p, s' p)) := by
    intro k hk; induction k with
    | zero => rw [prefixMat_zero, TTDecomposition.prefixMat_zero]
    | succ k ih => rw [prefixMat_succ, TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hk)]
                   congr 1; ext α β; simp [ofTT]
  rw [eval_def, TTDecomposition.eval_def, hpref d le_rfl]

private lemma eval_toTT [Semiring R] [NeZero (b 0)] [NeZero (b (Fin.last d))]
    (W : TTOperator d m n b R) (s : (p : Fin d) → Fin (m p)) (s' : (p : Fin d) → Fin (n p)) :
    W.toTT.eval (fun p ↦ finProdFinEquiv (s p, s' p)) = W.eval s s' := by
  rw [← eval_ofTT W.toTT s s', show ofTT W.toTT = W by
    ext p α sp sp' β; dsimp [ofTT, toTT]; rw [Equiv.symm_apply_apply]]

/-- Scalar multiplication of an MPO by scaling core `0`. -/
def smul [Mul R] (c : R) (W : TTOperator d m n b R) : TTOperator d m n b R := ofTT (W.toTT.smul c)

/-- Scaling core `0` via `TTOperator.smul` scales `W.eval` by `c` when `0 < d`. -/
theorem eval_smul [CommSemiring R] [NeZero (b 0)] [NeZero (b (Fin.last d))]
    (c : R) (W : TTOperator d m n b R) (hd : 0 < d) : (W.smul c).eval = c • W.eval := by
  ext s s'; rw [smul, eval_ofTT, congr_fun (W.toTT.eval_smul c hd) _, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, eval_toTT]

/-- Direct-sum addition of two MPOs with unit boundary ranks, of bond rank `sumRank b₁ b₂`. -/
def add {b₁ b₂ : Fin (d + 1) → ℕ} [AddZeroClass R] (W₁ : TTOperator d m n b₁ R)
    (W₂ : TTOperator d m n b₂ R) (hb10 : b₁ 0 = 1) (hb1d : b₁ (Fin.last d) = 1)
    (hb20 : b₂ 0 = 1) (hb2d : b₂ (Fin.last d) = 1) : TTOperator d m n (sumRank b₁ b₂) R :=
  ofTT (W₁.toTT.add W₂.toTT hb10 hb1d hb20 hb2d)

/-- Evaluating the MPO direct sum `W₁.add W₂` yields `W₁.eval s s' + W₂.eval s s'` when `0 < d`. -/
theorem eval_add {b₁ b₂ : Fin (d + 1) → ℕ} [Semiring R]
    [NeZero (b₁ 0)] [NeZero (b₁ (Fin.last d))] [NeZero (b₂ 0)] [NeZero (b₂ (Fin.last d))]
    (W₁ : TTOperator d m n b₁ R) (W₂ : TTOperator d m n b₂ R)
    (hb10 : b₁ 0 = 1) (hb1d : b₁ (Fin.last d) = 1) (hb20 : b₂ 0 = 1) (hb2d : b₂ (Fin.last d) = 1)
    (hd : 0 < d) (s : (p : Fin d) → Fin (m p)) (s' : (p : Fin d) → Fin (n p)) :
    (W₁.add W₂ hb10 hb1d hb20 hb2d).eval s s' = W₁.eval s s' + W₂.eval s s' := by
  rw [add, eval_ofTT,
    congr_fun (TTDecomposition.eval_add W₁.toTT W₂.toTT hb10 hb1d hb20 hb2d hd) _,
    Pi.add_apply, eval_toTT, eval_toTT]

/-- Modewise Kronecker composition of `W₁` and `W₂`, of bond rank `fun i ↦ b₁ i * b₂ i`. -/
def comp {k : Fin d → ℕ} {b₁ b₂ : Fin (d + 1) → ℕ} [Semiring R]
    (W₁ : TTOperator d k m b₁ R) (W₂ : TTOperator d m n b₂ R) :
    TTOperator d k n (fun i ↦ b₁ i * b₂ i) R where
  cores p α s s'' β :=
    ∑ s' : Fin (m p), W₁.cores p (finProdFinEquiv.symm α).1 s s' (finProdFinEquiv.symm β).1 *
      W₂.cores p (finProdFinEquiv.symm α).2 s' s'' (finProdFinEquiv.symm β).2

private def colTT (W : TTOperator d m n b R) (s' : (p : Fin d) → Fin (n p)) :
    TTDecomposition d m b R where cores p α s β := W.cores p α s (s' p) β

private lemma eval_colTT [Semiring R] [NeZero (b 0)] [NeZero (b (Fin.last d))]
    (W : TTOperator d m n b R) (s : (p : Fin d) → Fin (m p)) (s' : (p : Fin d) → Fin (n p)) :
    (colTT W s').eval s = W.eval s s' := by
  have hpref : ∀ (j : ℕ) (hj : j ≤ d), (colTT W s').prefixMat j hj s = W.prefixMat j hj s s' := by
    intro j hj; induction j with
    | zero => rw [TTDecomposition.prefixMat_zero, prefixMat_zero]
    | succ j ih => rw [TTDecomposition.prefixMat_succ, prefixMat_succ, ih (Nat.le_of_succ_le hj)]
                   congr 1; ext α β; simp [colTT]
  rw [TTDecomposition.eval_def, eval_def, hpref d le_rfl]

/-- Exact evaluation identity for MPO composition `W₁.comp W₂`. -/
theorem eval_comp {k : Fin d → ℕ} {b₁ b₂ : Fin (d + 1) → ℕ} [CommSemiring R]
    [NeZero (b₁ 0)] [NeZero (b₁ (Fin.last d))] [NeZero (b₂ 0)] [NeZero (b₂ (Fin.last d))]
    (W₁ : TTOperator d k m b₁ R) (W₂ : TTOperator d m n b₂ R)
    (s : (p : Fin d) → Fin (k p)) (s'' : (p : Fin d) → Fin (n p)) :
    (W₁.comp W₂).eval s s'' = ∑ s' : (p : Fin d) → Fin (m p), W₁.eval s s' * W₂.eval s' s'' := by
  have hcol : colTT (W₁.comp W₂) s'' = W₁.applyTT (colTT W₂ s'') := by ext; rfl
  rw [← eval_colTT (W₁.comp W₂) s s'', hcol, W₁.eval_applyTT (colTT W₂ s'') s]
  exact Finset.sum_congr rfl fun s' _ ↦ by rw [eval_colTT]
end Contractions
end TTOperator
/-! ### 6. Spatial mode concatenation (`appendMode`, `appendRank`, `append`) -/
section SpatialConcatenation
variable {d₁ d₂ : ℕ}
section Modes
variable (n₁ : Fin d₁ → ℕ) (n₂ : Fin d₂ → ℕ)
/-- Concatenation of mode-dimension profiles `n₁ : Fin d₁ → ℕ` and `n₂ : Fin d₂ → ℕ`. -/
def appendMode (p : Fin (d₁ + d₂)) : ℕ :=
  if h : p.val < d₁ then n₁ ⟨p.val, h⟩ else n₂ ⟨p.val - d₁, by omega⟩

/-- Definitional expansion of `TensorTrain.appendMode`. -/
theorem appendMode_def (p : Fin (d₁ + d₂)) :
    appendMode n₁ n₂ p = if h : p.val < d₁ then n₁ ⟨p.val, h⟩ else n₂ ⟨p.val - d₁, by omega⟩ := rfl

/-- Left-block evaluation of `TensorTrain.appendMode` at `Fin.castAdd d₂ p`. -/
@[simp, grind =] theorem appendMode_castAdd (p : Fin d₁) :
    appendMode n₁ n₂ (Fin.castAdd d₂ p) = n₁ p := dite_eq_left p.isLt

/-- Right-block evaluation of `TensorTrain.appendMode` at `Fin.natAdd d₁ q`. -/
@[simp, grind =] theorem appendMode_natAdd (q : Fin d₂) :
    appendMode n₁ n₂ (Fin.natAdd d₁ q) = n₂ q := by
  rw [appendMode_def, dite_eq_right (by simp)]; exact congr_arg n₂ (Fin.ext (by simp))

/-- Equivalence splitting a multi-index on `appendMode n₁ n₂` into blocks on `n₁` and `n₂`. -/
def splitModeEquiv : ((p : Fin (d₁ + d₂)) → Fin (appendMode n₁ n₂ p)) ≃
    ((p : Fin d₁) → Fin (n₁ p)) × ((q : Fin d₂) → Fin (n₂ q)) where
  toFun s := (fun p ↦ Fin.cast (appendMode_castAdd n₁ n₂ p) (s (Fin.castAdd d₂ p)),
    fun q ↦ Fin.cast (appendMode_natAdd n₁ n₂ q) (s (Fin.natAdd d₁ q)))
  invFun uv p := if h : p.val < d₁ then Fin.cast (by simp [appendMode, h]) (uv.1 ⟨p.val, h⟩)
    else Fin.cast (by simp [appendMode, h]) (uv.2 ⟨p.val - d₁, by omega⟩)
  left_inv s := funext fun p ↦ by
    have hs : ∀ {a b : Fin (d₁ + d₂)} (_ : a = b), (s a).val = (s b).val :=
      fun h ↦ by cases h; rfl
    by_cases h : p.val < d₁ <;> simp only [h, ↓reduceDIte]
    · exact Fin.ext (by simp only [Fin.val_cast]; exact hs (Fin.ext rfl))
    · exact Fin.ext (by simp only [Fin.val_cast]; exact hs (Fin.ext (by simp; omega)))
  right_inv := fun ⟨_, v⟩ ↦
    Prod.ext (funext fun p ↦ Fin.ext (by simp [p.isLt])) <| funext fun q ↦ by
      have hv : ∀ {a b : Fin d₂} (_ : a = b), (v a).val = (v b).val :=
        fun h ↦ by cases h; rfl
      have hnot : ¬ ((Fin.natAdd d₁ q).val < d₁) := by simp
      exact Fin.ext (by simp only [Fin.val_cast, hnot, ↓reduceDIte]; exact hv (Fin.ext (by simp)))

/-- Left component of `TensorTrain.splitModeEquiv`. -/
@[simp, grind =] theorem splitModeEquiv_apply_fst
    (s : (p : Fin (d₁ + d₂)) → Fin (appendMode n₁ n₂ p)) (p : Fin d₁) :
    (splitModeEquiv n₁ n₂ s).1 p = Fin.cast (appendMode_castAdd n₁ n₂ p) (s (Fin.castAdd d₂ p)) :=
  rfl

/-- Right component of `TensorTrain.splitModeEquiv`. -/
@[simp, grind =] theorem splitModeEquiv_apply_snd
    (s : (p : Fin (d₁ + d₂)) → Fin (appendMode n₁ n₂ p)) (q : Fin d₂) :
    (splitModeEquiv n₁ n₂ s).2 q = Fin.cast (appendMode_natAdd n₁ n₂ q) (s (Fin.natAdd d₁ q)) := rfl
end Modes
/-- Bond-rank profile concatenating `r₁` and `r₂` across interface bond `k = d₁`. -/
def appendRank (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ) (k : Fin (d₁ + d₂ + 1)) : ℕ :=
  if h : k.val ≤ d₁ then r₁ ⟨k.val, Nat.lt_succ_of_le h⟩ else r₂ ⟨k.val - d₁, by omega⟩

/-- Definitional expansion of `TensorTrain.appendRank`. -/
theorem appendRank_def (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ) (k : Fin (d₁ + d₂ + 1)) :
    appendRank r₁ r₂ k =
      if h : k.val ≤ d₁ then r₁ ⟨k.val, Nat.lt_succ_of_le h⟩ else r₂ ⟨k.val - d₁, by omega⟩ := rfl

private lemma appendRank_of_le {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ}
    {k : Fin (d₁ + d₂ + 1)} (hk : k.val ≤ d₁) :
    appendRank r₁ r₂ k = r₁ ⟨k.val, Nat.lt_succ_of_le hk⟩ := dite_eq_left hk

private lemma appendRank_add {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ}
    (hr1 : r₁ (Fin.last d₁) = 1) (hr2 : r₂ 0 = 1) (j : ℕ) (hj : j ≤ d₂) :
    appendRank r₁ r₂ ⟨d₁ + j, by omega⟩ = r₂ ⟨j, Nat.lt_succ_of_le hj⟩ := by
  by_cases hj0 : j = 0
  · subst hj0; rw [appendRank_of_le (by simp)]; exact hr1.trans hr2.symm
  · have hnot : ¬ (d₁ + j ≤ d₁) := by omega
    rw [appendRank_def, dite_eq_right hnot]; exact congr_arg r₂ (Fin.ext (by dsimp; omega))

/-- Left bond of `appendRank` on the right block `¬ p.val < d₁` across unit interface ranks. -/
theorem appendRank_castSucc {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ}
    (hr1 : r₁ (Fin.last d₁) = 1) (hr2 : r₂ 0 = 1) {p : Fin (d₁ + d₂)} (hp : ¬ p.val < d₁) :
    appendRank r₁ r₂ p.castSucc = r₂ (⟨p.val - d₁, by omega⟩ : Fin d₂).castSucc := by
  rw [show p.castSucc = ⟨d₁ + (p.val - d₁), by omega⟩ from Fin.ext (by simp; omega)]
  exact appendRank_add hr1 hr2 (p.val - d₁) (by omega)

/-- Right bond of `appendRank` on the right block `¬ p.val < d₁`. -/
theorem appendRank_succ {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ}
    {p : Fin (d₁ + d₂)} (hp : ¬ p.val < d₁) :
    appendRank r₁ r₂ p.succ = r₂ (⟨p.val - d₁, by omega⟩ : Fin d₂).succ := by
  have hnot : ¬ (p.succ.val ≤ d₁) := by simp; omega
  rw [appendRank_def, dite_eq_right hnot]; exact congr_arg r₂ (Fin.ext (by simp; omega))

/-- Left boundary `NeZero` instance for `TensorTrain.appendRank`. -/
instance instNeZeroAppendRankZero (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ)
    [NeZero (r₁ 0)] : NeZero (appendRank r₁ r₂ 0) :=
  ⟨by rw [appendRank_of_le (Nat.zero_le d₁)]; exact NeZero.ne (r₁ 0)⟩

/-- Right boundary `NeZero` instance for `TensorTrain.appendRank`. -/
instance instNeZeroAppendRankLast (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ)
    [NeZero (r₁ (Fin.last d₁))] [NeZero (r₂ (Fin.last d₂))] :
    NeZero (appendRank r₁ r₂ (Fin.last (d₁ + d₂))) := by
  refine ⟨?_⟩; rw [appendRank_def]; split_ifs with h
  · obtain rfl : d₂ = 0 := by dsimp [Fin.last] at h; omega
    exact NeZero.ne (r₁ (Fin.last d₁))
  · rw [show (⟨(Fin.last (d₁ + d₂)).val - d₁, by omega⟩ : Fin (d₂ + 1)) = Fin.last d₂ from
      Fin.ext (by simp)]; exact NeZero.ne (r₂ (Fin.last d₂))

/-- Upper bound `appendRank r₁ r₂ k ≤ max R₁ R₂` from componentwise rank bounds. -/
theorem appendRank_le_max {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ} {R₁ R₂ : ℕ}
    (hr₁ : ∀ k, r₁ k ≤ R₁) (hr₂ : ∀ k, r₂ k ≤ R₂) (k : Fin (d₁ + d₂ + 1)) :
    appendRank r₁ r₂ k ≤ max R₁ R₂ := by
  rw [appendRank_def]; split_ifs with h
  · exact (hr₁ _).trans (le_max_left R₁ R₂)
  · exact (hr₂ _).trans (le_max_right R₁ R₂)

/-- Spatial concatenation of two TT decompositions across unit interface ranks. -/
def TTDecomposition.append {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ} {R : Type*}
    (T₁ : TTDecomposition d₁ n₁ r₁ R) (T₂ : TTDecomposition d₂ n₂ r₂ R)
    (hr1 : r₁ (Fin.last d₁) = 1) (hr2 : r₂ 0 = 1) :
    TTDecomposition (d₁ + d₂) (appendMode n₁ n₂) (appendRank r₁ r₂) R where
  cores p α s β := if hp : p.val < d₁ then
      T₁.cores ⟨p.val, hp⟩ (Fin.cast (by simp [appendRank, hp.le]) α)
        (Fin.cast (by simp [appendMode, hp]) s) (Fin.cast (by simp [appendRank, hp]) β)
    else T₂.cores ⟨p.val - d₁, by omega⟩ (Fin.cast (appendRank_castSucc hr1 hr2 hp) α)
      (Fin.cast (by simp [appendMode, hp]) s) (Fin.cast (appendRank_succ hp) β)

/-- Multiplicative evaluation of spatially concatenated TT decompositions. -/
theorem TTDecomposition.eval_append {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d₁))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d₂))]
    (T₁ : TTDecomposition d₁ n₁ r₁ R) (T₂ : TTDecomposition d₂ n₂ r₂ R)
    (hr1 : r₁ (Fin.last d₁) = 1) (hr2 : r₂ 0 = 1)
    (s : (p : Fin (d₁ + d₂)) → Fin (appendMode n₁ n₂ p)) : (T₁.append T₂ hr1 hr2).eval s =
      T₁.eval (splitModeEquiv n₁ n₂ s).1 * T₂.eval (splitModeEquiv n₁ n₂ s).2 := by
  let T := T₁.append T₂ hr1 hr2
  have h0_eq : appendRank r₁ r₂ ⟨0, Nat.zero_lt_succ _⟩ = r₁ ⟨0, Nat.zero_lt_succ d₁⟩ :=
    appendRank_of_le (Nat.zero_le d₁)
  have hpref1 : ∀ (k : ℕ) (hk : k ≤ d₁) (α : Fin (appendRank r₁ r₂ ⟨0, Nat.zero_lt_succ _⟩))
      (β : Fin (appendRank r₁ r₂ ⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_add_right d₁ d₂))⟩)),
      T.prefixMat k (hk.trans (Nat.le_add_right d₁ d₂)) s α β =
        T₁.prefixMat k hk (splitModeEquiv n₁ n₂ s).1
          (Fin.cast h0_eq α) (Fin.cast (appendRank_of_le hk) β) := by
    intro k hk; induction k with
    | zero => intro α β; rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
              simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_cast]
    | succ k ih =>
      intro α β; rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
        Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv (finCongr (appendRank_of_le (Nat.le_of_succ_le hk))) _ _ fun γ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk) α γ]; congr 1
      rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply]
      dsimp only [T, TTDecomposition.append]
      rw [dite_eq_left (show k < d₁ from hk), splitModeEquiv_apply_fst]
      exact tt_cores_congr T₁ rfl rfl rfl rfl
  have hpref2 : ∀ (j : ℕ) (hj : j ≤ d₂)
      (β : Fin (appendRank r₁ r₂ ⟨d₁ + j, Nat.lt_succ_of_le (Nat.add_le_add_left hj d₁)⟩)),
      T.prefixMat (d₁ + j) (Nat.add_le_add_left hj d₁) s ⟨0, NeZero.pos (appendRank r₁ r₂ 0)⟩ β =
        T₁.eval (splitModeEquiv n₁ n₂ s).1 * T₂.prefixMat j hj (splitModeEquiv n₁ n₂ s).2
          ⟨0, NeZero.pos (r₂ 0)⟩ (Fin.cast (appendRank_add hr1 hr2 j hj) β) := by
    intro j hj; induction j with
    | zero =>
      intro β; have hr1' : r₁ ⟨d₁, Nat.lt_succ_of_le le_rfl⟩ = 1 := hr1
      have hd1_eq := (appendRank_of_le (r₁ := r₁) (r₂ := r₂)
        (k := ⟨d₁, Nat.lt_succ_of_le (Nat.le_add_right d₁ d₂)⟩) le_rfl).trans hr1'
      have hβ0 : β.val = 0 := by have := β.isLt; dsimp at this ⊢; omega
      have h0eq : (⟨0, NeZero.pos (r₂ 0)⟩ : Fin (r₂ ⟨0, Nat.lt_succ_of_le hj⟩)) =
          Fin.cast (appendRank_add hr1 hr2 0 hj) β := Fin.ext hβ0.symm
      rw [TTDecomposition.prefixMat_zero, Matrix.one_apply, ite_eq_left h0eq, mul_one]
      change T.prefixMat d₁ (Nat.le_add_right d₁ d₂) s ⟨0, NeZero.pos (appendRank r₁ r₂ 0)⟩ β = _
      rw [hpref1 d₁ le_rfl, TTDecomposition.eval_def]
      exact congr_arg₂ _ (Fin.ext rfl) (Fin.ext hβ0)
    | succ j ih =>
      intro β; have hstep : d₁ + (j + 1) = (d₁ + j) + 1 := by omega
      have hpre : T.prefixMat (d₁ + (j + 1)) (Nat.add_le_add_left hj d₁) s
          ⟨0, NeZero.pos (appendRank r₁ r₂ 0)⟩ β = T.prefixMat ((d₁ + j) + 1) (by omega) s
          ⟨0, NeZero.pos (appendRank r₁ r₂ 0)⟩
          (Fin.cast (congr_arg (appendRank r₁ r₂) (Fin.ext hstep)) β) := by cases hstep; rfl
      rw [hpre, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ, Matrix.mul_apply,
        Matrix.mul_apply, Finset.mul_sum]
      refine Fintype.sum_equiv (finCongr (appendRank_add hr1 hr2 j (Nat.le_of_succ_le hj)))
        _ _ fun γ ↦ ?_
      rw [ih (Nat.le_of_succ_le hj) γ, mul_assoc]; congr 1; refine congr_arg₂ (· * ·) rfl ?_
      rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply]
      have hnot : ¬ (d₁ + j < d₁) := by omega
      dsimp only [T, TTDecomposition.append]; rw [dite_eq_right hnot, splitModeEquiv_apply_snd]
      have hs_val : ∀ {a b : Fin (d₁ + d₂)} (_ : a = b), (s a).val = (s b).val :=
        fun h ↦ by cases h; rfl
      refine tt_cores_congr T₂ (show (⟨(d₁ + j) - d₁, _⟩ : Fin d₂) = ⟨j, hj⟩ from
        Fin.ext (by dsimp; omega)) rfl ?_ rfl
      simp only [Fin.val_cast]
      exact hs_val (show ⟨d₁ + j, _⟩ = Fin.natAdd d₁ ⟨j, hj⟩ from Fin.ext (by simp))
  rw [TTDecomposition.eval_def, hpref2 d₂ le_rfl]
  congr 1; rw [TTDecomposition.eval_def]; exact congr_arg _ (Fin.ext rfl)

/-- Spatial concatenation of two MPOs across unit interface ranks. -/
def TTOperator.append {m₁ n₁ : Fin d₁ → ℕ} {m₂ n₂ : Fin d₂ → ℕ}
    {b₁ : Fin (d₁ + 1) → ℕ} {b₂ : Fin (d₂ + 1) → ℕ} {R : Type*}
    (W₁ : TTOperator d₁ m₁ n₁ b₁ R) (W₂ : TTOperator d₂ m₂ n₂ b₂ R)
    (hb1 : b₁ (Fin.last d₁) = 1) (hb2 : b₂ 0 = 1) :
    TTOperator (d₁ + d₂) (appendMode m₁ m₂) (appendMode n₁ n₂) (appendRank b₁ b₂) R where
  cores p α s s' β := if hp : p.val < d₁ then
      W₁.cores ⟨p.val, hp⟩ (Fin.cast (by simp [appendRank, hp.le]) α)
        (Fin.cast (by simp [appendMode, hp]) s) (Fin.cast (by simp [appendMode, hp]) s')
        (Fin.cast (by simp [appendRank, hp]) β)
    else W₂.cores ⟨p.val - d₁, by omega⟩ (Fin.cast (appendRank_castSucc hb1 hb2 hp) α)
      (Fin.cast (by simp [appendMode, hp]) s) (Fin.cast (by simp [appendMode, hp]) s')
      (Fin.cast (appendRank_succ hp) β)

/-- Multiplicative evaluation of spatially concatenated MPOs. -/
theorem TTOperator.eval_append {m₁ n₁ : Fin d₁ → ℕ} {m₂ n₂ : Fin d₂ → ℕ}
    {b₁ : Fin (d₁ + 1) → ℕ} {b₂ : Fin (d₂ + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (b₁ 0)] [NeZero (b₁ (Fin.last d₁))] [NeZero (b₂ 0)] [NeZero (b₂ (Fin.last d₂))]
    (W₁ : TTOperator d₁ m₁ n₁ b₁ R) (W₂ : TTOperator d₂ m₂ n₂ b₂ R)
    (hb1 : b₁ (Fin.last d₁) = 1) (hb2 : b₂ 0 = 1)
    (s : (p : Fin (d₁ + d₂)) → Fin (appendMode m₁ m₂ p))
    (s' : (p : Fin (d₁ + d₂)) → Fin (appendMode n₁ n₂ p)) : (W₁.append W₂ hb1 hb2).eval s s' =
      W₁.eval (splitModeEquiv m₁ m₂ s).1 (splitModeEquiv n₁ n₂ s').1 *
        W₂.eval (splitModeEquiv m₁ m₂ s).2 (splitModeEquiv n₁ n₂ s').2 := by
  have hs' : ∀ {a b : Fin (d₁ + d₂)} (_ : a = b), (s' a).val = (s' b).val :=
    fun h ↦ by cases h; rfl
  have hcol : TTOperator.colTT (W₁.append W₂ hb1 hb2) s' =
      (TTOperator.colTT W₁ (splitModeEquiv n₁ n₂ s').1).append
        (TTOperator.colTT W₂ (splitModeEquiv n₁ n₂ s').2) hb1 hb2 := by
    ext p α sp β; dsimp only [TTOperator.colTT, TTOperator.append, TTDecomposition.append]
    split_ifs with hp
    · simp only [splitModeEquiv_apply_fst]; congr 2
    · simp only [splitModeEquiv_apply_snd]
      have hp_eq : p = Fin.natAdd d₁ ⟨p.val - d₁, by omega⟩ := Fin.ext (by simp; omega)
      have harg : Fin.cast (dite_eq_right hp) (s' p) =
          Fin.cast (appendMode_natAdd n₁ n₂ ⟨p.val - d₁, by omega⟩)
            (s' (Fin.natAdd d₁ ⟨p.val - d₁, by omega⟩)) :=
        Fin.ext (by simp only [Fin.val_cast]; exact hs' hp_eq)
      rw [← harg]; congr 1
  rw [← TTOperator.eval_colTT, hcol, TTDecomposition.eval_append,
    TTOperator.eval_colTT, TTOperator.eval_colTT]
end SpatialConcatenation
/-! ### 7. Canonical forms and mixed-canonical Schmidt spectrum -/
private lemma coreRightMat_mul_transpose {rL₁ rL₂ m rR : ℕ} {R : Type*} [Semiring R]
    (G : Fin rL₁ → Fin m → Fin rR → R) (H : Fin rL₂ → Fin m → Fin rR → R) :
    coreRightMat G * (coreRightMat H)ᵀ =
      ∑ i : Fin m, (Matrix.of fun α β ↦ G α i β) * (Matrix.of fun α β ↦ H α i β)ᵀ := by
  ext α₁ α₂; simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
namespace TTDecomposition
section CanonicalCores
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
section Semiring
variable [Semiring R]
/-- Core `p` of `T` is left-canonical when `∑ s, (T.slice p s)ᵀ * T.slice p s = 1`. -/
def IsLeftCanonicalAt (T : TTDecomposition d n r R) (p : Fin d) : Prop :=
  ∑ s : Fin (n p), (T.slice p s)ᵀ * T.slice p s = 1

/-- Definitional expansion of `TensorTrain.TTDecomposition.IsLeftCanonicalAt`. -/
theorem isLeftCanonicalAt_def (T : TTDecomposition d n r R) (p : Fin d) :
    T.IsLeftCanonicalAt p ↔ ∑ s : Fin (n p), (T.slice p s)ᵀ * T.slice p s = 1 := Iff.rfl

/-- Characterization of `TensorTrain.TTDecomposition.IsLeftCanonicalAt`. -/
@[simp, grind =] theorem isLeftCanonicalAt_iff {T : TTDecomposition d n r R} {p : Fin d} :
    T.IsLeftCanonicalAt p ↔ ∑ s : Fin (n p), (T.slice p s)ᵀ * T.slice p s = 1 := Iff.rfl

/-- Equivalence between `IsLeftCanonicalAt` and left-unfolding column orthonormality. -/
theorem isLeftCanonicalAt_iff_coreLeftMat (T : TTDecomposition d n r R) (p : Fin d) :
    T.IsLeftCanonicalAt p ↔ (coreLeftMat (T.cores p))ᵀ * coreLeftMat (T.cores p) = 1 := by
  rw [isLeftCanonicalAt_def, transpose_coreLeftMat_mul (T.cores p) (T.cores p)]; simp_rw [slice_def]

/-- Core `p` of `T` is right-canonical when `∑ s, T.slice p s * (T.slice p s)ᵀ = 1`. -/
def IsRightCanonicalAt (T : TTDecomposition d n r R) (p : Fin d) : Prop :=
  ∑ s : Fin (n p), T.slice p s * (T.slice p s)ᵀ = 1

/-- Definitional expansion of `TensorTrain.TTDecomposition.IsRightCanonicalAt`. -/
theorem isRightCanonicalAt_def (T : TTDecomposition d n r R) (p : Fin d) :
    T.IsRightCanonicalAt p ↔ ∑ s : Fin (n p), T.slice p s * (T.slice p s)ᵀ = 1 := Iff.rfl

/-- Characterization of `TensorTrain.TTDecomposition.IsRightCanonicalAt`. -/
@[simp, grind =] theorem isRightCanonicalAt_iff {T : TTDecomposition d n r R} {p : Fin d} :
    T.IsRightCanonicalAt p ↔ ∑ s : Fin (n p), T.slice p s * (T.slice p s)ᵀ = 1 := Iff.rfl

/-- Equivalence between `IsRightCanonicalAt` and right-unfolding row orthonormality. -/
theorem isRightCanonicalAt_iff_coreRightMat (T : TTDecomposition d n r R) (p : Fin d) :
    T.IsRightCanonicalAt p ↔ coreRightMat (T.cores p) * (coreRightMat (T.cores p))ᵀ = 1 := by
  rw [isRightCanonicalAt_def, coreRightMat_mul_transpose (T.cores p) (T.cores p)]
  simp_rw [slice_def]

/-- Left block matrix `L_{\le k}` collecting row `0` of `T.prefixSubMat k hk`. -/
def leftBlockMat [NeZero (r 0)] (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) :
    Matrix ((q : {q : Fin d // q.val < k}) → Fin (n q.val)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R :=
  Matrix.of fun u α ↦ T.prefixSubMat k hk u ⟨0, NeZero.pos (r 0)⟩ α

/-- Definitional expansion of `TensorTrain.TTDecomposition.leftBlockMat`. -/
theorem leftBlockMat_def [NeZero (r 0)] (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) :
    T.leftBlockMat k hk = Matrix.of fun u α ↦ T.prefixSubMat k hk u ⟨0, NeZero.pos (r 0)⟩ α := rfl

/-- Entrywise evaluation of `TensorTrain.TTDecomposition.leftBlockMat`. -/
@[simp, grind =] theorem leftBlockMat_apply [NeZero (r 0)] (T : TTDecomposition d n r R) (k : ℕ)
    (hk : k ≤ d) (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val))
    (α : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    T.leftBlockMat k hk u α = T.prefixSubMat k hk u ⟨0, NeZero.pos (r 0)⟩ α := rfl

/-- Right block matrix `R_{\ge k}` collecting column `0` of `T.suffixSubMat k hk`. -/
def rightBlockMat [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ((q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) R :=
  Matrix.of fun α v ↦ T.suffixSubMat k hk v α ⟨0, NeZero.pos (r (Fin.last d))⟩

/-- Definitional expansion of `TensorTrain.TTDecomposition.rightBlockMat`. -/
theorem rightBlockMat_def [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) (k : ℕ)
    (hk : k ≤ d) : T.rightBlockMat k hk =
      Matrix.of fun α v ↦ T.suffixSubMat k hk v α ⟨0, NeZero.pos (r (Fin.last d))⟩ := rfl

/-- Entrywise evaluation of `TensorTrain.TTDecomposition.rightBlockMat`. -/
@[simp, grind =] theorem rightBlockMat_apply [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
    (k : ℕ) (hk : k ≤ d) (α : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩))
    (v : (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) :
    T.rightBlockMat k hk α v = T.suffixSubMat k hk v α ⟨0, NeZero.pos (r (Fin.last d))⟩ := rfl

/-- Unfolding factorization `prefixUnfolding T.eval k = T.leftBlockMat k hk * T.rightBlockMat k hk`.
-/
theorem prefixUnfolding_eval_eq_leftBlockMat_mul_rightBlockMat [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) :
    prefixUnfolding T.eval k = T.leftBlockMat k hk * T.rightBlockMat k hk := by
  ext u v; rw [prefixUnfolding_apply, T.eval_eq_prefixMat_mul_suffixMat k hk,
    ← T.prefixSubMat_eq_prefixMat k hk, ← T.suffixSubMat_eq_suffixMat k hk,
    Matrix.mul_apply, Matrix.mul_apply]
  have hu : (fun q : {q : Fin d // q.val < k} ↦ spliceIdx k u v q.val) = u :=
    funext fun q ↦ spliceIdx_of_lt u v q.property
  have hv : (fun q : {q : Fin d // k ≤ q.val} ↦ spliceIdx k u v q.val) = v :=
    funext fun q ↦ spliceIdx_of_ge u v q.property
  rw [hu, hv]; rfl
end Semiring
/-- Column orthonormality `(T.leftBlockMat k hk)ᵀ * T.leftBlockMat k hk = 1` when `r 0 = 1` and
every prefix core `p < k` is left-canonical. -/
theorem transpose_leftBlockMat_mul_self [CommSemiring R] [NeZero (r 0)]
    (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (hr0 : r 0 = 1)
    (hcanon : ∀ p : Fin d, p.val < k → T.IsLeftCanonicalAt p) :
    (T.leftBlockMat k hk)ᵀ * T.leftBlockMat k hk = 1 := by
  have hgram : ∀ (j : ℕ) (hj : j ≤ d), j ≤ k → ∑ u : (q : {q : Fin d // q.val < j}) → Fin (n q.val),
      (T.prefixSubMat j hj u)ᵀ * T.prefixSubMat j hj u = 1 := by
    intro j hj hjk; induction j with
    | zero =>
      have : IsEmpty {q : Fin d // q.val < 0} := ⟨fun q ↦ Nat.not_lt_zero _ q.property⟩
      rw [Fintype.sum_unique, prefixSubMat, Matrix.transpose_one, Matrix.mul_one]
    | succ j ih =>
      rw [← (prefixStepIdxEquiv hj).sum_comp]; simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm, ← (isLeftCanonicalAt_def T ⟨j, hj⟩).mp (hcanon ⟨j, hj⟩ hjk)]
      refine Finset.sum_congr rfl fun s _ ↦ by
        rw [← Matrix.mul_one (T.slice ⟨j, hj⟩ s)ᵀ,
          ← ih (Nat.le_of_succ_le hj) (Nat.le_of_succ_le hjk), Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [prefixSubMat, prefixStepIdxEquiv_fst, prefixStepIdxEquiv_snd, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
  rw [← hgram k hk le_rfl]; ext α β
  simp only [Matrix.mul_apply, Matrix.transpose_apply, leftBlockMat_apply, Matrix.sum_apply]
  have hr0' : r ⟨0, Nat.zero_lt_succ d⟩ = 1 := hr0; refine Finset.sum_congr rfl fun u _ ↦ ?_
  symm; rw [← (finCongr hr0').symm.sum_comp, Fin.sum_univ_one]
  exact congr_arg₂ (fun x y ↦ T.prefixSubMat k hk u x α * T.prefixSubMat k hk u y β)
    (Fin.ext rfl) (Fin.ext rfl)

/-- Row orthonormality `T.rightBlockMat k hk * (T.rightBlockMat k hk)ᵀ = 1` when
`r (Fin.last d) = 1` and every suffix core `p ≥ k` is right-canonical. -/
theorem rightBlockMat_mul_transpose_self [CommSemiring R] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (hrd : r (Fin.last d) = 1)
    (hcanon : ∀ p : Fin d, k ≤ p.val → T.IsRightCanonicalAt p) :
    T.rightBlockMat k hk * (T.rightBlockMat k hk)ᵀ = 1 := by
  have hgram : ∀ (j : ℕ) (hj : j ≤ d), k ≤ j → ∑ v : (q : {q : Fin d // j ≤ q.val}) → Fin (n q.val),
      T.suffixSubMat j hj v * (T.suffixSubMat j hj v)ᵀ = 1 := by
    refine suffix_induction (fun j hj ↦ k ≤ j →
        ∑ v : (q : {q : Fin d // j ≤ q.val}) → Fin (n q.val),
          T.suffixSubMat j hj v * (T.suffixSubMat j hj v)ᵀ = 1)
      (fun _ ↦ ?_) (fun j hlt ih hkj ↦ ?_)
    · have : IsEmpty {q : Fin d // d ≤ q.val} := ⟨fun q ↦ Nat.not_lt_of_ge q.property q.val.isLt⟩
      have hlast : T.suffixSubMat d le_rfl default = 1 := by
        rw [suffixSubMat, dite_eq_right (Nat.lt_irrefl d)]; ext α β
        simp [Matrix.one_apply, Fin.ext_iff]
      rw [Fintype.sum_unique, hlast, Matrix.transpose_one, Matrix.mul_one]
    · rw [← (suffixStepIdxEquiv hlt).sum_comp]; simp only [Fintype.sum_prod_type]
      rw [← (isRightCanonicalAt_def T ⟨j, hlt⟩).mp (hcanon ⟨j, hlt⟩ hkj)]
      refine Finset.sum_congr rfl fun s _ ↦ by
        nth_rw 1 [← Matrix.mul_one (T.slice ⟨j, hlt⟩ s)]
        rw [← ih (Nat.le_succ_of_le hkj), Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [suffixSubMat, dite_eq_left hlt, suffixStepIdxEquiv_fst, suffixStepIdxEquiv_snd,
          Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [← hgram k hk le_rfl]; ext α β
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rightBlockMat_apply, Matrix.sum_apply]
  have hrd' : r ⟨d, Nat.lt_succ_self d⟩ = 1 := hrd; refine Finset.sum_congr rfl fun v _ ↦ ?_
  symm; rw [← (finCongr hrd').symm.sum_comp, Fin.sum_univ_one]
  exact congr_arg₂ (fun x y ↦ T.suffixSubMat k hk v α x * T.suffixSubMat k hk v β y)
    (Fin.ext rfl) (Fin.ext rfl)
end CanonicalCores
end TTDecomposition
private lemma sum_sq_eq_trace_transpose_mul {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) : ∑ u : I, ∑ v : J, (M u v) ^ 2 = Matrix.trace (Mᵀ * M) := by
  rw [Matrix.trace, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma transpose_mul_center_mul {I J : Type*} [Fintype I] {rL rR : ℕ}
    {L : Matrix I (Fin rL) ℝ} (hL : Lᵀ * L = 1) (C : Matrix (Fin rL) (Fin rR) ℝ)
    (R : Matrix (Fin rR) J ℝ) : (L * C * R)ᵀ * (L * C * R) = Rᵀ * (Cᵀ * C) * R := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc Rᵀ * (Cᵀ * Lᵀ) * (L * C * R)
    _ = Rᵀ * (Cᵀ * ((Lᵀ * L) * C)) * R := by simp only [Matrix.mul_assoc]
    _ = Rᵀ * (Cᵀ * C) * R := by rw [hL, Matrix.one_mul]

/-- Frobenius norm-squared isometry for `L * C * R` when `Lᵀ * L = 1` and `R * Rᵀ = 1`. -/
theorem sum_sq_mul_center_mul_eq {I J : Type*} [Fintype I] [Fintype J] {rL rR : ℕ}
    {L : Matrix I (Fin rL) ℝ} (hL : Lᵀ * L = 1) {R : Matrix (Fin rR) J ℝ} (hR : R * Rᵀ = 1)
    (C : Matrix (Fin rL) (Fin rR) ℝ) :
    ∑ u : I, ∑ v : J, ((L * C * R) u v) ^ 2 = ∑ α : Fin rL, ∑ β : Fin rR, (C α β) ^ 2 := by
  rw [sum_sq_eq_trace_transpose_mul, sum_sq_eq_trace_transpose_mul,
    transpose_mul_center_mul hL C R, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul]

/-- Frobenius distance isometry for mixed-canonical perturbations `L * C * R - L * C' * R`. -/
theorem sum_sq_mul_center_mul_sub_eq {I J : Type*} [Fintype I] [Fintype J] {rL rR : ℕ}
    {L : Matrix I (Fin rL) ℝ} (hL : Lᵀ * L = 1) {R : Matrix (Fin rR) J ℝ} (hR : R * Rᵀ = 1)
    (C C' : Matrix (Fin rL) (Fin rR) ℝ) : ∑ u : I, ∑ v : J, ((L * C * R - L * C' * R) u v) ^ 2 =
      ∑ α : Fin rL, ∑ β : Fin rR, ((C - C') α β) ^ 2 := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, sum_sq_mul_center_mul_eq hL hR (C - C')]

private lemma mem_spectrum_real_iff_exists_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (μ : ℝ) : μ ∈ spectrum ℝ M ↔ ∃ x : n → ℝ, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_injective_iff_isUnit]
  have hinj : Function.Injective ((μ • (1 : Matrix n n ℝ) - M).mulVec) ↔
      ∀ x : n → ℝ, (μ • (1 : Matrix n n ℝ) - M) *ᵥ x = 0 → x = 0 := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  rw [hinj]; push Not; refine exists_congr fun x ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  exact and_comm

/-- Exact Schmidt singular-value identity `(L * C * R).posSingularValueSet = C.posSingularValueSet`
when `Lᵀ * L = 1` and `R * Rᵀ = 1`. -/
theorem posSingularValueSet_mul_center_mul {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {rL rR : ℕ} {L : Matrix I (Fin rL) ℝ} (hL : Lᵀ * L = 1) {R : Matrix (Fin rR) J ℝ}
    (hR : R * Rᵀ = 1) (C : Matrix (Fin rL) (Fin rR) ℝ) :
    (L * C * R).posSingularValueSet = C.posSingularValueSet := by
  ext s; by_cases hs : 0 < s
  · rw [Matrix.mem_posSingularValueSet_iff_sq_mem_spectrum _ hs,
      Matrix.mem_posSingularValueSet_iff_sq_mem_spectrum _ hs,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_mul_center_mul hL C R, mem_spectrum_real_iff_exists_eigenvector,
      mem_spectrum_real_iff_exists_eigenvector]
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'; let G := Cᵀ * C; constructor
    · rintro ⟨x, hx0, hmul⟩; refine ⟨R *ᵥ x, fun hy0 ↦ ?_, ?_⟩
      · have h0 : (s ^ 2) • x = 0 := by
          rw [← hmul, ← Matrix.mulVec_mulVec, hy0, Matrix.mulVec_zero]
        exact hx0 ((smul_eq_zero.mp h0).resolve_left hs2)
      · calc G *ᵥ (R *ᵥ x)
          _ = ((R * Rᵀ) * G * R) *ᵥ x := by rw [hR, Matrix.one_mul, Matrix.mulVec_mulVec]
          _ = R *ᵥ ((Rᵀ * G * R) *ᵥ x) := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = (s ^ 2) • (R *ᵥ x) := by rw [hmul, Matrix.mulVec_smul]
    · rintro ⟨y, hy0, hmul⟩; refine ⟨Rᵀ *ᵥ y, fun hx0 ↦ hy0 ?_, ?_⟩
      · calc y = (R * Rᵀ) *ᵥ y := by rw [hR, Matrix.one_mulVec]
          _ = 0 := by rw [← Matrix.mulVec_mulVec, hx0, Matrix.mulVec_zero]
      · calc (Rᵀ * G * R) *ᵥ (Rᵀ *ᵥ y)
          _ = Rᵀ *ᵥ (G *ᵥ y) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, hR, Matrix.mul_one]
          _ = (s ^ 2) • (Rᵀ *ᵥ y) := by rw [hmul, Matrix.mulVec_smul]
  · simp [Matrix.mem_posSingularValueSet_iff, hs]

/-! ### 8. Concrete two-mode (`d = 2`, `n = 2`) witnesses -/

/-- Concrete two-mode (`d = 2`, `n = fun _ ↦ 2`) witness for `TTOperator` and `applyTT`. -/
theorem exists_ttOperator_applyTT_fin_two :
    ∃ (W : TTOperator 2 (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 1) ℝ)
      (T : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ),
      W.eval ≠ (TTOperator.idOp 2 (fun _ ↦ 2) ℝ).eval ∧
      (W.applyTT T).eval ≠ 0 ∧ (W.applyTT T).eval = W.toLinearMap T.eval := by
  let W : TTOperator 2 (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 1) ℝ :=
    ⟨fun _ _ s s' _ ↦ if s ≠ s' then 1 else 0⟩
  let T : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ :=
    TTDecomposition.ofOuterProd (fun _ s ↦ if s = 0 then 1 else 0)
  have hW10 : W.eval (fun _ ↦ 1) (fun _ ↦ 0) = 1 := by
    simp [W, TTOperator.eval_def, TTOperator.prefixMat, TTOperator.slice, Matrix.mul_apply]
  refine ⟨W, T, ?_, ?_, W.eval_applyTT_eq_toLinearMap T⟩
  · intro hEq; have h := congr_fun (congr_fun hEq (fun _ ↦ 1)) (fun _ ↦ 0)
    have hne : (fun _ : Fin 2 ↦ (1 : Fin 2)) ≠ (fun _ ↦ 0) :=
      fun hfn ↦ absurd (congr_fun hfn 0) (by decide)
    rw [hW10, TTOperator.eval_idOp, ite_eq_right hne] at h; exact one_ne_zero h
  · intro hZero; have h := congr_fun hZero (fun _ ↦ 1)
    rw [Pi.zero_apply, W.eval_applyTT T (fun _ ↦ 1), TTDecomposition.eval_ofOuterProd,
      Finset.sum_eq_single (fun _ ↦ 0) (fun s' _ hs' ↦ by
          have hex : ∃ p : Fin 2, s' p ≠ 0 := by
            by_contra hall; push Not at hall; exact hs' (funext hall)
          obtain ⟨p, hp⟩ := hex
          rw [Matrix.outerProd_apply, Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp),
            mul_zero])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _))), hW10, Matrix.outerProd_apply] at h
    norm_num at h

/-- Positive canonical-form witness on `(Fin 2 → Fin 2) → ℝ`. -/
theorem exists_isLeftCanonicalAt_fin_two : ∃ T : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ,
      T.eval ≠ 0 ∧ ∀ p : Fin 2, T.IsLeftCanonicalAt p ∧ T.IsRightCanonicalAt p := by
  let T := TTDecomposition.ofOuterProd (fun (_ : Fin 2) (s : Fin 2) ↦ if s = 0 then (1 : ℝ) else 0)
  refine ⟨T, fun h0 ↦ ?_, fun p ↦ ⟨?_, ?_⟩⟩
  · have h := congr_fun h0 (fun _ ↦ 0)
    rw [TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply, Pi.zero_apply] at h; norm_num at h
  · rw [TTDecomposition.isLeftCanonicalAt_def]; ext α β; fin_cases α; fin_cases β
    simp [T, Matrix.mul_apply]
  · rw [TTDecomposition.isRightCanonicalAt_def]; ext α β; fin_cases α; fin_cases β
    simp [T, Matrix.mul_apply]

/-- Negative canonical-form witness on `(Fin 2 → Fin 2) → ℝ`. -/
theorem exists_not_isLeftCanonicalAt_fin_two :
    ∃ T : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ, T.eval ≠ 0 ∧ ¬ T.IsLeftCanonicalAt 0 := by
  let T : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ := TTDecomposition.ofOuterProd (fun _ _ ↦ 1)
  refine ⟨T, fun h0 ↦ ?_, fun hL ↦ ?_⟩
  · have h := congr_fun h0 (fun _ ↦ 0)
    rw [TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply, Pi.zero_apply] at h; norm_num at h
  · have h := congr_fun (congr_fun ((TTDecomposition.isLeftCanonicalAt_def T 0).mp hL) 0) 0
    simp only [T, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply, TTDecomposition.slice_apply, TTDecomposition.cores_ofOuterProd,
      Matrix.one_apply_eq] at h; norm_num at h
end TensorTrain
