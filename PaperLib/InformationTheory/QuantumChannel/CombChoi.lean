module

public import PaperLib.InformationTheory.QuantumChannel.SequentialComb

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Sequential Comb Choi Operators and Performance Tensors

This module develops the Choi–Jamiołkowski formalism and link-product trace identity for
sequential $m$-slot quantum combs on `CStarMatrix n n ℂ`:

1. **Comb wire products and task reindexing**: `QuantumInformation.CombWirePrefix`,
   `QuantumInformation.CombWire`, `QuantumInformation.CombSlotProd`,
   `QuantumInformation.combWireSplitEquiv`, `QuantumInformation.combWireTaskEquiv`,
   `QuantumInformation.combWireMainProj`, and `QuantumInformation.combWireSlotProj`.
2. **Sequential comb Choi operator and positivity**: `QuantumInformation.combChoiStep`,
   `QuantumInformation.SequentialComb.choiOperator`, and
   `QuantumInformation.SequentialComb.choiOperator_nonneg`, constructing the $(m + 1)$-tooth
   Choi–Jamiołkowski link-product matrix inductively and proving it is positive semidefinite.
3. **Performance tensors and link-product trace identity**:
   `QuantumInformation.choiMatrixFlat`, `QuantumInformation.slotTensorPrefix`,
   `QuantumInformation.performanceTensor`, `QuantumInformation.performanceTensor_nonneg`,
   `QuantumInformation.performanceTensor_ofUnitary`,
   `QuantumInformation.SequentialComb.trace_choiOperator_mul_performanceTensor`, and
   `QuantumInformation.exists_sequentialComb_fin_two_fidelity_witness`.

## Main declarations

- `QuantumInformation.CombWirePrefix`, `QuantumInformation.CombWire`,
  `QuantumInformation.CombSlotProd`, `QuantumInformation.combWireSplitEquiv`,
  `QuantumInformation.combWireTaskEquiv`, `QuantumInformation.combWireMainProj`,
  `QuantumInformation.combWireSlotProj`.
- `QuantumInformation.combChoiStep`, `QuantumInformation.SequentialComb.choiOperator`,
  `QuantumInformation.SequentialComb.choiOperator_nonneg`.
- `QuantumInformation.choiMatrixFlat`, `QuantumInformation.slotTensorPrefix`,
  `QuantumInformation.performanceTensor`, `QuantumInformation.performanceTensor_nonneg`,
  `QuantumInformation.performanceTensor_ofUnitary`,
  `QuantumInformation.SequentialComb.trace_choiOperator_mul_performanceTensor`,
  `QuantumInformation.exists_sequentialComb_fin_two_fidelity_witness`.

## References

* Yin Mo, Lei Zhang, Yu-Ao Chen, Yingjian Liu, Tengxiang Lin, et al., *Parameterized quantum
  comb and simpler circuits for reversing unknown qubit-unitary operations*, arXiv:2403.03761
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

universe u v

namespace QuantumInformation

/-! ### 1. Wire products and task reindexing for sequential combs -/

section WireProducts

/-- Prefix wire product index set of the first `k + 1` teeth (`k ≤ m`) of an $m$-slot comb. -/
@[expose] def CombWirePrefix (P F : Type u) {m : ℕ} (I O : Fin m → Type u) :
    (k : ℕ) → k ≤ m → Type u
  | 0, _ => combInWire P O 0 × combOutWire I F 0
  | k + 1, hk =>
      CombWirePrefix P F I O k (Nat.le_of_succ_le hk) ×
        (combInWire P O ⟨k + 1, by omega⟩ × combOutWire I F ⟨k + 1, by omega⟩)

/-- Full wire index set of all $m + 1$ teeth of an $m$-slot sequential quantum comb. -/
@[expose] def CombWire (m : ℕ) (P F : Type u) (I O : Fin m → Type u) : Type u :=
  CombWirePrefix P F I O m le_rfl

/-- Nested product of the first `k` slot input-output pairs `I j × O j` (`k ≤ m`). -/
@[expose] def CombSlotProd {m : ℕ} (I O : Fin m → Type u) : (k : ℕ) → k ≤ m → Type u
  | 0, _ => PUnit.{u + 1}
  | k + 1, hk => CombSlotProd I O k (Nat.le_of_succ_le hk) × (I ⟨k, hk⟩ × O ⟨k, hk⟩)

/-- `Fintype` instance on `CombWirePrefix P F I O k hk`. -/
instance instFintypeCombWirePrefix (P F : Type u) {m : ℕ} (I O : Fin m → Type u)
    [Fintype P] [Fintype F] [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] :
    ∀ (k : ℕ) (hk : k ≤ m), Fintype (CombWirePrefix P F I O k hk)
  | 0, _ => inferInstanceAs (Fintype (combInWire P O 0 × combOutWire I F 0))
  | k + 1, hk =>
      let _ := instFintypeCombWirePrefix P F I O k (Nat.le_of_succ_le hk)
      inferInstanceAs (Fintype
        (CombWirePrefix P F I O k (Nat.le_of_succ_le hk) ×
          (combInWire P O ⟨k + 1, by omega⟩ × combOutWire I F ⟨k + 1, by omega⟩)))

/-- `Fintype` instance on `CombWire m P F I O`. -/
instance instFintypeCombWire (m : ℕ) (P F : Type u) (I O : Fin m → Type u)
    [Fintype P] [Fintype F] [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] :
    Fintype (CombWire m P F I O) :=
  instFintypeCombWirePrefix P F I O m le_rfl

/-- `Fintype` instance on `CombSlotProd I O k hk`. -/
instance instFintypeCombSlotProd {m : ℕ} (I O : Fin m → Type u)
    [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] :
    ∀ (k : ℕ) (hk : k ≤ m), Fintype (CombSlotProd I O k hk)
  | 0, _ => inferInstanceAs (Fintype PUnit.{u + 1})
  | k + 1, hk =>
      let _ := instFintypeCombSlotProd I O k (Nat.le_of_succ_le hk)
      inferInstanceAs (Fintype
        (CombSlotProd I O k (Nat.le_of_succ_le hk) × (I ⟨k, hk⟩ × O ⟨k, hk⟩)))

/-- Equivalence splitting `CombWirePrefix P F I O k hk` into the open outer pair
`P × combOutWire I F ⟨k, _⟩` and the contracted slot pairs `CombSlotProd I O k hk`. -/
@[expose] def combWireSplitEquiv (P F : Type u) {m : ℕ} (I O : Fin m → Type u) :
    ∀ (k : ℕ) (hk : k ≤ m),
      CombWirePrefix P F I O k hk ≃ (P × combOutWire I F ⟨k, by omega⟩) × CombSlotProd I O k hk
  | 0, _ =>
      { toFun := fun ⟨p, out₀⟩ ↦ ((p, out₀), PUnit.unit)
        invFun := fun ⟨⟨p, out₀⟩, _⟩ ↦ ⟨p, out₀⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  | k + 1, hk =>
      let ih := combWireSplitEquiv P F I O k (Nat.le_of_succ_le hk)
      let j : Fin m := ⟨k, hk⟩
      let eCast := combOutWireCastEquiv I F j
      { toFun := fun ⟨w, ⟨o, outNext⟩⟩ ↦
          let ⟨⟨p, iWire⟩, s⟩ := ih w
          ((p, outNext), (s, (eCast iWire, o)))
        invFun := fun ⟨⟨p, outNext⟩, ⟨s, ⟨i, o⟩⟩⟩ ↦
          ⟨ih.symm ((p, eCast.symm i), s), ⟨o, outNext⟩⟩
        left_inv := fun ⟨w, ⟨o, outNext⟩⟩ ↦ by
          dsimp only
          simp only [eCast.symm_apply_apply]
          congr 1
          exact ih.left_inv w
        right_inv := fun ⟨⟨p, outNext⟩, ⟨s, ⟨i, o⟩⟩⟩ ↦ by
          simp [ih.apply_symm_apply, eCast.apply_symm_apply] }

/-- Canonical equivalence reindexing `CombWire m P F I O` into
`(P × F) × CombSlotProd I O m le_rfl`. -/
@[expose] def combWireTaskEquiv (m : ℕ) (P F : Type u) (I O : Fin m → Type u) :
    CombWire m P F I O ≃ (P × F) × CombSlotProd I O m le_rfl :=
  (combWireSplitEquiv P F I O m le_rfl).trans
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl P) (combOutWireLastEquiv I F)) (Equiv.refl _))

/-- Projection of a full comb wire index onto the main input-output pair `P × F`. -/
def combWireMainProj {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    (w : CombWire m P F I O) : P × F :=
  (combWireTaskEquiv m P F I O w).1

/-- Definitional expansion of `combWireMainProj`. -/
theorem combWireMainProj_def {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    (w : CombWire m P F I O) :
    combWireMainProj w = (combWireTaskEquiv m P F I O w).1 := by
  rfl

private def combSlotProdProj {m : ℕ} {I O : Fin m → Type u} :
    ∀ {k : ℕ} (hk : k ≤ m), CombSlotProd I O k hk → ∀ j : Fin m, j.val < k → I j × O j
  | 0, _, _, j, hj => False.elim (Nat.not_lt_zero j.val hj)
  | k + 1, hk, ⟨s, pair⟩, j, hj =>
      if hjk : j.val = k then
        have hfin : (⟨k, hk⟩ : Fin m) = j := Fin.ext hjk.symm
        cast (congrArg (fun r : Fin m ↦ I r × O r) hfin) pair
      else
        combSlotProdProj (Nat.le_of_succ_le hk) s j (by omega)

/-- Projection of a full comb wire index onto slot pair `I j × O j` for `j : Fin m`. -/
def combWireSlotProj {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    (w : CombWire m P F I O) (j : Fin m) : I j × O j :=
  combSlotProdProj le_rfl (combWireTaskEquiv m P F I O w).2 j j.isLt

private lemma combWireSlotProj_def {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    (w : CombWire m P F I O) (j : Fin m) :
    combWireSlotProj w j = combSlotProdProj le_rfl (combWireTaskEquiv m P F I O w).2 j j.isLt :=
  rfl

end WireProducts

/-! ### 2. Sequential comb Choi operator and positivity -/

section CombChoiOperator

private def singleMat {n : Type*} (i j : n) : Matrix n n ℂ :=
  let _ := Classical.decEq n
  Matrix.single i j 1

private lemma singleMat_eq_stdBasis {n : Type*} [DecidableEq n] (i j : n) :
    CStarMatrix.ofMatrix (singleMat i j) = CStarMatrix.stdBasis i j := by
  ext a b
  change (let _ := Classical.decEq n; Matrix.single i j (1 : ℂ) a b) =
    CStarMatrix.stdBasis i j a b
  rw [Subsingleton.elim (Classical.decEq n) ‹DecidableEq n›]
  simp [Matrix.single_apply, CStarMatrix.stdBasis_apply]

variable {m : ℕ} {P F : Type u} {I O : Fin m → Type u} {Aux : Fin (m + 2) → Type v}
  [Fintype P] [Fintype F] [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]

/-- Inductive Choi–Jamiołkowski prefix matrix `combChoiStep c k hk` of the first `k + 1` teeth of
sequential comb `c`, living on `(Aux ⟨k + 1, _⟩ × CombWirePrefix P F I O k hk)`. -/
def combChoiStep (c : SequentialComb m P F I O Aux) :
    ∀ (k : ℕ) (hk : k ≤ m),
      CStarMatrix (Aux ⟨k + 1, by omega⟩ × CombWirePrefix P F I O k hk)
        (Aux ⟨k + 1, by omega⟩ × CombWirePrefix P F I O k hk) ℂ
  | 0, _ =>
      CStarMatrix.ofMatrix <| Matrix.of fun ⟨a₁, (p₁, out₁)⟩ ⟨a₂, (p₂, out₂)⟩ ↦
        (c.tooth 0 (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ singleMat p₁ p₂))) (a₁, out₁) (a₂, out₂)
  | k + 1, hk =>
      let prev := combChoiStep c k (Nat.le_of_succ_le hk)
      CStarMatrix.ofMatrix <| Matrix.of fun ⟨a'₁, (w₁, (in₁, out₁))⟩ ⟨a'₂, (w₂, (in₂, out₂))⟩ ↦
        ∑ b₁ : Aux ⟨k + 1, by omega⟩, ∑ b₂ : Aux ⟨k + 1, by omega⟩,
          prev (b₁, w₁) (b₂, w₂) *
            (c.tooth ⟨k + 1, by omega⟩
              (CStarMatrix.ofMatrix (singleMat (b₁, in₁) (b₂, in₂)))) (a'₁, out₁) (a'₂, out₂)

/-- Entrywise formula for `combChoiStep` at `k = 0`. -/
theorem combChoiStep_zero_apply (c : SequentialComb m P F I O Aux) [DecidableEq P]
    (a₁ a₂ : Aux ⟨1, by omega⟩) (p₁ p₂ : P)
    (out₁ out₂ : combOutWire I F 0) :
    combChoiStep c 0 (Nat.zero_le m) (a₁, (p₁, out₁)) (a₂, (p₂, out₂)) =
      (c.tooth 0 (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ (Matrix.single p₁ p₂ 1 : Matrix P P ℂ))))
        (a₁, out₁) (a₂, out₂) := by
  change (c.tooth 0 (CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ singleMat p₁ p₂))) (a₁, out₁) (a₂, out₂) = _
  have hsing : singleMat p₁ p₂ = Matrix.single p₁ p₂ (1 : ℂ) := by
    have h := singleMat_eq_stdBasis (n := P) p₁ p₂
    rw [CStarMatrix.stdBasis_def] at h
    exact CStarMatrix.ofMatrix.injective h
  exact congrArg (fun M ↦ (c.tooth 0 (CStarMatrix.ofMatrix
    (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ M))) (a₁, out₁) (a₂, out₂)) hsing

/-- Entrywise recurrence for `combChoiStep` at `k + 1`. -/
theorem combChoiStep_succ_apply (c : SequentialComb m P F I O Aux)
    (k : ℕ) (hk : k + 1 ≤ m)
    [DecidableEq (Aux ⟨k + 1, by omega⟩)] [DecidableEq (O ⟨k, hk⟩)]
    (a'₁ a'₂ : Aux ⟨k + 2, by omega⟩)
    (w₁ w₂ : CombWirePrefix P F I O k (Nat.le_of_succ_le hk))
    (in₁ in₂ : O ⟨k, hk⟩)
    (out₁ out₂ : combOutWire I F ⟨k + 1, by omega⟩) :
    combChoiStep c (k + 1) hk (a'₁, (w₁, (in₁, out₁))) (a'₂, (w₂, (in₂, out₂))) =
      ∑ b₁ : Aux ⟨k + 1, by omega⟩, ∑ b₂ : Aux ⟨k + 1, by omega⟩,
        combChoiStep c k (Nat.le_of_succ_le hk) (b₁, w₁) (b₂, w₂) *
          (c.tooth ⟨k + 1, by omega⟩
            ((CStarMatrix.stdBasis (b₁, in₁) (b₂, in₂) :
              CStarMatrix (Aux ⟨k + 1, by omega⟩ × O ⟨k, hk⟩)
                (Aux ⟨k + 1, by omega⟩ × O ⟨k, hk⟩) ℂ))) (a'₁, out₁) (a'₂, out₂) := by
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  congr 1
  exact congrArg (fun Z ↦ (c.tooth ⟨k + 1, by omega⟩ Z) (a'₁, out₁) (a'₂, out₂))
    (singleMat_eq_stdBasis (b₁, in₁) (b₂, in₂))

private lemma step_pos_of_pos {A1 A2 Wk In Out Sidx : Type*}
    [Fintype A1] [Fintype A2] [Fintype Wk] [Fintype In] [Fintype Out] [Fintype Sidx]
    (M : CStarMatrix (A1 × Wk) (A1 × Wk) ℂ) (hM : 0 ≤ M)
    (R : Sidx → (A1 × In) × (A2 × Out) → ℂ)
    (x : A2 × (Wk × (In × Out)) → ℂ) :
    0 ≤ ∑ p : A2 × (Wk × (In × Out)), ∑ q : A2 × (Wk × (In × Out)),
      star (x p) *
        (∑ b₁ : A1, ∑ b₂ : A1, M (b₁, p.2.1) (b₂, q.2.1) *
          ∑ s : Sidx, star (R s ((b₁, p.2.2.1), (p.1, p.2.2.2))) *
            R s ((b₂, q.2.2.1), (q.1, q.2.2.2))) * x q := by
  have hM' := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM
  let y : Sidx → A1 × Wk → ℂ := fun s u ↦
    ∑ a' : A2, ∑ in_ : In, ∑ out_ : Out,
      R s ((u.1, in_), (a', out_)) * x (a', (u.2, (in_, out_)))
  have hsum :
      (∑ p : A2 × (Wk × (In × Out)), ∑ q : A2 × (Wk × (In × Out)),
        star (x p) *
          (∑ b₁ : A1, ∑ b₂ : A1, M (b₁, p.2.1) (b₂, q.2.1) *
            ∑ s : Sidx, star (R s ((b₁, p.2.2.1), (p.1, p.2.2.2))) *
              R s ((b₂, q.2.2.1), (q.1, q.2.2.2))) * x q) =
        ∑ s : Sidx, ∑ u : A1 × Wk, ∑ v : A1 × Wk, star (y s u) * M u v * y s v := by
    let P1 := (A2 × (Wk × (In × Out))) × (A2 × (Wk × (In × Out))) × (A1 × (A1 × Sidx))
    let P2 := Sidx × ((A1 × Wk) × ((A1 × Wk) × ((A2 × (In × Out)) × (A2 × (In × Out)))))
    let e : P1 ≃ P2 :=
      { toFun := fun ⟨⟨a'₁, ⟨w₁, ⟨in₁, out₁⟩⟩⟩, ⟨a'₂, ⟨w₂, ⟨in₂, out₂⟩⟩⟩, ⟨b₁, ⟨b₂, s⟩⟩⟩ ↦
          ⟨s, ⟨(b₁, w₁), ⟨(b₂, w₂), ⟨⟨a'₁, ⟨in₁, out₁⟩⟩, ⟨a'₂, ⟨in₂, out₂⟩⟩⟩⟩⟩⟩
        invFun := fun ⟨s, ⟨⟨b₁, w₁⟩, ⟨⟨b₂, w₂⟩, ⟨⟨a'₁, ⟨in₁, out₁⟩⟩, ⟨a'₂, ⟨in₂, out₂⟩⟩⟩⟩⟩⟩ ↦
          ⟨⟨a'₁, ⟨w₁, ⟨in₁, out₁⟩⟩⟩, ⟨a'₂, ⟨w₂, ⟨in₂, out₂⟩⟩⟩, ⟨b₁, ⟨b₂, s⟩⟩⟩
        left_inv := fun ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, ⟨_, ⟨_, ⟨_, _⟩⟩⟩, ⟨_, ⟨_, _⟩⟩⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨⟨_, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩⟩⟩⟩⟩⟩ ↦ rfl }
    have hL :
        (∑ p : A2 × (Wk × (In × Out)), ∑ q : A2 × (Wk × (In × Out)),
          star (x p) *
            (∑ b₁ : A1, ∑ b₂ : A1, M (b₁, p.2.1) (b₂, q.2.1) *
              ∑ s : Sidx, star (R s ((b₁, p.2.2.1), (p.1, p.2.2.2))) *
                R s ((b₂, q.2.2.1), (q.1, q.2.2.2))) * x q) =
          ∑ r : P1,
            star (x r.1) * M (r.2.2.1, r.1.2.1) (r.2.2.2.1, r.2.1.2.1) *
              (star (R r.2.2.2.2 ((r.2.2.1, r.1.2.2.1), (r.1.1, r.1.2.2.2))) *
                R r.2.2.2.2 ((r.2.2.2.1, r.2.1.2.2.1), (r.2.1.1, r.2.1.2.2.2))) * x r.2.1 := by
      conv_rhs =>
        dsimp only [P1]
        rw [Fintype.sum_prod_type]
        arg 2; ext p
        rw [Fintype.sum_prod_type]
        arg 2; ext q
        rw [Fintype.sum_prod_type]
        arg 2; ext b₁
        rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    have hR :
        (∑ s : Sidx, ∑ u : A1 × Wk, ∑ v : A1 × Wk, star (y s u) * M u v * y s v) =
          ∑ r : P2,
            (star (x (r.2.2.2.1.1, (r.2.1.2, r.2.2.2.1.2))) *
              star (R r.1 ((r.2.1.1, r.2.2.2.1.2.1), (r.2.2.2.1.1, r.2.2.2.1.2.2)))) *
            M r.2.1 r.2.2.1 *
            (R r.1 ((r.2.2.1.1, r.2.2.2.2.2.1), (r.2.2.2.2.1, r.2.2.2.2.2.2)) *
              x (r.2.2.2.2.1, (r.2.2.1.2, r.2.2.2.2.2))) := by
      conv_rhs =>
        dsimp only [P2]
        rw [Fintype.sum_prod_type]; arg 2; ext s
        rw [Fintype.sum_prod_type]; arg 2; ext u
        rw [Fintype.sum_prod_type]; arg 2; ext v
        simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [y]
      simp only [star_sum, star_mul']
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a'₁ _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun in₁ _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun out₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a'₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun in₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun out₂ _ ↦ ?_
      ring
    rw [hL, hR]
    exact Fintype.sum_equiv e _ _ fun ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, ⟨_, ⟨_, ⟨_, _⟩⟩⟩, ⟨_, ⟨_, _⟩⟩⟩ ↦ by
      simp only [e, Equiv.coe_fn_mk]; ring
  rw [hsum]
  exact Finset.sum_nonneg fun s _ ↦ hM' (y s)

private lemma combChoiStep_nonneg (c : SequentialComb m P F I O Aux) :
    ∀ (k : ℕ) (hk : k ≤ m), 0 ≤ combChoiStep c k hk
  | 0, hk => by
      classical
      let ψ : QuantumChannel P (Aux ⟨1, by omega⟩ × combOutWire I F 0) :=
        (c.tooth 0).comp (QuantumChannel.prependDensity c.initAux c.initAux_isDensity)
      have hC : 0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.choiMatrix ψ.toCP.toLinearMap) :=
        (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr ψ.toCP.choiMatrix_nonneg
      let e : (P × (Aux ⟨1, by omega⟩ × combOutWire I F 0)) ≃
          (Aux ⟨1, by omega⟩ × CombWirePrefix P F I O 0 hk) :=
        { toFun := fun ⟨p, ⟨a, out⟩⟩ ↦ (a, (p, out))
          invFun := fun ⟨a, ⟨p, out⟩⟩ ↦ (p, (a, out))
          left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      have heq : combChoiStep c 0 hk =
          CStarMatrix.reindexₐ ℂ ℂ e
            (CStarMatrix.blockNonUnitalStarAlgEquiv
              (CStarMatrix.choiMatrix ψ.toCP.toLinearMap)) := by
        ext ⟨a₁, ⟨p₁, out₁⟩⟩ ⟨a₂, ⟨p₂, out₂⟩⟩
        change (c.tooth 0 (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ singleMat p₁ p₂)))
            (a₁, out₁) (a₂, out₂) =
          (CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.choiMatrix ψ.toCP.toLinearMap)) (p₁, (a₁, out₁)) (p₂, (a₂, out₂))
        rw [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply]
        change _ = ψ (CStarMatrix.stdBasis p₁ p₂) (a₁, out₁) (a₂, out₂)
        have hψ : ψ (CStarMatrix.stdBasis p₁ p₂) =
            c.tooth 0 (CStarMatrix.ofMatrix
              (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ singleMat p₁ p₂)) := by
          change (c.tooth 0) (QuantumChannel.prependDensity c.initAux c.initAux_isDensity
            (CStarMatrix.stdBasis p₁ p₂)) = _
          rw [QuantumChannel.prependDensity_apply, ← singleMat_eq_stdBasis]
          rfl
        rw [hψ]
        rfl
      rw [heq]
      exact map_nonneg (CStarMatrix.reindexₐ ℂ ℂ e) hC
  | k + 1, hk => by
      classical
      have ih : 0 ≤ combChoiStep c k (Nat.le_of_succ_le hk) :=
        combChoiStep_nonneg c k (Nat.le_of_succ_le hk)
      let toothk := c.tooth ⟨k + 1, by omega⟩
      let C := CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix toothk.toCP.toLinearMap)
      have hC : 0 ≤ C :=
        (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr toothk.toCP.choiMatrix_nonneg
      obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC
      have hCentry : ∀ u₁ u₂,
          (toothk (CStarMatrix.stdBasis u₁.1 u₂.1)) u₁.2 u₂.2 =
            ∑ s, star (R s u₁) * R s u₂ := fun u₁ u₂ ↦ by
        have h1 := congrArg (fun Z ↦ Z u₁ u₂) hR
        dsimp only [C] at h1
        rw [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply] at h1
        exact h1
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro x
      have heq :
          (∑ p, ∑ q, star (x p) * combChoiStep c (k + 1) hk p q * x q) =
            ∑ p, ∑ q, star (x p) *
              (∑ b₁ : Aux ⟨k + 1, by omega⟩, ∑ b₂ : Aux ⟨k + 1, by omega⟩,
                combChoiStep c k (Nat.le_of_succ_le hk) (b₁, p.2.1) (b₂, q.2.1) *
                  ∑ s, star (R s ((b₁, p.2.2.1), (p.1, p.2.2.2))) *
                    R s ((b₂, q.2.2.1), (q.1, q.2.2.2))) * x q := by
        refine Finset.sum_congr rfl fun ⟨a'₁, ⟨w₁, ⟨in₁, out₁⟩⟩⟩ _ ↦
          Finset.sum_congr rfl fun ⟨a'₂, ⟨w₂, ⟨in₂, out₂⟩⟩⟩ _ ↦ ?_
        congr 2
        refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
        have hsing := singleMat_eq_stdBasis (b₁, in₁) (b₂, in₂)
        change combChoiStep c k (Nat.le_of_succ_le hk) (b₁, w₁) (b₂, w₂) *
            (toothk (CStarMatrix.ofMatrix (singleMat (b₁, in₁) (b₂, in₂))))
              (a'₁, out₁) (a'₂, out₂) = _
        rw [hsing, hCentry ((b₁, in₁), (a'₁, out₁)) ((b₂, in₂), (a'₂, out₂))]
      rw [heq]
      exact step_pos_of_pos (combChoiStep c k (Nat.le_of_succ_le hk)) ih (fun s u ↦ R s u) x

/-- Full Choi–Jamiołkowski operator $C_{\mathbf{V}}$ of sequential comb `c`, obtained by tracing
out the final auxiliary memory `Aux (Fin.last (m + 1))` from `combChoiStep c m le_rfl`. -/
def SequentialComb.choiOperator (c : SequentialComb m P F I O Aux) :
    CStarMatrix (CombWire m P F I O) (CombWire m P F I O) ℂ :=
  CStarMatrix.partialTraceLeftCP (Aux (Fin.last (m + 1))) (CombWire m P F I O)
    (combChoiStep c m le_rfl)

/-- Entrywise evaluation of `SequentialComb.choiOperator`. -/
@[simp, grind =]
theorem SequentialComb.choiOperator_apply (c : SequentialComb m P F I O Aux)
    (w₁ w₂ : CombWire m P F I O) :
    c.choiOperator w₁ w₂ =
      ∑ a : Aux (Fin.last (m + 1)), combChoiStep c m le_rfl (a, w₁) (a, w₂) :=
  CStarMatrix.partialTraceLeftCP_apply (Aux (Fin.last (m + 1))) (CombWire m P F I O)
    (combChoiStep c m le_rfl) w₁ w₂

/-- The Choi operator `c.choiOperator` of any sequential quantum comb is positive in
`CStarMatrix (CombWire m P F I O) (CombWire m P F I O) ℂ`. -/
theorem SequentialComb.choiOperator_nonneg (c : SequentialComb m P F I O Aux) :
    0 ≤ c.choiOperator :=
  map_nonneg (CStarMatrix.partialTraceLeftCP (Aux (Fin.last (m + 1))) (CombWire m P F I O))
    (combChoiStep_nonneg c m le_rfl)

end CombChoiOperator

/-! ### 3. Performance tensors and link-product trace theorem -/

section PerformanceTensor

/-- Flattened Choi matrix `CStarMatrix (A × B) (A × B) ℂ` of a `QuantumChannel A B`. -/
def choiMatrixFlat {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : QuantumChannel A B) : CStarMatrix (A × B) (A × B) ℂ :=
  CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ.toCP.toLinearMap)

/-- Entrywise evaluation of `choiMatrixFlat`. -/
@[simp, grind =]
theorem choiMatrixFlat_apply {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : QuantumChannel A B) (p q : A × B) :
    choiMatrixFlat Φ p q = Φ (CStarMatrix.stdBasis p.1 q.1) p.2 q.2 := by
  change (CStarMatrix.blockNonUnitalStarAlgEquiv
    (CStarMatrix.choiMatrix Φ.toCP.toLinearMap)) p q = _
  rw [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply]
  rfl

/-- `choiMatrixFlat` of any quantum channel is positive. -/
theorem choiMatrixFlat_nonneg {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : QuantumChannel A B) :
    0 ≤ choiMatrixFlat Φ :=
  (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr Φ.toCP.choiMatrix_nonneg

/-- `choiMatrixFlat` of a unitary channel `QuantumChannel.ofUnitary U hU` equals `choiVecProj U`. -/
@[simp]
theorem choiMatrixFlat_ofUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    choiMatrixFlat (QuantumChannel.ofUnitary U hU) = choiVecProj U :=
  block_choiMatrix_ofUnitary U hU

/-- Tensor product of transposed slot Choi operators across the first `k` slots (`k ≤ m`). -/
def slotTensorPrefix {m : ℕ} {I O : Fin m → Type u}
    [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, DecidableEq (I j)]
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    ∀ (k : ℕ) (hk : k ≤ m),
      CStarMatrix (CombSlotProd I O k hk) (CombSlotProd I O k hk) ℂ
  | 0, _ => CStarMatrix.pureState (fun _ : PUnit.{u + 1} ↦ (1 : ℂ))
  | k + 1, hk =>
      let j : Fin m := ⟨k, hk⟩
      let slotT := (choiMatrixFlat (slots j)).transpose
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (slotTensorPrefix slots k (Nat.le_of_succ_le hk)) ⊗ₖ
          CStarMatrix.ofMatrix.symm slotT)

/-- Entrywise evaluation of `slotTensorPrefix` at `k = 0`. -/
@[simp]
theorem slotTensorPrefix_zero_apply {m : ℕ} {I O : Fin m → Type u}
    [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, DecidableEq (I j)]
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j))
    (s₁ s₂ : CombSlotProd I O 0 (Nat.zero_le m)) :
    slotTensorPrefix slots 0 (Nat.zero_le m) s₁ s₂ = 1 := by
  change (1 : ℂ) * star (1 : ℂ) = 1
  simp

/-- Entrywise evaluation of `slotTensorPrefix` at `k + 1`. -/
@[simp]
theorem slotTensorPrefix_succ_apply {m : ℕ} {I O : Fin m → Type u}
    [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, DecidableEq (I j)]
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j))
    (k : ℕ) (hk : k + 1 ≤ m)
    (s₁ s₂ : CombSlotProd I O k (Nat.le_of_succ_le hk))
    (p₁ p₂ : I ⟨k, hk⟩ × O ⟨k, hk⟩) :
    slotTensorPrefix slots (k + 1) hk (s₁, p₁) (s₂, p₂) =
      slotTensorPrefix slots k (Nat.le_of_succ_le hk) s₁ s₂ *
        choiMatrixFlat (slots ⟨k, hk⟩) p₂ p₁ := by
  rfl

/-- Positivity of `slotTensorPrefix` for any tuple of slot channels. -/
theorem slotTensorPrefix_nonneg {m : ℕ} {I O : Fin m → Type u}
    [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, DecidableEq (I j)]
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    ∀ (k : ℕ) (hk : k ≤ m), 0 ≤ slotTensorPrefix slots k hk
  | 0, _ => CStarMatrix.pureState_nonneg (fun _ : PUnit.{u + 1} ↦ (1 : ℂ))
  | k + 1, hk => by
      have ih : (CStarMatrix.ofMatrix.symm
          (slotTensorPrefix slots k (Nat.le_of_succ_le hk))).PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp
          (slotTensorPrefix_nonneg slots k (Nat.le_of_succ_le hk))
      have hsl : (CStarMatrix.ofMatrix.symm
          (choiMatrixFlat (slots ⟨k, hk⟩)).transpose).PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp
          ((CStarMatrix.transpose_nonneg_iff _).mpr (choiMatrixFlat_nonneg (slots ⟨k, hk⟩)))
      exact CStarMatrix.nonneg_iff_posSemidef.mpr (ih.kronecker hsl)

/-- Performance operator `performanceTensor T slots` on `CombWire m P F I O`, coupling target
Choi operator `T : CStarMatrix (P × F) (P × F) ℂ` with the transposed Choi operators of `slots`. -/
def performanceTensor {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    [Fintype P] [Fintype F] [∀ j, Fintype (I j)] [∀ j, Fintype (O j)]
    [∀ j, DecidableEq (I j)]
    (T : CStarMatrix (P × F) (P × F) ℂ)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    CStarMatrix (CombWire m P F I O) (CombWire m P F I O) ℂ :=
  CStarMatrix.reindexₐ ℂ ℂ (combWireTaskEquiv m P F I O).symm
    (CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm T ⊗ₖ
        CStarMatrix.ofMatrix.symm (slotTensorPrefix slots m le_rfl)))

/-- Entrywise evaluation of `performanceTensor`. -/
@[simp, grind =]
theorem performanceTensor_apply {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    [Fintype P] [Fintype F] [∀ j, Fintype (I j)] [∀ j, Fintype (O j)]
    [∀ j, DecidableEq (I j)]
    (T : CStarMatrix (P × F) (P × F) ℂ)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j))
    (w₁ w₂ : CombWire m P F I O) :
    performanceTensor T slots w₁ w₂ =
      T (combWireTaskEquiv m P F I O w₁).1 (combWireTaskEquiv m P F I O w₂).1 *
        slotTensorPrefix slots m le_rfl
          (combWireTaskEquiv m P F I O w₁).2 (combWireTaskEquiv m P F I O w₂).2 := by
  rfl

/-- Positivity of `performanceTensor T slots` whenever `0 ≤ T`. -/
theorem performanceTensor_nonneg {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    [Fintype P] [Fintype F] [∀ j, Fintype (I j)] [∀ j, Fintype (O j)]
    [∀ j, DecidableEq (I j)]
    {T : CStarMatrix (P × F) (P × F) ℂ} (hT : 0 ≤ T)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    0 ≤ performanceTensor T slots := by
  have hT_psd : (CStarMatrix.ofMatrix.symm T).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp hT
  have hS_psd : (CStarMatrix.ofMatrix.symm (slotTensorPrefix slots m le_rfl)).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp (slotTensorPrefix_nonneg slots m le_rfl)
  have hk_nonneg : 0 ≤ CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm T ⊗ₖ
        CStarMatrix.ofMatrix.symm (slotTensorPrefix slots m le_rfl)) :=
    CStarMatrix.nonneg_iff_posSemidef.mpr (hT_psd.kronecker hS_psd)
  exact map_nonneg (CStarMatrix.reindexₐ ℂ ℂ (combWireTaskEquiv m P F I O).symm) hk_nonneg

private lemma slotTensorPrefix_apply_prod {m : ℕ} {I O : Fin m → Type u}
    [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, DecidableEq (I j)]
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    ∀ (k : ℕ) (hk : k ≤ m) (s₁ s₂ : CombSlotProd I O k hk),
      slotTensorPrefix slots k hk s₁ s₂ =
        ∏ j : Fin m, if hj : j.val < k then
          choiMatrixFlat (slots j) (combSlotProdProj hk s₂ j hj) (combSlotProdProj hk s₁ j hj)
        else 1
  | 0, _, _, _ => by
      simp [slotTensorPrefix_zero_apply]
  | k + 1, hk, ⟨s₁, p₁⟩, ⟨s₂, p₂⟩ => by
      let j₀ : Fin m := ⟨k, hk⟩
      rw [slotTensorPrefix_succ_apply,
        slotTensorPrefix_apply_prod slots k (Nat.le_of_succ_le hk) s₁ s₂]
      have hj₀ : j₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ j₀
      rw [← Finset.mul_prod_erase Finset.univ _ hj₀, ← Finset.mul_prod_erase Finset.univ _ hj₀]
      have hhead : (if hj : j₀.val < k + 1 then
            choiMatrixFlat (slots j₀)
              (combSlotProdProj hk ⟨s₂, p₂⟩ j₀ hj) (combSlotProdProj hk ⟨s₁, p₁⟩ j₀ hj)
          else 1) = choiMatrixFlat (slots j₀) p₂ p₁ := by
        simp [j₀, combSlotProdProj]
      have hhead0 : (if hj : j₀.val < k then
            choiMatrixFlat (slots j₀)
              (combSlotProdProj (Nat.le_of_succ_le hk) s₂ j₀ hj)
              (combSlotProdProj (Nat.le_of_succ_le hk) s₁ j₀ hj)
          else 1) = 1 := by
        simp [j₀]
      rw [hhead, hhead0, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjne : j.val ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      by_cases hjlt : j.val < k
      · have hjlt1 : j.val < k + 1 := Nat.lt_succ_of_lt hjlt
        simp [hjlt, hjlt1, combSlotProdProj, hjne]
      · have hjlt1 : ¬ j.val < k + 1 :=
          fun h ↦ hjlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hjne)
        simp [hjlt, hjlt1]

/-- Explicit entrywise factorization of `performanceTensor` for a target matrix `V_out` and
unitary slot channels `QuantumChannel.ofUnitary (U j) (hU j)`. -/
theorem performanceTensor_ofUnitary {m : ℕ} {P F : Type u} {I : Fin m → Type u}
    [Fintype P] [Fintype F] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (V_out : Matrix F P ℂ)
    (U : ∀ j : Fin m, Matrix (I j) (I j) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (I j) ℂ)
    (w₁ w₂ : CombWire m P F I I) :
    performanceTensor (choiVecProj V_out)
        (fun j ↦ QuantumChannel.ofUnitary (U j) (hU j)) w₁ w₂ =
      choiVecProj V_out (combWireMainProj w₁) (combWireMainProj w₂) *
        ∏ j : Fin m, choiVecProj ((U j).map star)
          (combWireSlotProj w₁ j) (combWireSlotProj w₂ j) := by
  rw [performanceTensor_apply, slotTensorPrefix_apply_prod]
  simp only [combWireMainProj_def, combWireSlotProj_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : (if h : j.val < m then
        choiMatrixFlat (QuantumChannel.ofUnitary (U j) (hU j))
          (combSlotProdProj le_rfl (combWireTaskEquiv m P F I I w₂).2 j h)
          (combSlotProdProj le_rfl (combWireTaskEquiv m P F I I w₁).2 j h)
      else 1) =
      choiMatrixFlat (QuantumChannel.ofUnitary (U j) (hU j))
        (combSlotProdProj le_rfl (combWireTaskEquiv m P F I I w₂).2 j j.isLt)
        (combSlotProdProj le_rfl (combWireTaskEquiv m P F I I w₁).2 j j.isLt) := by
    simp only [j.isLt, ↓reduceDIte]
  rw [hj, choiMatrixFlat_ofUnitary, choiVecProj_apply, choiVecProj_apply]
  change (U j) _ _ * star ((U j) _ _) = star ((U j) _ _) * star (star ((U j) _ _))
  rw [star_star, mul_comm]

section TraceIdentity

variable {m : ℕ} {P F : Type u} {I O : Fin m → Type u} {Aux : Fin (m + 2) → Type v}
  [Fintype P] [Fintype F] [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]

private lemma prefixContraction_eq (c : SequentialComb m P F I O Aux)
    [DecidableEq P] [∀ j, DecidableEq (I j)]
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j)) :
    ∀ (k : ℕ) (hk : k ≤ m)
      (a₁ a₂ : Aux ⟨k + 1, by omega⟩) (p₁ p₂ : P)
      (out₁ out₂ : combOutWire I F ⟨k, by omega⟩),
      (∑ s₁ : CombSlotProd I O k hk, ∑ s₂ : CombSlotProd I O k hk,
        combChoiStep c k hk
            (a₁, (combWireSplitEquiv P F I O k hk).symm ((p₁, out₁), s₁))
            (a₂, (combWireSplitEquiv P F I O k hk).symm ((p₂, out₂), s₂)) *
          slotTensorPrefix slots k hk s₂ s₁) =
        (c.composeChainPrefix slots k hk
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ Matrix.single p₁ p₂ 1)))
          (a₁, out₁) (a₂, out₂)
  | 0, hk, a₁, a₂, p₁, p₂, out₁, out₂ => by
      change ∑ s₁ : PUnit.{u + 1}, ∑ s₂ : PUnit.{u + 1},
          combChoiStep c 0 hk (a₁, (p₁, out₁)) (a₂, (p₂, out₂)) *
            slotTensorPrefix slots 0 hk s₂ s₁ = _
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      have hzero : slotTensorPrefix slots 0 hk PUnit.unit PUnit.unit = 1 :=
        slotTensorPrefix_zero_apply slots PUnit.unit PUnit.unit
      rw [hzero, mul_one, SequentialComb.composeChainPrefix_zero_eq]
      exact combChoiStep_zero_apply c a₁ a₂ p₁ p₂ out₁ out₂
  | k + 1, hk, a₁, a₂, p₁, p₂, out₁, out₂ => by
      classical
      let j : Fin m := ⟨k, hk⟩
      let eCast := combOutWireCastEquiv I F j
      let ePrev := combWireSplitEquiv P F I O k (Nat.le_of_succ_le hk)
      let M : CStarMatrix (Aux ⟨k + 1, by omega⟩ × combOutWire I F j.castSucc)
          (Aux ⟨k + 1, by omega⟩ × combOutWire I F j.castSucc) ℂ :=
        c.composeChainPrefix slots k (Nat.le_of_succ_le hk)
          (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm c.initAux ⊗ₖ Matrix.single p₁ p₂ 1))
      have ih := prefixContraction_eq c slots k (Nat.le_of_succ_le hk)
      have hLHS :
          (∑ s₁ : CombSlotProd I O (k + 1) hk, ∑ s₂ : CombSlotProd I O (k + 1) hk,
            combChoiStep c (k + 1) hk
                (a₁, (combWireSplitEquiv P F I O (k + 1) hk).symm ((p₁, out₁), s₁))
                (a₂, (combWireSplitEquiv P F I O (k + 1) hk).symm ((p₂, out₂), s₂)) *
              slotTensorPrefix slots (k + 1) hk s₂ s₁) =
            ∑ b₁ : Aux ⟨k + 1, by omega⟩, ∑ b₂ : Aux ⟨k + 1, by omega⟩,
              ∑ i₁ : I j, ∑ i₂ : I j, ∑ o₁ : O j, ∑ o₂ : O j,
                M (b₁, eCast.symm i₁) (b₂, eCast.symm i₂) *
                  (slots j (CStarMatrix.stdBasis i₁ i₂)) o₁ o₂ *
                  (c.tooth ⟨k + 1, by omega⟩
                    (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂) := by
        let Sk := CombSlotProd I O k (Nat.le_of_succ_le hk)
        let A1 := Aux ⟨k + 1, by omega⟩
        let Q1 := (Sk × I j × O j) × (Sk × I j × O j) × (A1 × A1)
        let Q2 := (A1 × A1) × (I j × I j × O j × O j) × (Sk × Sk)
        let eqv : Q1 ≃ Q2 :=
          { toFun := fun ⟨⟨s₁, i₁, o₁⟩, ⟨s₂, i₂, o₂⟩, ⟨b₁, b₂⟩⟩ ↦
              ⟨⟨b₁, b₂⟩, ⟨i₁, i₂, o₁, o₂⟩, ⟨s₁, s₂⟩⟩
            invFun := fun ⟨⟨b₁, b₂⟩, ⟨i₁, i₂, o₁, o₂⟩, ⟨s₁, s₂⟩⟩ ↦
              ⟨⟨s₁, i₁, o₁⟩, ⟨s₂, i₂, o₂⟩, ⟨b₁, b₂⟩⟩
            left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩, ⟨_, _⟩⟩ ↦ rfl }
        let eSlot : CombSlotProd I O (k + 1) hk ≃ Sk × (I j × O j) :=
          { toFun := id
            invFun := id
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hcomb_step (s₁ s₂ : Sk) (i₁ i₂ : I j) (o₁ o₂ : O j) :
            combChoiStep c (k + 1) hk
                (a₁, (combWireSplitEquiv P F I O (k + 1) hk).symm
                  ((p₁, out₁), eSlot.symm (s₁, (i₁, o₁))))
                (a₂, (combWireSplitEquiv P F I O (k + 1) hk).symm
                  ((p₂, out₂), eSlot.symm (s₂, (i₂, o₂)))) =
              ∑ b₁ : Aux ⟨k + 1, by omega⟩, ∑ b₂ : Aux ⟨k + 1, by omega⟩,
                combChoiStep c k (Nat.le_of_succ_le hk)
                    (b₁, ePrev.symm ((p₁, eCast.symm i₁), s₁))
                    (b₂, ePrev.symm ((p₂, eCast.symm i₂), s₂)) *
                  (c.tooth ⟨k + 1, by omega⟩
                    (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂) := by
          exact combChoiStep_succ_apply c k hk a₁ a₂ _ _ o₁ o₂ out₁ out₂
        have hslot_step (s₁ s₂ : Sk) (i₁ i₂ : I j) (o₁ o₂ : O j) :
            slotTensorPrefix slots (k + 1) hk
                (eSlot.symm (s₂, (i₂, o₂))) (eSlot.symm (s₁, (i₁, o₁))) =
              slotTensorPrefix slots k (Nat.le_of_succ_le hk) s₂ s₁ *
                choiMatrixFlat (slots j) (i₁, o₁) (i₂, o₂) :=
          slotTensorPrefix_succ_apply slots k hk s₂ s₁ (i₂, o₂) (i₁, o₁)
        have hstep1 :
            (∑ s₁ : CombSlotProd I O (k + 1) hk, ∑ s₂ : CombSlotProd I O (k + 1) hk,
              combChoiStep c (k + 1) hk
                  (a₁, (combWireSplitEquiv P F I O (k + 1) hk).symm ((p₁, out₁), s₁))
                  (a₂, (combWireSplitEquiv P F I O (k + 1) hk).symm ((p₂, out₂), s₂)) *
                slotTensorPrefix slots (k + 1) hk s₂ s₁) =
              ∑ r : Q1,
                combChoiStep c k (Nat.le_of_succ_le hk)
                    (r.2.2.1, ePrev.symm ((p₁, eCast.symm r.1.2.1), r.1.1))
                    (r.2.2.2, ePrev.symm ((p₂, eCast.symm r.2.1.2.1), r.2.1.1)) *
                  (c.tooth ⟨k + 1, by omega⟩
                    (CStarMatrix.stdBasis (r.2.2.1, r.1.2.2) (r.2.2.2, r.2.1.2.2)))
                    (a₁, out₁) (a₂, out₂) *
                  (slotTensorPrefix slots k (Nat.le_of_succ_le hk) r.2.1.1 r.1.1 *
                    choiMatrixFlat (slots j) (r.1.2.1, r.1.2.2) (r.2.1.2.1, r.2.1.2.2)) := by
          conv_rhs => dsimp only [Q1]; simp only [Fintype.sum_prod_type]
          rw [← eSlot.symm.sum_comp]
          simp_rw [← eSlot.symm.sum_comp]
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s₁ _ ↦
            Finset.sum_congr rfl fun i₁ _ ↦
            Finset.sum_congr rfl fun o₁ _ ↦
            Finset.sum_congr rfl fun s₂ _ ↦
            Finset.sum_congr rfl fun i₂ _ ↦
            Finset.sum_congr rfl fun o₂ _ ↦ ?_
          rw [hcomb_step, hslot_step, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.sum_mul]
        have hstep2 :
            (∑ b₁ : A1, ∑ b₂ : A1, ∑ i₁ : I j, ∑ i₂ : I j, ∑ o₁ : O j, ∑ o₂ : O j,
              (∑ s₁ : Sk, ∑ s₂ : Sk,
                combChoiStep c k (Nat.le_of_succ_le hk)
                    (b₁, ePrev.symm ((p₁, eCast.symm i₁), s₁))
                    (b₂, ePrev.symm ((p₂, eCast.symm i₂), s₂)) *
                  slotTensorPrefix slots k (Nat.le_of_succ_le hk) s₂ s₁) *
                (slots j (CStarMatrix.stdBasis i₁ i₂)) o₁ o₂ *
                (c.tooth ⟨k + 1, by omega⟩
                  (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂)) =
              ∑ r : Q2,
                (combChoiStep c k (Nat.le_of_succ_le hk)
                    (r.1.1, ePrev.symm ((p₁, eCast.symm r.2.1.1), r.2.2.1))
                    (r.1.2, ePrev.symm ((p₂, eCast.symm r.2.1.2.1), r.2.2.2)) *
                  slotTensorPrefix slots k (Nat.le_of_succ_le hk) r.2.2.2 r.2.2.1) *
                  (slots j (CStarMatrix.stdBasis r.2.1.1 r.2.1.2.1))
                    r.2.1.2.2.1 r.2.1.2.2.2 *
                  (c.tooth ⟨k + 1, by omega⟩
                    (CStarMatrix.stdBasis (r.1.1, r.2.1.2.2.1) (r.1.2, r.2.1.2.2.2)))
                    (a₁, out₁) (a₂, out₂) := by
          conv_rhs => dsimp only [Q2]; simp only [Fintype.sum_prod_type]
          simp only [Finset.sum_mul]
        have hswap := Fintype.sum_equiv eqv
          (fun r : Q1 ↦
            combChoiStep c k (Nat.le_of_succ_le hk)
                (r.2.2.1, ePrev.symm ((p₁, eCast.symm r.1.2.1), r.1.1))
                (r.2.2.2, ePrev.symm ((p₂, eCast.symm r.2.1.2.1), r.2.1.1)) *
              (c.tooth ⟨k + 1, by omega⟩
                (CStarMatrix.stdBasis (r.2.2.1, r.1.2.2) (r.2.2.2, r.2.1.2.2)))
                (a₁, out₁) (a₂, out₂) *
              (slotTensorPrefix slots k (Nat.le_of_succ_le hk) r.2.1.1 r.1.1 *
                choiMatrixFlat (slots j) (r.1.2.1, r.1.2.2) (r.2.1.2.1, r.2.1.2.2)))
          (fun r : Q2 ↦
            (combChoiStep c k (Nat.le_of_succ_le hk)
                (r.1.1, ePrev.symm ((p₁, eCast.symm r.2.1.1), r.2.2.1))
                (r.1.2, ePrev.symm ((p₂, eCast.symm r.2.1.2.1), r.2.2.2)) *
              slotTensorPrefix slots k (Nat.le_of_succ_le hk) r.2.2.2 r.2.2.1) *
              (slots j (CStarMatrix.stdBasis r.2.1.1 r.2.1.2.1))
                r.2.1.2.2.1 r.2.1.2.2.2 *
              (c.tooth ⟨k + 1, by omega⟩
                (CStarMatrix.stdBasis (r.1.1, r.2.1.2.2.1) (r.1.2, r.2.1.2.2.2)))
                (a₁, out₁) (a₂, out₂))
          fun ⟨⟨s₁, i₁, o₁⟩, ⟨s₂, i₂, o₂⟩, ⟨b₁, b₂⟩⟩ ↦ by
            simp only [eqv, Equiv.coe_fn_mk, choiMatrixFlat_apply]
            ring
        rw [hstep1, hswap, ← hstep2]
        refine Finset.sum_congr rfl fun b₁ _ ↦
          Finset.sum_congr rfl fun b₂ _ ↦
          Finset.sum_congr rfl fun i₁ _ ↦
          Finset.sum_congr rfl fun i₂ _ ↦
          Finset.sum_congr rfl fun o₁ _ ↦
          Finset.sum_congr rfl fun o₂ _ ↦ ?_
        rw [ih b₁ b₂ p₁ p₂ (eCast.symm i₁) (eCast.symm i₂)]
      rw [hLHS, SequentialComb.composeChainPrefix_succ]
      let slotStep : QuantumChannel (Aux ⟨k + 1, by omega⟩ × combOutWire I F j.castSucc)
          (Aux ⟨k + 1, by omega⟩ × O j) :=
        (QuantumChannel.id (Aux ⟨k + 1, by omega⟩)).kronecker
          ((slots j).reindex eCast.symm (Equiv.refl (O j)))
      let N : CStarMatrix (Aux ⟨k + 1, by omega⟩ × O j) (Aux ⟨k + 1, by omega⟩ × O j) ℂ :=
        slotStep M
      have hN_entry : ∀ (b₁ b₂ : Aux ⟨k + 1, by omega⟩) (o₁ o₂ : O j),
          N (b₁, o₁) (b₂, o₂) =
            ∑ i₁ : I j, ∑ i₂ : I j,
              M (b₁, eCast.symm i₁) (b₂, eCast.symm i₂) *
                (slots j (CStarMatrix.stdBasis i₁ i₂)) o₁ o₂ := by
        intro b₁ b₂ o₁ o₂
        dsimp only [N]
        have hM : M = ∑ p, ∑ q, M p q • CStarMatrix.stdBasis p q :=
          CStarMatrix.matrix_eq_sum_stdBasis M
        have hslotM : slotStep M =
            ∑ p : Aux ⟨k + 1, by omega⟩ × combOutWire I F j.castSucc,
              ∑ q : Aux ⟨k + 1, by omega⟩ × combOutWire I F j.castSucc,
                M p q • slotStep (CStarMatrix.stdBasis p q) := by
          conv_lhs => rw [hM]
          rw [map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          exact map_smul slotStep.toCP.toLinearMap (M p q) (CStarMatrix.stdBasis p q)
        rw [hslotM]
        simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_comm]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single b₂]
          · rw [Finset.sum_comm]
            rw [← eCast.symm.sum_comp]
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            rw [← eCast.symm.sum_comp]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            congr 1
            have hstd : CStarMatrix.stdBasis (b₁, eCast.symm i₁) (b₂, eCast.symm i₂) =
                CStarMatrix.ofMatrix (Matrix.single b₁ b₂ (1 : ℂ) ⊗ₖ
                  Matrix.single (eCast.symm i₁) (eCast.symm i₂) (1 : ℂ)) := by
              rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
            change (slotStep (CStarMatrix.stdBasis (b₁, eCast.symm i₁) (b₂, eCast.symm i₂)))
                (b₁, o₁) (b₂, o₂) = _
            rw [hstd]
            dsimp only [slotStep]
            rw [QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.id_apply,
              QuantumChannel.reindex_apply, Equiv.symm_symm]
            have hrefl : ∀ W : CStarMatrix (O j) (O j) ℂ,
                CStarMatrix.reindexₐ ℂ ℂ (Equiv.refl (O j)) W = W := fun W ↦ by
              ext u v; rfl
            rw [hrefl]
            have hre : CStarMatrix.reindexₐ ℂ ℂ eCast
                (CStarMatrix.ofMatrix
                  (Matrix.single (eCast.symm i₁) (eCast.symm i₂) (1 : ℂ))) =
                CStarMatrix.stdBasis i₁ i₂ := by
              ext u v
              change Matrix.single (eCast.symm i₁) (eCast.symm i₂) (1 : ℂ)
                  (eCast.symm u) (eCast.symm v) =
                CStarMatrix.stdBasis i₁ i₂ u v
              simp [Matrix.single_apply, CStarMatrix.stdBasis_apply, eCast.symm.injective.eq_iff]
            rw [hre]
            change (CStarMatrix.ofMatrix (Matrix.single b₁ b₂ (1 : ℂ) ⊗ₖ
                CStarMatrix.ofMatrix.symm (slots j (CStarMatrix.stdBasis i₁ i₂))))
                (b₁, o₁) (b₂, o₂) = _
            simp
          · intro b'₂ _ hb'₂
            refine Finset.sum_eq_zero fun iWire₂ _ ↦ Finset.sum_eq_zero fun iWire₁ _ ↦ ?_
            have hstd : CStarMatrix.stdBasis (b₁, iWire₁) (b'₂, iWire₂) =
                CStarMatrix.ofMatrix (Matrix.single b₁ b'₂ (1 : ℂ) ⊗ₖ
                  Matrix.single iWire₁ iWire₂ (1 : ℂ)) := by
              rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
            change _ * (slotStep (CStarMatrix.stdBasis (b₁, iWire₁) (b'₂, iWire₂)))
                (b₁, o₁) (b₂, o₂) = 0
            rw [hstd]
            dsimp only [slotStep]
            rw [QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.id_apply]
            have h0 : Matrix.single b₁ b'₂ (1 : ℂ) b₁ b₂ = 0 := by
              simp [hb'₂]
            change _ * (Matrix.single b₁ b'₂ (1 : ℂ) b₁ b₂ * _) = 0
            rw [h0, zero_mul, mul_zero]
          · intro hb; exact absurd (Finset.mem_univ b₂) hb
        · intro b'₁ _ hb'₁
          refine Finset.sum_eq_zero fun iWire₁ _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
          have hstd : CStarMatrix.stdBasis (b'₁, iWire₁) q =
              CStarMatrix.ofMatrix (Matrix.single b'₁ q.1 (1 : ℂ) ⊗ₖ
                Matrix.single iWire₁ q.2 (1 : ℂ)) := by
            rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
          change _ * (slotStep (CStarMatrix.stdBasis (b'₁, iWire₁) q)) (b₁, o₁) (b₂, o₂) = 0
          rw [hstd]
          dsimp only [slotStep]
          rw [QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.id_apply]
          have h0 : Matrix.single b'₁ q.1 (1 : ℂ) b₁ b₂ = 0 := by
            simp [hb'₁]
          change _ * (Matrix.single b'₁ q.1 (1 : ℂ) b₁ b₂ * _) = 0
          rw [h0, zero_mul, mul_zero]
        · intro hb; exact absurd (Finset.mem_univ b₁) hb
      have hRHS :
          ((c.tooth ⟨k + 1, by omega⟩) N) (a₁, out₁) (a₂, out₂) =
            ∑ b₁ : Aux ⟨k + 1, by omega⟩, ∑ b₂ : Aux ⟨k + 1, by omega⟩,
              ∑ i₁ : I j, ∑ i₂ : I j, ∑ o₁ : O j, ∑ o₂ : O j,
                M (b₁, eCast.symm i₁) (b₂, eCast.symm i₂) *
                  (slots j (CStarMatrix.stdBasis i₁ i₂)) o₁ o₂ *
                  (c.tooth ⟨k + 1, by omega⟩
                    (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂) := by
        let T : QuantumChannel (Aux ⟨k + 1, by omega⟩ × O j)
            (Aux (⟨k + 1, by omega⟩ : Fin (m + 1)).succ × combOutWire I F ⟨k + 1, by omega⟩) :=
          c.tooth ⟨k + 1, by omega⟩
        have hN_exp : N = ∑ p : Aux ⟨k + 1, by omega⟩ × O j,
            ∑ q : Aux ⟨k + 1, by omega⟩ × O j, N p q • CStarMatrix.stdBasis p q :=
          CStarMatrix.matrix_eq_sum_stdBasis N
        have hT_exp : T N =
            ∑ p : Aux ⟨k + 1, by omega⟩ × O j,
              ∑ q : Aux ⟨k + 1, by omega⟩ × O j, N p q • T (CStarMatrix.stdBasis p q) := by
          conv_lhs => rw [hN_exp]
          change T.toCP.toLinearMap (∑ p, ∑ q, N p q • CStarMatrix.stdBasis p q) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          exact map_smul T.toCP.toLinearMap (N p q) (CStarMatrix.stdBasis p q)
        change (T N) (a₁, out₁) (a₂, out₂) = _
        rw [hT_exp]
        simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
          Fintype.sum_prod_type]
        let R1 := Aux ⟨k + 1, by omega⟩ × O j × Aux ⟨k + 1, by omega⟩ × O j
        let R2 := Aux ⟨k + 1, by omega⟩ × Aux ⟨k + 1, by omega⟩ × O j × O j
        let er : R1 ≃ R2 :=
          { toFun := fun ⟨b₁, o₁, b₂, o₂⟩ ↦ ⟨b₁, b₂, o₁, o₂⟩
            invFun := fun ⟨b₁, b₂, o₁, o₂⟩ ↦ ⟨b₁, o₁, b₂, o₂⟩
            left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
        have hswap :
            (∑ b₁, ∑ o₁, ∑ b₂, ∑ o₂,
              N (b₁, o₁) (b₂, o₂) *
                (T (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂)) =
              ∑ b₁, ∑ b₂, ∑ o₁, ∑ o₂,
                N (b₁, o₁) (b₂, o₂) *
                  (T (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂) := by
          have h1 : (∑ b₁, ∑ o₁, ∑ b₂, ∑ o₂,
              N (b₁, o₁) (b₂, o₂) *
                (T (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂)) =
              ∑ r : R1, N (r.1, r.2.1) (r.2.2.1, r.2.2.2) *
                (T (CStarMatrix.stdBasis (r.1, r.2.1) (r.2.2.1, r.2.2.2)))
                  (a₁, out₁) (a₂, out₂) := by
            conv_rhs => dsimp only [R1]; simp only [Fintype.sum_prod_type]
          have h2 : (∑ b₁, ∑ b₂, ∑ o₁, ∑ o₂,
              N (b₁, o₁) (b₂, o₂) *
                (T (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂)) =
              ∑ r : R2, N (r.1, r.2.2.1) (r.2.1, r.2.2.2) *
                (T (CStarMatrix.stdBasis (r.1, r.2.2.1) (r.2.1, r.2.2.2)))
                  (a₁, out₁) (a₂, out₂) := by
            conv_rhs => dsimp only [R2]; simp only [Fintype.sum_prod_type]
          rw [h1, h2]
          exact Fintype.sum_equiv er _ _ fun ⟨_, _, _, _⟩ ↦ rfl
        rw [hswap]
        refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
        simp_rw [hN_entry, Finset.sum_mul]
        let S1 := O j × O j × I j × I j
        let S2 := I j × I j × O j × O j
        let es : S1 ≃ S2 :=
          { toFun := fun ⟨o₁, o₂, i₁, i₂⟩ ↦ ⟨i₁, i₂, o₁, o₂⟩
            invFun := fun ⟨i₁, i₂, o₁, o₂⟩ ↦ ⟨o₁, o₂, i₁, i₂⟩
            left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
        have hs1 :
            (∑ o₁ : O j, ∑ o₂ : O j,
              ∑ i₁ : I j, ∑ i₂ : I j,
                M (b₁, eCast.symm i₁) (b₂, eCast.symm i₂) *
                  (slots j (CStarMatrix.stdBasis i₁ i₂)) o₁ o₂ *
                  (T (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂)) =
              ∑ r : S1,
                M (b₁, eCast.symm r.2.2.1) (b₂, eCast.symm r.2.2.2) *
                  (slots j (CStarMatrix.stdBasis r.2.2.1 r.2.2.2)) r.1 r.2.1 *
                  (T (CStarMatrix.stdBasis (b₁, r.1) (b₂, r.2.1))) (a₁, out₁) (a₂, out₂) := by
          conv_rhs => dsimp only [S1]; simp only [Fintype.sum_prod_type]
        have hs2 :
            (∑ i₁ : I j, ∑ i₂ : I j, ∑ o₁ : O j, ∑ o₂ : O j,
              M (b₁, eCast.symm i₁) (b₂, eCast.symm i₂) *
                (slots j (CStarMatrix.stdBasis i₁ i₂)) o₁ o₂ *
                (c.tooth ⟨k + 1, by omega⟩
                  (CStarMatrix.stdBasis (b₁, o₁) (b₂, o₂))) (a₁, out₁) (a₂, out₂)) =
              ∑ r : S2,
                M (b₁, eCast.symm r.1) (b₂, eCast.symm r.2.1) *
                  (slots j (CStarMatrix.stdBasis r.1 r.2.1)) r.2.2.1 r.2.2.2 *
                  (c.tooth ⟨k + 1, by omega⟩
                    (CStarMatrix.stdBasis (b₁, r.2.2.1) (b₂, r.2.2.2))) (a₁, out₁) (a₂, out₂) := by
          conv_rhs => dsimp only [S2]; simp only [Fintype.sum_prod_type]
        rw [hs1, hs2]
        refine Fintype.sum_equiv es _ _ fun ⟨o₁, o₂, i₁, i₂⟩ ↦ ?_
        simp only [es, Equiv.coe_fn_mk]
        congr 3
      exact hRHS.symm

/-- **Link-product trace identity**: pairing `c.choiOperator` with `performanceTensor T slots`
equals pairing the flattened Choi matrix of the composed channel `c.eval slots` with `T`. -/
theorem SequentialComb.trace_choiOperator_mul_performanceTensor
    (c : SequentialComb m P F I O Aux) [DecidableEq P] [∀ j, DecidableEq (I j)]
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j))
    (T : CStarMatrix (P × F) (P × F) ℂ) :
    CStarMatrix.trace (c.choiOperator * performanceTensor T slots) =
      CStarMatrix.trace (choiMatrixFlat (c.eval slots) * T) := by
  classical
  let eTask := combWireTaskEquiv m P F I O
  let eLast := combOutWireLastEquiv I F
  have hL :
      CStarMatrix.trace (c.choiOperator * performanceTensor T slots) =
        ∑ p₁ : P, ∑ f₁ : F, ∑ p₂ : P, ∑ f₂ : F,
          (∑ a : Aux (Fin.last (m + 1)),
            ∑ s₁ : CombSlotProd I O m le_rfl, ∑ s₂ : CombSlotProd I O m le_rfl,
              combChoiStep c m le_rfl
                  (a, (combWireSplitEquiv P F I O m le_rfl).symm ((p₁, eLast.symm f₁), s₁))
                  (a, (combWireSplitEquiv P F I O m le_rfl).symm ((p₂, eLast.symm f₂), s₂)) *
                slotTensorPrefix slots m le_rfl s₂ s₁) * T (p₂, f₂) (p₁, f₁) := by
    simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply]
    rw [← eTask.symm.sum_comp]
    simp_rw [← eTask.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun f₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
    have hchoi (u v : (P × F) × CombSlotProd I O m le_rfl) :
        c.choiOperator (eTask.symm u) (eTask.symm v) =
          ∑ a : Aux (Fin.last (m + 1)),
            combChoiStep c m le_rfl
              (a, (combWireSplitEquiv P F I O m le_rfl).symm ((u.1.1, eLast.symm u.1.2), u.2))
              (a, (combWireSplitEquiv P F I O m le_rfl).symm
                ((v.1.1, eLast.symm v.1.2), v.2)) :=
      c.choiOperator_apply (eTask.symm u) (eTask.symm v)
    have hperf (u v : (P × F) × CombSlotProd I O m le_rfl) :
        performanceTensor T slots (eTask.symm u) (eTask.symm v) =
          T u.1 v.1 * slotTensorPrefix slots m le_rfl u.2 v.2 := by
      rw [performanceTensor_apply, eTask.apply_symm_apply, eTask.apply_symm_apply]
    simp_rw [hchoi, hperf]
    have hrhs :
        (∑ a : Aux (Fin.last (m + 1)),
          ∑ s₁ : CombSlotProd I O m le_rfl, ∑ s₂ : CombSlotProd I O m le_rfl,
            combChoiStep c m le_rfl
                (a, (combWireSplitEquiv P F I O m le_rfl).symm ((p₁, eLast.symm f₁), s₁))
                (a, (combWireSplitEquiv P F I O m le_rfl).symm ((p₂, eLast.symm f₂), s₂)) *
              slotTensorPrefix slots m le_rfl s₂ s₁) * T (p₂, f₂) (p₁, f₁) =
          ∑ a : Aux (Fin.last (m + 1)),
            ∑ s₁ : CombSlotProd I O m le_rfl, ∑ s₂ : CombSlotProd I O m le_rfl,
              combChoiStep c m le_rfl
                  (a, (combWireSplitEquiv P F I O m le_rfl).symm ((p₁, eLast.symm f₁), s₁))
                  (a, (combWireSplitEquiv P F I O m le_rfl).symm ((p₂, eLast.symm f₂), s₂)) *
                slotTensorPrefix slots m le_rfl s₂ s₁ * T (p₂, f₂) (p₁, f₁) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hrhs]
    simp_rw [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext s₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s₁ _ ↦
      Finset.sum_congr rfl fun s₂ _ ↦ ?_
    ring
  rw [hL]
  have hsum : ∀ p₁ f₁ p₂ f₂,
      (∑ a : Aux (Fin.last (m + 1)),
        ∑ s₁ : CombSlotProd I O m le_rfl, ∑ s₂ : CombSlotProd I O m le_rfl,
          combChoiStep c m le_rfl
              (a, (combWireSplitEquiv P F I O m le_rfl).symm ((p₁, eLast.symm f₁), s₁))
              (a, (combWireSplitEquiv P F I O m le_rfl).symm ((p₂, eLast.symm f₂), s₂)) *
            slotTensorPrefix slots m le_rfl s₂ s₁) =
        choiMatrixFlat (c.eval slots) (p₁, f₁) (p₂, f₂) := by
    intro p₁ f₁ p₂ f₂
    rw [choiMatrixFlat_apply, SequentialComb.eval_apply, CStarMatrix.partialTraceLeftCP_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [prefixContraction_eq c slots m le_rfl a a p₁ p₂ (eLast.symm f₁) (eLast.symm f₂)]
    rw [SequentialComb.composeChain_apply, CStarMatrix.stdBasis_def]
    rfl
  simp_rw [hsum]
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, Fintype.sum_prod_type]

end TraceIdentity

/-- Non-vacuity witness on `Fin 2`: a `1`-slot unitary qubit comb `c` with `0 ≤ c.choiOperator`
such that for every `U ∈ U(2)`, pairing `c.choiOperator` with `performanceTensor (choiVecProj 1)`
at `U` yields squared Choi trace `4 = |Fin 2|^2` (unit process fidelity). -/
theorem exists_sequentialComb_fin_two_fidelity_witness
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (c : SequentialComb 1 (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Unit)),
      0 ≤ c.choiOperator ∧
      0 ≤ performanceTensor (choiVecProj (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun _ : Fin 1 ↦ QuantumChannel.ofUnitary U hU) ∧
      CStarMatrix.trace (c.choiOperator *
        performanceTensor (choiVecProj (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (fun _ : Fin 1 ↦ QuantumChannel.ofUnitary U hU)) = 4 := by
  obtain ⟨c, hc⟩ := exists_sequentialComb_fin_two_unitary_witness U hU
  refine ⟨c, c.choiOperator_nonneg,
    performanceTensor_nonneg (choiVecProj_nonneg (1 : Matrix (Fin 2) (Fin 2) ℂ)) _, ?_⟩
  rw [c.trace_choiOperator_mul_performanceTensor, hc]
  have hid : choiMatrixFlat (QuantumChannel.id (Fin 2)) =
      choiVecProj (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [choiMatrixFlat_apply, QuantumChannel.id_apply, CStarMatrix.stdBasis_apply,
      choiVecProj_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2, eq_comm]
  rw [hid]
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, choiVecProj_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

end PerformanceTensor

end QuantumInformation

end

end
