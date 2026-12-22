module

public import PaperLib.Analysis.OperatorSpace.CompletelyBounded

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Minimal and Maximal Quantizations and Hilbert Operator Spaces

Bounded sup-semilattice of compatible operator space structures on a normed `𝕜`-space `E`
(`𝕜 = ℝ` or `ℂ`), universal properties of `MIN(E)` and `MAX(E)`, column and row Hilbert
operator spaces `H_c` and `H_r`, and orthonormal separation / non-complete boundedness on
`ℓ²(ℕ, 𝕜)`.

## Main definitions

- `PaperLib.OperatorSpace.comap`, `PaperLib.OperatorSpace.supComap`,
  `PaperLib.OperatorSpace.ofBddAboveSet`: pullback and supremum constructors for operator space
  structures.
- `PaperLib.OperatorSpace.instSemilatticeSup`, `PaperLib.OperatorSpace.minQuantization`,
  `PaperLib.OperatorSpace.maxQuantization`, `PaperLib.OperatorSpace.instBoundedOrder`: bounded
  sup-semilattice structure with bottom `MIN(E)` and top `MAX(E)`.
- `PaperLib.MinOpSpace`, `PaperLib.MinOpSpace.cbEquiv`, `PaperLib.MaxOpSpace`,
  `PaperLib.MaxOpSpace.cbEquiv`: minimal and maximal quantization wrappers and universal
  completely bounded equivalences.
- `PaperLib.OperatorSpace.hilbertToColCLM`, `PaperLib.OperatorSpace.columnHilbert`,
  `PaperLib.OperatorSpace.rowHilbert`, `PaperLib.ColumnHilbert`, `PaperLib.RowHilbert`:
  column and row Hilbert operator spaces.

## Main results

- `PaperLib.OperatorSpace.minQuantization_le`, `PaperLib.OperatorSpace.le_maxQuantization`,
  `PaperLib.MinOpSpace.isCompletelyBounded_to_min`,
  `PaperLib.MaxOpSpace.isCompletelyBounded_from_max`: extremality and universal properties of
  `MIN(E)` and `MAX(E)`.
- `PaperLib.OperatorSpace.instSubsingletonSelf`,
  `PaperLib.OperatorSpace.pi_self_eq_minQuantization`: uniqueness of compatible operator space
  structure on `𝕜` and minimality of the `ℓ∞` product structure on `ι → 𝕜`.
- `PaperLib.ColumnHilbert.matrixNorm_col`, `PaperLib.RowHilbert.matrixNorm_row`,
  `PaperLib.ColumnHilbert.cbEquiv`, `PaperLib.RowHilbert.cbEquiv`,
  `PaperLib.RowHilbert.isCompleteLinearIsometry_toOppositeColumn`: Hilbert–Schmidt column/row
  formulas, operator homogeneity, and opposite duality.
- `PaperLib.OperatorSpace.minQuantization_matrixNorm_orthonormal_col`,
  `PaperLib.OperatorSpace.rowHilbert_matrixNorm_orthonormal_col`,
  `PaperLib.OperatorSpace.columnHilbert_matrixNorm_orthonormal_col`,
  `PaperLib.OperatorSpace.minQuantization_lt_columnHilbert`,
  `PaperLib.OperatorSpace.minQuantization_lt_rowHilbert`,
  `PaperLib.OperatorSpace.columnHilbert_ne_rowHilbert`,
  `PaperLib.MinOpSpace.not_isCompletelyBounded_idMinToCol`: orthonormal separation and
  non-complete boundedness of `id : MIN(ℓ²(ℕ, 𝕜)) → ℓ²(ℕ, 𝕜)_c`.

## References

- E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Mathematical Society Monographs,
  New Series 23, Oxford University Press, Oxford, 2000, Chapter 3.
- G. Pisier, *Introduction to Operator Space Theory*, London Mathematical Society Lecture Note
  Series 294, Cambridge University Press, Cambridge, 2003, Chapters 1 and 3.
- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge Studies in Advanced
  Mathematics 78, Cambridge University Press, Cambridge, 2002, Chapters 13–14.
-/

public section

open OperatorSpace
open scoped ENNReal Matrix

namespace PaperLib.OperatorSpace

/-! ### Dominance Order, Pointwise Supremum, and Minimal/Maximal Quantizations -/

/-- Pulls back an `OperatorSpace 𝕜 F` structure along a linear isometry
`f : E →ₗᵢ[𝕜] F`. -/
@[expose, instance_reducible] def comap {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (O : OperatorSpace 𝕜 F) (f : E →ₗᵢ[𝕜] F) :
    OperatorSpace 𝕜 E where
  matrixNorm m n x := O.matrixNorm m n (x.map f)
  matrixNorm_one_one v := by
    change O.matrixNorm 1 1 (Matrix.of fun _ _ ↦ f v) = ‖v‖
    rw [O.matrixNorm_one_one, f.norm_map]
  matrixNorm_add_le x y := by
    rw [Matrix.map_add f f.map_add]; exact O.matrixNorm_add_le _ _
  matrixNorm_smul c x := by
    rw [Matrix.map_smul f c (f.map_smul c), O.matrixNorm_smul]
  ruan_bimodule_le α x β := by
    rw [Matrix.map_opBimodule]; exact O.ruan_bimodule_le α (x.map f) β
  ruan_blockDiag x y := by rw [Matrix.map_finBlockDiag, O.ruan_blockDiag]

/-- Matrix norm of the pullback `O.comap f` is `O.matrixNorm` evaluated on `x.map f`. -/
lemma comap_matrixNorm {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (O : OperatorSpace 𝕜 F) (f : E →ₗᵢ[𝕜] F)
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    (comap O f).matrixNorm m n x = O.matrixNorm m n (x.map f) := rfl

/-- Pulls back an `OperatorSpace 𝕜 F` along a contractive `f : E →L[𝕜] F` via `max` with
`O₀`. -/
@[expose, instance_reducible] def supComap {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (O₀ : OperatorSpace 𝕜 E)
    (O : OperatorSpace 𝕜 F) (f : E →L[𝕜] F) (hf : ∀ v, ‖f v‖ ≤ ‖v‖) :
    OperatorSpace 𝕜 E where
  matrixNorm m n x := max (O₀.matrixNorm m n x) (O.matrixNorm m n (x.map f))
  matrixNorm_one_one v := by
    rw [O₀.matrixNorm_one_one v]
    change max ‖v‖ (O.matrixNorm 1 1 (Matrix.of fun _ _ ↦ f v)) = ‖v‖
    rw [O.matrixNorm_one_one]; exact max_eq_left (hf v)
  matrixNorm_add_le x y := by
    rw [Matrix.map_add f f.map_add]; exact max_le
      ((O₀.matrixNorm_add_le x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((O.matrixNorm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  matrixNorm_smul c x := by
    rw [Matrix.map_smul f c (f.map_smul c), O₀.matrixNorm_smul, O.matrixNorm_smul,
      ← mul_max_of_nonneg _ _ (norm_nonneg c)]
  ruan_bimodule_le α x β := by
    rw [Matrix.map_opBimodule]; exact max_le
      ((O₀.ruan_bimodule_le α x β).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Matrix.l2OpNorm_nonneg α))
        (Matrix.l2OpNorm_nonneg β)))
      ((O.ruan_bimodule_le α (x.map f) β).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Matrix.l2OpNorm_nonneg α))
        (Matrix.l2OpNorm_nonneg β)))
  ruan_blockDiag x y := by
    rw [Matrix.map_finBlockDiag, O₀.ruan_blockDiag, O.ruan_blockDiag, max_max_max_comm]

/-- Constructs an `OperatorSpace 𝕜 E` from bounded-above nonempty sets `S m n x ⊆ ℝ` with
element witnesses `w₀ m n x ∈ S m n x` and upper bounds for `0`, `(1, 1)`, `+`, `•`, `(R₁)`,
and `(R₂)`. -/
@[expose, instance_reducible] noncomputable def ofBddAboveSet {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : ∀ m n, Matrix (Fin m) (Fin n) E → Set ℝ)
    (w₀ : ∀ m n, Matrix (Fin m) (Fin n) E → ℝ) (hw₀ : ∀ m n x, w₀ m n x ∈ S m n x)
    (hw₀_nonneg : ∀ m n, 0 ≤ w₀ m n 0) (hbdd : ∀ m n x, BddAbove (S m n x))
    (h0_le : ∀ m n, ∀ r ∈ S m n 0, r ≤ 0)
    (hone : ∀ v : E, sSup (S 1 1 (Matrix.of fun _ _ ↦ v)) = ‖v‖)
    (hadd : ∀ {m n} (x y : Matrix (Fin m) (Fin n) E), ∀ r ∈ S m n (x + y),
      r ≤ sSup (S m n x) + sSup (S m n y))
    (hsmul : ∀ {m n} (c : 𝕜) (x : Matrix (Fin m) (Fin n) E), ∀ r ∈ S m n (c • x),
      r ≤ ‖c‖ * sSup (S m n x))
    (hbimod : ∀ {p m n q} (α : Matrix (Fin p) (Fin m) 𝕜) (x : Matrix (Fin m) (Fin n) E)
      (β : Matrix (Fin n) (Fin q) 𝕜), ∀ r ∈ S p q (Matrix.opBimodule α x β),
      r ≤ Matrix.l2OpNorm α * sSup (S m n x) * Matrix.l2OpNorm β)
    (hbd_le : ∀ {m₁ m₂ n₁ n₂} (x : Matrix (Fin m₁) (Fin n₁) E)
      (y : Matrix (Fin m₂) (Fin n₂) E),
      ∀ r ∈ S (m₁ + m₂) (n₁ + n₂) (Matrix.finBlockDiag x y),
      r ≤ max (sSup (S m₁ n₁ x)) (sSup (S m₂ n₂ y)))
    (hbd_l : ∀ {m₁ m₂ n₁ n₂} (x : Matrix (Fin m₁) (Fin n₁) E)
      (y : Matrix (Fin m₂) (Fin n₂) E),
      ∀ r ∈ S m₁ n₁ x,
      r ≤ sSup (S (m₁ + m₂) (n₁ + n₂) (Matrix.finBlockDiag x y)))
    (hbd_r : ∀ {m₁ m₂ n₁ n₂} (x : Matrix (Fin m₁) (Fin n₁) E)
      (y : Matrix (Fin m₂) (Fin n₂) E),
      ∀ r ∈ S m₂ n₂ y,
      r ≤ sSup (S (m₁ + m₂) (n₁ + n₂) (Matrix.finBlockDiag x y))) :
    OperatorSpace 𝕜 E where
  matrixNorm m n x := sSup (S m n x)
  matrixNorm_one_one := hone
  matrixNorm_add_le x y := csSup_le ⟨_, hw₀ _ _ _⟩ (hadd x y)
  matrixNorm_smul {m n} c x := by
    by_cases hc : c = 0
    · subst hc; simp only [zero_smul, norm_zero, zero_mul]
      exact le_antisymm (csSup_le ⟨_, hw₀ m n 0⟩ (h0_le m n))
        ((hw₀_nonneg m n).trans (le_csSup (hbdd m n 0) (hw₀ m n 0)))
    · refine le_antisymm (csSup_le ⟨_, hw₀ m n _⟩ (hsmul c x)) ?_
      have hinv := csSup_le ⟨_, hw₀ m n _⟩ (hsmul c⁻¹ (c • x))
      rw [inv_smul_smul₀ hc, norm_inv] at hinv
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv
  ruan_bimodule_le α x β := csSup_le ⟨_, hw₀ _ _ _⟩ (hbimod α x β)
  ruan_blockDiag x y := le_antisymm (csSup_le ⟨_, hw₀ _ _ _⟩ (hbd_le x y))
    (max_le (csSup_le ⟨_, hw₀ _ _ _⟩ (hbd_l x y)) (csSup_le ⟨_, hw₀ _ _ _⟩ (hbd_r x y)))

end PaperLib.OperatorSpace

namespace PaperLib.OperatorSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Dominance relation `O₁ ≤ O₂` on operator space structures on `(E, ‖·‖)`. -/
instance instLE : LE (OperatorSpace 𝕜 E) where
  le O₁ O₂ :=
    ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E), O₁.matrixNorm m n x ≤ O₂.matrixNorm m n x

/-- Dominance `O₁ ≤ O₂` holds iff `O₁.matrixNorm m n x ≤ O₂.matrixNorm m n x` at all levels. -/
@[grind =] lemma le_iff {O₁ O₂ : OperatorSpace 𝕜 E} :
    O₁ ≤ O₂ ↔ ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E),
      O₁.matrixNorm m n x ≤ O₂.matrixNorm m n x := Iff.rfl

/-- Pointwise binary supremum `O₁ ⊔ O₂` of two compatible operator space structures on `E`. -/
instance instMax : Max (OperatorSpace 𝕜 E) where
  max O₁ O₂ := supComap O₁ O₂ (ContinuousLinearMap.id 𝕜 E) fun _ ↦ le_rfl

/-- Matrix norm of the binary supremum `O₁ ⊔ O₂` is the pointwise maximum of the norms. -/
lemma sup_matrixNorm (O₁ O₂ : OperatorSpace 𝕜 E) (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    (O₁ ⊔ O₂).matrixNorm m n x = max (O₁.matrixNorm m n x) (O₂.matrixNorm m n x) := by
  change max (O₁.matrixNorm m n x)
    (O₂.matrixNorm m n (x.map (ContinuousLinearMap.id 𝕜 E))) = _
  have hx : x.map (ContinuousLinearMap.id 𝕜 E) = x := by ext; rfl
  rw [hx]

/-- Compatible operator space structures on `(E, ‖·‖)` form a `SemilatticeSup`. -/
instance instSemilatticeSup : SemilatticeSup (OperatorSpace 𝕜 E) where
  le := (· ≤ ·); sup := (· ⊔ ·); le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ m n x := (h₁ m n x).trans (h₂ m n x)
  le_antisymm _ _ h₁ h₂ := OperatorSpace.ext <| funext fun m ↦ funext fun n ↦
    funext fun x ↦ le_antisymm (h₁ m n x) (h₂ m n x)
  le_sup_left O₁ O₂ m n x := (sup_matrixNorm O₁ O₂ m n x).symm ▸ le_max_left _ _
  le_sup_right O₁ O₂ m n x := (sup_matrixNorm O₁ O₂ m n x).symm ▸ le_max_right _ _
  sup_le O₁ O₂ _ h₁ h₂ m n x :=
    (sup_matrixNorm O₁ O₂ m n x).symm ▸ max_le (h₁ m n x) (h₂ m n x)
end PaperLib.OperatorSpace

namespace PaperLib.OperatorSpace

/-- Set `{‖x.map φ‖_{M_{m,n}(𝕜)} | φ ∈ Ball(E*)}` defining `MIN(E)`. -/
@[expose] def minNormSet (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) : Set ℝ :=
  { r : ℝ | ∃ φ : E →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧ r = Matrix.l2OpNorm (x.map φ) }
end PaperLib.OperatorSpace

namespace PaperLib.OperatorSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- Zero belongs to `minNormSet 𝕜 m n x`, witnessed by the zero functional. -/
lemma zero_mem_minNormSet (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    0 ∈ minNormSet 𝕜 m n x :=
  ⟨0, by simp, by have h0 : x.map (0 : E →L[𝕜] 𝕜) = 0 := by ext; rfl
                  rw [h0, Matrix.l2OpNorm_zero]⟩

/-- The defining set `minNormSet 𝕜 m n x` for `MIN(E)` is nonempty. -/
lemma minNormSet_nonempty (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    (minNormSet 𝕜 m n x).Nonempty := ⟨0, zero_mem_minNormSet m n x⟩

/-- The defining set `minNormSet 𝕜 m n x` is bounded above by the entrywise norm sum. -/
lemma minNormSet_bddAbove (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    BddAbove (minNormSet 𝕜 m n x) := by
  refine ⟨∑ i : Fin m, ∑ j : Fin n, ‖x i j‖, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩; rw [← matrixNorm_self]
  refine (matrixNorm_le_sum_norm _).trans <|
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      by simpa only [Matrix.map_apply, one_mul] using
        (φ.le_opNorm (x i j)).trans (mul_le_mul_of_nonneg_right hφ (norm_nonneg _))

/-- For every contractive `φ : E →L[𝕜] 𝕜`, `Matrix.l2OpNorm (x.map φ)` is at most
`sSup (minNormSet 𝕜 m n x)`. -/
lemma le_sSup_minNormSet {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) {φ : E →L[𝕜] 𝕜}
    (hφ : ‖φ‖ ≤ 1) :
    Matrix.l2OpNorm (x.map φ) ≤ sSup (minNormSet 𝕜 m n x) :=
  le_csSup (minNormSet_bddAbove m n x) ⟨φ, hφ, rfl⟩

/-- The supremum `sSup (minNormSet 𝕜 m n x)` is nonnegative. -/
lemma sSup_minNormSet_nonneg (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    0 ≤ sSup (minNormSet 𝕜 m n x) :=
  le_csSup (minNormSet_bddAbove m n x) (zero_mem_minNormSet m n x)
end PaperLib.OperatorSpace

namespace PaperLib.OperatorSpace
/-- Minimal quantization `MIN(E)` of a normed `𝕜`-space `E`, with `(m, n)` matrix norm
`sup_{φ ∈ Ball(E*)} ‖φ^{(m,n)}(x)‖_{M_{m,n}(𝕜)}`. -/
@[expose, instance_reducible] noncomputable def minQuantization (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : OperatorSpace 𝕜 E :=
  ofBddAboveSet (minNormSet 𝕜) (fun _ _ _ ↦ 0) zero_mem_minNormSet (fun _ _ ↦ le_rfl)
    minNormSet_bddAbove
    (fun _ _ _ ⟨φ, _, hr⟩ ↦ by
      rw [hr, Matrix.map_zero φ φ.map_zero, Matrix.l2OpNorm_zero])
    (fun v ↦ le_antisymm
      (csSup_le (minNormSet_nonempty 1 1 _) fun _ ⟨φ, hφ, hr⟩ ↦ by
        rw [hr, ← matrixNorm_self, matrixNorm_one_one_eq]
        simpa only [Matrix.map_apply, Matrix.of_apply, one_mul] using
          (φ.le_opNorm v).trans (mul_le_mul_of_nonneg_right hφ (norm_nonneg v)))
      (by
        by_cases hv : ‖v‖ = 0
        · rw [hv]; exact sSup_minNormSet_nonneg 1 1 _
        · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector 𝕜 v hv
          refine (le_sSup_minNormSet _ hφ_norm.le).trans_eq' ?_
          rw [← matrixNorm_self, matrixNorm_one_one_eq]; simp [hφ_val]))
    (fun x y _ ⟨φ, hφ, hr⟩ ↦ by
      rw [hr, Matrix.map_add φ φ.map_add]
      exact (Matrix.l2OpNorm_add_le _ _).trans
        (add_le_add (le_sSup_minNormSet x hφ) (le_sSup_minNormSet y hφ)))
    (fun d z _ ⟨φ, hφ, hr⟩ ↦ by
      rw [hr, Matrix.map_smul φ d (φ.map_smul d), Matrix.l2OpNorm_smul]
      exact mul_le_mul_of_nonneg_left (le_sSup_minNormSet z hφ) (norm_nonneg d))
    (fun α x β _ ⟨φ, hφ, hr⟩ ↦ by
      rw [hr, Matrix.map_opBimodule, Matrix.opBimodule_self]
      exact (Matrix.l2OpNorm_mul_le (α * x.map φ) β).trans <| mul_le_mul_of_nonneg_right
        ((Matrix.l2OpNorm_mul_le α (x.map φ)).trans
          (mul_le_mul_of_nonneg_left (le_sSup_minNormSet x hφ) (Matrix.l2OpNorm_nonneg α)))
        (Matrix.l2OpNorm_nonneg β))
    (fun x y _ ⟨φ, hφ, hr⟩ ↦ by
      rw [hr, Matrix.map_finBlockDiag, Matrix.l2OpNorm_finBlockDiag]
      exact max_le_max (le_sSup_minNormSet x hφ) (le_sSup_minNormSet y hφ))
    (fun x y _ ⟨φ, hφ, hr⟩ ↦ by
      rw [hr]; exact (le_max_left _ (Matrix.l2OpNorm (y.map φ))).trans <| by
        rw [← Matrix.l2OpNorm_finBlockDiag, ← Matrix.map_finBlockDiag]
        exact le_sSup_minNormSet (Matrix.finBlockDiag x y) hφ)
    (fun x y _ ⟨φ, hφ, hr⟩ ↦ by
      rw [hr]; exact (le_max_right (Matrix.l2OpNorm (x.map φ)) _).trans <| by
        rw [← Matrix.l2OpNorm_finBlockDiag, ← Matrix.map_finBlockDiag]
        exact le_sSup_minNormSet (Matrix.finBlockDiag x y) hφ)

/-- Definitional formula `(minQuantization 𝕜 E).matrixNorm m n x = sSup (minNormSet 𝕜 m n x)`. -/
lemma minQuantization_matrixNorm_def {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    (minQuantization 𝕜 E).matrixNorm m n x = sSup (minNormSet 𝕜 m n x) := rfl

/-- `(minQuantization 𝕜 E).matrixNorm m n x ≤ C` iff `Matrix.l2OpNorm (x.map φ) ≤ C` for all
contractive functionals `φ : E →L[𝕜] 𝕜`. -/
lemma minQuantization_matrixNorm_le_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) {C : ℝ} :
    (minQuantization 𝕜 E).matrixNorm m n x ≤ C ↔
      ∀ φ : E →L[𝕜] 𝕜, ‖φ‖ ≤ 1 → Matrix.l2OpNorm (x.map φ) ≤ C :=
  ⟨fun h φ hφ ↦ (le_sSup_minNormSet x hφ).trans h,
    fun h ↦ csSup_le (minNormSet_nonempty m n x) <| by
      rintro _ ⟨φ, hφ, rfl⟩; exact h φ hφ⟩

/-- Every compatible operator space structure `O` dominates `minQuantization 𝕜 E`. -/
lemma minQuantization_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (O : OperatorSpace 𝕜 E) : minQuantization 𝕜 E ≤ O := fun m n x ↦ by
  let _ : OperatorSpace 𝕜 E := O
  exact (minQuantization_matrixNorm_le_iff x).mpr fun φ hφ ↦ by
    rw [← matrixNorm_self]
    calc matrixNorm 𝕜 m n (x.map φ)
        ≤ ‖φ.opAmplify m n‖ * matrixNorm 𝕜 m n x := φ.matrixNorm_map_le_opAmplify m n x
      _ ≤ ‖φ‖ * matrixNorm 𝕜 m n x :=
          mul_le_mul_of_nonneg_right (φ.norm_opAmplify_to_self_le m n) (matrixNorm_nonneg x)
      _ ≤ 1 * matrixNorm 𝕜 m n x := mul_le_mul_of_nonneg_right hφ (matrixNorm_nonneg x)
      _ = matrixNorm 𝕜 m n x := one_mul _

/-- Set `{‖x‖_{O,m,n} | O : OperatorSpace 𝕜 E}` defining `MAX(E)`. -/
@[expose] def maxNormSet (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) : Set ℝ :=
  { r : ℝ | ∃ O : OperatorSpace 𝕜 E, r = O.matrixNorm m n x }
end PaperLib.OperatorSpace

namespace PaperLib.OperatorSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- The minimal quantization norm of `x` belongs to `maxNormSet 𝕜 m n x`. -/
lemma minQuantization_mem_maxNormSet (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    (minQuantization 𝕜 E).matrixNorm m n x ∈ maxNormSet 𝕜 m n x :=
  ⟨minQuantization 𝕜 E, rfl⟩

/-- The defining set `maxNormSet 𝕜 m n x` for `MAX(E)` is nonempty. -/
lemma maxNormSet_nonempty (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    (maxNormSet 𝕜 m n x).Nonempty := ⟨_, minQuantization_mem_maxNormSet m n x⟩

/-- The defining set `maxNormSet 𝕜 m n x` is bounded above by the entrywise norm sum. -/
lemma maxNormSet_bddAbove (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    BddAbove (maxNormSet 𝕜 m n x) := by
  refine ⟨∑ i : Fin m, ∑ j : Fin n, ‖x i j‖, ?_⟩
  rintro _ ⟨O, rfl⟩; let _ : OperatorSpace 𝕜 E := O; exact matrixNorm_le_sum_norm x

/-- Every compatible operator space norm `O.matrixNorm m n x` is at most
`sSup (maxNormSet 𝕜 m n x)`. -/
lemma le_sSup_maxNormSet (O : OperatorSpace 𝕜 E) (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    O.matrixNorm m n x ≤ sSup (maxNormSet 𝕜 m n x) :=
  le_csSup (maxNormSet_bddAbove m n x) ⟨O, rfl⟩
end PaperLib.OperatorSpace

namespace PaperLib.OperatorSpace
/-- Maximal quantization `MAX(E)` of a normed `𝕜`-space `E`, with `(m, n)` matrix norm
`sup_{O : OperatorSpace 𝕜 E} ‖x‖_{O,m,n}`. -/
@[expose, instance_reducible] noncomputable def maxQuantization (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : OperatorSpace 𝕜 E :=
  ofBddAboveSet (maxNormSet 𝕜) (fun m n x ↦ (minQuantization 𝕜 E).matrixNorm m n x)
    minQuantization_mem_maxNormSet (fun m n ↦ sSup_minNormSet_nonneg m n 0) maxNormSet_bddAbove
    (fun m n _ ⟨O, hr⟩ ↦ by let _ : OperatorSpace 𝕜 E := O; rw [hr, matrixNorm_zero])
    (fun v ↦ le_antisymm
      (csSup_le (maxNormSet_nonempty 1 1 _) fun _ ⟨O, hr⟩ ↦
        hr ▸ (O.matrixNorm_one_one v).le)
      ((minQuantization 𝕜 E).matrixNorm_one_one v ▸
        le_sSup_maxNormSet (minQuantization 𝕜 E) 1 1 _))
    (fun x y _ ⟨O, hr⟩ ↦ hr ▸ (O.matrixNorm_add_le x y).trans
      (add_le_add (le_sSup_maxNormSet O _ _ x) (le_sSup_maxNormSet O _ _ y)))
    (fun d z _ ⟨O, hr⟩ ↦ by
      rw [hr, O.matrixNorm_smul d z]
      exact mul_le_mul_of_nonneg_left (le_sSup_maxNormSet O _ _ z) (norm_nonneg d))
    (fun α x β _ ⟨O, hr⟩ ↦ hr ▸ (O.ruan_bimodule_le α x β).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_sSup_maxNormSet O _ _ x) (Matrix.l2OpNorm_nonneg α))
        (Matrix.l2OpNorm_nonneg β)))
    (fun x y _ ⟨O, hr⟩ ↦ by
      rw [hr, O.ruan_blockDiag x y]
      exact max_le_max (le_sSup_maxNormSet O _ _ x) (le_sSup_maxNormSet O _ _ y))
    (fun x y _ ⟨O, hr⟩ ↦ by
      rw [hr]; exact (le_max_left _ (O.matrixNorm _ _ y)).trans
        ((O.ruan_blockDiag x y).symm ▸ le_sSup_maxNormSet O _ _ (Matrix.finBlockDiag x y)))
    (fun x y _ ⟨O, hr⟩ ↦ by
      rw [hr]; exact (le_max_right (O.matrixNorm _ _ x) _).trans
        ((O.ruan_blockDiag x y).symm ▸ le_sSup_maxNormSet O _ _ (Matrix.finBlockDiag x y)))

/-- Definitional formula `(maxQuantization 𝕜 E).matrixNorm m n x = sSup (maxNormSet 𝕜 m n x)`. -/
lemma maxQuantization_matrixNorm_def {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (m n : ℕ) (x : Matrix (Fin m) (Fin n) E) :
    (maxQuantization 𝕜 E).matrixNorm m n x = sSup (maxNormSet 𝕜 m n x) := rfl

/-- `maxQuantization 𝕜 E` dominates every compatible operator space structure `O` on `E`. -/
lemma le_maxQuantization {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (O : OperatorSpace 𝕜 E) : O ≤ maxQuantization 𝕜 E :=
  fun m n x ↦ le_sSup_maxNormSet O m n x
end PaperLib.OperatorSpace

namespace PaperLib.OperatorSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- Bottom element `minQuantization 𝕜 E` on `OperatorSpace 𝕜 E`. -/
noncomputable instance instOrderBot : OrderBot (OperatorSpace 𝕜 E) where
  bot := minQuantization 𝕜 E; bot_le := minQuantization_le

/-- Top element `maxQuantization 𝕜 E` on `OperatorSpace 𝕜 E`. -/
noncomputable instance instOrderTop : OrderTop (OperatorSpace 𝕜 E) where
  top := maxQuantization 𝕜 E; le_top := le_maxQuantization

/-- Bounded order on `OperatorSpace 𝕜 E`. -/
noncomputable instance instBoundedOrder : BoundedOrder (OperatorSpace 𝕜 E) where

/-- The bottom operator space structure on `E` is `minQuantization 𝕜 E`. -/
@[simp] lemma bot_eq_minQuantization : (⊥ : OperatorSpace 𝕜 E) = minQuantization 𝕜 E := rfl

/-- The top operator space structure on `E` is `maxQuantization 𝕜 E`. -/
@[simp] lemma top_eq_maxQuantization : (⊤ : OperatorSpace 𝕜 E) = maxQuantization 𝕜 E := rfl
end PaperLib.OperatorSpace
/-! ### `MinOpSpace E`, `MaxOpSpace E`, Universal Mapping Properties, and Uniqueness on `𝕜` -/
namespace PaperLib.CompletelyBoundedMap
/-- Constructs `CompletelyBoundedMap 𝕜 X Y ≃ₗᵢ[𝕜] (E →L[𝕜] F)` from
`e₁ : E ≃ₗᵢ[𝕜] X` and `e₂ : F ≃ₗᵢ[𝕜] Y` whenever conjugating any `u : E →L[𝕜] F`
yields square amplifications `≤ ‖u‖`. -/
@[expose] noncomputable def equivOfConjugation {𝕜 E F X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [OperatorSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [OperatorSpace 𝕜 Y]
    (e₁ : E ≃ₗᵢ[𝕜] X) (e₂ : F ≃ₗᵢ[𝕜] Y)
    (hamp : ∀ (n : ℕ) (u : E →L[𝕜] F),
      ‖(e₂.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (u.comp e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap)).opAmplify n n‖
        ≤ ‖u‖) :
    CompletelyBoundedMap 𝕜 X Y ≃ₗᵢ[𝕜] (E →L[𝕜] F) :=
  { toFun := fun w ↦ e₂.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (w.toContinuousLinearMap.comp e₁.toContinuousLinearEquiv.toContinuousLinearMap)
    invFun := fun u ↦ CompletelyBoundedMap.mkOfBound
      (e₂.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (u.comp e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap)) ‖u‖ (norm_nonneg u)
      (fun n x ↦ ((ContinuousLinearMap.norm_opAmplify_le_iff _ (norm_nonneg u)).mp (hamp n u)) x)
    left_inv := fun _ ↦ by ext; simp
    right_inv := fun _ ↦ by ext; simp
    map_add' := fun _ _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ by ext; simp
    norm_map' := fun w ↦ by
      let u : E →L[𝕜] F := e₂.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (w.toContinuousLinearMap.comp e₁.toContinuousLinearEquiv.toContinuousLinearMap)
      have hw : w.toContinuousLinearMap = e₂.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (u.comp e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by ext; simp [u]
      have h_op : ‖u‖ = ‖w.toContinuousLinearMap‖ := le_antisymm
        (u.opNorm_le_bound (norm_nonneg _) fun v ↦ by
          simpa [u] using w.toContinuousLinearMap.le_opNorm (e₁ v))
        (w.toContinuousLinearMap.opNorm_le_bound (norm_nonneg u) fun x ↦ by
          simpa [u] using u.le_opNorm (e₁.symm x))
      change ‖u‖ = ‖w‖
      exact le_antisymm (h_op ▸ w.norm_coe_le_norm)
        ((w.norm_le_iff (norm_nonneg u)).mpr fun n ↦ hw ▸ hamp n u) }
end PaperLib.CompletelyBoundedMap

namespace PaperLib
/-- Type wrapper equipping a normed space `E` with `PaperLib.OperatorSpace.minQuantization 𝕜 E`. -/
@[ext] structure MinOpSpace (E : Type*) where
  /-- Underlying element of `E`. -/
  ofMin : E
end PaperLib

namespace PaperLib.MinOpSpace
variable {R 𝕜 E : Type*} [NormedAddCommGroup E]
/-- Canonical bijection with `F`. -/
@[expose] def equiv {F : Type*} : MinOpSpace F ≃ F := ⟨ofMin, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive group on `MinOpSpace`. -/
instance instAddCommGroup {F : Type*} [AddCommGroup F] :
    AddCommGroup (MinOpSpace F) := equiv.addCommGroup

/-- Module structure on `MinOpSpace`. -/
instance instModule {F : Type*} [Semiring R] [AddCommGroup F] [Module R F] :
    Module R (MinOpSpace F) := equiv.addEquiv.module R

/-- Induced normed additive group on `MinOpSpace E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (MinOpSpace E) :=
  NormedAddCommGroup.induced (MinOpSpace E) E equiv.addEquiv.toAddMonoidHom equiv.injective

/-- The underlying norm of `x.ofMin` equals the norm of `x : MinOpSpace E`. -/
@[simp] lemma norm_ofMin (x : MinOpSpace E) : ‖x.ofMin‖ = ‖x‖ := rfl

/-- Normed `𝕜`-space structure on `MinOpSpace E`. -/
noncomputable instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (MinOpSpace E) where norm_smul_le c x := norm_smul_le c x.ofMin

/-- Canonical `𝕜`-linear isometric equivalence between `E` and `MinOpSpace E`. -/
@[expose] def toMin [Semiring 𝕜] [Module 𝕜 E] : E ≃ₗᵢ[𝕜] MinOpSpace E :=
  { toFun := mk, invFun := equiv, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }

/-- Unwrapping `toMin (𝕜 := 𝕜) v` recovers `v`. -/
@[simp] lemma ofMin_toMin [Semiring 𝕜] [Module 𝕜 E] (v : E) :
    (toMin (𝕜 := 𝕜) v).ofMin = v := rfl

/-- Wrapping `x.ofMin` via `toMin` recovers `x`. -/
@[simp] lemma toMin_ofMin [Semiring 𝕜] [Module 𝕜 E] (x : MinOpSpace E) :
    toMin (𝕜 := 𝕜) x.ofMin = x := rfl

/-- Applying `(toMin (𝕜 := 𝕜)).symm` to `x` returns `x.ofMin`. -/
@[simp] lemma toMin_symm_apply [Semiring 𝕜] [Module 𝕜 E] (x : MinOpSpace E) :
    (toMin (𝕜 := 𝕜) (E := E)).symm x = x.ofMin := rfl

/-- Completeness of `MinOpSpace E` inherited from `[CompleteSpace E]`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (MinOpSpace E) :=
  ((toMin (𝕜 := ℕ) (E := E)).isometry.isUniformInducing.completeSpace_congr
    (toMin (𝕜 := ℕ) (E := E)).surjective).mp inferInstance
end PaperLib.MinOpSpace

namespace PaperLib.MinOpSpace
variable {𝕜 X E : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [OperatorSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- Minimal operator space structure on `MinOpSpace E`. -/
noncomputable instance instOperatorSpace : OperatorSpace 𝕜 (MinOpSpace E) :=
  OperatorSpace.comap (OperatorSpace.minQuantization 𝕜 E)
    (toMin (𝕜 := 𝕜) (E := E)).symm.toLinearIsometry

/-- The `(m, n)` matrix norm on `MinOpSpace E` equals the `minQuantization 𝕜 E` matrix norm. -/
@[simp] lemma matrixNorm_apply (m n : ℕ) (x : Matrix (Fin m) (Fin n) (MinOpSpace E)) :
    matrixNorm 𝕜 m n x =
      (OperatorSpace.minQuantization 𝕜 E).matrixNorm m n (x.map ofMin) := rfl

/-- Continuous linear isometric embedding `E →L[𝕜] MinOpSpace E`. -/
noncomputable abbrev toMinCLM : E →L[𝕜] MinOpSpace E :=
  (toMin (𝕜 := 𝕜) (E := E)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous linear isometric projection `MinOpSpace E →L[𝕜] E`. -/
noncomputable abbrev ofMinCLM : MinOpSpace E →L[𝕜] E :=
  (toMin (𝕜 := 𝕜) (E := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Every `u : X →L[𝕜] E` into `MinOpSpace E` has `(m, n)` amplification norm bounded by
`‖u‖`. -/
lemma norm_opAmplify_toMin_comp_le (m n : ℕ) (u : X →L[𝕜] E) :
    ‖((toMinCLM (𝕜 := 𝕜) (E := E)).comp u).opAmplify m n‖ ≤ ‖u‖ := by
  set u' : X →L[𝕜] MinOpSpace E := (toMinCLM (𝕜 := 𝕜) (E := E)).comp u
  rw [u'.norm_opAmplify_le_iff (norm_nonneg u)]
  intro x; rw [matrixNorm_apply, OperatorSpace.minQuantization_matrixNorm_le_iff _]; intro φ hφ
  have hmap : ((x.map u').map ofMin).map φ = x.map (φ.comp u) := by ext; rfl
  rw [hmap, ← matrixNorm_self]
  have hle : ‖(φ.comp u).opAmplify m n‖ ≤ ‖u‖ :=
    ((φ.comp u).norm_opAmplify_to_self_le m n).trans <| (φ.opNorm_comp_le u).trans <| by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hφ (norm_nonneg u)
  exact ((φ.comp u).matrixNorm_map_le_opAmplify m n x).trans
    (mul_le_mul_of_nonneg_right hle (matrixNorm_nonneg x))

/-- Universal property of `MIN(E)`: every `u : X →L[𝕜] E` has `ecbNorm = ‖u‖₊` into
`MIN(E)`. -/
@[simp] lemma ecbNorm_toMin_comp (u : X →L[𝕜] E) :
    ((toMinCLM (𝕜 := 𝕜) (E := E)).comp u).ecbNorm = ‖u‖₊ := by
  set u' : X →L[𝕜] MinOpSpace E := (toMinCLM (𝕜 := 𝕜) (E := E)).comp u
  have hu' : ‖u'‖₊ = ‖u‖₊ := NNReal.eq <| le_antisymm
    (u'.opNorm_le_bound (norm_nonneg u) fun x ↦ u.le_opNorm x)
    (u.opNorm_le_bound (norm_nonneg u') fun x ↦ u'.le_opNorm x)
  exact le_antisymm (iSup_le fun n ↦ by exact_mod_cast norm_opAmplify_toMin_comp_le n n u)
    (hu' ▸ u'.nnnorm_le_ecbNorm)

/-- Every bounded linear map into `MinOpSpace E` is automatically completely bounded. -/
theorem isCompletelyBounded_to_min (w : X →L[𝕜] MinOpSpace E) :
    w.IsCompletelyBounded 𝕜 := by
  have hw : w = (toMinCLM (𝕜 := 𝕜) (E := E)).comp
      ((ofMinCLM (𝕜 := 𝕜) (E := E)).comp w) := by ext; rfl
  rw [hw, ContinuousLinearMap.isCompletelyBounded_iff_ecbNorm_lt_top, ecbNorm_toMin_comp]
  exact ENNReal.coe_lt_top

/-- Universal isometric equivalence `𝒞ℬ(X, MIN(E)) ≃ₗᵢ[𝕜] ℬ(X, E)`. -/
@[expose] noncomputable def cbEquiv :
    CompletelyBoundedMap 𝕜 X (MinOpSpace E) ≃ₗᵢ[𝕜] (X →L[𝕜] E) :=
  CompletelyBoundedMap.equivOfConjugation (.refl 𝕜 X) (toMin (𝕜 := 𝕜) (E := E))
    fun n u ↦ norm_opAmplify_toMin_comp_le n n u

/-- Pointwise evaluation of `MinOpSpace.cbEquiv w` unwraps the output via `ofMin`. -/
@[simp] lemma cbEquiv_apply (w : CompletelyBoundedMap 𝕜 X (MinOpSpace E)) (x : X) :
    cbEquiv w x = (w x).ofMin := rfl

/-- Pointwise evaluation of `MinOpSpace.cbEquiv.symm u` wraps `u x` via `toMin`. -/
@[simp] lemma cbEquiv_symm_apply (u : X →L[𝕜] E) (x : X) :
    cbEquiv.symm u x = toMin (𝕜 := 𝕜) (u x) := rfl
end PaperLib.MinOpSpace

namespace PaperLib
/-- Type wrapper equipping a normed space `E` with `PaperLib.OperatorSpace.maxQuantization 𝕜 E`. -/
@[ext] structure MaxOpSpace (E : Type*) where
  /-- Underlying element of `E`. -/
  ofMax : E
end PaperLib

namespace PaperLib.MaxOpSpace
variable {R 𝕜 E : Type*} [NormedAddCommGroup E]
/-- Canonical bijection with `F`. -/
@[expose] def equiv {F : Type*} : MaxOpSpace F ≃ F := ⟨ofMax, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive group on `MaxOpSpace`. -/
instance instAddCommGroup {F : Type*} [AddCommGroup F] :
    AddCommGroup (MaxOpSpace F) := equiv.addCommGroup

/-- Module structure on `MaxOpSpace`. -/
instance instModule {F : Type*} [Semiring R] [AddCommGroup F] [Module R F] :
    Module R (MaxOpSpace F) := equiv.addEquiv.module R

/-- Induced normed additive group on `MaxOpSpace E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (MaxOpSpace E) :=
  NormedAddCommGroup.induced (MaxOpSpace E) E equiv.addEquiv.toAddMonoidHom equiv.injective

/-- The underlying norm of `x.ofMax` equals the norm of `x : MaxOpSpace E`. -/
@[simp] lemma norm_ofMax (x : MaxOpSpace E) : ‖x.ofMax‖ = ‖x‖ := rfl

/-- Normed `𝕜`-space structure on `MaxOpSpace E`. -/
noncomputable instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (MaxOpSpace E) where norm_smul_le c x := norm_smul_le c x.ofMax

/-- Canonical `𝕜`-linear isometric equivalence between `E` and `MaxOpSpace E`. -/
@[expose] def toMax [Semiring 𝕜] [Module 𝕜 E] : E ≃ₗᵢ[𝕜] MaxOpSpace E :=
  { toFun := mk, invFun := equiv, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }

/-- Unwrapping `toMax (𝕜 := 𝕜) v` recovers `v`. -/
@[simp] lemma ofMax_toMax [Semiring 𝕜] [Module 𝕜 E] (v : E) :
    (toMax (𝕜 := 𝕜) v).ofMax = v := rfl

/-- Wrapping `x.ofMax` via `toMax` recovers `x`. -/
@[simp] lemma toMax_ofMax [Semiring 𝕜] [Module 𝕜 E] (x : MaxOpSpace E) :
    toMax (𝕜 := 𝕜) x.ofMax = x := rfl

/-- Applying `(toMax (𝕜 := 𝕜)).symm` to `x` returns `x.ofMax`. -/
@[simp] lemma toMax_symm_apply [Semiring 𝕜] [Module 𝕜 E] (x : MaxOpSpace E) :
    (toMax (𝕜 := 𝕜) (E := E)).symm x = x.ofMax := rfl

/-- Completeness of `MaxOpSpace E` inherited from `[CompleteSpace E]`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (MaxOpSpace E) :=
  ((toMax (𝕜 := ℕ) (E := E)).isometry.isUniformInducing.completeSpace_congr
    (toMax (𝕜 := ℕ) (E := E)).surjective).mp inferInstance
end PaperLib.MaxOpSpace

namespace PaperLib.MaxOpSpace
variable {𝕜 E Y : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [OperatorSpace 𝕜 Y]
/-- Maximal operator space structure on `MaxOpSpace E`. -/
noncomputable instance instOperatorSpace : OperatorSpace 𝕜 (MaxOpSpace E) :=
  OperatorSpace.comap (OperatorSpace.maxQuantization 𝕜 E)
    (toMax (𝕜 := 𝕜) (E := E)).symm.toLinearIsometry

/-- The `(m, n)` matrix norm on `MaxOpSpace E` equals the `maxQuantization 𝕜 E` matrix norm. -/
@[simp] lemma matrixNorm_apply (m n : ℕ) (x : Matrix (Fin m) (Fin n) (MaxOpSpace E)) :
    matrixNorm 𝕜 m n x =
      (OperatorSpace.maxQuantization 𝕜 E).matrixNorm m n (x.map ofMax) := rfl

/-- Continuous linear isometric embedding `E →L[𝕜] MaxOpSpace E`. -/
noncomputable abbrev toMaxCLM : E →L[𝕜] MaxOpSpace E :=
  (toMax (𝕜 := 𝕜) (E := E)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous linear isometric projection `MaxOpSpace E →L[𝕜] E`. -/
noncomputable abbrev ofMaxCLM : MaxOpSpace E →L[𝕜] E :=
  (toMax (𝕜 := 𝕜) (E := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Every `v : E →L[𝕜] Y` out of `MaxOpSpace E` has `(m, n)` amplification norm bounded by
`‖v‖`. -/
lemma norm_opAmplify_comp_ofMax_le (m n : ℕ) (v : E →L[𝕜] Y) :
    ‖(v.comp (ofMaxCLM (𝕜 := 𝕜) (E := E))).opAmplify m n‖ ≤ ‖v‖ := by
  set v' : MaxOpSpace E →L[𝕜] Y := v.comp (ofMaxCLM (𝕜 := 𝕜) (E := E))
  rw [v'.norm_opAmplify_le_iff (norm_nonneg v)]; intro x
  by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.mp hv
    have hx0 : x.map v' = 0 := by ext; simp [v', hv0]
    rw [hx0, hv, zero_mul, matrixNorm_zero]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    let c₀ : 𝕜 := (‖v‖ : 𝕜); have hc₀ : c₀ ≠ 0 := RCLike.ofReal_ne_zero.mpr hv
    let v₀ : E →L[𝕜] Y := c₀⁻¹ • v
    have hv₀_le : ∀ w : E, ‖v₀ w‖ ≤ ‖w‖ := fun w ↦ by
      change ‖c₀⁻¹ • v w‖ ≤ ‖w‖
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos]
      exact (inv_mul_le_iff₀ hv_pos).mpr (v.le_opNorm w)
    let Ov :=
      OperatorSpace.supComap (OperatorSpace.minQuantization 𝕜 E) inferInstance v₀ hv₀_le
    have hOv_le := OperatorSpace.le_maxQuantization Ov m n (x.map ofMax)
    have hv_eq : x.map v' = c₀ • (x.map ofMax).map v₀ := by
      ext i j; change v (x i j).ofMax = c₀ • (c₀⁻¹ • v (x i j).ofMax)
      rw [smul_smul, mul_inv_cancel₀ hc₀, one_smul]
    rw [hv_eq, matrixNorm_smul, RCLike.norm_ofReal, abs_of_pos hv_pos,
      matrixNorm_apply]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hOv_le) hv_pos.le

/-- Universal property of `MAX(E)`: every `v : E →L[𝕜] Y` has `ecbNorm = ‖v‖₊` on
`MaxOpSpace E`. -/
@[simp] lemma ecbNorm_comp_ofMax (v : E →L[𝕜] Y) :
    (v.comp (ofMaxCLM (𝕜 := 𝕜) (E := E))).ecbNorm = ‖v‖₊ := by
  set v' : MaxOpSpace E →L[𝕜] Y := v.comp (ofMaxCLM (𝕜 := 𝕜) (E := E))
  have hv' : ‖v'‖₊ = ‖v‖₊ := NNReal.eq <| le_antisymm
    (v'.opNorm_le_bound (norm_nonneg v) fun x ↦ v.le_opNorm x.ofMax)
    (v.opNorm_le_bound (norm_nonneg v') fun w ↦ v'.le_opNorm (toMax (𝕜 := 𝕜) w))
  exact le_antisymm (iSup_le fun n ↦ by exact_mod_cast norm_opAmplify_comp_ofMax_le n n v)
    (hv' ▸ v'.nnnorm_le_ecbNorm)

/-- Every bounded linear map out of `MaxOpSpace E` is automatically completely bounded. -/
theorem isCompletelyBounded_from_max (w : MaxOpSpace E →L[𝕜] Y) :
    w.IsCompletelyBounded 𝕜 := by
  have hw : w = (w.comp (toMaxCLM (𝕜 := 𝕜) (E := E))).comp
      (ofMaxCLM (𝕜 := 𝕜) (E := E)) := by ext; rfl
  rw [hw, ContinuousLinearMap.isCompletelyBounded_iff_ecbNorm_lt_top, ecbNorm_comp_ofMax]
  exact ENNReal.coe_lt_top

/-- Universal isometric equivalence `𝒞ℬ(MAX(E), Y) ≃ₗᵢ[𝕜] ℬ(E, Y)`. -/
@[expose] noncomputable def cbEquiv :
    CompletelyBoundedMap 𝕜 (MaxOpSpace E) Y ≃ₗᵢ[𝕜] (E →L[𝕜] Y) :=
  CompletelyBoundedMap.equivOfConjugation (toMax (𝕜 := 𝕜) (E := E)) (.refl 𝕜 Y)
    fun n v ↦ norm_opAmplify_comp_ofMax_le n n v

/-- Pointwise evaluation of `MaxOpSpace.cbEquiv w` applies `w` to `toMax (𝕜 := 𝕜) v`. -/
@[simp] lemma cbEquiv_apply (w : CompletelyBoundedMap 𝕜 (MaxOpSpace E) Y) (v : E) :
    cbEquiv w v = w (toMax (𝕜 := 𝕜) v) := rfl

/-- Pointwise evaluation of `MaxOpSpace.cbEquiv.symm v` applies `v` to `x.ofMax`. -/
@[simp] lemma cbEquiv_symm_apply (v : E →L[𝕜] Y) (x : MaxOpSpace E) :
    cbEquiv.symm v x = v x.ofMax := rfl
end PaperLib.MaxOpSpace

namespace PaperLib.OperatorSpace
variable (𝕜 : Type*) [RCLike 𝕜]
private lemma matrixNorm_one_eq_one_of_operatorSpace (O : OperatorSpace 𝕜 𝕜) :
    ∀ k : ℕ, 1 ≤ k → O.matrixNorm k k (1 : Matrix (Fin k) (Fin k) 𝕜) = 1 := by
  let _ : OperatorSpace 𝕜 𝕜 := O
  intro k; induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [matrixNorm_one_one_eq (𝕜 := 𝕜)]; simp
    · have hbd : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) =
          Matrix.finBlockDiag (1 : Matrix (Fin k) (Fin k) 𝕜)
            (1 : Matrix (Fin 1) (Fin 1) 𝕜) :=
        Matrix.finBlockDiag_one_one.symm
      have h11 : matrixNorm 𝕜 1 1 (1 : Matrix (Fin 1) (Fin 1) 𝕜) = 1 := by
        rw [matrixNorm_one_one_eq (𝕜 := 𝕜)]; simp
      change matrixNorm 𝕜 (k + 1) (k + 1) 1 = 1
      rw [hbd, ruan_blockDiag, ih hk_pos, h11, max_self]

/-- Uniqueness of compatible operator space structure on the ground field `𝕜`. -/
instance instSubsingletonSelf : Subsingleton (OperatorSpace 𝕜 𝕜) :=
  ⟨fun O₁ O₂ ↦ by
    suffices ∀ O : OperatorSpace 𝕜 𝕜, O = instOperatorSpaceSelf 𝕜 by
      rw [this O₁, this O₂]
    intro O
    refine le_antisymm (fun m n α ↦ ?_) (le_trans (fun m n α ↦ ?_) (minQuantization_le O))
    · change O.matrixNorm m n α ≤ Matrix.l2OpNorm α
      rcases Nat.eq_zero_or_pos m with rfl | _
      · let _ : OperatorSpace 𝕜 𝕜 := O
        rw [Subsingleton.elim α 0, matrixNorm_zero]; exact Matrix.l2OpNorm_nonneg 0
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · let _ : OperatorSpace 𝕜 𝕜 := O
          rw [Subsingleton.elim α 0, matrixNorm_zero]; exact Matrix.l2OpNorm_nonneg 0
        · have hα : Matrix.opBimodule α (1 : Matrix (Fin n) (Fin n) 𝕜)
              (1 : Matrix (Fin n) (Fin n) 𝕜) = α := by simp
          have h1 := O.ruan_bimodule_le α (1 : Matrix (Fin n) (Fin n) 𝕜)
            (1 : Matrix (Fin n) (Fin n) 𝕜)
          rw [hα, matrixNorm_one_eq_one_of_operatorSpace 𝕜 O n hn] at h1
          exact h1.trans <| by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (Matrix.l2OpNorm_one_le (𝕜 := 𝕜) (n := Fin n)) (Matrix.l2OpNorm_nonneg α)
    · change Matrix.l2OpNorm α ≤ (minQuantization 𝕜 𝕜).matrixNorm m n α
      have hid : ‖ContinuousLinearMap.id 𝕜 𝕜‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hmap : α.map (ContinuousLinearMap.id 𝕜 𝕜) = α := by ext; rfl
      simpa only [minQuantization_matrixNorm_def, hmap] using le_sSup_minNormSet α hid⟩

/-- On the ground field `𝕜`, `minQuantization 𝕜 𝕜` coincides with `instOperatorSpaceSelf 𝕜`. -/
@[simp] theorem minQuantization_self : minQuantization 𝕜 𝕜 = instOperatorSpaceSelf 𝕜 :=
  Subsingleton.elim _ _

/-- On the ground field `𝕜`, `maxQuantization 𝕜 𝕜` coincides with `instOperatorSpaceSelf 𝕜`. -/
@[simp] theorem maxQuantization_self : maxQuantization 𝕜 𝕜 = instOperatorSpaceSelf 𝕜 :=
  Subsingleton.elim _ _

/-- On any finite `ℓ∞` product `ι → 𝕜` of copies of `𝕜`, the canonical `ℓ∞` product
operator space structure coincides with `minQuantization 𝕜 (ι → 𝕜)`. -/
theorem pi_self_eq_minQuantization (ι : Type*) [Fintype ι] :
    Pi.instOperatorSpace (𝕜 := 𝕜) (E := fun _ : ι ↦ 𝕜) =
      minQuantization 𝕜 (ι → 𝕜) := by
  refine le_antisymm (fun m n z ↦ ?_) (minQuantization_le _)
  have hnonneg : 0 ≤ (minQuantization 𝕜 (ι → 𝕜)).matrixNorm m n z := by
    let _ : OperatorSpace 𝕜 (ι → 𝕜) := minQuantization 𝕜 (ι → 𝕜)
    exact matrixNorm_nonneg z
  refine (Pi.matrixNorm_le_iff (𝕜 := 𝕜) z hnonneg).mpr fun i ↦ ?_
  let πi : (ι → 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.proj i
  have hπi : ‖πi‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound πi zero_le_one fun f ↦ by
    rw [one_mul]; exact norm_le_pi_norm f i
  have hz : z.map (fun f : ι → 𝕜 ↦ f i) = z.map πi := by ext; rfl
  rw [hz, matrixNorm_self, minQuantization_matrixNorm_def]; exact le_sSup_minNormSet z hπi
end PaperLib.OperatorSpace
/-! ### Column and Row Hilbert Operator Spaces and Operator Homogeneity -/
namespace PaperLib.OperatorSpace
variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Canonical `𝕜`-linear isometry `h ↦ (c ↦ c • h)` embedding `H` into
`𝕜 →L[𝕜] H`. -/
@[expose] noncomputable def hilbertToColCLM : H →ₗᵢ[𝕜] (𝕜 →L[𝕜] H) where
  toFun h := ContinuousLinearMap.smulRight (ContinuousLinearMap.id 𝕜 𝕜) h
  map_add' x y := ContinuousLinearMap.ext fun c ↦ smul_add c x y
  map_smul' a x := ContinuousLinearMap.ext fun c ↦ by simp [smul_smul, mul_comm]
  norm_map' h :=
    (ContinuousLinearMap.norm_smulRight_apply (ContinuousLinearMap.id 𝕜 𝕜) h).trans
      (by rw [ContinuousLinearMap.norm_id, one_mul])

/-- Evaluation of the column embedding `hilbertToColCLM 𝕜 H h` at a scalar `c` is `c • h`. -/
@[simp] lemma hilbertToColCLM_apply (h : H) (c : 𝕜) : hilbertToColCLM 𝕜 H h c = c • h := rfl

/-- Column Hilbert operator space structure `H_c` on `H`, pulled back from `𝕜 →L[𝕜] H`. -/
@[expose, instance_reducible] noncomputable def columnHilbert : OperatorSpace 𝕜 H :=
  comap (ContinuousLinearMap.instOperatorSpace (𝕜 := 𝕜) (H₁ := 𝕜) (H₂ := H))
    (hilbertToColCLM 𝕜 H)

/-- Row Hilbert operator space structure `H_r = (H_c)ᵒᵖ` on a `𝕜`-inner product space `H`. -/
@[expose, instance_reducible] noncomputable def rowHilbert : OperatorSpace 𝕜 H where
  matrixNorm m n x := (columnHilbert 𝕜 H).matrixNorm n m xᵀ
  matrixNorm_one_one v := (columnHilbert 𝕜 H).matrixNorm_one_one v
  matrixNorm_add_le x y := (columnHilbert 𝕜 H).matrixNorm_add_le xᵀ yᵀ
  matrixNorm_smul c x := (columnHilbert 𝕜 H).matrixNorm_smul c xᵀ
  ruan_bimodule_le α x β := by
    rw [Matrix.transpose_opBimodule]
    refine ((columnHilbert 𝕜 H).ruan_bimodule_le βᵀ xᵀ αᵀ).trans ?_
    rw [Matrix.l2OpNorm_transpose, Matrix.l2OpNorm_transpose]; exact le_of_eq (by ring)
  ruan_blockDiag x y := by rw [Matrix.transpose_finBlockDiag, (columnHilbert 𝕜 H).ruan_blockDiag]
end PaperLib.OperatorSpace

namespace PaperLib.OperatorSpace
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Definitional formula for `(columnHilbert 𝕜 H).matrixNorm` as the block operator norm
along `hilbertToColCLM 𝕜 H`. -/
lemma columnHilbert_matrixNorm_def (m n : ℕ) (x : Matrix (Fin m) (Fin n) H) :
    (columnHilbert 𝕜 H).matrixNorm m n x =
      ‖ContinuousLinearMap.blockCLM (x.map (hilbertToColCLM 𝕜 H))‖ := rfl

/-- Definitional transpose formula equating `(rowHilbert 𝕜 H).matrixNorm m n x` with
`(columnHilbert 𝕜 H).matrixNorm n m xᵀ`. -/
lemma rowHilbert_matrixNorm_def (m n : ℕ) (x : Matrix (Fin m) (Fin n) H) :
    (rowHilbert 𝕜 H).matrixNorm m n x = (columnHilbert 𝕜 H).matrixNorm n m xᵀ := rfl

/-- Hilbert–Schmidt column norm identity: `‖x‖_{H_c, m, 1} = √(∑ i, ‖x i 0‖²)`. -/
theorem columnHilbert_matrixNorm_col {m : ℕ} (x : Matrix (Fin m) (Fin 1) H) :
    (columnHilbert 𝕜 H).matrixNorm m 1 x = √(∑ i : Fin m, ‖x i 0‖ ^ 2) := by
  rw [columnHilbert_matrixNorm_def]
  set B := ContinuousLinearMap.blockCLM (x.map (hilbertToColCLM 𝕜 H))
  set S : ℝ := √(∑ i : Fin m, ‖x i 0‖ ^ 2)
  have hB_sq : ∀ ξ : PiLp 2 (fun _ : Fin 1 ↦ 𝕜),
      ‖B ξ‖ ^ 2 = (S * ‖ξ‖) ^ 2 := fun ξ ↦ by
    have hξ : ‖ξ‖ ^ 2 = ‖ξ 0‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2]
    have hS : S ^ 2 = ∑ i : Fin m, ‖x i 0‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, hS, hξ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : B ξ i = ξ 0 • x i 0 := by simp [B]
    change ‖B ξ i‖ ^ 2 = ‖x i 0‖ ^ 2 * ‖ξ 0‖ ^ 2
    rw [hi, norm_smul, mul_pow, mul_comm]
  refine le_antisymm (B.opNorm_le_bound (Real.sqrt_nonneg _) fun ξ ↦
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp (hB_sq ξ)
      |>.le) ?_
  let ξ₀ : PiLp 2 (fun _ : Fin 1 ↦ 𝕜) := WithLp.toLp 2 (fun _ ↦ 1)
  have hξ₀ : ‖ξ₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by simp [PiLp.norm_sq_eq_of_L2, ξ₀])
  have hval : ‖B ξ₀‖ = S := (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (by have h := hB_sq ξ₀; rwa [hξ₀, mul_one] at h)
  simpa [hξ₀, hval] using B.le_opNorm ξ₀

/-- Hilbert–Schmidt row norm identity: `‖x‖_{H_r, 1, n} = √(∑ j, ‖x 0 j‖²)`. -/
theorem rowHilbert_matrixNorm_row {n : ℕ} (x : Matrix (Fin 1) (Fin n) H) :
    (rowHilbert 𝕜 H).matrixNorm 1 n x = √(∑ j : Fin n, ‖x 0 j‖ ^ 2) := by
  rw [rowHilbert_matrixNorm_def, columnHilbert_matrixNorm_col]; rfl
end PaperLib.OperatorSpace

namespace PaperLib
/-- Type wrapper equipping an inner product space `H` with
`PaperLib.OperatorSpace.columnHilbert 𝕜 H`. -/
@[ext] structure ColumnHilbert (E : Type*) where
  /-- Underlying element of `E`. -/
  ofHilbert : E
end PaperLib

namespace PaperLib.ColumnHilbert
variable {R 𝕜 E : Type*} [NormedAddCommGroup E]
/-- Canonical bijection with `F`. -/
@[expose] def equiv {F : Type*} : ColumnHilbert F ≃ F := ⟨ofHilbert, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive group on `ColumnHilbert`. -/
instance instAddCommGroup {F : Type*} [AddCommGroup F] :
    AddCommGroup (ColumnHilbert F) := equiv.addCommGroup

/-- Module structure on `ColumnHilbert`. -/
instance instModule {F : Type*} [Semiring R] [AddCommGroup F] [Module R F] :
    Module R (ColumnHilbert F) := equiv.addEquiv.module R

/-- Induced normed additive group on `ColumnHilbert E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ColumnHilbert E) :=
  NormedAddCommGroup.induced (ColumnHilbert E) E equiv.addEquiv.toAddMonoidHom equiv.injective

/-- The underlying norm of `x.ofHilbert` equals the norm of `x : ColumnHilbert E`. -/
@[simp] lemma norm_ofHilbert (x : ColumnHilbert E) : ‖x.ofHilbert‖ = ‖x‖ := rfl

/-- Normed `𝕜`-space structure on `ColumnHilbert E`. -/
noncomputable instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (ColumnHilbert E) where norm_smul_le c x := norm_smul_le c x.ofHilbert

/-- Canonical `𝕜`-linear isometric equivalence between `E` and `ColumnHilbert E`. -/
@[expose] def toCol [Semiring 𝕜] [Module 𝕜 E] : E ≃ₗᵢ[𝕜] ColumnHilbert E :=
  { toFun := mk, invFun := equiv, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }

/-- Unwrapping `toCol (𝕜 := 𝕜) v` recovers `v`. -/
@[simp] lemma ofHilbert_toCol [Semiring 𝕜] [Module 𝕜 E] (v : E) :
    (toCol (𝕜 := 𝕜) v).ofHilbert = v := rfl

/-- Wrapping `x.ofHilbert` via `toCol` recovers `x`. -/
@[simp] lemma toCol_ofHilbert [Semiring 𝕜] [Module 𝕜 E] (x : ColumnHilbert E) :
    toCol (𝕜 := 𝕜) x.ofHilbert = x := rfl

/-- Applying `(toCol (𝕜 := 𝕜)).symm` to `x` returns `x.ofHilbert`. -/
@[simp] lemma toCol_symm_apply [Semiring 𝕜] [Module 𝕜 E] (x : ColumnHilbert E) :
    (toCol (𝕜 := 𝕜) (E := E)).symm x = x.ofHilbert := rfl

/-- Completeness of `ColumnHilbert E` inherited from `[CompleteSpace E]`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ColumnHilbert E) :=
  ((toCol (𝕜 := ℕ) (E := E)).isometry.isUniformInducing.completeSpace_congr
    (toCol (𝕜 := ℕ) (E := E)).surjective).mp inferInstance
end PaperLib.ColumnHilbert

namespace PaperLib.ColumnHilbert
variable {𝕜 H H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace 𝕜 H₂]
/-- Column Hilbert operator space structure on `ColumnHilbert H`. -/
noncomputable instance instOperatorSpace : OperatorSpace 𝕜 (ColumnHilbert H) :=
  OperatorSpace.comap (OperatorSpace.columnHilbert 𝕜 H)
    (toCol (𝕜 := 𝕜) (E := H)).symm.toLinearIsometry

/-- The `(m, n)` matrix norm on `ColumnHilbert H` equals the `columnHilbert 𝕜 H` matrix norm. -/
@[simp] lemma matrixNorm_apply (m n : ℕ) (x : Matrix (Fin m) (Fin n) (ColumnHilbert H)) :
    matrixNorm 𝕜 m n x =
      (OperatorSpace.columnHilbert 𝕜 H).matrixNorm m n (x.map ofHilbert) := rfl

/-- Hilbert–Schmidt `(m, 1)` column norm formula on `ColumnHilbert H`. -/
theorem matrixNorm_col {m : ℕ} (x : Matrix (Fin m) (Fin 1) (ColumnHilbert H)) :
    matrixNorm 𝕜 m 1 x = √(∑ i : Fin m, ‖(x i 0).ofHilbert‖ ^ 2) := by
  rw [matrixNorm_apply, OperatorSpace.columnHilbert_matrixNorm_col]; rfl

/-- Continuous linear isometric embedding `G →L[𝕜] ColumnHilbert G`. -/
noncomputable abbrev toColCLM (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G] :=
  (toCol (𝕜 := 𝕜) (E := G)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous linear isometric projection `ColumnHilbert G →L[𝕜] G`. -/
noncomputable abbrev ofColCLM (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G] :=
  (toCol (𝕜 := 𝕜) (E := G)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Conjugating `T : H₁ →L[𝕜] H₂` onto `ColumnHilbert` scales `(m, n)` norms by at most
`‖T‖`. -/
lemma norm_opAmplify_map_le (m n : ℕ) (T : H₁ →L[𝕜] H₂) :
    ‖((toColCLM (𝕜 := 𝕜) H₂).comp
      (T.comp (ofColCLM (𝕜 := 𝕜) H₁))).opAmplify m n‖ ≤ ‖T‖ := by
  set T' := (toColCLM (𝕜 := 𝕜) H₂).comp (T.comp (ofColCLM (𝕜 := 𝕜) H₁))
  rw [T'.norm_opAmplify_le_iff (norm_nonneg T)]; intro x
  rw [matrixNorm_apply, matrixNorm_apply, OperatorSpace.columnHilbert_matrixNorm_def,
    OperatorSpace.columnHilbert_matrixNorm_def]
  set B₁ := ContinuousLinearMap.blockCLM
    ((x.map ofHilbert).map (OperatorSpace.hilbertToColCLM 𝕜 H₁))
  set B₂ := ContinuousLinearMap.blockCLM
    (((x.map T').map ofHilbert).map (OperatorSpace.hilbertToColCLM 𝕜 H₂))
  refine B₂.opNorm_le_bound (mul_nonneg (norm_nonneg T) (norm_nonneg B₁)) fun ξ ↦ ?_
  have hB₂ξ : ‖B₂ ξ‖ ≤ ‖T‖ * ‖B₁ ξ‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg _))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : B₂ ξ i = T (B₁ ξ i) := by
      rw [ContinuousLinearMap.blockCLM_apply, ContinuousLinearMap.blockCLM_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (T.map_smul (ξ j) (x i j).ofHilbert).symm
    change ‖B₂ ξ i‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖B₁ ξ i‖ ^ 2; rw [hi, ← mul_pow]
    exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg _)) |>.mpr
      (T.le_opNorm _)
  exact hB₂ξ.trans <| (mul_le_mul_of_nonneg_left (B₁.le_opNorm ξ) (norm_nonneg T)).trans_eq
    (mul_assoc _ _ _).symm

/-- Operator homogeneity of `ColumnHilbert`:
`𝒞ℬ((H₁)_c, (H₂)_c) ≃ₗᵢ[𝕜] ℬ(H₁, H₂)`. -/
@[expose] noncomputable def cbEquiv :
    CompletelyBoundedMap 𝕜 (ColumnHilbert H₁) (ColumnHilbert H₂)
      ≃ₗᵢ[𝕜] (H₁ →L[𝕜] H₂) :=
  CompletelyBoundedMap.equivOfConjugation
    (toCol (𝕜 := 𝕜) (E := H₁)) (toCol (𝕜 := 𝕜) (E := H₂))
    fun n T ↦ norm_opAmplify_map_le n n T

/-- Pointwise evaluation of `ColumnHilbert.cbEquiv w` conjugates `w` by `toCol` and `ofHilbert`. -/
@[simp] lemma cbEquiv_apply
    (w : CompletelyBoundedMap 𝕜 (ColumnHilbert H₁) (ColumnHilbert H₂))
    (v : H₁) : cbEquiv w v = (w (toCol (𝕜 := 𝕜) v)).ofHilbert := rfl

/-- Pointwise evaluation of `ColumnHilbert.cbEquiv.symm T` conjugates `T` onto `ColumnHilbert`. -/
@[simp] lemma cbEquiv_symm_apply (T : H₁ →L[𝕜] H₂) (x : ColumnHilbert H₁) :
    cbEquiv.symm T x = toCol (𝕜 := 𝕜) (T x.ofHilbert) := rfl
end PaperLib.ColumnHilbert

namespace PaperLib
/-- Type wrapper equipping an inner product space `H` with
`PaperLib.OperatorSpace.rowHilbert 𝕜 H`. -/
@[ext] structure RowHilbert (E : Type*) where
  /-- Underlying element of `E`. -/
  ofHilbert : E
end PaperLib

namespace PaperLib.RowHilbert
variable {R 𝕜 E : Type*} [NormedAddCommGroup E]
/-- Canonical bijection with `F`. -/
@[expose] def equiv {F : Type*} : RowHilbert F ≃ F := ⟨ofHilbert, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive group on `RowHilbert`. -/
instance instAddCommGroup {F : Type*} [AddCommGroup F] :
    AddCommGroup (RowHilbert F) := equiv.addCommGroup

/-- Module structure on `RowHilbert`. -/
instance instModule {F : Type*} [Semiring R] [AddCommGroup F] [Module R F] :
    Module R (RowHilbert F) := equiv.addEquiv.module R

/-- Induced normed additive group on `RowHilbert E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RowHilbert E) :=
  NormedAddCommGroup.induced (RowHilbert E) E equiv.addEquiv.toAddMonoidHom equiv.injective

/-- The underlying norm of `x.ofHilbert` equals the norm of `x : RowHilbert E`. -/
@[simp] lemma norm_ofHilbert (x : RowHilbert E) : ‖x.ofHilbert‖ = ‖x‖ := rfl

/-- Normed `𝕜`-space structure on `RowHilbert E`. -/
noncomputable instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (RowHilbert E) where norm_smul_le c x := norm_smul_le c x.ofHilbert

/-- Canonical `𝕜`-linear isometric equivalence between `E` and `RowHilbert E`. -/
@[expose] def toRow [Semiring 𝕜] [Module 𝕜 E] : E ≃ₗᵢ[𝕜] RowHilbert E :=
  { toFun := mk, invFun := equiv, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }

/-- Unwrapping `toRow (𝕜 := 𝕜) v` recovers `v`. -/
@[simp] lemma ofHilbert_toRow [Semiring 𝕜] [Module 𝕜 E] (v : E) :
    (toRow (𝕜 := 𝕜) v).ofHilbert = v := rfl

/-- Wrapping `x.ofHilbert` via `toRow` recovers `x`. -/
@[simp] lemma toRow_ofHilbert [Semiring 𝕜] [Module 𝕜 E] (x : RowHilbert E) :
    toRow (𝕜 := 𝕜) x.ofHilbert = x := rfl

/-- Applying `(toRow (𝕜 := 𝕜)).symm` to `x` returns `x.ofHilbert`. -/
@[simp] lemma toRow_symm_apply [Semiring 𝕜] [Module 𝕜 E] (x : RowHilbert E) :
    (toRow (𝕜 := 𝕜) (E := E)).symm x = x.ofHilbert := rfl

/-- Completeness of `RowHilbert E` inherited from `[CompleteSpace E]`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (RowHilbert E) :=
  ((toRow (𝕜 := ℕ) (E := E)).isometry.isUniformInducing.completeSpace_congr
    (toRow (𝕜 := ℕ) (E := E)).surjective).mp inferInstance
end PaperLib.RowHilbert

namespace PaperLib.RowHilbert
variable {𝕜 H H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace 𝕜 H₂]
/-- Row Hilbert operator space structure on `RowHilbert H`. -/
noncomputable instance instOperatorSpace : OperatorSpace 𝕜 (RowHilbert H) :=
  OperatorSpace.comap (OperatorSpace.rowHilbert 𝕜 H)
    (toRow (𝕜 := 𝕜) (E := H)).symm.toLinearIsometry

/-- The `(m, n)` matrix norm on `RowHilbert H` equals `(columnHilbert 𝕜 H).matrixNorm n m`
of the transposed matrix `(x.map ofHilbert)ᵀ`. -/
@[simp] lemma matrixNorm_apply (m n : ℕ) (x : Matrix (Fin m) (Fin n) (RowHilbert H)) :
    matrixNorm 𝕜 m n x =
      (OperatorSpace.columnHilbert 𝕜 H).matrixNorm n m (x.map ofHilbert)ᵀ := rfl

/-- Linear isometric equivalence
`RowHilbert H ≃ₗᵢ[𝕜] OppositeOpSpace (ColumnHilbert H)`. -/
@[expose] noncomputable def toOppositeColumn :
    RowHilbert H ≃ₗᵢ[𝕜] OppositeOpSpace (ColumnHilbert H) :=
  ((toRow (𝕜 := 𝕜) (E := H)).symm.trans (ColumnHilbert.toCol (𝕜 := 𝕜) (E := H))).trans
    (OppositeOpSpace.toOpposite (𝕜 := 𝕜))

/-- `RowHilbert.toOppositeColumn` is a complete linear isometry at all rectangular matrix
levels. -/
theorem isCompleteLinearIsometry_toOppositeColumn :
    (toOppositeColumn (𝕜 := 𝕜)
      (H := H)).toContinuousLinearEquiv.toContinuousLinearMap.IsCompleteLinearIsometry 𝕜 := by
  intro m n x
  rw [OppositeOpSpace.matrixNorm_apply, ColumnHilbert.matrixNorm_apply, matrixNorm_apply]; rfl

/-- Hilbert–Schmidt `(1, n)` row norm formula on `RowHilbert H`. -/
theorem matrixNorm_row {n : ℕ} (x : Matrix (Fin 1) (Fin n) (RowHilbert H)) :
    matrixNorm 𝕜 1 n x = √(∑ j : Fin n, ‖(x 0 j).ofHilbert‖ ^ 2) :=
  OperatorSpace.rowHilbert_matrixNorm_row (x.map ofHilbert)

/-- Continuous linear isometric embedding `G →L[𝕜] RowHilbert G`. -/
noncomputable abbrev toRowCLM (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G] :
    G →L[𝕜] RowHilbert G :=
  (toRow (𝕜 := 𝕜) (E := G)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous linear isometric projection `RowHilbert G →L[𝕜] G`. -/
noncomputable abbrev ofRowCLM (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G] :=
  (toRow (𝕜 := 𝕜) (E := G)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Conjugating `T : H₁ →L[𝕜] H₂` onto `RowHilbert` scales `(m, n)` norms by at most
`‖T‖`. -/
lemma norm_opAmplify_map_le (m n : ℕ) (T : H₁ →L[𝕜] H₂) :
    ‖((toRowCLM (𝕜 := 𝕜) H₂).comp
      (T.comp (ofRowCLM (𝕜 := 𝕜) H₁))).opAmplify m n‖ ≤ ‖T‖ := by
  set T' := (toRowCLM (𝕜 := 𝕜) H₂).comp (T.comp (ofRowCLM (𝕜 := 𝕜) H₁))
  set Tc := (ColumnHilbert.toColCLM (𝕜 := 𝕜) H₂).comp
    (T.comp (ColumnHilbert.ofColCLM (𝕜 := 𝕜) H₁))
  rw [T'.norm_opAmplify_le_iff (norm_nonneg T)]; intro x
  let xc : Matrix (Fin n) (Fin m) (ColumnHilbert H₁) :=
    (x.map ofHilbert)ᵀ.map (ColumnHilbert.toCol (𝕜 := 𝕜))
  have h1 : matrixNorm 𝕜 m n (x.map T') =
      matrixNorm 𝕜 n m (xc.map Tc) := rfl
  have h2 : matrixNorm 𝕜 m n x = matrixNorm 𝕜 n m xc := rfl
  rw [h1, h2]
  exact (Tc.norm_opAmplify_le_iff (norm_nonneg T)).mp
    (ColumnHilbert.norm_opAmplify_map_le n m T) xc

/-- Operator homogeneity of `RowHilbert`:
`𝒞ℬ((H₁)_r, (H₂)_r) ≃ₗᵢ[𝕜] ℬ(H₁, H₂)`. -/
@[expose] noncomputable def cbEquiv :
    CompletelyBoundedMap 𝕜 (RowHilbert H₁) (RowHilbert H₂)
      ≃ₗᵢ[𝕜] (H₁ →L[𝕜] H₂) :=
  CompletelyBoundedMap.equivOfConjugation
    (toRow (𝕜 := 𝕜) (E := H₁)) (toRow (𝕜 := 𝕜) (E := H₂))
    fun n T ↦ norm_opAmplify_map_le n n T

/-- Pointwise evaluation of `RowHilbert.cbEquiv w` conjugates `w` by `toRow` and `ofHilbert`. -/
@[simp] lemma cbEquiv_apply (w : CompletelyBoundedMap 𝕜 (RowHilbert H₁) (RowHilbert H₂))
    (v : H₁) : cbEquiv w v = (w (toRow (𝕜 := 𝕜) v)).ofHilbert := rfl

/-- Pointwise evaluation of `RowHilbert.cbEquiv.symm T` conjugates `T` onto `RowHilbert`. -/
@[simp] lemma cbEquiv_symm_apply (T : H₁ →L[𝕜] H₂) (x : RowHilbert H₁) :
    cbEquiv.symm T x = toRow (𝕜 := 𝕜) (T x.ofHilbert) := rfl
end PaperLib.RowHilbert
/-! ### Orthonormal Column Separation and Non-Complete Boundedness on `ℓ²(ℕ)` -/
namespace PaperLib.OperatorSpace
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
private lemma norm_sq_sum_smul_of_orthonormal {n : ℕ} {e : Fin n → H} (he : Orthonormal 𝕜 e)
    (c : Fin n → 𝕜) : ‖∑ j : Fin n, c j • e j‖ ^ 2 = ∑ j : Fin n, ‖c j‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), he.inner_sum c c Finset.univ, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- An orthonormal `(n, 1)` column has norm `√n` in `columnHilbert 𝕜 H`. -/
theorem columnHilbert_matrixNorm_orthonormal_col {n : ℕ} {e : Fin n → H}
    (he : Orthonormal 𝕜 e) :
    (columnHilbert 𝕜 H).matrixNorm n 1 (Matrix.of fun i _ ↦ e i) = √(n : ℝ) := by
  rw [columnHilbert_matrixNorm_col]; simp [he.1]

/-- An orthonormal `(n, 1)` column (`n ≥ 1`) has norm `1` in `rowHilbert 𝕜 H`. -/
theorem rowHilbert_matrixNorm_orthonormal_col {n : ℕ} [NeZero n] {e : Fin n → H}
    (he : Orthonormal 𝕜 e) :
    (rowHilbert 𝕜 H).matrixNorm n 1 (Matrix.of fun i _ ↦ e i) = 1 := by
  rw [rowHilbert_matrixNorm_def, columnHilbert_matrixNorm_def]
  set B := ContinuousLinearMap.blockCLM
    ((Matrix.of fun i (_ : Fin 1) ↦ e i)ᵀ.map (hilbertToColCLM 𝕜 H))
  have hB_iso : ∀ ξ : PiLp 2 (fun _ : Fin n ↦ 𝕜), ‖B ξ‖ = ‖ξ‖ := fun ξ ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    have h0 : B ξ 0 = ∑ j : Fin n, ξ j • e j := by
      rw [ContinuousLinearMap.blockCLM_apply]; rfl
    change ‖B ξ 0‖ ^ 2 = ‖ξ‖ ^ 2
    rw [h0, norm_sq_sum_smul_of_orthonormal he, PiLp.norm_sq_eq_of_L2]
  refine le_antisymm (B.opNorm_le_bound zero_le_one fun ξ ↦ by rw [hB_iso, one_mul]) ?_
  let ξ₀ : PiLp 2 (fun _ : Fin n ↦ 𝕜) := PiLp.single 2 0 1
  have hξ₀ : ‖ξ₀‖ = 1 := by simp [ξ₀]
  simpa [hB_iso ξ₀, hξ₀] using B.le_opNorm ξ₀

/-- An orthonormal `(n, 1)` column (`n ≥ 1`) has norm `1` in `minQuantization 𝕜 H`. -/
theorem minQuantization_matrixNorm_orthonormal_col {n : ℕ} [NeZero n] {e : Fin n → H}
    (he : Orthonormal 𝕜 e) :
    (minQuantization 𝕜 H).matrixNorm n 1 (Matrix.of fun i _ ↦ e i) = 1 := by
  refine le_antisymm ((minQuantization_le (rowHilbert 𝕜 H) n 1 _).trans_eq
    (rowHilbert_matrixNorm_orthonormal_col he)) ?_
  let _ : OperatorSpace 𝕜 H := minQuantization 𝕜 H
  simpa [he.1 0] using
    norm_entry_le_matrixNorm (𝕜 := 𝕜) (Matrix.of fun i (_ : Fin 1) ↦ e i) 0 0

private lemma exists_orthonormal_fin_two (h : (2 : Cardinal) ≤ Module.rank 𝕜 H) :
    ∃ e : Fin 2 → H, Orthonormal 𝕜 e := by
  classical
  have h2 : ((2 : ℕ) : Cardinal) ≤ Module.rank 𝕜 H := by norm_cast
  obtain ⟨s, hs_card, hli⟩ := le_rank_iff_exists_linearIndependent_finset.mp h2
  let S : Submodule 𝕜 H := Submodule.span 𝕜 (s : Set H)
  have _ : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 s.finite_toSet
  have hdim : Module.finrank 𝕜 S = 2 := by rw [finrank_span_finset_eq_card hli, hs_card]
  let b := stdOrthonormalBasis 𝕜 S
  exact ⟨fun i ↦ (b (i.cast hdim.symm) : H), orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [Submodule.coe_inner] using
      orthonormal_iff_ite.mp b.orthonormal (i.cast hdim.symm) (j.cast hdim.symm)⟩

private lemma one_ne_sqrt_two : (1 : ℝ) ≠ √(2 : ℝ) := fun h ↦ by
  have hsq : (1 : ℝ) ^ 2 = (√(2 : ℝ)) ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by positivity)] at hsq; norm_num at hsq

/-- When `dim_𝕜 H ≥ 2`, `minQuantization 𝕜 H < columnHilbert 𝕜 H`. -/
theorem minQuantization_lt_columnHilbert (h : (2 : Cardinal) ≤ Module.rank 𝕜 H) :
    minQuantization 𝕜 H < columnHilbert 𝕜 H :=
  lt_of_le_of_ne (minQuantization_le _) fun heq ↦ by
    obtain ⟨e, he⟩ := exists_orthonormal_fin_two h
    have hval := congrArg (fun O : OperatorSpace 𝕜 H ↦
      O.matrixNorm 2 1 (Matrix.of fun i _ ↦ e i)) heq
    rw [minQuantization_matrixNorm_orthonormal_col he,
      columnHilbert_matrixNorm_orthonormal_col he] at hval; exact one_ne_sqrt_two hval

/-- When `dim_𝕜 H ≥ 2`, `columnHilbert 𝕜 H ≠ rowHilbert 𝕜 H`. -/
theorem columnHilbert_ne_rowHilbert (h : (2 : Cardinal) ≤ Module.rank 𝕜 H) :
    columnHilbert 𝕜 H ≠ rowHilbert 𝕜 H := fun heq ↦ by
  obtain ⟨e, he⟩ := exists_orthonormal_fin_two h
  have hval := congrArg (fun O : OperatorSpace 𝕜 H ↦
    O.matrixNorm 2 1 (Matrix.of fun i _ ↦ e i)) heq
  rw [columnHilbert_matrixNorm_orthonormal_col he,
    rowHilbert_matrixNorm_orthonormal_col he] at hval; exact one_ne_sqrt_two hval.symm

/-- When `dim_𝕜 H ≥ 2`, `minQuantization 𝕜 H < rowHilbert 𝕜 H`. -/
theorem minQuantization_lt_rowHilbert (h : (2 : Cardinal) ≤ Module.rank 𝕜 H) :
    minQuantization 𝕜 H < rowHilbert 𝕜 H :=
  lt_of_le_of_ne (minQuantization_le _) fun heq ↦ by
    obtain ⟨e, he⟩ := exists_orthonormal_fin_two h
    let R2 : Matrix (Fin 1) (Fin 2) H := (Matrix.of fun i (_ : Fin 1) ↦ e i)ᵀ
    have hmin : (minQuantization 𝕜 H).matrixNorm 1 2 R2 = 1 := le_antisymm
      ((minQuantization_matrixNorm_le_iff R2).mpr fun φ hφ ↦ by
        have htr : (R2.map φ)ᵀ = (Matrix.of fun i (_ : Fin 1) ↦ e i).map φ := rfl
        rw [← Matrix.l2OpNorm_transpose, htr]
        exact (le_sSup_minNormSet _ hφ).trans_eq (minQuantization_matrixNorm_orthonormal_col he))
      (by let _ : OperatorSpace 𝕜 H := minQuantization 𝕜 H
          simpa [R2, he.1 0] using norm_entry_le_matrixNorm (𝕜 := 𝕜) R2 0 0)
    have hrow : (rowHilbert 𝕜 H).matrixNorm 1 2 R2 = √(2 : ℝ) := by
      rw [rowHilbert_matrixNorm_def]; exact columnHilbert_matrixNorm_orthonormal_col he
    have hval := congrArg (fun O : OperatorSpace 𝕜 H ↦ O.matrixNorm 1 2 R2) heq
    rw [hmin, hrow] at hval; exact one_ne_sqrt_two hval

private lemma two_le_rank_of_two_le_finrank (h : 2 ≤ Module.finrank 𝕜 H) :
    (2 : Cardinal) ≤ Module.rank 𝕜 H := by
  by_contra! hlt; have hle : Module.finrank 𝕜 H < 2 := Module.finrank_lt_of_rank_lt hlt; omega

/-- Finite-dimensional case: `2 ≤ finrank 𝕜 H` gives
`minQuantization 𝕜 H < columnHilbert 𝕜 H`. -/
theorem minQuantization_lt_columnHilbert_of_finrank (h : 2 ≤ Module.finrank 𝕜 H) :
    minQuantization 𝕜 H < columnHilbert 𝕜 H :=
  minQuantization_lt_columnHilbert (two_le_rank_of_two_le_finrank h)

/-- Finite-dimensional corollary: `2 ≤ finrank 𝕜 H` gives
`minQuantization 𝕜 H < rowHilbert 𝕜 H`. -/
theorem minQuantization_lt_rowHilbert_of_finrank (h : 2 ≤ Module.finrank 𝕜 H) :
    minQuantization 𝕜 H < rowHilbert 𝕜 H :=
  minQuantization_lt_rowHilbert (two_le_rank_of_two_le_finrank h)

/-- Finite-dimensional corollary: `2 ≤ finrank 𝕜 H` gives
`columnHilbert 𝕜 H ≠ rowHilbert 𝕜 H`. -/
theorem columnHilbert_ne_rowHilbert_of_finrank (h : 2 ≤ Module.finrank 𝕜 H) :
    columnHilbert 𝕜 H ≠ rowHilbert 𝕜 H :=
  columnHilbert_ne_rowHilbert (two_le_rank_of_two_le_finrank h)
end PaperLib.OperatorSpace

namespace PaperLib.MinOpSpace
variable (𝕜 : Type*) [RCLike 𝕜]
/-- Isometric identity map `MIN(ℓ²(ℕ, 𝕜)) →L[𝕜] ℓ²(ℕ, 𝕜)_c`. -/
@[expose] noncomputable def idMinToCol :
    MinOpSpace (lp (fun _ : ℕ ↦ 𝕜) 2) →L[𝕜]
      ColumnHilbert (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  ((toMin (𝕜 := 𝕜) (E := lp (fun _ : ℕ ↦ 𝕜) 2)).symm.trans
    (ColumnHilbert.toCol (𝕜 := 𝕜)
      (E := lp (fun _ : ℕ ↦ 𝕜) 2))).toContinuousLinearEquiv.toContinuousLinearMap

/-- Unwrapping `idMinToCol 𝕜 x` recovers `x.ofMin`. -/
@[simp] lemma ofHilbert_idMinToCol (x : MinOpSpace (lp (fun _ : ℕ ↦ 𝕜) 2)) :
    (idMinToCol 𝕜 x).ofHilbert = x.ofMin := rfl

/-- The identity `idMinToCol 𝕜` has operator norm `1`. -/
@[simp] theorem norm_idMinToCol : ‖idMinToCol 𝕜‖ = 1 := by
  refine le_antisymm ((idMinToCol 𝕜).opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul]; change ‖x.ofMin‖ ≤ ‖x‖; rw [norm_ofMin]) ?_
  let e₀ : MinOpSpace (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    toMin (𝕜 := 𝕜) (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜))
  have he₀ : ‖e₀‖ = 1 := by
    rw [← norm_ofMin, ofMin_toMin, lp.norm_single (by norm_num), norm_one]
  have hid : ‖idMinToCol 𝕜 e₀‖ = 1 := by change ‖e₀.ofMin‖ = 1; rwa [norm_ofMin]
  simpa [he₀, hid] using (idMinToCol 𝕜).le_opNorm e₀

/-- For every `n ≥ 1`, the `(n, 1)` matrix amplification of `idMinToCol 𝕜` has norm
`≥ √n`. -/
theorem sqrt_le_norm_opAmplify_idMinToCol {n : ℕ} (hn : 1 ≤ n) :
    √(n : ℝ) ≤ ‖(idMinToCol 𝕜).opAmplify n 1‖ := by
  have _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let b : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    ⟨LinearIsometryEquiv.refl 𝕜 _⟩
  let e : Fin n → lp (fun _ : ℕ ↦ 𝕜) 2 := fun i ↦ b i.val
  have he : Orthonormal 𝕜 e := b.orthonormal.comp Fin.val Fin.val_injective
  let C : Matrix (Fin n) (Fin 1) (MinOpSpace (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    Matrix.of fun i _ ↦ toMin (𝕜 := 𝕜) (e i)
  have hmin : matrixNorm 𝕜 n 1 C = 1 := by
    rw [matrixNorm_apply]; exact OperatorSpace.minQuantization_matrixNorm_orthonormal_col he
  have hcol : matrixNorm 𝕜 n 1 (C.map (idMinToCol 𝕜)) = √(n : ℝ) := by
    rw [ColumnHilbert.matrixNorm_apply]
    exact OperatorSpace.columnHilbert_matrixNorm_orthonormal_col he
  have hle := (idMinToCol 𝕜).matrixNorm_map_le_opAmplify n 1 C
  rwa [hmin, hcol, mul_one] at hle

/-- On `ℓ²(ℕ, 𝕜)`, `idMinToCol 𝕜 : MIN(ℓ²) →L[𝕜] ℓ²_c` fails to be completely
bounded. -/
theorem not_isCompletelyBounded_idMinToCol : ¬ (idMinToCol 𝕜).IsCompletelyBounded 𝕜 := by
  intro hcb
  let u : CompletelyBoundedMap 𝕜 (MinOpSpace (lp (fun _ : ℕ ↦ 𝕜) 2))
      (ColumnHilbert (lp (fun _ : ℕ ↦ 𝕜) 2)) := ⟨idMinToCol 𝕜, hcb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (‖u‖ ^ 2)
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; rw [Nat.cast_zero] at hn; linarith [sq_nonneg ‖u‖]
  have h1 := (sqrt_le_norm_opAmplify_idMinToCol 𝕜 hn1).trans (u.norm_opAmplify_le_norm n 1)
  have h2 := sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg u) |>.mpr h1
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h2; linarith
end PaperLib.MinOpSpace

