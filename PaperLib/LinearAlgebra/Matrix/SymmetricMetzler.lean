module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.Connected
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Irreducible Symmetric Metzler Matrices and Discrete Sturm–Liouville Theory

Spectral, variational, sign-characterization, and linear-ODE stability theory for real
irreducible symmetric Metzler matrices:
1. **Off-diagonal connectedness & positive-margin shifting**: `PaperLib.Matrix.OffDiagConnected`,
   `PaperLib.Matrix.IsOffDiagIrreducible` (`Subsingleton` / `1 × 1` safe), and
   `PaperLib.Matrix.shiftNonnegMargin` (`≥ 1 > 0`), showing `L + s • 1`
   (`s ≥ shiftNonnegMargin L`) is entrywise nonnegative, irreducible, and primitive.
2. **Principal eigenpair**: `PaperLib.Matrix.principalEigVal`, `PaperLib.Matrix.principalEigVec`,
   shift invariance, equality with `Finset.univ.sup'` and `eigenvalues₀ 0`, strict simplicity
   `eigenvalues₀ k < principalEigVal L` (`0 < k.val`), and positivity/unit-norm/eigenvector laws.
3. **Discrete Sturm–Liouville & Rayleigh theory**: strict positivity and uniqueness of nonzero
   nonnegative eigenvectors, eigenspace simplicity, and the Rayleigh bound and equality iff.
4. **ODE / matrix exponential stability**: norm decay bound for `NormedSpace.exp (t • L) *ᵥ w₀`,
   `principalEigVal L < 0 ↔ (-L).PosDef`, exponential decay, instability, and zero-mode laws.
5. **Witnesses**: `Fin 2` stable, unstable, zero-mode, and disconnected sharpness witnesses, plus
   a `Unique (Fin 1)` witness.

## Main declarations

All declarations live under `namespace PaperLib.Matrix`:
- Shifting & irreducibility: `OffDiagConnected`, `offDiagConnected_def`, `offDiagConnected_iff`,
  `OffDiagConnected.of_subsingleton`, `OffDiagConnected.transpose`,
  `offDiagConnected_transpose_iff`, `offDiagConnected_add_diagonal_iff`,
  `offDiagConnected_add_smul_one_iff`, `offDiagConnected_iff_forall_cut`,
  `IsOffDiagIrreducible`, `isOffDiagIrreducible_def`, `isOffDiagIrreducible_iff`,
  `IsOffDiagIrreducible.isMetzler`, `IsOffDiagIrreducible.offDiagConnected`,
  `IsOffDiagIrreducible.of_subsingleton`, `IsOffDiagIrreducible.transpose`,
  `isOffDiagIrreducible_transpose_iff`, `isOffDiagIrreducible_add_diagonal_iff`,
  `isOffDiagIrreducible_add_smul_one_iff`, `IsIrreducible.isOffDiagIrreducible`,
  `IsOffDiagIrreducible.isIrreducible`, `IsIrreducible.isPrimitive_of_diag_pos`,
  `shiftNonnegMargin`, `shiftNonnegMargin_def`,
  `one_le_shiftNonnegMargin`, `shiftNonnegMargin_pos`, `one_le_add_smul_one_diag`,
  `diag_pos_of_shiftNonnegMargin_le`, `IsMetzler.isEntrywiseNonneg_add_smul_one`,
  `IsOffDiagIrreducible.isIrreducible_add_smul_one`,
  `IsOffDiagIrreducible.isPrimitive_add_smul_one`.
- Principal eigenpair & Sturm–Liouville / Rayleigh: `principalEigVal`, `principalEigVal_def`,
  `principalEigVec`, `principalEigVec_def`, `IsEntrywiseNonneg.perronRoot_add_smul_one`,
  `IsMetzler.perronRoot_add_smul_one_sub`, `IsOffDiagIrreducible.perronVec_add_smul_one`,
  `IsSymm.eigenvalues₀_add_smul_one`, `IsSymm.eigenvalues_add_smul_one`,
  `IsSymm.eigenvalues_le_principalEigVal`, `IsSymm.exists_eigenvalues_eq_principalEigVal`,
  `IsSymm.principalEigVal_eq_sup'_eigenvalues`, `IsSymm.eigenvalues₀_zero_eq_principalEigVal`,
  `IsSymm.eigenvalues₀_lt_principalEigVal`, `principalEigVec_pos`, `principalEigVec_nonneg`,
  `principalEigVec_ne_zero`, `principalEigVec_dotProduct_self`, `mulVec_principalEigVec`,
  `vecMul_principalEigVec`, `IsOffDiagIrreducible.pos_of_nonneg_mulVec_eq_smul`,
  `IsOffDiagIrreducible.eigenvalue_eq_principalEigVal_of_nonneg`,
  `IsOffDiagIrreducible.eq_principalEigVec_of_nonneg_unit`,
  `IsOffDiagIrreducible.eq_smul_principalEigVec_of_mulVec_eq`,
  `IsSymm.dotProduct_mulVec_le_principalEigVal`, `IsSymm.dotProduct_mulVec_eq_principalEigVal_iff`.
- ODE stability & witnesses: `hasDerivAt_exp_smul_mulVec`, `exp_smul_mulVec_eq_of_mulVec_eq`,
  `norm_exp_smul_mulVec_le_of_isSymm`, `principalEigVal_lt_zero_iff_posDef_neg`,
  `tendsto_exp_smul_mulVec_zero_of_principalEigVal_neg`,
  `tendsto_norm_exp_smul_principalEigVec_atTop`, `exp_smul_mulVec_principalEigVec_of_eq_zero`,
  `stableMetzlerWitness_spec`, `unstableMetzlerWitness_spec`, `zeroModeMetzlerWitness_spec`,
  `uniqueMetzlerWitness_spec`, `disconnectedMetzlerWitness_sharpness`.

## References

* Muhammad Luthfi Shahab, Fidya Almira Suheri, Rudy Kusdiantara, Hadi Susanto, *Physics-informed
  neural networks for high-dimensional solutions and snaking bifurcations in nonlinear
  lattices*, arXiv:2507.09782 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix NNReal ENNReal Topology

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Off-diagonal connectedness, irreducibility, and positive-margin shifting -/

section OffDiagIrreducible

section Basic
variable {ι R : Type*} [LT R] [Zero R]

/-- A square matrix `L : Matrix ι ι R` is **off-diagonally connected** if its graph of strictly
positive off-diagonal entries `a ≠ b ∧ 0 < L a b` is strongly connected under `ReflTransGen`.
On any `Subsingleton` index type (`1 × 1`), this holds automatically via reflexivity. -/
@[expose]
def OffDiagConnected (L : Matrix ι ι R) : Prop :=
  ∀ i j : ι, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < L a b) i j

theorem offDiagConnected_def (L : Matrix ι ι R) :
    OffDiagConnected L ↔
      ∀ i j : ι, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < L a b) i j := Iff.rfl

@[grind =] theorem offDiagConnected_iff {L : Matrix ι ι R} :
    OffDiagConnected L ↔
      ∀ i j : ι, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < L a b) i j := Iff.rfl

/-- Every square matrix on a `Subsingleton` index type is off-diagonally connected. -/
theorem OffDiagConnected.of_subsingleton [Subsingleton ι] (L : Matrix ι ι R) :
    OffDiagConnected L := fun i j ↦ by rw [Subsingleton.elim i j]

/-- Transposition preserves off-diagonal connectedness. -/
theorem OffDiagConnected.transpose {L : Matrix ι ι R} (hL : OffDiagConnected L) :
    OffDiagConnected Lᵀ := fun i j ↦ by
  have hji := hL j i
  induction hji with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.head
        ⟨hbc.1.symm, by simpa [Matrix.transpose_apply] using hbc.2⟩ ih

@[grind =] theorem offDiagConnected_transpose_iff {L : Matrix ι ι R} :
    OffDiagConnected Lᵀ ↔ OffDiagConnected L :=
  ⟨fun h ↦ by simpa using h.transpose, OffDiagConnected.transpose⟩
end Basic

section DiagonalShift
variable {ι R : Type*} [LT R]
/-- Adding an arbitrary diagonal matrix leaves `PaperLib.Matrix.OffDiagConnected` unchanged. -/
theorem offDiagConnected_add_diagonal_iff [DecidableEq ι] [AddZeroClass R]
    (L : Matrix ι ι R) (d : ι → R) :
    OffDiagConnected (L + Matrix.diagonal d) ↔ OffDiagConnected L := by
  have heq : (fun a b : ι ↦ a ≠ b ∧ 0 < (L + Matrix.diagonal d) a b) =
      fun a b : ι ↦ a ≠ b ∧ 0 < L a b := by
    ext a b; exact and_congr_right fun hab ↦ by simp [hab]
  simp only [offDiagConnected_def, heq]

/-- Adding a scalar multiple of the identity leaves `PaperLib.Matrix.OffDiagConnected` unchanged. -/
theorem offDiagConnected_add_smul_one_iff [DecidableEq ι] [Semiring R]
    (L : Matrix ι ι R) (c : R) :
    OffDiagConnected (L + c • (1 : Matrix ι ι R)) ↔ OffDiagConnected L := by
  have heq : (fun a b : ι ↦ a ≠ b ∧ 0 < (L + c • (1 : Matrix ι ι R)) a b) =
      fun a b : ι ↦ a ≠ b ∧ 0 < L a b := by
    ext a b; exact and_congr_right fun hab ↦ by simp [hab]
  simp only [offDiagConnected_def, heq]
end DiagonalShift

/-- For a Metzler matrix over a partially ordered scalar type, `OffDiagConnected L` holds iff no
proper nonempty subset cuts off all outgoing positive entries. -/
theorem offDiagConnected_iff_forall_cut {ι R : Type*} [PartialOrder R] [Zero R]
    {L : Matrix ι ι R} (hM : L.IsMetzler) :
    OffDiagConnected L ↔
      ∀ s : Set ι, s.Nonempty → s ≠ Set.univ → ¬ ∀ i ∈ s, ∀ j ∉ s, L i j = 0 :=
  forall_reflTransGen_ne_and_pos_iff L hM

section IrreducibleDefs
variable {ι R : Type*} [Preorder R] [Zero R]
/-- A square matrix `L : Matrix ι ι R` is **off-diagonally irreducible** if `L.IsMetzler` and
`OffDiagConnected L`. This handles `Unique ι` (`1 × 1` matrices) cleanly without vacuity. -/
@[expose]
def IsOffDiagIrreducible (L : Matrix ι ι R) : Prop := L.IsMetzler ∧ OffDiagConnected L

theorem isOffDiagIrreducible_def (L : Matrix ι ι R) :
    IsOffDiagIrreducible L ↔ L.IsMetzler ∧ OffDiagConnected L := Iff.rfl

@[simp, grind =] theorem isOffDiagIrreducible_iff {L : Matrix ι ι R} :
    IsOffDiagIrreducible L ↔ L.IsMetzler ∧ OffDiagConnected L := Iff.rfl

/-- Extract `L.IsMetzler` from `IsOffDiagIrreducible L`. -/
theorem IsOffDiagIrreducible.isMetzler {L : Matrix ι ι R} (hL : IsOffDiagIrreducible L) :
    L.IsMetzler := hL.1

/-- Extract `OffDiagConnected L` from `IsOffDiagIrreducible L`. -/
theorem IsOffDiagIrreducible.offDiagConnected {L : Matrix ι ι R} (hL : IsOffDiagIrreducible L) :
    OffDiagConnected L := hL.2

/-- Every square matrix on a `Subsingleton` index type is off-diagonally irreducible. -/
theorem IsOffDiagIrreducible.of_subsingleton [Subsingleton ι] (L : Matrix ι ι R) :
    IsOffDiagIrreducible L :=
  ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, OffDiagConnected.of_subsingleton L⟩

/-- Transposition preserves off-diagonal irreducibility. -/
theorem IsOffDiagIrreducible.transpose {L : Matrix ι ι R} (hL : IsOffDiagIrreducible L) :
    IsOffDiagIrreducible Lᵀ := ⟨hL.1.transpose, hL.2.transpose⟩

@[grind =] theorem isOffDiagIrreducible_transpose_iff {L : Matrix ι ι R} :
    IsOffDiagIrreducible Lᵀ ↔ IsOffDiagIrreducible L :=
  ⟨fun h ↦ by simpa using h.transpose, IsOffDiagIrreducible.transpose⟩
end IrreducibleDefs

section IrreducibleBridge
variable {ι R : Type*}
/-- Adding an arbitrary diagonal matrix preserves off-diagonal irreducibility. -/
theorem isOffDiagIrreducible_add_diagonal_iff [DecidableEq ι] [AddZeroClass R] [Preorder R]
    (L : Matrix ι ι R) (d : ι → R) :
    IsOffDiagIrreducible (L + Matrix.diagonal d) ↔ IsOffDiagIrreducible L := by
  rw [isOffDiagIrreducible_def, isOffDiagIrreducible_def, isMetzler_add_diagonal_iff,
    offDiagConnected_add_diagonal_iff]

/-- Adding a scalar multiple of the identity leaves `PaperLib.Matrix.IsOffDiagIrreducible`
unchanged. -/
theorem isOffDiagIrreducible_add_smul_one_iff [DecidableEq ι] [Semiring R] [Preorder R]
    (L : Matrix ι ι R) (c : R) :
    IsOffDiagIrreducible (L + c • (1 : Matrix ι ι R)) ↔ IsOffDiagIrreducible L := by
  rw [isOffDiagIrreducible_def, isOffDiagIrreducible_def, isMetzler_add_smul_one_iff,
    offDiagConnected_add_smul_one_iff]

private lemma exists_pos_path_of_reflTransGen [Ring R] [LinearOrder R] {A : Matrix ι ι R}
    {i j : ι} (h : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < A a b) i j) (hij : i ≠ j) :
    ∃ p : @Quiver.Path ι A.toQuiver i j, 0 < @Quiver.Path.length ι A.toQuiver i j p := by
  let _ : Quiver ι := A.toQuiver
  induction h with
  | refl => exact absurd rfl hij
  | @tail b c _ hbc ih =>
      by_cases hib : i = b
      · subst hib; exact ⟨@Quiver.Hom.toPath ι A.toQuiver i c (PLift.up hbc.2), by
          rw [Quiver.Path.length_toPath]; exact Nat.zero_lt_one⟩
      · obtain ⟨p, _⟩ := ih hib
        exact ⟨@Quiver.Path.cons ι A.toQuiver i b c p (PLift.up hbc.2), by
          rw [Quiver.Path.length_cons]; exact Nat.succ_pos _⟩

/-- Every `Matrix.IsIrreducible` matrix is off-diagonally irreducible. -/
theorem IsIrreducible.isOffDiagIrreducible [Ring R] [LinearOrder R] {A : Matrix ι ι R}
    (hA : A.IsIrreducible) : IsOffDiagIrreducible A := by
  refine ⟨fun i j _ ↦ hA.nonneg i j, fun i j ↦ ?_⟩
  let _ : Quiver ι := A.toQuiver
  obtain ⟨p, hp⟩ := hA.connected i j; clear hp
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons b c _ e ih =>
      by_cases hbc : b = c
      · subst hbc; exact ih
      · exact Relation.ReflTransGen.tail ih ⟨hbc, e.down⟩

/-- An entrywise nonnegative, off-diagonally irreducible matrix with strictly positive diagonal
entries is `Matrix.IsIrreducible`. -/
theorem IsOffDiagIrreducible.isIrreducible [Ring R] [LinearOrder R] {A : Matrix ι ι R}
    (hA : IsOffDiagIrreducible A) (hnn : A.IsEntrywiseNonneg) (hdiag : ∀ i, 0 < A i i) :
    A.IsIrreducible := by
  let _ : Quiver ι := A.toQuiver
  refine ⟨fun i j ↦ hnn.apply i j, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact ⟨@Quiver.Hom.toPath ι A.toQuiver i i (PLift.up (hdiag i)), by
      rw [Quiver.Path.length_toPath]; exact Nat.zero_lt_one⟩
  · exact exists_pos_path_of_reflTransGen (hA.offDiagConnected i j) hij

/-- An irreducible nonnegative matrix with strictly positive diagonal entries is primitive. -/
theorem IsIrreducible.isPrimitive_of_diag_pos [Fintype ι] [DecidableEq ι] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R}
    (hA : A.IsIrreducible) (hdiag : ∀ i, 0 < A i i) : A.IsPrimitive := by
  classical
  choose k _ hk using (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA
  let N : ℕ := (Finset.univ.sup fun p : ι × ι ↦ k p.1 p.2) + 1
  have hdiag_pow (j : ι) : ∀ m : ℕ, 0 < (A ^ m) j j := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (pow_apply_nonneg hA.nonneg m j l)
          (hA.nonneg l j)) ⟨j, Finset.mem_univ j, mul_pos ih (hdiag j)⟩
  refine ⟨hA.nonneg, N, Nat.succ_pos _, fun i j ↦ ?_⟩
  have hkN : k i j ≤ N :=
    (Finset.le_sup (f := fun p : ι × ι ↦ k p.1 p.2) (Finset.mem_univ (i, j))).trans (Nat.le_succ _)
  rw [show N = k i j + (N - k i j) by omega, pow_add, Matrix.mul_apply]
  exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (pow_apply_nonneg hA.nonneg (k i j) i l)
    (pow_apply_nonneg hA.nonneg (N - k i j) l j))
    ⟨j, Finset.mem_univ j, mul_pos (hk i j) (hdiag_pow j (N - k i j))⟩
end IrreducibleBridge

section ShiftMargin
variable {ι : Type*} [Fintype ι]
/-- Positive diagonal shift margin `1 + ∑ i, max (-L i i) 0`, always `≥ 1 > 0`. -/
@[expose]
noncomputable def shiftNonnegMargin (L : Matrix ι ι ℝ) : ℝ := 1 + ∑ i : ι, max (-L i i) 0

theorem shiftNonnegMargin_def (L : Matrix ι ι ℝ) :
    shiftNonnegMargin L = 1 + ∑ i : ι, max (-L i i) 0 := rfl

/-- `PaperLib.Matrix.shiftNonnegMargin L` is always at least `1`. -/
theorem one_le_shiftNonnegMargin (L : Matrix ι ι ℝ) : 1 ≤ shiftNonnegMargin L := by
  rw [shiftNonnegMargin_def]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ le_max_right (-L i i) 0]

/-- `PaperLib.Matrix.shiftNonnegMargin L` is always strictly positive. -/
theorem shiftNonnegMargin_pos (L : Matrix ι ι ℝ) : 0 < shiftNonnegMargin L :=
  lt_of_lt_of_le zero_lt_one (one_le_shiftNonnegMargin L)

/-- Shifting `L` by `s ≥ shiftNonnegMargin L` makes every diagonal entry at least `1`. -/
theorem one_le_add_smul_one_diag [DecidableEq ι] {L : Matrix ι ι ℝ} {s : ℝ}
    (hs : shiftNonnegMargin L ≤ s) (i : ι) : 1 ≤ (L + s • (1 : Matrix ι ι ℝ)) i i := by
  have hterm : -L i i ≤ ∑ k : ι, max (-L k k) 0 := (le_max_left (-L i i) 0).trans <|
    Finset.single_le_sum (fun k _ ↦ le_max_right (-L k k) 0) (Finset.mem_univ i)
  rw [shiftNonnegMargin_def] at hs
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  linarith

/-- Shifting `L` by `s ≥ shiftNonnegMargin L` makes every diagonal entry strictly positive. -/
theorem diag_pos_of_shiftNonnegMargin_le [DecidableEq ι] {L : Matrix ι ι ℝ} {s : ℝ}
    (hs : shiftNonnegMargin L ≤ s) (i : ι) : 0 < (L + s • (1 : Matrix ι ι ℝ)) i i :=
  lt_of_lt_of_le zero_lt_one (one_le_add_smul_one_diag hs i)

/-- Shifting a Metzler matrix `L` by `s ≥ shiftNonnegMargin L` yields an entrywise nonnegative
matrix. -/
theorem IsMetzler.isEntrywiseNonneg_add_smul_one [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.IsMetzler) {s : ℝ} (hs : shiftNonnegMargin L ≤ s) :
    (L + s • (1 : Matrix ι ι ℝ)).IsEntrywiseNonneg := fun i j ↦ by
  by_cases hij : i = j
  · subst hij; exact (diag_pos_of_shiftNonnegMargin_le hs i).le
  · simpa [hij] using hL i j hij

/-- Shifting an off-diagonally irreducible Metzler matrix `L` by `s ≥ shiftNonnegMargin L` yields
an irreducible nonnegative matrix (`Matrix.IsIrreducible`). -/
theorem IsOffDiagIrreducible.isIrreducible_add_smul_one [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsOffDiagIrreducible L) {s : ℝ} (hs : shiftNonnegMargin L ≤ s) :
    (L + s • (1 : Matrix ι ι ℝ)).IsIrreducible :=
  IsOffDiagIrreducible.isIrreducible ((isOffDiagIrreducible_add_smul_one_iff L s).mpr hL)
    (IsMetzler.isEntrywiseNonneg_add_smul_one hL.isMetzler hs) (diag_pos_of_shiftNonnegMargin_le hs)

/-- Shifting an off-diagonally irreducible Metzler matrix `L` by `s ≥ shiftNonnegMargin L` yields
a primitive matrix (`Matrix.IsPrimitive`). -/
theorem IsOffDiagIrreducible.isPrimitive_add_smul_one [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsOffDiagIrreducible L) {s : ℝ} (hs : shiftNonnegMargin L ≤ s) :
    (L + s • (1 : Matrix ι ι ℝ)).IsPrimitive :=
  IsIrreducible.isPrimitive_of_diag_pos (hL.isIrreducible_add_smul_one hs)
    (diag_pos_of_shiftNonnegMargin_le hs)
end ShiftMargin
end OffDiagIrreducible

/-! ### 2. Principal eigenvalue and unit positive principal eigenvector -/

section PrincipalEigen
variable {ι : Type*} [Fintype ι]

/-- The **principal eigenvalue** of a real square matrix `L`, defined by shifting `L` via
`PaperLib.Matrix.shiftNonnegMargin L` and subtracting the shift from `perronRoot`. -/
@[expose]
noncomputable def principalEigVal (L : Matrix ι ι ℝ) : ℝ :=
  let _ := Classical.decEq ι
  perronRoot (L + shiftNonnegMargin L • 1) - shiftNonnegMargin L

theorem principalEigVal_def [DecidableEq ι] (L : Matrix ι ι ℝ) :
    principalEigVal L = perronRoot (L + shiftNonnegMargin L • 1) - shiftNonnegMargin L := by
  unfold principalEigVal; congr!

/-- The canonical L2-unit strictly positive **principal eigenvector** of an off-diagonally
irreducible Metzler matrix `L`. -/
@[expose]
noncomputable def principalEigVec (L : Matrix ι ι ℝ) : ι → ℝ :=
  let _ := Classical.decEq ι
  perronVec (L + shiftNonnegMargin L • 1)

theorem principalEigVec_def [DecidableEq ι] (L : Matrix ι ι ℝ) :
    principalEigVec L = perronVec (L + shiftNonnegMargin L • 1) := by
  unfold principalEigVec; congr!

private lemma map_ofReal_mulVec_eq_smul {A : Matrix ι ι ℝ} {v : ι → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (heig : A *ᵥ v = μ • v) :
    let z : ι → ℂ := fun i ↦ (v i : ℂ)
    z ≠ 0 ∧ A.map Complex.ofReal *ᵥ z = (μ : ℂ) • z := by
  refine ⟨fun h ↦ hv0 <| funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i),
    funext fun i ↦ ?_⟩
  have hi := congrFun heig i
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  exact_mod_cast hi

private lemma le_perronRoot_of_mulVec_eq_smul {A : Matrix ι ι ℝ} {v : ι → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (heig : A *ᵥ v = μ • v) : μ ≤ perronRoot A := by
  classical
  obtain ⟨hz, hAz⟩ := map_ofReal_mulVec_eq_smul hv0 heig
  have hmem : (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hz, hAz⟩
  have hle : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ℝ≥0∞)) (μ : ℂ) hmem
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ENNReal.coe_nnreal_eq, coe_nnNorm,
    Complex.norm_real, Real.norm_eq_abs] at hle
  exact (le_abs_self μ).trans ((ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp hle)

/-- Shifting an entrywise nonnegative matrix `A` on a nonempty finite type by `d • 1` (`d ≥ 0`)
increases `perronRoot A` by `d`. -/
theorem IsEntrywiseNonneg.perronRoot_add_smul_one [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) {d : ℝ} (hd : 0 ≤ d) :
    perronRoot (A + d • 1) = perronRoot A + d := by
  obtain ⟨r, hr, hspec, v, _, hv0, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA.apply
  have hr_eq : perronRoot A = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  have hAd : (A + d • 1).IsEntrywiseNonneg := hA.add (isEntrywiseNonneg_one.smul hd)
  obtain ⟨R, hR, hspecR, w, _, hw0, hAw⟩ := exists_mulVec_eq_smul_of_nonneg hAd.apply
  have hR_eq : perronRoot (A + d • 1) = R := by
    rw [perronRoot_def, hspecR, ENNReal.toReal_ofReal hR]
  have hAv_shift : (A + d • 1) *ᵥ v = (r + d) • v := by
    rw [add_mulVec, hAv, smul_mulVec, one_mulVec, add_smul]
  have hAw_unshift : A *ᵥ w = (R - d) • w := by
    have h1 := hAw; rw [add_mulVec, smul_mulVec, one_mulVec] at h1
    rw [sub_smul, eq_sub_iff_add_eq.mpr h1]
  have h1 : r + d ≤ R := hR_eq ▸ le_perronRoot_of_mulVec_eq_smul hv0 hAv_shift
  have h2 : R - d ≤ r := hr_eq ▸ le_perronRoot_of_mulVec_eq_smul hw0 hAw_unshift
  rw [hr_eq, hR_eq]; linarith

/-- Shift invariance of `PaperLib.Matrix.principalEigVal`: for any Metzler matrix `L` on a
nonempty finite type and `s ≥ shiftNonnegMargin L`,
`perronRoot (L + s • 1) - s = principalEigVal L`. -/
theorem IsMetzler.perronRoot_add_smul_one_sub [Nonempty ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.IsMetzler) {s : ℝ} (hs : shiftNonnegMargin L ≤ s) :
    perronRoot (L + s • 1) - s = principalEigVal L := by
  have hsplit : L + s • (1 : Matrix ι ι ℝ) =
      (L + shiftNonnegMargin L • 1) + (s - shiftNonnegMargin L) • 1 := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  rw [principalEigVal_def, hsplit,
    IsEntrywiseNonneg.perronRoot_add_smul_one
      (IsMetzler.isEntrywiseNonneg_add_smul_one hL le_rfl) (sub_nonneg.mpr hs)]
  ring

/-- Shift invariance of `PaperLib.Matrix.principalEigVec`: for any off-diagonally irreducible
Metzler matrix `L` and `s ≥ shiftNonnegMargin L`, `perronVec (L + s • 1) = principalEigVec L`. -/
theorem IsOffDiagIrreducible.perronVec_add_smul_one [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsOffDiagIrreducible L) {s : ℝ} (hs : shiftNonnegMargin L ≤ s) :
    perronVec (L + s • 1) = principalEigVec L := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact funext isEmptyElim
  rw [principalEigVec_def]
  have hsplit : L + s • (1 : Matrix ι ι ℝ) =
      (L + shiftNonnegMargin L • 1) + (s - shiftNonnegMargin L) • 1 := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hIrr0 := hL.isIrreducible_add_smul_one le_rfl
  have heig : (L + s • 1) *ᵥ perronVec (L + shiftNonnegMargin L • 1) =
      (perronRoot (L + shiftNonnegMargin L • 1) + (s - shiftNonnegMargin L)) •
        perronVec (L + shiftNonnegMargin L • 1) := by
    rw [hsplit, add_mulVec, mulVec_perronVec hIrr0, smul_mulVec, one_mulVec, add_smul]
  exact (eq_perronVec_of_mulVec_eq_of_nonneg_norm (hL.isIrreducible_add_smul_one hs)
    (perronVec_nonneg _) (perronVec_dotProduct_self hIrr0) heig).symm

/-- Shifting a real symmetric matrix `L` by `s • 1` translates its ordered eigenvalues
`eigenvalues₀` by `+ s`. -/
theorem IsSymm.eigenvalues₀_add_smul_one [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (s : ℝ) (k : Fin (Fintype.card ι)) :
    (isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))).eigenvalues₀ k =
      (isHermitian_iff_isSymm.mpr hL).eigenvalues₀ k + s := by
  let hH := isHermitian_iff_isSymm.mpr hL
  let hHs := isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))
  let U := hH.eigenvectorUnitary
  have hspec : L + s • (1 : Matrix ι ι ℝ) =
      (U : Matrix ι ι ℝ) * diagonal (fun i ↦ hH.eigenvalues i + s) *
        star (U : Matrix ι ι ℝ) := by
    have hL_eq : L = (U : Matrix ι ι ℝ) * diagonal hH.eigenvalues * star (U : Matrix ι ι ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hH.spectral_theorem
    have h1_eq : (1 : Matrix ι ι ℝ) = (U : Matrix ι ι ℝ) * 1 * star (U : Matrix ι ι ℝ) := by simp
    have hdiag : diagonal (fun i ↦ hH.eigenvalues i + s) =
        diagonal hH.eigenvalues + s • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hL_eq, ← h1_eq]
  have hchar : (L + s • (1 : Matrix ι ι ℝ)).charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C (hH.eigenvalues i + s)) := by
    conv_lhs => rw [hspec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots : (L + s • (1 : Matrix ι ι ℝ)).charpoly.roots =
      Multiset.map (fun i ↦ hH.eigenvalues i + s) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp [-map_add]
  have hroots₀ : (L + s • (1 : Matrix ι ι ℝ)).charpoly.roots =
      Multiset.map (fun m ↦ hH.eigenvalues₀ m + s) Finset.univ.val := by
    rw [hroots]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    change Multiset.map ((fun m ↦ hH.eigenvalues₀ m + s) ∘ e.symm) Finset.univ.val = _
    rw [← Multiset.map_map]; congr 1; exact congrArg Finset.val (Finset.map_univ_equiv e.symm)
  have hsort_lhs : ((L + s • (1 : Matrix ι ι ℝ)).charpoly.roots.map id).sort (· ≥ ·) =
      List.ofFn hHs.eigenvalues₀ := by simpa using hHs.sort_roots_charpoly_eq_eigenvalues₀
  have hsort_rhs : ((L + s • (1 : Matrix ι ι ℝ)).charpoly.roots.map id).sort (· ≥ ·) =
      List.ofFn (fun m ↦ hH.eigenvalues₀ m + s) := by
    rw [hroots₀, Multiset.map_id, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    have hant : Antitone (fun m ↦ hH.eigenvalues₀ m + s) := fun _ _ h ↦ by
      linarith [hH.eigenvalues₀_antitone h]
    exact hant.sortedGE_ofFn
  exact congrArg (fun f ↦ f k) (List.ofFn_inj.mp (hsort_lhs.symm.trans hsort_rhs))

/-- Shifting a real symmetric matrix `L` by `s • 1` translates `eigenvalues` by `+ s`. -/
theorem IsSymm.eigenvalues_add_smul_one [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (s : ℝ) (i : ι) :
    (isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))).eigenvalues i =
      (isHermitian_iff_isSymm.mpr hL).eigenvalues i + s := by
  simp only [IsHermitian.eigenvalues, IsSymm.eigenvalues₀_add_smul_one hL s]

/-- Every eigenvalue of a real symmetric matrix `L` is at most
`PaperLib.Matrix.principalEigVal L`. -/
theorem IsSymm.eigenvalues_le_principalEigVal [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (i : ι) : (isHermitian_iff_isSymm.mpr hL).eigenvalues i ≤ principalEigVal L := by
  let s := shiftNonnegMargin L
  have hle : (isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))).eigenvalues i ≤
      perronRoot (L + s • 1) :=
    (isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))).eigenvalues_le_perronRoot i
  rw [IsSymm.eigenvalues_add_smul_one hL s i] at hle; rw [principalEigVal_def]; linarith

/-- Every real symmetric Metzler matrix on a nonempty finite type attains
`PaperLib.Matrix.principalEigVal L` as an eigenvalue. -/
theorem IsSymm.exists_eigenvalues_eq_principalEigVal [Nonempty ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsSymm) (hM : L.IsMetzler) :
    ∃ i : ι, (isHermitian_iff_isSymm.mpr hL).eigenvalues i = principalEigVal L := by
  let s := shiftNonnegMargin L
  have hHs := isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))
  obtain ⟨i, hi⟩ := hHs.exists_eigenvalues_eq_perronRoot
    (IsMetzler.isEntrywiseNonneg_add_smul_one hM le_rfl).apply
  refine ⟨i, ?_⟩
  rw [IsSymm.eigenvalues_add_smul_one hL s i] at hi; rw [principalEigVal_def]; linarith

/-- For a real symmetric Metzler matrix `L` on a nonempty finite type,
`PaperLib.Matrix.principalEigVal L` equals the maximum of its eigenvalues. -/
theorem IsSymm.principalEigVal_eq_sup'_eigenvalues [Nonempty ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsSymm) (hM : L.IsMetzler) :
    principalEigVal L =
      Finset.univ.sup' Finset.univ_nonempty (isHermitian_iff_isSymm.mpr hL).eigenvalues := by
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun i _ ↦ IsSymm.eigenvalues_le_principalEigVal hL i)
  obtain ⟨i, hi⟩ := IsSymm.exists_eigenvalues_eq_principalEigVal hL hM
  exact hi ▸ Finset.le_sup' (isHermitian_iff_isSymm.mpr hL).eigenvalues (Finset.mem_univ i)

/-- For a real symmetric Metzler matrix `L` on a nonempty finite type, `eigenvalues₀ 0` equals
`PaperLib.Matrix.principalEigVal L`. -/
theorem IsSymm.eigenvalues₀_zero_eq_principalEigVal [Nonempty ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsSymm) (hM : L.IsMetzler) :
    (isHermitian_iff_isSymm.mpr hL).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = principalEigVal L := by
  let s := shiftNonnegMargin L
  have hHs := isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))
  have h0 := hHs.eigenvalues₀_zero_eq_perronRoot
    (IsMetzler.isEntrywiseNonneg_add_smul_one hM le_rfl).apply
  rw [IsSymm.eigenvalues₀_add_smul_one hL s ⟨0, Fintype.card_pos⟩] at h0
  rw [principalEigVal_def]; linarith

/-- Strict simplicity: for an off-diagonally irreducible symmetric Metzler matrix `L`, every
ordered eigenvalue `eigenvalues₀ k` with `0 < k.val` is strictly smaller than
`PaperLib.Matrix.principalEigVal L`. -/
theorem IsSymm.eigenvalues₀_lt_principalEigVal [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.IsSymm) (hIrr : IsOffDiagIrreducible L) {k : Fin (Fintype.card ι)}
    (hk : 0 < k.val) :
    (isHermitian_iff_isSymm.mpr hL).eigenvalues₀ k < principalEigVal L := by
  let s := shiftNonnegMargin L
  have hHs := isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))
  have hlt :=
    hHs.eigenvalues₀_lt_perronRoot_of_isIrreducible (hIrr.isIrreducible_add_smul_one le_rfl) hk
  rw [IsSymm.eigenvalues₀_add_smul_one hL s k] at hlt; rw [principalEigVal_def]; linarith

/-- Every entry of `PaperLib.Matrix.principalEigVec L` is strictly positive when `L` is
off-diagonally irreducible. -/
theorem principalEigVec_pos {L : Matrix ι ι ℝ} (hL : IsOffDiagIrreducible L) (i : ι) :
    0 < principalEigVec L i := by
  classical
  rw [principalEigVec_def]
  exact perronVec_pos (hL.isIrreducible_add_smul_one le_rfl) i

/-- Every entry of `PaperLib.Matrix.principalEigVec L` is nonnegative when `L` is off-diagonally
irreducible. -/
theorem principalEigVec_nonneg {L : Matrix ι ι ℝ} (hL : IsOffDiagIrreducible L) (i : ι) :
    0 ≤ principalEigVec L i := (principalEigVec_pos hL i).le

/-- On a nonempty finite type, `PaperLib.Matrix.principalEigVec L` is nonzero when `L` is
off-diagonally irreducible. -/
theorem principalEigVec_ne_zero [Nonempty ι] {L : Matrix ι ι ℝ} (hL : IsOffDiagIrreducible L) :
    principalEigVec L ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; exact fun h ↦ (principalEigVec_pos hL i₀).ne' (congrFun h i₀)

/-- On a nonempty finite type, `PaperLib.Matrix.principalEigVec L` has unit L2 norm when `L` is
off-diagonally irreducible. -/
@[grind =] theorem principalEigVec_dotProduct_self [Nonempty ι] {L : Matrix ι ι ℝ}
    (hL : IsOffDiagIrreducible L) : principalEigVec L ⬝ᵥ principalEigVec L = 1 := by
  classical
  rw [principalEigVec_def]
  exact perronVec_dotProduct_self (hL.isIrreducible_add_smul_one le_rfl)

/-- `PaperLib.Matrix.principalEigVec L` is a right eigenvector of `L` for
`PaperLib.Matrix.principalEigVal L` when `L` is off-diagonally irreducible. -/
theorem mulVec_principalEigVec {L : Matrix ι ι ℝ} (hL : IsOffDiagIrreducible L) :
    L *ᵥ principalEigVec L = principalEigVal L • principalEigVec L := by
  classical
  rw [principalEigVal_def, principalEigVec_def]
  have hshift := mulVec_perronVec (hL.isIrreducible_add_smul_one le_rfl)
  rw [add_mulVec, smul_mulVec, one_mulVec] at hshift
  rw [sub_smul]; exact eq_sub_of_add_eq hshift

/-- When `L` is symmetric and off-diagonally irreducible, `PaperLib.Matrix.principalEigVec L` is
also a left eigenvector for `PaperLib.Matrix.principalEigVal L`. -/
theorem vecMul_principalEigVec {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (hIrr : IsOffDiagIrreducible L) :
    principalEigVec L ᵥ* L = principalEigVal L • principalEigVec L := by
  rw [← mulVec_transpose, hL.eq, mulVec_principalEigVec hIrr]
end PrincipalEigen

/-! ### 3. Discrete Sturm–Liouville sign characterization and Rayleigh variational principle -/

section SturmRayleigh
variable {ι : Type*} [Fintype ι]

/-- **Discrete Sturm–Liouville positivity**: any nonzero nonnegative eigenvector of an
off-diagonally irreducible Metzler matrix has all coordinates strictly positive. -/
theorem IsOffDiagIrreducible.pos_of_nonneg_mulVec_eq_smul {L : Matrix ι ι ℝ}
    (hL : IsOffDiagIrreducible L) {v : ι → ℝ} {μ : ℝ} (hv : 0 ≤ v) (hv0 : v ≠ 0)
    (heig : L *ᵥ v = μ • v) (i : ι) : 0 < v i := by
  classical
  have hshift : (L + shiftNonnegMargin L • 1) *ᵥ v = (μ + shiftNonnegMargin L) • v := by
    rw [add_mulVec, heig, smul_mulVec, one_mulVec, add_smul]
  exact (hL.isIrreducible_add_smul_one le_rfl).pos_of_mulVec_eq_smul hv hv0 hshift i

/-- Every nonzero nonnegative eigenvector of an off-diagonally irreducible Metzler matrix `L`
has eigenvalue `PaperLib.Matrix.principalEigVal L`. -/
theorem IsOffDiagIrreducible.eigenvalue_eq_principalEigVal_of_nonneg {L : Matrix ι ι ℝ}
    (hL : IsOffDiagIrreducible L) {v : ι → ℝ} {μ : ℝ} (hv : 0 ≤ v) (hv0 : v ≠ 0)
    (heig : L *ᵥ v = μ • v) : μ = principalEigVal L := by
  classical
  have hshift : (L + shiftNonnegMargin L • 1) *ᵥ v = (μ + shiftNonnegMargin L) • v := by
    rw [add_mulVec, heig, smul_mulVec, one_mulVec, add_smul]
  have hroot := eigenvalue_eq_perronRoot_of_nonneg (hL.isIrreducible_add_smul_one le_rfl)
    hv hv0 hshift
  rw [principalEigVal_def]; linarith

/-- Uniqueness of the principal eigenpair: any L2-unit nonnegative eigenvector of an off-diagonally
irreducible Metzler matrix `L` equals `PaperLib.Matrix.principalEigVec L` and has eigenvalue
`PaperLib.Matrix.principalEigVal L`. -/
theorem IsOffDiagIrreducible.eq_principalEigVec_of_nonneg_unit {L : Matrix ι ι ℝ}
    (hL : IsOffDiagIrreducible L) {v : ι → ℝ} {μ : ℝ} (hv : 0 ≤ v) (hv_norm : v ⬝ᵥ v = 1)
    (heig : L *ᵥ v = μ • v) : v = principalEigVec L ∧ μ = principalEigVal L := by
  classical
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv_norm
  have hμ : μ = principalEigVal L := hL.eigenvalue_eq_principalEigVal_of_nonneg hv hv0 heig
  have hshift : (L + shiftNonnegMargin L • 1) *ᵥ v = (μ + shiftNonnegMargin L) • v := by
    rw [add_mulVec, heig, smul_mulVec, one_mulVec, add_smul]
  have hv_eq := eq_perronVec_of_mulVec_eq_of_nonneg_norm
    (hL.isIrreducible_add_smul_one le_rfl) hv hv_norm hshift
  rw [← principalEigVec_def] at hv_eq; exact ⟨hv_eq, hμ⟩

/-- Simplicity of the principal eigenspace: every eigenvector of an off-diagonally irreducible
Metzler matrix `L` for `PaperLib.Matrix.principalEigVal L` is a scalar multiple of
`PaperLib.Matrix.principalEigVec L`. -/
theorem IsOffDiagIrreducible.eq_smul_principalEigVec_of_mulVec_eq {L : Matrix ι ι ℝ}
    (hL : IsOffDiagIrreducible L) {v : ι → ℝ} (heig : L *ᵥ v = principalEigVal L • v) :
    ∃ c : ℝ, v = c • principalEigVec L := by
  classical
  have hshift : (L + shiftNonnegMargin L • 1) *ᵥ v =
      perronRoot (L + shiftNonnegMargin L • 1) • v := by
    rw [add_mulVec, heig, smul_mulVec, one_mulVec, ← add_smul, principalEigVal_def, sub_add_cancel]
  simpa only [← principalEigVec_def] using
    eq_smul_perronVec_of_mulVec_eq (hL.isIrreducible_add_smul_one le_rfl) hshift

/-- **Rayleigh-quotient upper bound** for any real symmetric matrix `L`:
`x ⬝ᵥ (L *ᵥ x) ≤ principalEigVal L * (x ⬝ᵥ x)`. -/
theorem IsSymm.dotProduct_mulVec_le_principalEigVal {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (x : ι → ℝ) : x ⬝ᵥ (L *ᵥ x) ≤ principalEigVal L * (x ⬝ᵥ x) := by
  classical
  let s := shiftNonnegMargin L
  have hHs := isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))
  have hray := hHs.dotProduct_mulVec_le_perronRoot_mul_dotProduct x
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hray
  rw [principalEigVal_def, sub_mul]; linarith

/-- **Rayleigh-quotient equality characterization** for an off-diagonally irreducible real
symmetric Metzler matrix `L`: `x ⬝ᵥ (L *ᵥ x) = principalEigVal L * (x ⬝ᵥ x)` iff `x` is a
scalar multiple of `PaperLib.Matrix.principalEigVec L`. -/
theorem IsSymm.dotProduct_mulVec_eq_principalEigVal_iff {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (hIrr : IsOffDiagIrreducible L) (x : ι → ℝ) :
    x ⬝ᵥ (L *ᵥ x) = principalEigVal L * (x ⬝ᵥ x) ↔ ∃ c : ℝ, x = c • principalEigVec L := by
  classical
  let s := shiftNonnegMargin L
  have hHs := isHermitian_iff_isSymm.mpr (hL.add (isSymm_one.smul s))
  have heq : x ⬝ᵥ (L *ᵥ x) = principalEigVal L * (x ⬝ᵥ x) ↔
      x ⬝ᵥ ((L + s • 1) *ᵥ x) = perronRoot (L + s • 1) * (x ⬝ᵥ x) := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      principalEigVal_def, sub_mul]
    constructor <;> intro h <;> linarith
  rw [heq, hHs.dotProduct_mulVec_eq_perronRoot_iff_exists_smul
    (hIrr.isIrreducible_add_smul_one le_rfl), principalEigVec_def]
end SturmRayleigh

/-! ### 4. Linear ODE stability and matrix exponential bounds -/

section Stability
variable {ι : Type*} [Fintype ι]

/-- Differentiating `u ↦ NormedSpace.exp (u • L) *ᵥ w₀` coordinatewise yields
`L *ᵥ (NormedSpace.exp (t • L) *ᵥ w₀)`. -/
theorem hasDerivAt_exp_smul_mulVec [DecidableEq ι] (L : Matrix ι ι ℝ) (w₀ : ι → ℝ) (t : ℝ)
    (i : ι) :
    HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • L) *ᵥ w₀) i)
      ((L *ᵥ (NormedSpace.exp (t • L) *ᵥ w₀)) i) t := by
  have hterm (j : ι) := (hasDerivAt_exp_smul_apply L i j t).mul_const (w₀ j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  have hcomm : Commute L (NormedSpace.exp (t • L)) := ((Commute.refl L).smul_right t).exp_right
  have heq : (∑ j : ι, (NormedSpace.exp (t • L) * L) i j * w₀ j) =
      (L *ᵥ (NormedSpace.exp (t • L) *ᵥ w₀)) i := by
    change ((NormedSpace.exp (t • L) * L) *ᵥ w₀) i = _; rw [← hcomm.eq, mulVec_mulVec]
  simpa only [mulVec, dotProduct, heq] using hsum

/-- Action of `NormedSpace.exp (t • L)` on an eigenvector `v` of `L` with eigenvalue `μ`. -/
theorem exp_smul_mulVec_eq_of_mulVec_eq [DecidableEq ι] {L : Matrix ι ι ℝ} {v : ι → ℝ} {μ : ℝ}
    (heig : L *ᵥ v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • L) *ᵥ v = Real.exp (μ * t) • v := by
  let w : ℝ → ι → ℝ := fun u ↦ NormedSpace.exp (u • L) *ᵥ v
  have hderiv (i : ι) (u : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ * s) * w s i) 0 u := by
    have hcomm : (NormedSpace.exp (u • L) * L) *ᵥ v = μ • w u := by
      rw [← mulVec_mulVec, heig, mulVec_smul]
    have hw' : HasDerivAt (fun s : ℝ ↦ w s i) (μ * w u i) u := by
      have hd := hasDerivAt_exp_smul_mulVec L v u i
      have hL : (L *ᵥ (NormedSpace.exp (u • L) *ᵥ v)) i = μ * w u i := by
        have hc : Commute L (NormedSpace.exp (u • L)) := ((Commute.refl L).smul_right u).exp_right
        rw [mulVec_mulVec, hc.eq, hcomm]; rfl
      dsimp only [w]; rwa [hL] at hd
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-μ)).exp
    convert hexp.mul hw' using 1; ring
  have hconst (i : ι) : Real.exp (-μ * t) * w t i = v i := by
    let f : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * w s i
    have h0 : f t = f 0 := by
      rcases le_total 0 t with ht | ht
      · exact le_antisymm (antitone_of_hasDerivAt_nonpos (hderiv i) le_rfl ht)
          (monotone_of_hasDerivAt_nonneg (hderiv i) le_rfl ht)
      · exact le_antisymm (monotone_of_hasDerivAt_nonneg (hderiv i) le_rfl ht)
          (antitone_of_hasDerivAt_nonpos (hderiv i) le_rfl ht)
    simpa [f, w, zero_smul, NormedSpace.exp_zero, one_mulVec] using h0
  ext i
  calc (NormedSpace.exp (t • L) *ᵥ v) i
      = Real.exp (μ * t) * (Real.exp (-μ * t) * w t i) := by
          rw [← mul_assoc, ← Real.exp_add]; simp [w]
    _ = Real.exp (μ * t) * v i := by rw [hconst i]

private lemma norm_toLp_sq_eq_dotProduct (x : ι → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]

/-- **Energy-dissipation exponential bound** for any real symmetric matrix `L`:
for `0 ≤ t` and any initial vector `w₀`, `‖WithLp.toLp 2 (NormedSpace.exp (t • L) *ᵥ w₀)‖ ≤
Real.exp (principalEigVal L * t) * ‖WithLp.toLp 2 w₀‖`. -/
theorem norm_exp_smul_mulVec_le_of_isSymm [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (w₀ : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (NormedSpace.exp (t • L) *ᵥ w₀)‖ ≤
      Real.exp (principalEigVal L * t) * ‖WithLp.toLp 2 w₀‖ := by
  let μ₀ : ℝ := principalEigVal L
  let w : ℝ → ι → ℝ := fun u ↦ NormedSpace.exp (u • L) *ᵥ w₀
  let E : ℝ → ℝ := fun u ↦ Real.exp (-2 * μ₀ * u) * (w u ⬝ᵥ w u)
  have hdot_deriv (u : ℝ) :
      HasDerivAt (fun s : ℝ ↦ w s ⬝ᵥ w s) (2 * (w u ⬝ᵥ (L *ᵥ w u))) u := by
    have hterm (i : ι) :
        HasDerivAt (fun s : ℝ ↦ w s i * w s i)
          ((L *ᵥ w u) i * w u i + w u i * (L *ᵥ w u) i) u :=
      (hasDerivAt_exp_smul_mulVec L w₀ u i).mul (hasDerivAt_exp_smul_mulVec L w₀ u i)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
    have heq : (∑ i : ι, ((L *ᵥ w u) i * w u i + w u i * (L *ᵥ w u) i)) =
        2 * (w u ⬝ᵥ (L *ᵥ w u)) := by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simpa only [dotProduct, heq] using hsum
  have hE_deriv (u : ℝ) :
      HasDerivAt E (2 * Real.exp (-2 * μ₀ * u) * (w u ⬝ᵥ (L *ᵥ w u) - μ₀ * (w u ⬝ᵥ w u))) u := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * μ₀ * s))
        ((-2 * μ₀) * Real.exp (-2 * μ₀ * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-2 * μ₀)).exp
    convert hexp.mul (hdot_deriv u) using 1; ring
  have hE_le : E t ≤ E 0 := antitone_of_hasDerivAt_nonpos hE_deriv (fun u ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (Real.exp_pos _).le)
      (sub_nonpos.mpr (IsSymm.dotProduct_mulVec_le_principalEigVal hL (w u)))) ht
  have hE0 : E 0 = w₀ ⬝ᵥ w₀ := by simp [E, w, zero_smul, NormedSpace.exp_zero, one_mulVec]
  rw [hE0] at hE_le
  have hdot_le : w t ⬝ᵥ w t ≤ (Real.exp (μ₀ * t) * ‖WithLp.toLp 2 w₀‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hE_le (Real.exp_pos (2 * μ₀ * t)).le
    have hleft : Real.exp (2 * μ₀ * t) * E t = w t ⬝ᵥ w t := by
      dsimp only [E]; rw [← mul_assoc, ← Real.exp_add]; simp
    have hright : Real.exp (2 * μ₀ * t) * (w₀ ⬝ᵥ w₀) =
        (Real.exp (μ₀ * t) * ‖WithLp.toLp 2 w₀‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_natCast_mul, norm_toLp_sq_eq_dotProduct w₀]; ring_nf
    linarith
  rw [← norm_toLp_sq_eq_dotProduct (w t)] at hdot_le
  exact le_of_sq_le_sq hdot_le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- On a nonempty finite index type, a real symmetric Metzler matrix `L` has strictly negative
principal eigenvalue iff `-L` is positive definite (`(-L).PosDef`). -/
theorem principalEigVal_lt_zero_iff_posDef_neg [Nonempty ι] {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (hM : L.IsMetzler) : principalEigVal L < 0 ↔ (-L).PosDef := by
  classical
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨fun hneg ↦ ⟨isHermitian_iff_isSymm.mpr hL.neg, fun x hx ↦ ?_⟩, fun ⟨_, hpos⟩ ↦ ?_⟩
  · have hxx : 0 < x ⬝ᵥ x := by
      rw [← norm_toLp_sq_eq_dotProduct]
      exact sq_pos_of_ne_zero fun hnorm ↦ hx <| by
        ext i; exact congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm)) i
    simpa [star_trivial, neg_mulVec, dotProduct_neg] using
      lt_of_le_of_lt (IsSymm.dotProduct_mulVec_le_principalEigVal hL x)
        (mul_neg_of_neg_of_pos hneg hxx)
  · obtain ⟨i₀, hi₀⟩ := IsSymm.exists_eigenvalues_eq_principalEigVal hL hM
    let hH := isHermitian_iff_isSymm.mpr hL
    let v : ι → ℝ := ⇑(hH.eigenvectorBasis i₀)
    have hv0 : v ≠ 0 := fun h ↦ by
      have h1 := hH.eigenvectorBasis.orthonormal.1 i₀
      have h0 : hH.eigenvectorBasis i₀ = 0 := by ext k; exact congrFun h k
      simp [h0] at h1
    have hv_dot : v ⬝ᵥ v = 1 := by
      rw [← norm_toLp_sq_eq_dotProduct]
      have h1 : ‖hH.eigenvectorBasis i₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
      simp [v, h1]
    have hLv : L *ᵥ v = principalEigVal L • v := by simpa [hi₀] using hH.mulVec_eigenvectorBasis i₀
    have h0 := hpos hv0
    simp only [star_trivial, neg_mulVec, dotProduct_neg, hLv, dotProduct_smul, smul_eq_mul,
      hv_dot, mul_one, neg_pos] at h0
    exact h0

/-- **Exponential asymptotic stability**: if `L` is real symmetric with `principalEigVal L < 0`,
then `NormedSpace.exp (t • L) *ᵥ w₀ → 0` as `t → ∞` for every initial state `w₀`. -/
theorem tendsto_exp_smul_mulVec_zero_of_principalEigVal_neg [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.IsSymm) (hneg : principalEigVal L < 0) (w₀ : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • L) *ᵥ w₀) atTop (𝓝 0) := by
  have hbound : Tendsto (fun t : ℝ ↦ Real.exp (principalEigVal L * t) * ‖WithLp.toLp 2 w₀‖)
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)).mul_const ‖WithLp.toLp 2 w₀‖
  have hnorm : Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (NormedSpace.exp (t • L) *ᵥ w₀)‖)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact norm_exp_smul_mulVec_le_of_isSymm hL w₀ ht
  have hLp : Tendsto (fun t : ℝ ↦ WithLp.toLp 2 (NormedSpace.exp (t • L) *ᵥ w₀)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa [Function.comp_def] using
    (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp hLp

/-- **Exponential instability along the principal mode**: if `L` is off-diagonally irreducible and
`0 < principalEigVal L`, then `‖WithLp.toLp 2 (NormedSpace.exp (t • L) *ᵥ principalEigVec L)‖`
diverges to `+∞` as `t → ∞`. -/
theorem tendsto_norm_exp_smul_principalEigVec_atTop [Nonempty ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hIrr : IsOffDiagIrreducible L) (hpos : 0 < principalEigVal L) :
    Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (NormedSpace.exp (t • L) *ᵥ principalEigVec L)‖)
      atTop atTop := by
  have hnorm_vec : ‖WithLp.toLp 2 (principalEigVec L)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (principalEigVec L)‖ ^ 2 = 1 := by
      rw [norm_toLp_sq_eq_dotProduct, principalEigVec_dotProduct_self hIrr]
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (WithLp.toLp 2 (principalEigVec L))])
  have hfun : (fun t : ℝ ↦ ‖WithLp.toLp 2 (NormedSpace.exp (t • L) *ᵥ principalEigVec L)‖) =
      fun t : ℝ ↦ Real.exp (principalEigVal L * t) := by
    funext t
    rw [exp_smul_mulVec_eq_of_mulVec_eq (mulVec_principalEigVec hIrr) t, WithLp.toLp_smul,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_vec, mul_one]
  rw [hfun]; exact Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hpos tendsto_id)

/-- **Non-decaying critical zero mode**: if `L` is off-diagonally irreducible and
`principalEigVal L = 0`, then `NormedSpace.exp (t • L) *ᵥ principalEigVec L = principalEigVec L`
for all `t : ℝ`. -/
theorem exp_smul_mulVec_principalEigVec_of_eq_zero [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hIrr : IsOffDiagIrreducible L) (hzero : principalEigVal L = 0) (t : ℝ) :
    NormedSpace.exp (t • L) *ᵥ principalEigVec L = principalEigVec L := by
  rw [exp_smul_mulVec_eq_of_mulVec_eq (mulVec_principalEigVec hIrr) t, hzero, zero_mul,
    Real.exp_zero, one_smul]
end Stability

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma finTwo_constOffDiag_spec (L : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ)
    (hL : L = Matrix.of fun i j ↦ if i = j then a else 1) :
    L.IsSymm ∧ IsOffDiagIrreducible L ∧ principalEigVal L = a + 1 := by
  have hsymm : L.IsSymm := by
    rw [hL]
    exact Matrix.IsSymm.ext_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hirr : IsOffDiagIrreducible L := by
    rw [hL]
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨hij, by simp [hij]⟩
  let v : Fin 2 → ℝ := fun _ ↦ 1
  have heig : L *ᵥ v = (a + 1) • v := by
    rw [hL]; ext i; fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_two, add_comm]
  exact ⟨hsymm, hirr, (hirr.eigenvalue_eq_principalEigVal_of_nonneg (fun _ ↦ zero_le_one)
    (fun h ↦ by simpa [v] using congrFun h 0) heig).symm⟩

/-- Stable discrete Schrödinger witness on `Fin 2`: `L = [[-2, 1], [1, -2]]`. -/
@[expose]
def stableMetzlerWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (-2 : ℝ) else 1

/-- `PaperLib.Matrix.stableMetzlerWitness` is symmetric, off-diagonally irreducible, has
`principalEigVal = -1 < 0`, gives `(-L).PosDef`, and exhibits exponential asymptotic stability. -/
theorem stableMetzlerWitness_spec :
    stableMetzlerWitness.IsSymm ∧ IsOffDiagIrreducible stableMetzlerWitness ∧
      principalEigVal stableMetzlerWitness = -1 ∧ (-stableMetzlerWitness).PosDef ∧
      ∀ w₀ : Fin 2 → ℝ,
        Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • stableMetzlerWitness) *ᵥ w₀) atTop (𝓝 0) := by
  obtain ⟨hsymm, hirr, hval⟩ := finTwo_constOffDiag_spec stableMetzlerWitness (-2) rfl
  norm_num at hval
  have hneg : principalEigVal stableMetzlerWitness < 0 := by linarith
  exact ⟨hsymm, hirr, hval, (principalEigVal_lt_zero_iff_posDef_neg hsymm hirr.isMetzler).mp hneg,
    tendsto_exp_smul_mulVec_zero_of_principalEigVal_neg hsymm hneg⟩

/-- Unstable symmetric Metzler witness on `Fin 2`: `L = [[1, 1], [1, 1]]`. -/
@[expose]
def unstableMetzlerWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 1

/-- `PaperLib.Matrix.unstableMetzlerWitness` is symmetric, off-diagonally irreducible, has
`principalEigVal = 2 > 0`, fails `(-L).PosDef`, and diverges along `principalEigVec`. -/
theorem unstableMetzlerWitness_spec :
    unstableMetzlerWitness.IsSymm ∧ IsOffDiagIrreducible unstableMetzlerWitness ∧
      principalEigVal unstableMetzlerWitness = 2 ∧ ¬ (-unstableMetzlerWitness).PosDef ∧
      Tendsto (fun t : ℝ ↦
        ‖WithLp.toLp 2 (NormedSpace.exp (t • unstableMetzlerWitness) *ᵥ
          principalEigVec unstableMetzlerWitness)‖) atTop atTop := by
  obtain ⟨hsymm, hirr, hval⟩ := finTwo_constOffDiag_spec unstableMetzlerWitness 1 rfl
  norm_num at hval
  have hpos : 0 < principalEigVal unstableMetzlerWitness := by linarith
  have hnot : ¬ (-unstableMetzlerWitness).PosDef := fun h ↦ by
    have hlt := (principalEigVal_lt_zero_iff_posDef_neg hsymm hirr.isMetzler).mpr h
    linarith
  exact ⟨hsymm, hirr, hval, hnot, tendsto_norm_exp_smul_principalEigVec_atTop hirr hpos⟩

/-- Critical zero-mode witness on `Fin 2`: the symmetric graph Laplacian `[[-1, 1], [1, -1]]`. -/
@[expose]
def zeroModeMetzlerWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (-1 : ℝ) else 1

/-- `PaperLib.Matrix.zeroModeMetzlerWitness` is symmetric, off-diagonally irreducible, has
`principalEigVal = 0`, and leaves `principalEigVec` stationary under `NormedSpace.exp (t • L)`. -/
theorem zeroModeMetzlerWitness_spec :
    zeroModeMetzlerWitness.IsSymm ∧ IsOffDiagIrreducible zeroModeMetzlerWitness ∧
      principalEigVal zeroModeMetzlerWitness = 0 ∧
      ∀ t : ℝ, NormedSpace.exp (t • zeroModeMetzlerWitness) *ᵥ
        principalEigVec zeroModeMetzlerWitness = principalEigVec zeroModeMetzlerWitness := by
  obtain ⟨hsymm, hirr, hval⟩ := finTwo_constOffDiag_spec zeroModeMetzlerWitness (-1) rfl
  norm_num at hval
  exact ⟨hsymm, hirr, hval, exp_smul_mulVec_principalEigVec_of_eq_zero hirr hval⟩

/-- `1 × 1` `Unique (Fin 1)` witness `[[-3]]`, proving `PaperLib.Matrix.IsOffDiagIrreducible`
handles `1 × 1` matrices cleanly without vacuity. -/
@[expose]
def uniqueMetzlerWitness : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ : Fin 1 ↦ (-3 : ℝ)

/-- `PaperLib.Matrix.uniqueMetzlerWitness` is symmetric, off-diagonally irreducible on
`Unique (Fin 1)`, has `principalEigVal = -3` and `principalEigVec = fun _ ↦ 1`, and satisfies
`(-L).PosDef`. -/
theorem uniqueMetzlerWitness_spec :
    uniqueMetzlerWitness.IsSymm ∧ IsOffDiagIrreducible uniqueMetzlerWitness ∧
      principalEigVal uniqueMetzlerWitness = -3 ∧
      principalEigVec uniqueMetzlerWitness = (fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      (-uniqueMetzlerWitness).PosDef := by
  have hsymm : uniqueMetzlerWitness.IsSymm :=
    Matrix.IsSymm.ext_iff.mpr fun i j ↦ by simp [uniqueMetzlerWitness]
  have hirr : IsOffDiagIrreducible uniqueMetzlerWitness :=
    IsOffDiagIrreducible.of_subsingleton uniqueMetzlerWitness
  let v : Fin 1 → ℝ := fun _ ↦ 1
  have heig : uniqueMetzlerWitness *ᵥ v = (-3 : ℝ) • v := by
    ext i; simp [uniqueMetzlerWitness, v, mulVec, dotProduct]
  obtain ⟨hv_eq, hval⟩ := hirr.eq_principalEigVec_of_nonneg_unit
    (fun _ ↦ zero_le_one) (by simp [dotProduct]) heig
  have hneg : principalEigVal uniqueMetzlerWitness < 0 := by linarith
  exact ⟨hsymm, hirr, hval.symm, hv_eq.symm,
    (principalEigVal_lt_zero_iff_posDef_neg hsymm hirr.isMetzler).mp hneg⟩

/-- Disconnected diagonal Metzler matrix `diag (-1, -2)` on `Fin 2`. -/
@[expose]
def disconnectedMetzlerWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-1, -2]

/-- `PaperLib.Matrix.disconnectedMetzlerWitness` is symmetric and Metzler with
`principalEigVal = -1`, yet fails `PaperLib.Matrix.OffDiagConnected` and
`PaperLib.Matrix.IsOffDiagIrreducible`, and admits two linearly independent nonnegative unit
eigenvectors `(1, 0)` and `(0, 1)` for distinct eigenvalues `-1 ≠ -2`. -/
theorem disconnectedMetzlerWitness_sharpness :
    disconnectedMetzlerWitness.IsSymm ∧ disconnectedMetzlerWitness.IsMetzler ∧
      ¬ OffDiagConnected disconnectedMetzlerWitness ∧
      ¬ IsOffDiagIrreducible disconnectedMetzlerWitness ∧
      principalEigVal disconnectedMetzlerWitness = -1 ∧
      let e₀ : Fin 2 → ℝ := Pi.single 0 1
      let e₁ : Fin 2 → ℝ := Pi.single 1 1
      0 ≤ e₀ ∧ 0 ≤ e₁ ∧ e₀ ⬝ᵥ e₀ = 1 ∧ e₁ ⬝ᵥ e₁ = 1 ∧
        disconnectedMetzlerWitness *ᵥ e₀ = (-1 : ℝ) • e₀ ∧
        disconnectedMetzlerWitness *ᵥ e₁ = (-2 : ℝ) • e₁ ∧
        (-1 : ℝ) ≠ -2 ∧ LinearIndependent ℝ ![e₀, e₁] := by
  have hsymm : disconnectedMetzlerWitness.IsSymm := isSymm_diagonal _
  have hmetz : disconnectedMetzlerWitness.IsMetzler := IsMetzler.diagonal _
  have hnotconn : ¬ OffDiagConnected disconnectedMetzlerWitness := by
    intro hconn
    have hstep : ∀ (j : Fin 2),
        Relation.ReflTransGen (fun a b : Fin 2 ↦ a ≠ b ∧ 0 < disconnectedMetzlerWitness a b) 0 j →
        0 = j := fun j hj ↦ by
      induction hj with
      | refl => rfl
      | @tail b c _ hbc _ =>
          exfalso
          have h0 : disconnectedMetzlerWitness b c = 0 := by
            simp [disconnectedMetzlerWitness, hbc.1]
          linarith [hbc.2]
    exact absurd (hstep 1 (hconn 0 1)) (by decide)
  have hnotirr : ¬ IsOffDiagIrreducible disconnectedMetzlerWitness := fun h ↦ hnotconn h.2
  have hval : principalEigVal disconnectedMetzlerWitness = -1 := by
    obtain ⟨i₀, hi₀⟩ := IsSymm.exists_eigenvalues_eq_principalEigVal hsymm hmetz
    let hH := isHermitian_iff_isSymm.mpr hsymm
    let v : Fin 2 → ℝ := ⇑(hH.eigenvectorBasis i₀)
    have hv_dot : v ⬝ᵥ v = 1 := by
      rw [← norm_toLp_sq_eq_dotProduct]; simp [v, hH.eigenvectorBasis.orthonormal.1 i₀]
    have hle : principalEigVal disconnectedMetzlerWitness ≤ -1 := by
      have hray : v ⬝ᵥ (disconnectedMetzlerWitness *ᵥ v) =
          principalEigVal disconnectedMetzlerWitness := by
        rw [hH.mulVec_eigenvectorBasis i₀, hi₀, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
      rw [← hray]
      simp only [disconnectedMetzlerWitness, mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hv1 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using hv_dot
      nlinarith [hv1, sq_nonneg (v 1)]
    have hge : -1 ≤ principalEigVal disconnectedMetzlerWitness := by
      simpa [disconnectedMetzlerWitness, dotProduct, Fin.sum_univ_two] using
        IsSymm.dotProduct_mulVec_le_principalEigVal hsymm (Pi.single 0 1)
    linarith
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let e₁ : Fin 2 → ℝ := Pi.single 1 1
  have hlin : LinearIndependent ℝ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0; have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply, e₀, e₁] at h0 h1
    fin_cases i
    · simpa using h0
    · simpa using h1
  exact ⟨hsymm, hmetz, hnotconn, hnotirr, hval,
    fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp,
    by simp [dotProduct, Fin.sum_univ_two], by simp [dotProduct, Fin.sum_univ_two],
    by ext i; fin_cases i <;> simp [disconnectedMetzlerWitness],
    by ext i; fin_cases i <;> simp [disconnectedMetzlerWitness], by norm_num, hlin⟩
end Witnesses
end PaperLib.Matrix
