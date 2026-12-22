module

public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

/-!
# Irreducibility, Matrix-Contraction Weak Irreducibility, and Z-Eigenpairs of Hypermatrices

Reusable spectral theory for real order-`r` hypermatrices (`Hypermatrix r V ℝ`) extending
`PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius`:

* **Irreducibility and matrix contraction**: Chang–Pearson–Zhang reducibility and irreducibility
  (`Hypermatrix.IsReducible`, `Hypermatrix.IsIrreducible`), the mode-collapsed nonnegative matrix
  `Hypermatrix.collapseMatrix` with entries `M_{ij} = ∑_{j₃,…,jᵣ} |A_{i j j₃ … jᵣ}|`, and the
  equivalence between `Hypermatrix.IsWeaklyIrreducible` and `(collapseMatrix A).IsIrreducible` for
  symmetric nonnegative hypermatrices of order `r ≥ 2` on a nontrivial finite index type.
* **Z-eigenpairs**: unnormalized Z-eigenpairs (`Hypermatrix.IsZEigenpair`), `ℓ₁`-normalized
  `Z₁`-eigenpairs (`Hypermatrix.IsZ1Eigenpair`), and `ℓ₂`-normalized `Z₂`-eigenpairs
  (`Hypermatrix.IsZ2Eigenpair`), together with scaling laws, even/odd order sign symmetries, and
  index-permutation invariance (including uniqueness-preserving invariance of the Perron
  H-eigenvector under automorphisms of `A`).
* **Variational and Chang–Pearson–Zhang `Z₂`-eigenpair existence**: the compact nonnegative
  Euclidean unit sphere `Hypermatrix.unitSphereL2Nonneg`, first-order variational optimality for
  maximizers of `Hypermatrix.eval` on `unitSphereL2Nonneg`, existence of nonnegative
  `Z₂`-eigenpairs for symmetric nonnegative hypermatrices, strict positivity of nonnegative
  Z-eigenvectors under `Hypermatrix.IsIrreducible`, and existence of strictly positive
  `Z₂`-eigenpairs for symmetric nonnegative irreducible hypermatrices.

## Main declarations

* `Hypermatrix.IsReducible`, `Hypermatrix.IsIrreducible`,
  `Hypermatrix.IsIrreducible.isWeaklyIrreducible`: Chang–Pearson–Zhang tensor irreducibility and
  implication to weak irreducibility.
* `Hypermatrix.collapseMatrix`, `Hypermatrix.collapseMatrix_nonneg`,
  `Hypermatrix.collapseMatrix_isSymm`, `Hypermatrix.isWeaklyIrreducible_iff_collapseMatrix`:
  mode-collapsed matrix and characterization of weak irreducibility via `Matrix.IsIrreducible`.
* `Hypermatrix.IsZEigenpair`, `Hypermatrix.IsZ1Eigenpair`, `Hypermatrix.IsZ2Eigenpair`,
  `Hypermatrix.IsZEigenpair.smul`, `Hypermatrix.IsZEigenpair.neg_of_even`,
  `Hypermatrix.IsZEigenpair.neg_of_odd`, `Hypermatrix.IsZ2Eigenpair.neg_of_even`,
  `Hypermatrix.IsZ2Eigenpair.neg_of_odd`: Z-, `Z₁`-, and `Z₂`-eigenpair APIs.
* `Hypermatrix.permute`, `Hypermatrix.contract_permute`,
  `Hypermatrix.principalEigenvector_comp_of_permute_eq`: index-permutation equivariance and
  automorphism invariance of `Hypermatrix.principalEigenvector`.
* `Hypermatrix.unitSphereL2Nonneg`, `Hypermatrix.isCompact_unitSphereL2Nonneg`,
  `Hypermatrix.unitSphereL2Nonneg_nonempty`,
  `Hypermatrix.isZ2Eigenpair_of_isMaxOn_unitSphereL2Nonneg`,
  `Hypermatrix.exists_nonneg_isZ2Eigenpair`,
  `Hypermatrix.mem_posOrthant_of_isZEigenpair_of_isIrreducible`,
  `Hypermatrix.exists_pos_isZ2Eigenpair_of_isIrreducible`: variational characterization and
  Chang–Pearson–Zhang existence and positivity theory for `Z₂`-eigenpairs.
* `Hypermatrix.isIrreducible_allOnesTensor`,
  `Hypermatrix.exists_isWeaklyIrreducible_not_isIrreducible_fin_three`: positive irreducibility
  benchmark witness for `allOnesTensor`, concrete order-3 witness separating weak irreducibility
  from irreducibility, plus positive and negative witnesses for `IsZEigenpair`, `IsZ1Eigenpair`,
  and `IsZ2Eigenpair`.

## References

* Gonzalo Contreras-Aso, Cristian Pérez-Corral, Miguel Romance, *Uplifting edges in higher order
  networks: spectral centralities for non-uniform hypergraphs*, arXiv:2310.20335 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Hypermatrix

/-! ### Section 1: Chang–Pearson–Zhang irreducibility and the mode-collapsed matrix -/

section Irreducibility

variable {r : ℕ} {V R : Type*}

/-- Chang–Pearson–Zhang reducibility: an order-`r` hypermatrix `A` is *reducible* if `1 ≤ r` and
there exists a nonempty proper subset `J ⊂ V` such that `A m = 0` whenever `m 0 ∈ J` and
`m k ∉ J` for every `k ≠ 0`. -/
def IsReducible [Zero R] (A : Hypermatrix r V R) : Prop :=
  ∃ (hr : 0 < r) (J : Set V), J.Nonempty ∧ J ≠ Set.univ ∧
    ∀ m : Fin r → V, m ⟨0, hr⟩ ∈ J → (∀ k : Fin r, k ≠ ⟨0, hr⟩ → m k ∉ J) → A m = 0

/-- Definitional unfolding of `Hypermatrix.IsReducible`. -/
theorem isReducible_def [Zero R] (A : Hypermatrix r V R) :
    A.IsReducible =
      ∃ (hr : 0 < r) (J : Set V), J.Nonempty ∧ J ≠ Set.univ ∧
        ∀ m : Fin r → V, m ⟨0, hr⟩ ∈ J → (∀ k : Fin r, k ≠ ⟨0, hr⟩ → m k ∉ J) → A m = 0 :=
  rfl

/-- Logical characterization of `Hypermatrix.IsReducible`. -/
@[simp, grind =]
theorem isReducible_iff [Zero R] (A : Hypermatrix r V R) :
    A.IsReducible ↔
      ∃ (hr : 0 < r) (J : Set V), J.Nonempty ∧ J ≠ Set.univ ∧
        ∀ m : Fin r → V, m ⟨0, hr⟩ ∈ J → (∀ k : Fin r, k ≠ ⟨0, hr⟩ → m k ∉ J) → A m = 0 :=
  Iff.rfl

/-- Chang–Pearson–Zhang irreducibility: an order-`r` hypermatrix is *irreducible* if it is not
reducible. -/
def IsIrreducible [Zero R] (A : Hypermatrix r V R) : Prop := ¬ A.IsReducible

/-- Definitional unfolding of `Hypermatrix.IsIrreducible`. -/
theorem isIrreducible_def [Zero R] (A : Hypermatrix r V R) :
    A.IsIrreducible = ¬ A.IsReducible := rfl

/-- Logical characterization of `Hypermatrix.IsIrreducible`. -/
@[simp, grind =]
theorem isIrreducible_iff [Zero R] (A : Hypermatrix r V R) :
    A.IsIrreducible ↔ ¬ A.IsReducible := Iff.rfl

/-- Characterization of `Hypermatrix.IsIrreducible` for positive order `0 < r`: for every nonempty
proper subset `J ⊂ V`, there exists a multi-index `m` with `m 0 ∈ J`, `m k ∉ J` for all `k ≠ 0`,
and `A m ≠ 0`. -/
theorem isIrreducible_iff_of_pos [Zero R] (hr : 0 < r) (A : Hypermatrix r V R) :
    A.IsIrreducible ↔
      ∀ J : Set V, J.Nonempty → J ≠ Set.univ →
        ∃ m : Fin r → V, m ⟨0, hr⟩ ∈ J ∧ (∀ k : Fin r, k ≠ ⟨0, hr⟩ → m k ∉ J) ∧ A m ≠ 0 := by
  simp only [isIrreducible_iff, isReducible_iff, not_exists, not_and, not_forall]
  constructor
  · intro h J hne huniv
    obtain ⟨m, hm0, hmk, hne0⟩ := h hr J hne huniv
    exact ⟨m, hm0, hmk, hne0⟩
  · intro h _ J hne huniv
    obtain ⟨m, hm0, hmk, hne0⟩ := h J hne huniv
    exact ⟨m, hm0, hmk, hne0⟩

/-- Every nonnegative irreducible hypermatrix of order `2 ≤ r` is weakly irreducible. -/
theorem IsIrreducible.isWeaklyIrreducible [Zero R] [PartialOrder R] (hr : 2 ≤ r)
    {A : Hypermatrix r V R} (hNonneg : A.IsNonneg) (hIrr : A.IsIrreducible) :
    A.IsWeaklyIrreducible := by
  have hr0 : 0 < r := by omega
  rw [isWeaklyIrreducible_iff_of_pos hr0]
  intro I hne huniv
  obtain ⟨m, hm0, hmk, hne0⟩ := (isIrreducible_iff_of_pos hr0 A).mp hIrr I hne huniv
  have hpos : 0 < A m := lt_of_le_of_ne (hNonneg m) (Ne.symm hne0)
  have h1ne0 : (⟨1, by omega⟩ : Fin r) ≠ ⟨0, hr0⟩ := by simp [Fin.ext_iff]
  exact ⟨m, hpos, hm0, ⟨1, by omega⟩, hmk ⟨1, by omega⟩ h1ne0⟩

end Irreducibility

section CollapseMatrix

variable {r : ℕ} {V : Type*}

/-- Prepend two head coordinates `i, j : V` to a tail multi-index `t : Fin k → V`. -/
def consTwoIdx {k : ℕ} (i j : V) (t : Fin k → V) : Fin (k + 2) → V :=
  Fin.cons i (Fin.cons j t)

/-- Definitional unfolding of `Hypermatrix.consTwoIdx`. -/
theorem consTwoIdx_def {k : ℕ} (i j : V) (t : Fin k → V) :
    consTwoIdx i j t = Fin.cons i (Fin.cons j t) := rfl

@[simp, grind =]
theorem consTwoIdx_zero {k : ℕ} (i j : V) (t : Fin k → V) :
    consTwoIdx i j t 0 = i := rfl

@[simp, grind =]
theorem consTwoIdx_one {k : ℕ} (i j : V) (t : Fin k → V) :
    consTwoIdx i j t 1 = j := rfl

@[simp, grind =]
theorem consTwoIdx_succ_succ {k : ℕ} (i j : V) (t : Fin k → V) (l : Fin k) :
    consTwoIdx i j t l.succ.succ = t l := rfl

/-- The mode-collapsed nonnegative matrix `M_{ij} = ∑_{j₃,…,jᵣ} |A_{i j j₃ … jᵣ}|` associated to a
real hypermatrix `A` of order `r` (`0` when `r < 2`). -/
def collapseMatrix [Fintype V] : {r : ℕ} → Hypermatrix r V ℝ → Matrix V V ℝ
  | 0, _ => 0
  | 1, _ => 0
  | _ + 2, A => Matrix.of fun i j ↦ ∑ t, |A (consTwoIdx i j t)|

/-- Definitional unfolding of `Hypermatrix.collapseMatrix` for order `k + 2`. -/
theorem collapseMatrix_def_add_two [Fintype V] {k : ℕ} (A : Hypermatrix (k + 2) V ℝ) :
    collapseMatrix A = Matrix.of fun i j ↦ ∑ t : Fin k → V, |A (consTwoIdx i j t)| := rfl

@[simp, grind =]
theorem collapseMatrix_apply_add_two [Fintype V] {k : ℕ} (A : Hypermatrix (k + 2) V ℝ)
    (i j : V) :
    collapseMatrix A i j = ∑ t : Fin k → V, |A (consTwoIdx i j t)| := rfl

@[simp, grind =]
theorem collapseMatrix_zero_order [Fintype V] (A : Hypermatrix 0 V ℝ) :
    collapseMatrix A = 0 := rfl

@[simp, grind =]
theorem collapseMatrix_one_order [Fintype V] (A : Hypermatrix 1 V ℝ) :
    collapseMatrix A = 0 := rfl

/-- Every entry of `collapseMatrix A` is nonnegative. -/
theorem collapseMatrix_nonneg [Fintype V] {r : ℕ} (A : Hypermatrix r V ℝ) (i j : V) :
    0 ≤ collapseMatrix A i j := by
  cases r with
  | zero => exact le_rfl
  | succ r' =>
    cases r' with
    | zero => exact le_rfl
    | succ k => exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For a symmetric hypermatrix `A`, `collapseMatrix A` is a symmetric matrix. -/
theorem collapseMatrix_isSymm [Fintype V] {r : ℕ} {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) :
    (collapseMatrix A).IsSymm := by
  cases r with
  | zero => exact Matrix.isSymm_zero
  | succ r' =>
    cases r' with
    | zero => exact Matrix.isSymm_zero
    | succ k =>
      rw [Matrix.IsSymm.ext_iff]
      intro i j
      simp only [collapseMatrix_apply_add_two]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hswap : consTwoIdx j i t = consTwoIdx i j t ∘ Equiv.swap (0 : Fin (k + 2)) 1 := by
        funext l
        refine Fin.cases ?_ (fun l' ↦ Fin.cases ?_ (fun l'' ↦ ?_) l') l
        · simp [consTwoIdx]
        · simp [consTwoIdx]
        · have h0 : l''.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
          have h1 : l''.succ.succ ≠ (1 : Fin (k + 2)) := by
            intro h
            exact Fin.succ_ne_zero l'' (Fin.succ_inj.mp h)
          simp [consTwoIdx, Equiv.swap_apply_of_ne_of_ne h0 h1]
      rw [hswap, hSym]

private lemma collapseMatrix_pos_iff_exists_add_two [Fintype V] {k : ℕ}
    {A : Hypermatrix (k + 2) V ℝ} (hNonneg : A.IsNonneg) (i j : V) :
    0 < collapseMatrix A i j ↔ ∃ t : Fin k → V, 0 < A (consTwoIdx i j t) := by
  rw [collapseMatrix_apply_add_two,
    Finset.sum_pos_iff_of_nonneg (fun t _ ↦ abs_nonneg _)]
  constructor
  · rintro ⟨t, _, ht⟩
    rw [abs_of_nonneg (hNonneg _)] at ht
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Finset.mem_univ t, by rwa [abs_of_nonneg (hNonneg _)]⟩

/-- For a symmetric nonnegative order-`(k + 2)` hypermatrix `A` on a nontrivial finite index type
`V`, Friedland–Gaubert–Han weak irreducibility coincides with matrix irreducibility of
`collapseMatrix A`. -/
theorem isWeaklyIrreducible_iff_collapseMatrix [Fintype V] [Nontrivial V] {k : ℕ}
    {A : Hypermatrix (k + 2) V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    A.IsWeaklyIrreducible ↔ (collapseMatrix A).IsIrreducible := by
  have hr0 : 0 < k + 2 := Nat.succ_pos _
  constructor
  · intro hWeak
    refine ⟨collapseMatrix_nonneg A, fun u v ↦ ?_⟩
    let _ : Quiver V := (collapseMatrix A).toQuiver
    have hreach : ∀ a b : V, a ≠ b → ∃ p : @Quiver.Path V (collapseMatrix A).toQuiver a b,
        0 < p.length := by
      intro a b hab
      let R : Set V := {x : V | x = a ∨ ∃ p : @Quiver.Path V (collapseMatrix A).toQuiver a x,
        0 < p.length}
      have haR : a ∈ R := Or.inl rfl
      have hRuniv : R = Set.univ := by
        by_contra hne
        obtain ⟨m, hm_pos, hm0, j, hmj⟩ :=
          (isWeaklyIrreducible_iff_of_pos hr0 A).mp hWeak R ⟨a, haR⟩ hne
        have hj0 : j ≠ ⟨0, hr0⟩ := fun heq ↦ hmj (heq ▸ hm0)
        let σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap (1 : Fin (k + 2)) j
        let m' : Fin (k + 2) → V := m ∘ σ
        have hm'_pos : 0 < A m' := by simpa [m', hSym σ m] using hm_pos
        have hm'0 : m' 0 = m ⟨0, hr0⟩ := by
          have h10 : (0 : Fin (k + 2)) ≠ 1 := by simp
          have hj0' : (0 : Fin (k + 2)) ≠ j := Ne.symm hj0
          simp [m', σ, Equiv.swap_apply_of_ne_of_ne h10 hj0']
        have hm'1 : m' 1 = m j := by simp [m', σ]
        have hm'_eq : m' = consTwoIdx (m' 0) (m' 1) (fun l : Fin k ↦ m' l.succ.succ) := by
          funext l
          refine Fin.cases rfl (fun l' ↦ Fin.cases rfl (fun _ ↦ rfl) l') l
        have hM_pos : 0 < collapseMatrix A (m' 0) (m' 1) :=
          (collapseMatrix_pos_iff_exists_add_two hNonneg _ _).mpr
            ⟨fun l ↦ m' l.succ.succ, hm'_eq ▸ hm'_pos⟩
        have hm'0R : m' 0 ∈ R := hm'0 ▸ hm0
        have hm'1R : m' 1 ∈ R := by
          rcases hm'0R with rfl | ⟨p, hp⟩
          · exact Or.inr ⟨Quiver.Hom.toPath (PLift.up hM_pos), by
              rw [Quiver.Path.length_toPath]; exact Nat.one_pos⟩
          · exact Or.inr ⟨p.cons (PLift.up hM_pos), by
              rw [Quiver.Path.length_cons]; exact Nat.succ_pos _⟩
        exact hmj (hm'1 ▸ hm'1R)
      have hbR : b ∈ R := hRuniv ▸ Set.mem_univ b
      rcases hbR with rfl | hpath
      · exact absurd rfl hab
      · exact hpath
    by_cases huv : u = v
    · subst huv
      obtain ⟨w, hwu⟩ := exists_ne u
      obtain ⟨p₁, hp₁⟩ := hreach u w hwu.symm
      obtain ⟨p₂, hp₂⟩ := hreach w u hwu
      exact ⟨p₁.comp p₂, by rw [Quiver.Path.length_comp]; omega⟩
    · exact hreach u v huv
  · intro hIrr
    rw [isWeaklyIrreducible_iff_of_pos hr0]
    intro I ⟨a, ha⟩ huniv
    have ⟨b, hb⟩ : ∃ b : V, b ∉ I := by
      by_contra hall; push Not at hall; exact huniv (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨p, _⟩ := hIrr.connected a b
    have hstep : ∀ {x y : V} (q : @Quiver.Path V (collapseMatrix A).toQuiver x y),
        x ∈ I → y ∉ I → ∃ u ∈ I, ∃ w, w ∉ I ∧ 0 < collapseMatrix A u w := by
      intro x y q hx hy
      induction q with
      | nil => exact absurd hx hy
      | @cons z w q' e ih =>
        by_cases hz : z ∈ I
        · exact ⟨z, hz, w, hy, e.down⟩
        · exact ih hz
    obtain ⟨u, huI, w, hwI, hMpos⟩ := hstep p ha hb
    obtain ⟨t, ht⟩ := (collapseMatrix_pos_iff_exists_add_two hNonneg u w).mp hMpos
    exact ⟨consTwoIdx u w t, ht, huI, 1, hwI⟩

end CollapseMatrix

/-! ### Section 2: Z-eigenpairs, `Z₁`-eigenpairs, and `Z₂`-eigenpairs -/

section ZEigenpairs

variable {r : ℕ} {V R : Type*}

/-- Unnormalized Z-eigenpair of an order-`r` hypermatrix `A`: `x ≠ 0` and `contract A x = lam • x`.
-/
def IsZEigenpair [Fintype V] [CommSemiring R] (A : Hypermatrix r V R) (lam : R)
    (x : V → R) : Prop :=
  x ≠ 0 ∧ contract A x = lam • x

/-- Definitional unfolding of `Hypermatrix.IsZEigenpair`. -/
theorem isZEigenpair_def [Fintype V] [CommSemiring R] (A : Hypermatrix r V R) (lam : R)
    (x : V → R) :
    A.IsZEigenpair lam x = (x ≠ 0 ∧ contract A x = lam • x) := rfl

/-- Logical characterization of `Hypermatrix.IsZEigenpair`. -/
@[simp, grind =]
theorem isZEigenpair_iff [Fintype V] [CommSemiring R] (A : Hypermatrix r V R) (lam : R)
    (x : V → R) :
    A.IsZEigenpair lam x ↔ x ≠ 0 ∧ contract A x = lam • x := Iff.rfl

/-- `Z₁`-eigenpair of a real order-`r` hypermatrix `A`: `∑ i, |x i| = 1` and
`contract A x = lam • x`. -/
def IsZ1Eigenpair [Fintype V] (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) : Prop :=
  (∑ i : V, |x i| = 1) ∧ contract A x = lam • x

/-- Definitional unfolding of `Hypermatrix.IsZ1Eigenpair`. -/
theorem isZ1Eigenpair_def [Fintype V] (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) :
    A.IsZ1Eigenpair lam x = ((∑ i : V, |x i| = 1) ∧ contract A x = lam • x) := rfl

/-- Logical characterization of `Hypermatrix.IsZ1Eigenpair`. -/
@[simp, grind =]
theorem isZ1Eigenpair_iff [Fintype V] (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) :
    A.IsZ1Eigenpair lam x ↔ (∑ i : V, |x i| = 1) ∧ contract A x = lam • x := Iff.rfl

/-- `Z₂`-eigenpair of a real order-`r` hypermatrix `A`: `x ⬝ᵥ x = 1` and
`contract A x = lam • x`. -/
def IsZ2Eigenpair [Fintype V] (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) : Prop :=
  x ⬝ᵥ x = 1 ∧ contract A x = lam • x

/-- Definitional unfolding of `Hypermatrix.IsZ2Eigenpair`. -/
theorem isZ2Eigenpair_def [Fintype V] (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) :
    A.IsZ2Eigenpair lam x = (x ⬝ᵥ x = 1 ∧ contract A x = lam • x) := rfl

/-- Logical characterization of `Hypermatrix.IsZ2Eigenpair`. -/
@[simp, grind =]
theorem isZ2Eigenpair_iff [Fintype V] (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) :
    A.IsZ2Eigenpair lam x ↔ x ⬝ᵥ x = 1 ∧ contract A x = lam • x := Iff.rfl

/-- Every `Z₁`-eigenpair is an unnormalized Z-eigenpair. -/
theorem IsZ1Eigenpair.isZEigenpair [Fintype V] {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ}
    (h : A.IsZ1Eigenpair lam x) : A.IsZEigenpair lam x :=
  ⟨fun hx0 ↦ by have h1 := h.1; rw [hx0] at h1; simp at h1, h.2⟩

/-- Every `Z₂`-eigenpair is an unnormalized Z-eigenpair. -/
theorem IsZ2Eigenpair.isZEigenpair [Fintype V] {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ}
    (h : A.IsZ2Eigenpair lam x) : A.IsZEigenpair lam x :=
  ⟨fun hx0 ↦ by have h1 := h.1; rw [hx0] at h1; simp at h1, h.2⟩

/-- Scaling law for Z-eigenpairs (`2 ≤ r`): if `(lam, x)` is a Z-eigenpair of `A` and `α ≠ 0`,
then `(α ^ (r - 2) * lam, α • x)` is also a Z-eigenpair of `A`. -/
theorem IsZEigenpair.smul [Fintype V] [CommSemiring R] [NoZeroDivisors R] (hr : 2 ≤ r)
    {A : Hypermatrix r V R} {lam α : R} (hα : α ≠ 0) {x : V → R}
    (h : A.IsZEigenpair lam x) : A.IsZEigenpair (α ^ (r - 2) * lam) (α • x) := by
  refine ⟨fun h0 ↦ h.1 (funext fun i ↦ (mul_eq_zero.mp (congrFun h0 i)).resolve_left hα), ?_⟩
  rw [contract_smul_right (by omega : 1 ≤ r), h.2]
  have hexp : r - 1 = (r - 2) + 1 := by omega
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, hexp, pow_succ]
  ring

/-- Sign symmetry of Z-eigenpairs for even order `r ≥ 2`: if `(lam, x)` is a Z-eigenpair of `A`,
then `(lam, -x)` is also a Z-eigenpair of `A`. -/
theorem IsZEigenpair.neg_of_even [Fintype V] [CommRing R] (hr : 2 ≤ r) (heven : Even r)
    {A : Hypermatrix r V R} {lam : R} {x : V → R} (h : A.IsZEigenpair lam x) :
    A.IsZEigenpair lam (-x) := by
  refine ⟨neg_ne_zero.mpr h.1, ?_⟩
  have hneg : (-x : V → R) = (-1 : R) • x := by simp
  have hodd : Odd (r - 1) := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k - 1, by omega⟩
  rw [hneg, contract_smul_right (by omega : 1 ≤ r), hodd.neg_one_pow, h.2]
  funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Sign symmetry of Z-eigenpairs for odd order `r ≥ 1`: if `(lam, x)` is a Z-eigenpair of `A`,
then `(-lam, -x)` is also a Z-eigenpair of `A`. -/
theorem IsZEigenpair.neg_of_odd [Fintype V] [CommRing R] (hr : 1 ≤ r) (hodd : Odd r)
    {A : Hypermatrix r V R} {lam : R} {x : V → R} (h : A.IsZEigenpair lam x) :
    A.IsZEigenpair (-lam) (-x) := by
  refine ⟨neg_ne_zero.mpr h.1, ?_⟩
  have hneg : (-x : V → R) = (-1 : R) • x := by simp
  have heven : Even (r - 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  rw [hneg, contract_smul_right hr, heven.neg_one_pow, one_smul, h.2]
  funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Sign symmetry of `Z₂`-eigenpairs for even order `r ≥ 2`. -/
theorem IsZ2Eigenpair.neg_of_even [Fintype V] (hr : 2 ≤ r) (heven : Even r)
    {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ} (h : A.IsZ2Eigenpair lam x) :
    A.IsZ2Eigenpair lam (-x) :=
  ⟨by simpa using h.1, (h.isZEigenpair.neg_of_even hr heven).2⟩

/-- Sign symmetry of `Z₂`-eigenpairs for odd order `r ≥ 1`. -/
theorem IsZ2Eigenpair.neg_of_odd [Fintype V] (hr : 1 ≤ r) (hodd : Odd r)
    {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ} (h : A.IsZ2Eigenpair lam x) :
    A.IsZ2Eigenpair (-lam) (-x) :=
  ⟨by simpa using h.1, (h.isZEigenpair.neg_of_odd hr hodd).2⟩

/-- Sign symmetry of `Z₁`-eigenpairs for even order `r ≥ 2`. -/
theorem IsZ1Eigenpair.neg_of_even [Fintype V] (hr : 2 ≤ r) (heven : Even r)
    {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ} (h : A.IsZ1Eigenpair lam x) :
    A.IsZ1Eigenpair lam (-x) :=
  ⟨by simpa [abs_neg] using h.1, (h.isZEigenpair.neg_of_even hr heven).2⟩

/-- Sign symmetry of `Z₁`-eigenpairs for odd order `r ≥ 1`. -/
theorem IsZ1Eigenpair.neg_of_odd [Fintype V] (hr : 1 ≤ r) (hodd : Odd r)
    {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ} (h : A.IsZ1Eigenpair lam x) :
    A.IsZ1Eigenpair (-lam) (-x) :=
  ⟨by simpa [abs_neg] using h.1, (h.isZEigenpair.neg_of_odd hr hodd).2⟩

/-- For an order-`2` hypermatrix `A`, `contract A x` coincides with matrix-vector multiplication
`Matrix.of (fun i j ↦ A ![i, j]) *ᵥ x`. -/
theorem contract_two_eq_mulVec [Fintype V] [CommSemiring R] (A : Hypermatrix 2 V R) (x : V → R) :
    contract A x = Matrix.of (fun i j ↦ A ![i, j]) *ᵥ x := by
  funext i
  rw [contract_apply_succ, Matrix.mulVec, dotProduct]
  let e : (Fin 1 → V) ≃ V := Equiv.funUnique (Fin 1) V
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcons : Fin.cons i (e.symm j) = ![i, j] := by
    funext l
    fin_cases l <;> rfl
  rw [hcons]
  simp [e]

end ZEigenpairs

/-! ### Section 3: Index-permutation equivariance and automorphism invariance -/

section Permute

variable {r : ℕ} {V R : Type*}

/-- Pull back a hypermatrix `A` along a vertex permutation `σ : Equiv.Perm V`. -/
def permute (σ : Equiv.Perm V) (A : Hypermatrix r V R) : Hypermatrix r V R :=
  fun m ↦ A (σ ∘ m)

/-- Definitional unfolding of `Hypermatrix.permute`. -/
theorem permute_def (σ : Equiv.Perm V) (A : Hypermatrix r V R) :
    permute σ A = fun m ↦ A (σ ∘ m) := rfl

@[simp, grind =]
theorem permute_apply (σ : Equiv.Perm V) (A : Hypermatrix r V R) (m : Fin r → V) :
    permute σ A m = A (σ ∘ m) := rfl

/-- Contraction is equivariant under vertex permutations:
`contract (permute σ A) (x ∘ σ) = (contract A x) ∘ σ`. -/
theorem contract_permute [Fintype V] [CommSemiring R] (σ : Equiv.Perm V)
    (A : Hypermatrix r V R) (x : V → R) :
    contract (permute σ A) (x ∘ σ) = (contract A x) ∘ σ := by
  cases r with
  | zero => funext i; simp
  | succ k =>
    funext i
    simp only [contract_apply_succ, Function.comp_apply, permute_apply]
    let e : (Fin k → V) ≃ (Fin k → V) := Equiv.arrowCongr (Equiv.refl (Fin k)) σ
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcomp : σ ∘ Fin.cons i (e.symm m) = Fin.cons (σ i) m := by
      funext l
      refine Fin.cases rfl (fun j ↦ ?_) l
      simp [e]
    have hprod : ∏ j : Fin k, x (σ (e.symm m j)) = ∏ j : Fin k, x (m j) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [e]
    rw [hcomp, hprod]

/-- Automorphism invariance of the Perron H-eigenvector: if a vertex permutation `σ` preserves a
symmetric nonnegative weakly irreducible hypermatrix `A` of order `r ≥ 2`, then
`principalEigenvector hr A ∘ σ = principalEigenvector hr A`. -/
theorem principalEigenvector_comp_of_permute_eq [Fintype V] [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) {σ : Equiv.Perm V} (hσ : permute σ A = A) :
    principalEigenvector hr A ∘ σ = principalEigenvector hr A := by
  set x := principalEigenvector hr A
  have hx_sph := principalEigenvector_mem_unitSphereNonneg hr A
  have hx_eig := isEigenvector_principalEigenvector hr hSym hNonneg
  have hxs_sph : x ∘ σ ∈ unitSphereNonneg r V := by
    refine ⟨fun i ↦ hx_sph.1 (σ i), ?_⟩
    simpa [Function.comp_apply] using (Equiv.sum_comp σ fun i ↦ x i ^ r).trans hx_sph.2
  have hxs_eig : A.IsEigenvector A.spectralRadius (x ∘ σ) := by
    refine ⟨fun h0 ↦ hx_eig.1 (funext fun i ↦ by simpa using congrFun h0 (σ.symm i)), ?_⟩
    calc contract A (x ∘ σ)
        = contract (permute σ A) (x ∘ σ) := by rw [hσ]
      _ = (contract A x) ∘ σ := contract_permute σ A x
      _ = A.spectralRadius • powVec (r - 1) (x ∘ σ) := by
          funext i
          simpa [Function.comp_apply, Pi.smul_apply, smul_eq_mul, powVec_apply] using
            congrFun hx_eig.2 (σ i)
  exact eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hr hSym hNonneg hIrr
    hxs_sph hxs_eig

end Permute

/-! ### Section 4: Variational and Chang–Pearson–Zhang existence theory for `Z₂`-eigenpairs -/

section Z2Existence

variable {r : ℕ} {V : Type*}

/-- Nonnegative Euclidean (`ℓ₂`) unit sphere
`{ x : V → ℝ | x ∈ nonnegOrthant V ∧ x ⬝ᵥ x = 1 }`. -/
def unitSphereL2Nonneg (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x | x ∈ nonnegOrthant V ∧ x ⬝ᵥ x = 1}

/-- Definitional unfolding of `Hypermatrix.unitSphereL2Nonneg`. -/
theorem unitSphereL2Nonneg_def (V : Type*) [Fintype V] :
    unitSphereL2Nonneg V = {x | x ∈ nonnegOrthant V ∧ x ⬝ᵥ x = 1} := rfl

@[simp, grind =]
theorem mem_unitSphereL2Nonneg [Fintype V] {x : V → ℝ} :
    x ∈ unitSphereL2Nonneg V ↔ x ∈ nonnegOrthant V ∧ x ⬝ᵥ x = 1 := Iff.rfl

/-- The nonnegative Euclidean unit sphere `unitSphereL2Nonneg V` is compact in `V → ℝ`. -/
theorem isCompact_unitSphereL2Nonneg [Fintype V] : IsCompact (unitSphereL2Nonneg V) := by
  have heq : unitSphereL2Nonneg V = unitSphereNonneg 2 V := by
    ext x
    simp [dotProduct, sq]
  rw [heq]
  exact isCompact_unitSphereNonneg (by decide : 1 ≤ 2) V

/-- When `V` is nonempty, `unitSphereL2Nonneg V` is nonempty. -/
theorem unitSphereL2Nonneg_nonempty [Fintype V] [Nonempty V] :
    (unitSphereL2Nonneg V).Nonempty := by
  refine ⟨fun _ ↦ (Real.sqrt (Fintype.card V : ℝ))⁻¹, ?_⟩
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _), ?_⟩
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_inv,
    Real.mul_self_sqrt hcard.le, mul_inv_cancel₀ hcard.ne']

private lemma dotProduct_self_nonneg [Fintype V] (y : V → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)

private lemma eq_zero_of_dotProduct_self_eq_zero [Fintype V] {y : V → ℝ} (hy : y ⬝ᵥ y = 0) :
    y = 0 := by
  rw [dotProduct] at hy
  funext i
  have hle : y i * y i ≤ ∑ j : V, y j * y j :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (y j)) (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (hle.trans_eq hy) (mul_self_nonneg (y i)))

private lemma eval_le_mul_sqrt_pow_of_isMaxOn_unitSphereL2Nonneg [Fintype V] (hr : 1 ≤ r)
    {A : Hypermatrix r V ℝ} {x : V → ℝ}
    (hmax : IsMaxOn A.eval (unitSphereL2Nonneg V) x) {y : V → ℝ} (hy : y ∈ nonnegOrthant V) :
    A.eval y ≤ A.eval x * (Real.sqrt (y ⬝ᵥ y)) ^ r := by
  rcases (dotProduct_self_nonneg y).eq_or_lt with hy0 | hy_pos
  · have hyz : y = 0 := eq_zero_of_dotProduct_self_eq_zero hy0.symm
    rw [← hy0, hyz, eval_zero_right hr, Real.sqrt_zero, zero_pow (by omega : r ≠ 0), mul_zero]
  · set s : ℝ := Real.sqrt (y ⬝ᵥ y)
    have hs : 0 < s := Real.sqrt_pos.mpr hy_pos
    have hmem : s⁻¹ • y ∈ unitSphereL2Nonneg V := by
      refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hy i), ?_⟩
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
    have hle : A.eval (s⁻¹ • y) ≤ A.eval x := hmax hmem
    rw [eval_smul_right] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg hs.le r)
    rwa [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, one_mul] at hmul

private lemma add_smul_single_mem_nonnegOrthant_of_nonneg [DecidableEq V]
    {x : V → ℝ} (hx : x ∈ nonnegOrthant V) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    x + t • Pi.single i 1 ∈ nonnegOrthant V := fun j ↦ by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; simp [add_nonneg (hx j) ht]
  · simp [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hji, hx j]

private lemma deriv_nonpos_of_nonpos_Ioi {g : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt g d 0)
    (hg0 : g 0 = 0) (hnonpos : ∀ t : ℝ, 0 < t → g t ≤ 0) : d ≤ 0 := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    simpa [smul_eq_mul, zero_add] using hd.tendsto_slope_zero_right
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  rw [hg0, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.out.le) (hnonpos t ht.out)

/-- First-order variational optimality on `unitSphereL2Nonneg V`: for a real symmetric entrywise
nonnegative order-`r` (`2 ≤ r`) hypermatrix `A`, every maximizer `x` of `A.eval` on
`unitSphereL2Nonneg V` yields a `Z₂`-eigenpair `(A.eval x, x)`. -/
theorem isZ2Eigenpair_of_isMaxOn_unitSphereL2Nonneg [Fintype V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    {x : V → ℝ} (hx : x ∈ unitSphereL2Nonneg V)
    (hmax : IsMaxOn A.eval (unitSphereL2Nonneg V) x) :
    A.IsZ2Eigenpair (A.eval x) x := by
  classical
  refine ⟨hx.2, funext fun i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  set lam : ℝ := A.eval x
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let e : V → ℝ := Pi.single i 1
  have hderiv_eval : HasDerivAt (fun t : ℝ ↦ A.eval (x + t • e))
      ((r : ℝ) * contract A x i) 0 :=
    hasDerivAt_eval_add_smul_single hr1 hSym x i
  rcases (eval_nonneg hNonneg hx.1).eq_or_lt with hlam0 | hlam_pos
  · have hlam0' : A.eval x = 0 := hlam0.symm
    have hd_nonpos : (r : ℝ) * contract A x i ≤ 0 :=
      deriv_nonpos_of_nonpos_Ioi hderiv_eval (by simp [hlam0']) fun t ht ↦
        (eval_le_mul_sqrt_pow_of_isMaxOn_unitSphereL2Nonneg hr1 hmax
          (add_smul_single_mem_nonnegOrthant_of_nonneg hx.1 i ht.le)).trans_eq
          (by rw [hlam0', zero_mul])
    rw [show lam = 0 from hlam0', zero_mul]
    exact le_antisymm (nonpos_of_mul_nonpos_right hd_nonpos hr_pos)
      (contract_nonneg hNonneg hx.1 i)
  · let H : ℝ → ℝ := fun t ↦
      (A.eval (x + t • e)) ^ 2 - lam ^ 2 * ((x + t • e) ⬝ᵥ (x + t • e)) ^ r
    have hH0 : H 0 = 0 := by simp [H, lam, hx.2]
    have hq_eq (t : ℝ) : (x + t • e) ⬝ᵥ (x + t • e) = 1 + 2 * t * x i + t ^ 2 := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hx.2, e, dotProduct_single, single_dotProduct, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same]
      ring
    have hderiv_q : HasDerivAt (fun t : ℝ ↦ (x + t • e) ⬝ᵥ (x + t • e)) (2 * x i) 0 := by
      simp_rw [hq_eq]
      exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x i))).add
        (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by ring)
    have hderiv_H : HasDerivAt H
        (2 * (r : ℝ) * lam * (contract A x i - lam * x i)) 0 := by
      refine ((hderiv_eval.fun_pow 2).sub ((hderiv_q.fun_pow r).const_mul (lam ^ 2))).congr_deriv
        ?_
      simp only [zero_smul, add_zero, hx.2, one_pow]
      change (2 : ℝ) * lam ^ (2 - 1) * ((r : ℝ) * contract A x i) -
          lam ^ 2 * ((r : ℝ) * 1 * (2 * x i)) =
        2 * (r : ℝ) * lam * (contract A x i - lam * x i)
      ring
    have hH_nonpos : ∀ t : ℝ, x + t • e ∈ nonnegOrthant V → H t ≤ 0 := fun t ht ↦ by
      have hle := eval_le_mul_sqrt_pow_of_isMaxOn_unitSphereL2Nonneg hr1 hmax ht
      have hsq : (A.eval (x + t • e)) ^ 2 ≤
          (lam * (Real.sqrt ((x + t • e) ⬝ᵥ (x + t • e))) ^ r) ^ 2 :=
        pow_le_pow_left₀ (eval_nonneg hNonneg ht) hle 2
      have hrhs : (lam * (Real.sqrt ((x + t • e) ⬝ᵥ (x + t • e))) ^ r) ^ 2 =
          lam ^ 2 * ((x + t • e) ⬝ᵥ (x + t • e)) ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul,
          Real.sq_sqrt (dotProduct_self_nonneg _)]
      exact sub_nonpos.mpr (hsq.trans_eq hrhs)
    have hc_pos : 0 < 2 * (r : ℝ) * lam := by positivity
    rcases (hx.1 i).eq_or_lt with hxi0 | hxi_pos
    · have hd_nonpos := deriv_nonpos_of_nonpos_Ioi hderiv_H hH0 fun t ht ↦
        hH_nonpos t (add_smul_single_mem_nonnegOrthant_of_nonneg hx.1 i ht.le)
      rw [← hxi0, mul_zero, sub_zero] at hd_nonpos
      rw [← hxi0, mul_zero]
      exact le_antisymm (nonpos_of_mul_nonpos_right hd_nonpos hc_pos)
        (contract_nonneg hNonneg hx.1 i)
    · have hloc : IsLocalMax H 0 := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hxi_pos) hxi_pos)
          fun t ht ↦ ?_
        have ht_mem : x + t • e ∈ nonnegOrthant V := fun j ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
          by_cases hji : j = i
          · subst hji; simp only [Pi.single_eq_same, mul_one]; linarith [ht.1]
          · simp [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hji, hx.1 j]
        rw [hH0]
        exact hH_nonpos t ht_mem
      have hd0 := hloc.hasDerivAt_eq_zero hderiv_H
      have hsub0 : contract A x i - lam * x i = 0 :=
        (mul_eq_zero.mp hd0).resolve_left hc_pos.ne'
      linarith

/-- Every real symmetric entrywise nonnegative order-`r` (`2 ≤ r`) hypermatrix on a nonempty finite
index type admits a nonnegative `Z₂`-eigenpair `(lam, x)` with `0 ≤ lam` and `x ∈ nonnegOrthant V`.
-/
theorem exists_nonneg_isZ2Eigenpair [Fintype V] [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    ∃ (lam : ℝ) (x : V → ℝ), 0 ≤ lam ∧ x ∈ nonnegOrthant V ∧ A.IsZ2Eigenpair lam x := by
  obtain ⟨x, hx, hmax⟩ := isCompact_unitSphereL2Nonneg.exists_isMaxOn
    unitSphereL2Nonneg_nonempty (continuous_eval A).continuousOn
  exact ⟨A.eval x, x, eval_nonneg hNonneg hx.1, hx.1,
    isZ2Eigenpair_of_isMaxOn_unitSphereL2Nonneg hr hSym hNonneg hx hmax⟩

/-- For a real entrywise nonnegative irreducible order-`r` (`2 ≤ r`) hypermatrix `A`, every
nonnegative Z-eigenvector of `A` lies in the strictly positive orthant `posOrthant V`. -/
theorem mem_posOrthant_of_isZEigenpair_of_isIrreducible [Fintype V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) (hIrr : A.IsIrreducible)
    {lam : ℝ} {x : V → ℝ} (hx : x ∈ nonnegOrthant V) (hz : A.IsZEigenpair lam x) :
    x ∈ posOrthant V := by
  by_contra hnot
  simp only [mem_posOrthant, not_forall, not_lt] at hnot
  obtain ⟨i₀, hi₀_le⟩ := hnot
  have hi₀0 : x i₀ = 0 := le_antisymm hi₀_le (hx i₀)
  have ⟨i₁, hi₁⟩ : ∃ i₁ : V, x i₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hz.1 (funext hall)
  let J : Set V := {i : V | x i = 0}
  have hJ_ne : J.Nonempty := ⟨i₀, hi₀0⟩
  have hJ_univ : J ≠ Set.univ := fun h ↦
    hi₁ (by have : i₁ ∈ J := h ▸ Set.mem_univ i₁; exact this)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
  obtain ⟨m, hm0, hmk, hAm_ne⟩ :=
    (isIrreducible_iff_of_pos (Nat.succ_pos k) A).mp hIrr J hJ_ne hJ_univ
  have hm0_eq : x (m 0) = 0 := hm0
  have hAm_pos : 0 < A m := lt_of_le_of_ne (hNonneg m) (Ne.symm hAm_ne)
  have hprod_pos : 0 < ∏ j : Fin k, x (m j.succ) :=
    Finset.prod_pos fun j _ ↦
      lt_of_le_of_ne (hx (m j.succ)) (Ne.symm (hmk j.succ (Fin.succ_ne_zero j)))
  have hterm_pos : 0 < A (Fin.cons (m 0) (Fin.tail m)) * ∏ j : Fin k, x (Fin.tail m j) := by
    simpa only [Fin.cons_self_tail, Fin.tail] using mul_pos hAm_pos hprod_pos
  have hle_contract :
      A (Fin.cons (m 0) (Fin.tail m)) * ∏ j : Fin k, x (Fin.tail m j) ≤
        contract A x (m 0) :=
    Finset.single_le_sum
      (fun t _ ↦ mul_nonneg (hNonneg _) (Finset.prod_nonneg fun j _ ↦ hx (t j)))
      (Finset.mem_univ (Fin.tail m))
  have hcontract0 : contract A x (m 0) = 0 := by
    have heq := congrFun hz.2 (m 0)
    simp only [Pi.smul_apply, smul_eq_mul, hm0_eq, mul_zero] at heq
    exact heq
  linarith

/-- Chang–Pearson–Zhang positive `Z₂`-eigenpair existence: every real symmetric entrywise
nonnegative irreducible order-`r` (`2 ≤ r`) hypermatrix on a nonempty finite index type admits a
strictly positive `Z₂`-eigenpair `(lam, x)` with `0 ≤ lam` and `x ∈ posOrthant V`. -/
theorem exists_pos_isZ2Eigenpair_of_isIrreducible [Fintype V] [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    (hIrr : A.IsIrreducible) :
    ∃ (lam : ℝ) (x : V → ℝ), 0 ≤ lam ∧ x ∈ posOrthant V ∧ A.IsZ2Eigenpair lam x := by
  obtain ⟨lam, x, hlam, hx, hz⟩ := exists_nonneg_isZ2Eigenpair hr hSym hNonneg
  exact ⟨lam, x, hlam,
    mem_posOrthant_of_isZEigenpair_of_isIrreducible hr hNonneg hIrr hx hz.isZEigenpair, hz⟩

end Z2Existence

/-! ### Section 5: Concrete separation and non-vacuity witnesses -/

section Witnesses

/-- Symmetric nonnegative order-`3` hypermatrix on `Fin 3` with entry `1` on all permutations of
`(0, 0, 1)` and `(1, 2, 2)`, and `0` otherwise. It is weakly irreducible (the mode-collapsed graph
is the connected path `0 - 1 - 2`) yet reducible with `J = {0}`. -/
def weaklyIrredNotIrredWitness : Hypermatrix 3 (Fin 3) ℝ :=
  fun m ↦ by
    classical
    exact if (Finset.univ.filter fun j : Fin 3 ↦ m j = 0).card = 2 ∧
        (Finset.univ.filter fun j : Fin 3 ↦ m j = 1).card = 1 then 1
      else if (Finset.univ.filter fun j : Fin 3 ↦ m j = 1).card = 1 ∧
        (Finset.univ.filter fun j : Fin 3 ↦ m j = 2).card = 2 then 1
      else 0

/-- Definitional unfolding of `Hypermatrix.weaklyIrredNotIrredWitness`. -/
theorem weaklyIrredNotIrredWitness_def :
    weaklyIrredNotIrredWitness = fun m : Fin 3 → Fin 3 ↦ by
      classical
      exact if (Finset.univ.filter fun j : Fin 3 ↦ m j = 0).card = 2 ∧
          (Finset.univ.filter fun j : Fin 3 ↦ m j = 1).card = 1 then (1 : ℝ)
        else if (Finset.univ.filter fun j : Fin 3 ↦ m j = 1).card = 1 ∧
          (Finset.univ.filter fun j : Fin 3 ↦ m j = 2).card = 2 then (1 : ℝ)
        else 0 := rfl

/-- `weaklyIrredNotIrredWitness` is symmetric. -/
theorem isSymmetric_weaklyIrredNotIrredWitness : weaklyIrredNotIrredWitness.IsSymmetric := by
  intro σ m
  classical
  have hcard (v : Fin 3) :
      (Finset.univ.filter fun j : Fin 3 ↦ m (σ j) = v).card =
        (Finset.univ.filter fun j : Fin 3 ↦ m j = v).card := by
    refine Finset.card_bij (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  simp only [weaklyIrredNotIrredWitness, Function.comp_apply, hcard]

/-- `weaklyIrredNotIrredWitness` is entrywise nonnegative. -/
theorem isNonneg_weaklyIrredNotIrredWitness : weaklyIrredNotIrredWitness.IsNonneg := fun m ↦ by
  classical
  dsimp only [weaklyIrredNotIrredWitness]
  split_ifs <;> norm_num

/-- `weaklyIrredNotIrredWitness` is weakly irreducible. -/
theorem isWeaklyIrreducible_weaklyIrredNotIrredWitness :
    weaklyIrredNotIrredWitness.IsWeaklyIrreducible := by
  rw [isWeaklyIrreducible_iff_of_pos (by decide : 0 < 3)]
  intro I hne huniv
  have hval01 : 0 < weaklyIrredNotIrredWitness ![0, 0, 1] := by
    have h1 : (Finset.univ.filter fun j : Fin 3 ↦ (![0, 0, 1] : Fin 3 → Fin 3) j = 0).card = 2 := by
      decide
    have h2 : (Finset.univ.filter fun j : Fin 3 ↦ (![0, 0, 1] : Fin 3 → Fin 3) j = 1).card = 1 := by
      decide
    classical
    simp only [weaklyIrredNotIrredWitness, h1, h2, and_self, ↓reduceIte]
    exact zero_lt_one
  have hval10 : 0 < weaklyIrredNotIrredWitness ![1, 0, 0] := by
    have h1 : (Finset.univ.filter fun j : Fin 3 ↦ (![1, 0, 0] : Fin 3 → Fin 3) j = 0).card = 2 := by
      decide
    have h2 : (Finset.univ.filter fun j : Fin 3 ↦ (![1, 0, 0] : Fin 3 → Fin 3) j = 1).card = 1 := by
      decide
    classical
    simp only [weaklyIrredNotIrredWitness, h1, h2, and_self, ↓reduceIte]
    exact zero_lt_one
  have hval12 : 0 < weaklyIrredNotIrredWitness ![1, 2, 2] := by
    have h0 : (Finset.univ.filter fun j : Fin 3 ↦ (![1, 2, 2] : Fin 3 → Fin 3) j = 0).card = 0 := by
      decide
    have h1 : (Finset.univ.filter fun j : Fin 3 ↦ (![1, 2, 2] : Fin 3 → Fin 3) j = 1).card = 1 := by
      decide
    have h2 : (Finset.univ.filter fun j : Fin 3 ↦ (![1, 2, 2] : Fin 3 → Fin 3) j = 2).card = 2 := by
      decide
    classical
    simp only [weaklyIrredNotIrredWitness, h0, h1, h2, OfNat.zero_ne_ofNat, false_and, ↓reduceIte,
      and_self]
    exact zero_lt_one
  have hval21 : 0 < weaklyIrredNotIrredWitness ![2, 2, 1] := by
    have h0 : (Finset.univ.filter fun j : Fin 3 ↦ (![2, 2, 1] : Fin 3 → Fin 3) j = 0).card = 0 := by
      decide
    have h1 : (Finset.univ.filter fun j : Fin 3 ↦ (![2, 2, 1] : Fin 3 → Fin 3) j = 1).card = 1 := by
      decide
    have h2 : (Finset.univ.filter fun j : Fin 3 ↦ (![2, 2, 1] : Fin 3 → Fin 3) j = 2).card = 2 := by
      decide
    classical
    simp only [weaklyIrredNotIrredWitness, h0, h1, h2, OfNat.zero_ne_ofNat, false_and, ↓reduceIte,
      and_self]
    exact zero_lt_one
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;> by_cases h2 : (2 : Fin 3) ∈ I
  · exfalso; apply huniv; ext x; fin_cases x <;> simp [h0, h1, h2]
  · exact ⟨![1, 2, 2], hval12, h1, 1, h2⟩
  · exact ⟨![0, 0, 1], hval01, h0, 2, h1⟩
  · exact ⟨![0, 0, 1], hval01, h0, 2, h1⟩
  · exact ⟨![1, 0, 0], hval10, h1, 1, h0⟩
  · exact ⟨![1, 0, 0], hval10, h1, 1, h0⟩
  · exact ⟨![2, 2, 1], hval21, h2, 2, h1⟩
  · exfalso; obtain ⟨x, hx⟩ := hne; fin_cases x <;> simp_all

/-- `weaklyIrredNotIrredWitness` is reducible (hence not irreducible), witnessed by `J = {0}`. -/
theorem not_isIrreducible_weaklyIrredNotIrredWitness :
    ¬ weaklyIrredNotIrredWitness.IsIrreducible := by
  rw [isIrreducible_iff, not_not, isReducible_iff]
  refine ⟨by decide, {0}, ⟨0, rfl⟩, fun h ↦ by
    have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Set.mem_univ 1
    exact absurd this (by decide), fun m hm0 hmk ↦ ?_⟩
  have hm0' : m 0 = 0 := hm0
  have hm1' : m 1 ≠ 0 := hmk 1 (by decide)
  have hm2' : m 2 ≠ 0 := hmk 2 (by decide)
  have hcard0 : (Finset.univ.filter fun j : Fin 3 ↦ m j = 0).card = 1 := by
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ m j = 0) = {0} := by
      ext j; fin_cases j <;> simp [hm0', hm1', hm2']
    rw [hfilt]; rfl
  have hne_second : ¬ ((Finset.univ.filter fun j : Fin 3 ↦ m j = 1).card = 1 ∧
      (Finset.univ.filter fun j : Fin 3 ↦ m j = 2).card = 2) := by
    rintro ⟨hc1, hc2⟩
    have hdisj12 : Disjoint (Finset.univ.filter fun j : Fin 3 ↦ m j = 1)
        (Finset.univ.filter fun j : Fin 3 ↦ m j = 2) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
    have hdisj0 : Disjoint (Finset.univ.filter fun j : Fin 3 ↦ m j = 0)
        ((Finset.univ.filter fun j : Fin 3 ↦ m j = 1) ∪
          (Finset.univ.filter fun j : Fin 3 ↦ m j = 2)) :=
      Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ absurd (h0.symm.trans h1) (by decide),
         Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ absurd (h0.symm.trans h2) (by decide)⟩
    have hsum :
        ((Finset.univ.filter fun j : Fin 3 ↦ m j = 0) ∪
          ((Finset.univ.filter fun j : Fin 3 ↦ m j = 1) ∪
            (Finset.univ.filter fun j : Fin 3 ↦ m j = 2))).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj0, Finset.card_union_of_disjoint hdisj12,
        hcard0, hc1, hc2]
    have hle3 : ((Finset.univ.filter fun j : Fin 3 ↦ m j = 0) ∪
        ((Finset.univ.filter fun j : Fin 3 ↦ m j = 1) ∪
          (Finset.univ.filter fun j : Fin 3 ↦ m j = 2))).card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq (by simp)
    omega
  classical
  dsimp only [weaklyIrredNotIrredWitness]
  rw [ite_eq_right (by omega), ite_eq_right hne_second]

/-- Positive irreducibility witness: for `1 ≤ r` and any scalar type with `1 ≠ 0`, the
all-ones hypermatrix `allOnesTensor r V` is Chang–Pearson–Zhang irreducible. -/
theorem isIrreducible_allOnesTensor {r : ℕ} {V R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (hr : 1 ≤ r) :
    (allOnesTensor r V : Hypermatrix r V R).IsIrreducible := by
  classical
  refine (isIrreducible_iff_of_pos hr _).mpr fun J ⟨a, ha⟩ huniv ↦ ?_
  have ⟨b, hb⟩ : ∃ b : V, b ∉ J := by
    by_contra hall
    push Not at hall
    exact huniv (Set.eq_univ_iff_forall.mpr hall)
  refine ⟨fun k ↦ if k = ⟨0, hr⟩ then a else b, ?_, ?_, ?_⟩
  · simp [ha]
  · intro k hk
    simp [hk, hb]
  · simp [one_ne_zero]

/-- Separation witness: there exists a symmetric nonnegative order-`3` hypermatrix on `Fin 3` that
is weakly irreducible yet not irreducible. -/
theorem exists_isWeaklyIrreducible_not_isIrreducible_fin_three :
    ∃ A : Hypermatrix 3 (Fin 3) ℝ,
      A.IsSymmetric ∧ A.IsNonneg ∧ A.IsWeaklyIrreducible ∧ ¬ A.IsIrreducible :=
  ⟨weaklyIrredNotIrredWitness, isSymmetric_weaklyIrredNotIrredWitness,
    isNonneg_weaklyIrredNotIrredWitness, isWeaklyIrreducible_weaklyIrredNotIrredWitness,
    not_isIrreducible_weaklyIrredNotIrredWitness⟩

/-- Positive `Z₁`- and `Z₂`-eigenpair witness on `unitTensor 3 (Fin 2)` at `![1, 0]`. -/
theorem isZ2Eigenpair_unitTensor_three_e0 :
    (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsZ2Eigenpair 1 ![1, 0] :=
  ⟨by simp [dotProduct, Fin.sum_univ_two], funext fun i ↦ by
    rw [contract_unitTensor_apply (by decide)]
    fin_cases i <;> simp⟩

/-- Positive `Z₁`-eigenpair witness on `unitTensor 3 (Fin 2)` at `![1, 0]`. -/
theorem isZ1Eigenpair_unitTensor_three_e0 :
    (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsZ1Eigenpair 1 ![1, 0] :=
  ⟨by simp [Fin.sum_univ_two], isZ2Eigenpair_unitTensor_three_e0.2⟩

/-- Negative Z-eigenpair witness on `unitTensor 3 (Fin 2)` at `![1, 2]`. -/
theorem not_isZEigenpair_unitTensor_three_one_two :
    ¬ (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsZEigenpair 1 ![1, 2] := fun h ↦ by
  have h1 := congrFun h.2 1
  rw [contract_unitTensor_apply (by decide)] at h1
  norm_num at h1

end Witnesses

end Hypermatrix
