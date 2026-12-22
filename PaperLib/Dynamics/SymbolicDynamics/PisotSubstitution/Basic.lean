module

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotMatrix

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.NumberTheory.FrobeniusNumber
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Pisot Substitutions, Primitivity, Fixed Points, and Pure Discrete Spectrum

Foundations under standard Lean axioms for symbolic substitutions `φ : α → List α`, incidence
matrices, irreducible Pisot substitutions, fixed points and uniform recurrence, two-sided
substitution subshifts, pure discrete spectrum, and the Pisot Substitution Conjecture.

## Main declarations

* `applyWord`, `incidenceMatrix`, `count_applyWord_iterate_singleton`,
  `length_applyWord_iterate_singleton_eq_sum`, `IsNonErasing`, `IsPrimitive`, `IsIrreduciblePisot`,
  `IsIrreduciblePisot.isPrimitive`, `IsPrimitive.exists_length_ratio_bound`.
* `PaperLib.SymbolicDynamics.Substitution.renameSubstitution`,
  `PaperLib.SymbolicDynamics.Substitution.map_applyWord_eq_applyWord_renameSubstitution`,
  `PaperLib.SymbolicDynamics.Substitution.incidenceMatrix_renameSubstitution`,
  `PaperLib.SymbolicDynamics.Substitution.isIrreduciblePisot_renameSubstitution`.
* `blockStart`, `IsFixedPoint`, `IsFixedPoint.applyWord_infSlice`,
  `IsFixedPoint.applyWord_iterate_prefix`, `IsProlongableAt`, `prolongFixedPoint`,
  `isFixedPoint_prolongFixedPoint`, `IsPrimitive.isUniformlyRecurrentOneSided_of_isFixedPoint`.
* `substitutionLanguage`, `substitutionSubshift`, `HasPureDiscreteSpectrum`,
  `PisotSubstitutionConjectureFor`, `PisotSubstitutionConjecture`,
  `pisotSubstitutionConjecture_iff_forall_fintype`.
* `pisotSubstitutionConjectureFor_fin_one`, `fibonacciSubstitution`, `twoConstSubstitution`,
  `thueMorseSubstitution` and their primitivity / irreducible-Pisot / spectral witnesses.

## References

* N. Pytheas Fogg, *Substitutions in Dynamics, Arithmetics and Combinatorics* (2002),
  DOI 10.1007/b13861.
* M. Queffélec, *Substitution Dynamical Systems – Spectral Analysis* (2010),
  DOI 10.1007/978-3-642-11212-6.
* M. Baake and U. Grimm, *Aperiodic Order*, vol. 1 (2013), DOI 10.1017/CBO9781139025256.
* Pavol Kebis, Florian Luca, Joel Ouaknine, Andrew Scoones, James Worrell, *Transcendence for
  Pisot Morphic Words over an Algebraic Base*, arXiv:2405.05279 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function Polynomial Set
open scoped Topology

namespace SymbolicDynamics.Substitution

/-! ### 1. Substitutions, Incidence Matrices, Primitivity, and Irreducible Pisot Substitutions -/

section Morphism
variable {α : Type*}

/-- Extension of a letter substitution `φ : α → List α` to a monoid endomorphism of `List α`. -/
def applyWord (φ : α → List α) (w : List α) : List α := w.flatMap φ

theorem applyWord_def (φ : α → List α) (w : List α) : applyWord φ w = w.flatMap φ := rfl

@[simp, grind =] theorem applyWord_nil (φ : α → List α) : applyWord φ [] = [] := rfl

@[grind =] theorem applyWord_singleton (φ : α → List α) (a : α) :
    applyWord φ [a] = φ a := by simp [applyWord_def]

@[simp, grind =] theorem applyWord_cons (φ : α → List α) (a : α) (w : List α) :
    applyWord φ (a :: w) = φ a ++ applyWord φ w := rfl

@[simp, grind =] theorem applyWord_append (φ : α → List α) (w₁ w₂ : List α) :
    applyWord φ (w₁ ++ w₂) = applyWord φ w₁ ++ applyWord φ w₂ := by
  simp [applyWord_def, List.flatMap_append]

/-- Every iterate `(applyWord φ)^[n]` is a monoid homomorphism on `List α`. -/
theorem applyWord_iterate_append (φ : α → List α) (n : ℕ) (w₁ w₂ : List α) :
    (applyWord φ)^[n] (w₁ ++ w₂) = (applyWord φ)^[n] w₁ ++ (applyWord φ)^[n] w₂ := by
  induction n generalizing w₁ w₂ with
  | zero => rfl | succ _ ih => simp only [iterate_succ_apply, applyWord_append, ih]

@[simp] theorem applyWord_iterate_nil (φ : α → List α) (n : ℕ) : (applyWord φ)^[n] [] = [] := by
  induction n with | zero => rfl | succ _ ih => rw [iterate_succ_apply', ih, applyWord_nil]

/-- `applyWord φ` preserves the prefix relation. -/
theorem applyWord_isPrefix_of_isPrefix (φ : α → List α) {u v : List α} (h : u <+: v) :
    applyWord φ u <+: applyWord φ v :=
  let ⟨t, ht⟩ := h; ⟨applyWord φ t, ht ▸ (applyWord_append φ u t).symm⟩

/-- Every iterate `(applyWord φ)^[n]` preserves the contiguous-factor (infix) relation. -/
theorem applyWord_iterate_isInfix_of_isInfix (φ : α → List α) (n : ℕ) {u v : List α}
    (h : u <:+: v) : (applyWord φ)^[n] u <:+: (applyWord φ)^[n] v :=
  let ⟨s, t, hst⟩ := h
  ⟨(applyWord φ)^[n] s, (applyWord φ)^[n] t, by simp only [← hst, applyWord_iterate_append]⟩

/-- A substitution `φ : α → List α` is *non-erasing* if `φ a ≠ []` for every letter `a : α`. -/
def IsNonErasing (φ : α → List α) : Prop := ∀ a : α, φ a ≠ []

theorem isNonErasing_def (φ : α → List α) : IsNonErasing φ = ∀ a : α, φ a ≠ [] := rfl

@[simp, grind =] theorem isNonErasing_iff {φ : α → List α} :
    IsNonErasing φ ↔ ∀ a : α, φ a ≠ [] := Iff.rfl

/-- Every letter image under a non-erasing substitution has positive length. -/
theorem IsNonErasing.length_pos {φ : α → List α} (hφ : IsNonErasing φ) (a : α) :
    0 < (φ a).length := List.length_pos_of_ne_nil (hφ a)

/-- Non-erasing substitutions map nonempty words to nonempty words. -/
theorem IsNonErasing.applyWord_ne_nil {φ : α → List α} (hφ : IsNonErasing φ) {w : List α}
    (hw : w ≠ []) : applyWord φ w ≠ [] := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a _ => rw [applyWord_cons]; exact List.append_ne_nil_of_left_ne_nil (hφ a) _

/-- Iterates of a non-erasing substitution map nonempty words to nonempty words. -/
theorem IsNonErasing.applyWord_iterate_ne_nil {φ : α → List α} (hφ : IsNonErasing φ) (n : ℕ)
    {w : List α} (hw : w ≠ []) : (applyWord φ)^[n] w ≠ [] := by
  induction n with
  | zero => exact hw
  | succ _ ih => rw [iterate_succ_apply']; exact hφ.applyWord_ne_nil ih
end Morphism

section Incidence
variable {α : Type*} [DecidableEq α]

/-- The *incidence matrix* `M_φ : Matrix α α ℕ` of `φ : α → List α`, with `(i, j)`-entry
`(φ i).count j`. -/
def incidenceMatrix (φ : α → List α) : Matrix α α ℕ := Matrix.of fun i j ↦ (φ i).count j

theorem incidenceMatrix_def (φ : α → List α) :
    incidenceMatrix φ = Matrix.of fun i j ↦ (φ i).count j := rfl

@[simp, grind =] theorem incidenceMatrix_apply (φ : α → List α) (i j : α) :
    incidenceMatrix φ i j = (φ i).count j := rfl

private lemma exists_pos_incidenceMatrix_of_isNonErasing {φ : α → List α} (hne : IsNonErasing φ)
    (i : α) : ∃ j : α, 0 < incidenceMatrix φ i j := by
  cases hφi : φ i with
  | nil => exact absurd hφi (hne i)
  | cons c _ => exact ⟨c, List.count_pos_iff.mpr (hφi ▸ List.mem_cons_self ..)⟩
section FinIncidence
variable [Fintype α]
private lemma list_length_eq_sum_count (w : List α) : w.length = ∑ j : α, w.count j := by
  induction w with
  | nil => simp
  | cons a w' ih =>
    rw [List.length_cons, ih]
    have hstep : ∀ j : α, (a :: w').count j = (if j = a then 1 else 0) + w'.count j := fun j ↦ by
      by_cases h : j = a
      · subst h; simp; omega
      · simp [h, Ne.symm h]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega

/-- Letter counts under `applyWord φ` multiply on the right by `incidenceMatrix φ`. -/
theorem count_applyWord (φ : α → List α) (w : List α) (j : α) :
    (applyWord φ w).count j = ∑ i : α, w.count i * (φ i).count j := by
  induction w with
  | nil => simp
  | cons a w' ih =>
    rw [applyWord_cons, List.count_append, ih]
    have hstep : ∀ i : α, (a :: w').count i * (φ i).count j =
        (if i = a then (φ i).count j else 0) + w'.count i * (φ i).count j := fun i ↦ by
      by_cases h : i = a
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Occurrences of `j` in `(applyWord φ)^[n] [i]` equal `(incidenceMatrix φ ^ n) i j`. -/
theorem count_applyWord_iterate_singleton (φ : α → List α) (n : ℕ) (i j : α) :
    ((applyWord φ)^[n] [i]).count j = (incidenceMatrix φ ^ n) i j := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply, List.count_singleton, beq_iff_eq]
  | succ _ ih =>
    rw [iterate_succ_apply', count_applyWord, pow_succ, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ih k, incidenceMatrix_apply]

/-- The length of `(applyWord φ)^[n] [i]` equals the `i`-th row sum of `(incidenceMatrix φ) ^ n`. -/
theorem length_applyWord_iterate_singleton_eq_sum (φ : α → List α) (n : ℕ) (i : α) :
    ((applyWord φ)^[n] [i]).length = ∑ j : α, (incidenceMatrix φ ^ n) i j := by
  rw [list_length_eq_sum_count]
  exact Finset.sum_congr rfl fun j _ ↦ count_applyWord_iterate_singleton φ n i j

/-- A substitution `φ : α → List α` is *primitive* if it is non-erasing and its integer incidence
matrix is primitive (`Matrix.IsPrimitive`). -/
def IsPrimitive (φ : α → List α) : Prop :=
  IsNonErasing φ ∧ ((incidenceMatrix φ).map (Nat.cast : ℕ → ℤ)).IsPrimitive

theorem isPrimitive_def (φ : α → List α) :
    IsPrimitive φ =
      (IsNonErasing φ ∧ ((incidenceMatrix φ).map (Nat.cast : ℕ → ℤ)).IsPrimitive) := rfl

@[simp, grind =] theorem isPrimitive_iff {φ : α → List α} :
    IsPrimitive φ ↔
      IsNonErasing φ ∧ ((incidenceMatrix φ).map (Nat.cast : ℕ → ℤ)).IsPrimitive := Iff.rfl

/-- Entrywise power-positivity characterization of `IsPrimitive`. -/
theorem isPrimitive_iff_exists_pow_pos {φ : α → List α} :
    IsPrimitive φ ↔ IsNonErasing φ ∧ ∃ k > 0, ∀ i j : α, 0 < (incidenceMatrix φ ^ k) i j := by
  rw [isPrimitive_iff, Matrix.isPrimitive_map_natCast_iff_exists_isStrictlyPositive]
  simp only [Matrix.isStrictlyPositive_iff]

/-- Every primitive substitution is non-erasing. -/
theorem IsPrimitive.isNonErasing {φ : α → List α} (h : IsPrimitive φ) : IsNonErasing φ := h.1

/-- **Uniform length-ratio bound**: for any primitive substitution `φ`, there exists `c₀ > 0` such
that `|(applyWord φ)^[n] [a]| ≤ c₀ * |(applyWord φ)^[n] [b]|` for all `n : ℕ` and `a, b : α`. -/
theorem IsPrimitive.exists_length_ratio_bound {φ : α → List α} (h : IsPrimitive φ) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ (n : ℕ) (a b : α),
      ((applyWord φ)^[n] [a]).length ≤ c₀ * ((applyWord φ)^[n] [b]).length := by
  obtain ⟨hne, K, _, hK⟩ := isPrimitive_iff_exists_pow_pos.mp h
  let L := (Finset.range (K + 1)).sup fun m ↦
    Finset.univ.sup fun a : α ↦ ((applyWord φ)^[m] [a]).length
  have hleL : ∀ m ≤ K, ∀ x : α, ((applyWord φ)^[m] [x]).length ≤ max L 1 := fun m hm x ↦
    ((Finset.le_sup (f := fun y : α ↦ ((applyWord φ)^[m] [y]).length) (Finset.mem_univ x)).trans
      (Finset.le_sup (f := fun r ↦ Finset.univ.sup fun y : α ↦ ((applyWord φ)^[r] [y]).length)
        (Finset.mem_range.mpr (by omega)))).trans (le_max_left L 1)
  refine ⟨max L 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right L 1), fun n a b ↦ ?_⟩
  by_cases hn : n ≤ K
  · exact (hleL n hn a).trans (Nat.le_mul_of_pos_right _
      (List.length_pos_of_ne_nil (hne.applyWord_iterate_ne_nil n (List.cons_ne_nil b []))))
  · rw [length_applyWord_iterate_singleton_eq_sum, length_applyWord_iterate_singleton_eq_sum,
      show incidenceMatrix φ ^ n = incidenceMatrix φ ^ K * incidenceMatrix φ ^ (n - K) by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)], Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hak : (incidenceMatrix φ ^ K) a k ≤ max L 1 := by
      have h1 := Finset.single_le_sum (f := fun c ↦ (incidenceMatrix φ ^ K) a c)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      rw [← length_applyWord_iterate_singleton_eq_sum] at h1; exact h1.trans (hleL K le_rfl a)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hak.trans (Nat.le_mul_of_pos_right _ (hK b k)))

/-- A substitution `φ : α → List α` is *irreducible Pisot* if it is non-erasing, the rational
characteristic polynomial of `incidenceMatrix φ` is irreducible in `ℚ[X]`, and its integer
incidence matrix is a Pisot matrix (`Matrix.IsPisotMatrix`). -/
def IsIrreduciblePisot (φ : α → List α) : Prop :=
  IsNonErasing φ ∧
    Irreducible ((incidenceMatrix φ).map (Nat.cast : ℕ → ℚ)).charpoly ∧
    ((incidenceMatrix φ).map (Nat.cast : ℕ → ℤ)).IsPisotMatrix

theorem isIrreduciblePisot_def (φ : α → List α) :
    IsIrreduciblePisot φ =
      (IsNonErasing φ ∧
        Irreducible ((incidenceMatrix φ).map (Nat.cast : ℕ → ℚ)).charpoly ∧
        ((incidenceMatrix φ).map (Nat.cast : ℕ → ℤ)).IsPisotMatrix) := rfl

@[simp, grind =] theorem isIrreduciblePisot_iff {φ : α → List α} :
    IsIrreduciblePisot φ ↔
      IsNonErasing φ ∧
        Irreducible ((incidenceMatrix φ).map (Nat.cast : ℕ → ℚ)).charpoly ∧
        ((incidenceMatrix φ).map (Nat.cast : ℕ → ℤ)).IsPisotMatrix := Iff.rfl
end FinIncidence
end Incidence

end SymbolicDynamics.Substitution

namespace PaperLib.SymbolicDynamics.Substitution

open _root_.SymbolicDynamics.Substitution

variable {α β : Type*}

/-- Transport a substitution along an equivalence of alphabets, relabeling the input
and every letter of its image. -/
def renameSubstitution (e : α ≃ β) (φ : α → List α) (b : β) : List β :=
  (φ (e.symm b)).map e

/-- Relabeling the substituted word gives the same word as applying the transported
substitution to the relabeled word. -/
theorem map_applyWord_eq_applyWord_renameSubstitution (e : α ≃ β) (φ : α → List α)
    (w : List α) :
    (applyWord φ w).map e = applyWord (renameSubstitution e φ) (w.map e) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [renameSubstitution, ih]

/-- Relabeling a substitution reindexes both coordinates of its incidence matrix. -/
theorem incidenceMatrix_renameSubstitution [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (φ : α → List α) :
    incidenceMatrix (renameSubstitution e φ) = Matrix.reindex e e (incidenceMatrix φ) := by
  ext b c
  simp only [incidenceMatrix_apply, renameSubstitution, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  simpa only [e.apply_symm_apply] using
    List.count_map_of_injective (φ (e.symm b)) e e.injective (e.symm c)

/-- Transport along an equivalence of finite alphabets preserves the irreducible
Pisot property. -/
theorem isIrreduciblePisot_renameSubstitution [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {φ : α → List α}
    (hφ : IsIrreduciblePisot φ) : IsIrreduciblePisot (renameSubstitution e φ) := by
  have hmat := incidenceMatrix_renameSubstitution e φ
  obtain ⟨hne, hirr, t, ht, hmult, hother⟩ := hφ
  refine ⟨fun b ↦ by simpa [renameSubstitution] using hne (e.symm b), ?_, t, ht, ?_, ?_⟩
  · simpa only [hmat, ← Matrix.reindex_map, Matrix.charpoly_reindex] using hirr
  · simpa only [hmat, ← Matrix.reindex_map, Matrix.charpoly_reindex] using hmult
  · simpa only [hmat, ← Matrix.reindex_map, Matrix.charpoly_reindex] using hother

end PaperLib.SymbolicDynamics.Substitution

namespace SymbolicDynamics.Substitution

/-! ### 2. Complex Power-Trace Identity and Primitivity of Irreducible Pisot Substitutions -/

section IrreduciblePisotPrimitive

private lemma fromBlocks_zero₂₁_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {R : Type*} [CommRing R] (A : Matrix m m R) (B : Matrix m n R)
    (D : Matrix n n R) (k : ℕ) :
    ∃ Bk : Matrix m n R, (Matrix.fromBlocks A B (0 : Matrix n m R) D) ^ k =
      Matrix.fromBlocks (A ^ k) Bk 0 (D ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp [Matrix.fromBlocks_one]⟩
  | succ k ih =>
    rcases ih with ⟨Bk, hBk⟩
    exact ⟨A ^ k * B + Bk * D, by rw [pow_succ, hBk, Matrix.fromBlocks_multiply]; simp [pow_succ]⟩

private lemma toMatrix_pow_eq {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module ℂ V] (b : Module.Basis ι ℂ V) (f : Module.End ℂ V) (m : ℕ) :
    LinearMap.toMatrix b b (f ^ m) = (LinearMap.toMatrix b b f) ^ m := by
  induction m with
  | zero => simp [LinearMap.toMatrix_one]
  | succ _ ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]

private lemma trace_pow_eq_sum_roots_pow_fin :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ),
      (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := by
  intro n; induction n with
  | zero => intro _ _; simp [Matrix.trace, Matrix.charpoly_isEmpty]
  | succ n ih =>
    intro A m; let V := Fin (n + 1) → ℂ; let f : Module.End ℂ V := A.mulVecLin
    have : Nontrivial V := Module.finrank_pos_iff (R := ℂ).mp (by simp [V])
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_mem, hv0⟩ := hμ.exists_hasEigenvector
    have hfv : f v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    let L : Submodule ℂ V := Submodule.span ℂ {v}; obtain ⟨K, hLK⟩ := Submodule.exists_isCompl L
    have hKdim : Module.finrank ℂ K = n := by
      have := Submodule.finrank_add_eq_of_isCompl hLK
      have : Module.finrank ℂ L = 1 := finrank_span_singleton hv0
      have : Module.finrank ℂ V = n + 1 := by simp [V]
      omega
    let lMap : ℂ →ₗ[ℂ] L :=
      { toFun := fun c ↦ ⟨c • v, Submodule.smul_mem L c (Submodule.subset_span rfl)⟩
        map_add' := fun _ _ ↦ by ext _; simp [add_smul]
        map_smul' := fun _ _ ↦ by ext _; simp [mul_smul] }
    let eL : ℂ ≃ₗ[ℂ] L := LinearEquiv.ofBijective lMap
      ⟨fun _ _ h ↦ smul_left_injective ℂ hv0 (congrArg Subtype.val h),
       fun ⟨_, hw⟩ ↦ let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw; ⟨c, Subtype.ext hc⟩⟩
    let b : Module.Basis (Fin 1 ⊕ Fin n) ℂ V :=
      (((Module.Basis.singleton (Fin 1) ℂ).map eL).prod
        (Module.finBasisOfFinrankEq ℂ K hKdim)).map (Submodule.prodEquivOfIsCompl L K hLK)
    have hb0 : b (Sum.inl 0) = v := by
      rw [show b (Sum.inl 0) = Submodule.prodEquivOfIsCompl L K hLK (eL 1, 0) by simp [b]]
      change (L.subtype.coprod K.subtype) (lMap 1, 0) = v; simp [lMap]
    let M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ := LinearMap.toMatrix b b f
    have hcol : ∀ i, M i (Sum.inl 0) = match i with | Sum.inl _ => μ | Sum.inr _ => 0 := fun i ↦ by
      change LinearMap.toMatrix b b f i (Sum.inl 0) = _
      rw [LinearMap.toMatrix_apply, hb0, hfv, map_smul, smul_apply, smul_eq_mul,
        ← hb0, b.repr_self, Finsupp.single_apply]
      cases i with | inl j => fin_cases j; simp | inr _ => simp
    let A₁₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ ↦ μ
    let B := M.toBlocks₁₂; let D := M.toBlocks₂₂
    have hM_eq : M = Matrix.fromBlocks A₁₁ B 0 D := by
      rw [← Matrix.fromBlocks_toBlocks M]; congr 1
      · ext i j; fin_cases i; fin_cases j; exact hcol (Sum.inl 0)
      · ext i j; fin_cases j; exact hcol (Sum.inr i)
    have hA_trace : (A ^ m).trace = (M ^ m).trace := by
      have h1 : (A ^ m).trace = LinearMap.trace ℂ V (f ^ m) := by
        rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (n + 1))), toMatrix_pow_eq]
        simp [f]
      rw [h1, LinearMap.trace_eq_matrix_trace ℂ b, toMatrix_pow_eq]
    have hA_char : A.charpoly = M.charpoly :=
      (Matrix.charpoly_mulVecLin A).symm.trans (LinearMap.charpoly_toMatrix f b).symm
    obtain ⟨_, hMpow⟩ := fromBlocks_zero₂₁_pow A₁₁ B D m
    have htr : (M ^ m).trace = μ ^ m + (D ^ m).trace := by
      rw [hM_eq, hMpow]
      simp [A₁₁, Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.diagonal_pow]
    have hroots : M.charpoly.roots = μ ::ₘ D.charpoly.roots := by
      rw [hM_eq, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal, Fin.prod_univ_one,
        roots_mul (mul_ne_zero (X_sub_C_ne_zero μ) D.charpoly_monic.ne_zero),
        roots_X_sub_C, Multiset.singleton_add]
    rw [hA_trace, htr, hA_char, hroots, Multiset.map_cons, Multiset.sum_cons, ih D m]

private lemma trace_pow_eq_sum_roots_pow_complex {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (m : ℕ) : (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := by
  let e := Fintype.equivFin α; let B := Matrix.reindex e e A
  have hpow : B ^ m = Matrix.reindex e e (A ^ m) := by
    induction m with
    | zero => ext i j; simp [B, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    | succ _ ih =>
      rw [pow_succ, ih, pow_succ]; ext i j
      simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Fintype.sum_equiv e _ _ fun _ ↦ by simp).symm
  have htr : (A ^ m).trace = (B ^ m).trace := by
    rw [hpow, Matrix.trace, Matrix.trace]
    exact Fintype.sum_equiv e _ _ fun _ ↦ by
      simp [Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [htr, trace_pow_eq_sum_roots_pow_fin (Fintype.card α) B m, Matrix.charpoly_reindex]

private lemma exists_pow_pos_of_irreducible_charpoly {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℕ} (hrow : ∀ i : α, ∃ j : α, 0 < M i j)
    (hirr : Irreducible (M.map (Nat.cast : ℕ → ℚ)).charpoly) :
    ∀ u v : α, ∃ n > 0, 0 < (M ^ n) u v := by
  classical
  have hreach : ∀ u v : α, ∃ n : ℕ, 0 < (M ^ n) u v := fun u v ↦ by
    let S : Set α := {j : α | ∃ n : ℕ, 0 < (M ^ n) u j}; have huS : u ∈ S := ⟨0, by simp⟩
    have hclosed : ∀ j ∈ S, ∀ k : α, k ∉ S → M j k = 0 := fun j ⟨n, hn⟩ k hk ↦ by
      by_contra hne; refine hk ⟨n + 1, ?_⟩; rw [pow_succ, Matrix.mul_apply]
      exact lt_of_lt_of_le (Nat.mul_pos hn (Nat.pos_of_ne_zero hne))
        (Finset.single_le_sum (f := fun r ↦ (M ^ n) u r * M r k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    by_contra hvS
    let e : α ≃ {x // x ∈ S} ⊕ {x // x ∉ S} := (Equiv.sumCompl (· ∈ S)).symm
    let MQ : Matrix α α ℚ := M.map (Nat.cast : ℕ → ℚ); let N := Matrix.reindex e e MQ
    have hN12 : N.toBlocks₁₂ = 0 := by
      ext j k; change MQ (e.symm (Sum.inl j)) (e.symm (Sum.inr k)) = 0
      simp only [e, Equiv.symm_symm, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, MQ,
        Matrix.map_apply, hclosed j.val j.property k.val k.property, Nat.cast_zero]
    have hfac : MQ.charpoly = N.toBlocks₁₁.charpoly * N.toBlocks₂₂.charpoly := by
      rw [← Matrix.charpoly_reindex e MQ]; change N.charpoly = _
      conv_lhs => rw [show N = Matrix.fromBlocks N.toBlocks₁₁ 0 N.toBlocks₂₁ N.toBlocks₂₂ by
        rw [← hN12, Matrix.fromBlocks_toBlocks]]
      simp only [Matrix.charpoly, Matrix.charmatrix_fromBlocks, Matrix.map_zero _ C_0, neg_zero,
        Matrix.det_fromBlocks_zero₁₂]
    have : Nonempty {x // x ∈ S} := ⟨⟨u, huS⟩⟩; have : Nonempty {x // x ∉ S} := ⟨⟨v, hvS⟩⟩
    rcases hirr.isUnit_or_isUnit hfac with h1 | h2
    · exact absurd (natDegree_eq_zero_of_isUnit h1)
        (by rw [Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_ne_zero)
    · exact absurd (natDegree_eq_zero_of_isUnit h2)
        (by rw [Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_ne_zero)
  intro u v; obtain ⟨w, hw⟩ := hrow u; obtain ⟨n, hn⟩ := hreach w v
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩; rw [pow_succ', Matrix.mul_apply]
  exact lt_of_lt_of_le (Nat.mul_pos hw hn)
    (Finset.single_le_sum (f := fun k ↦ M u k * (M ^ n) k v)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w))

private lemma eventually_trace_pow_pos_of_pisot {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℕ} (hpisot : (M.map (Nat.cast : ℕ → ℤ)).IsPisotMatrix) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, 0 < (M ^ m).trace := by
  obtain ⟨β, hβ1, hmult, hother⟩ := hpisot
  let Mℤ := M.map (Nat.cast : ℕ → ℤ); let Mℝ := Mℤ.map (Int.cast : ℤ → ℝ)
  let Mℂ := M.map (Nat.cast : ℕ → ℂ)
  have hMℂ_eq : Mℤ.map (Int.cast : ℤ → ℂ) = Mℂ := by ext _ _; simp [Mℤ, Mℂ]
  have hMℂ_char : Mℂ.charpoly = Mℝ.charpoly.map (algebraMap ℝ ℂ) := by
    rw [show Mℂ = Mℝ.map (algebraMap ℝ ℂ) by ext _ _; simp [Mℂ, Mℝ, Mℤ], Matrix.charpoly_map]
  have hβ_root_R : Mℝ.charpoly.IsRoot β :=
    (rootMultiplicity_pos Mℝ.charpoly_monic.ne_zero).mp (by rw [hmult]; exact zero_lt_one)
  have hβ_mem : (β : ℂ) ∈ Mℂ.charpoly.roots := by
    rw [mem_roots Mℂ.charpoly_monic.ne_zero, hMℂ_char, IsRoot.def, eval_map_algebraMap]
    simpa [IsRoot.def.mp hβ_root_R] using aeval_algebraMap_apply ℂ β Mℝ.charpoly
  let R := Mℂ.charpoly.roots.erase (β : ℂ)
  have hroots_eq : Mℂ.charpoly.roots = (β : ℂ) ::ₘ R := (Multiset.cons_erase hβ_mem).symm
  have hR_card : R.card ≤ Fintype.card α := (Multiset.card_le_card (Multiset.erase_le _ _)).trans <|
    (card_roots' _).trans_eq (Matrix.charpoly_natDegree_eq_dim Mℂ)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hβ1).eventually
    (eventually_gt_atTop (Fintype.card α : ℝ)))
  refine ⟨M₀, fun m hm ↦ ?_⟩
  have htr_re : ((Mℂ ^ m).trace).re = ((M ^ m).trace : ℝ) := by
    have hpow : Mℂ ^ m = (M ^ m).map (Nat.cast : ℕ → ℂ) := by
      simpa [RingHom.mapMatrix_apply] using (map_pow (Nat.castRingHom ℂ).mapMatrix M m).symm
    rw [hpow, Matrix.trace, Matrix.trace, Complex.re_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.diag]
  have hsum_re : ∀ S : Multiset ℂ, (∀ z ∈ S, (-1 : ℝ) ≤ (z ^ m).re) →
      -(S.card : ℝ) ≤ ((S.map (· ^ m)).sum).re := fun S ↦ by
    induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hS; rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
        Multiset.sum_cons, Complex.add_re]
      linarith [hS a (Multiset.mem_cons_self a s), ih fun z hz ↦ hS z (Multiset.mem_cons_of_mem hz)]
  have hR_lb : -(R.card : ℝ) ≤ ((R.map (· ^ m)).sum).re := hsum_re R fun z hz ↦ by
    by_cases hzb : z = (β : ℂ)
    · subst hzb; rw [← Complex.ofReal_pow, Complex.ofReal_re]
      linarith [pow_nonneg (zero_lt_one.trans hβ1).le m]
    · have hpow_le : ‖z ^ m‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z)
          (hother z (hMℂ_eq.symm ▸ Multiset.erase_subset _ _ hz) hzb).le
      linarith [(abs_le.mp (Complex.abs_re_le_norm (z ^ m))).1]
  have htr_pos : (0 : ℝ) < ((M ^ m).trace : ℝ) := by
    rw [← htr_re, trace_pow_eq_sum_roots_pow_complex, hroots_eq, Multiset.map_cons,
      Multiset.sum_cons, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    have : (R.card : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr hR_card
    linarith [hM₀ m hm]
  exact_mod_cast htr_pos

/-- **Primitivity of irreducible Pisot substitutions**: every irreducible Pisot substitution
`φ : α → List α` is primitive (`IsPrimitive φ`). -/
theorem IsIrreduciblePisot.isPrimitive {α : Type*} [Fintype α] [DecidableEq α] {φ : α → List α}
    (h : IsIrreduciblePisot φ) : IsPrimitive φ := by
  classical
  obtain ⟨hne, hirr, hpisot⟩ := h; let M := incidenceMatrix φ
  have hnonempty : Nonempty α := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hirr.not_isUnit (by rw [Matrix.charpoly_isEmpty]; exact isUnit_one)
  have hconn := exists_pow_pos_of_irreducible_charpoly
    (exists_pos_incidenceMatrix_of_isNonErasing hne) hirr
  obtain ⟨M₀, hM₀⟩ := eventually_trace_pow_pos_of_pisot hpisot; obtain ⟨i₀⟩ := hnonempty
  have hmul_pos : ∀ {x y z : α} {a b : ℕ}, 0 < (M ^ a) x y → 0 < (M ^ b) y z →
      0 < (M ^ (a + b)) x z := fun {x y z a b} ha hb ↦ by
    rw [pow_add, Matrix.mul_apply]
    exact lt_of_lt_of_le (Nat.mul_pos ha hb)
      (Finset.single_le_sum (f := fun k ↦ (M ^ a) x k * (M ^ b) k z)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y))
  let S₀ : Set ℕ := {n : ℕ | 0 < n ∧ 0 < (M ^ n) i₀ i₀}; let p := Nat.setGcd S₀
  have hp_pos : 0 < p := by
    obtain ⟨n₀, hn₀_pos, hn₀⟩ := hconn i₀ i₀
    exact Nat.pos_of_ne_zero fun hp0 ↦
      hn₀_pos.ne' (zero_dvd_iff.mp (hp0 ▸ Nat.setGcd_dvd_of_mem ⟨hn₀_pos, hn₀⟩))
  have hp_dvd_diag : ∀ (j : α) (r : ℕ), 0 < (M ^ r) j j → p ∣ r := fun j r hr ↦ by
    obtain ⟨a, ha_pos, ha⟩ := hconn i₀ j; obtain ⟨b, _, hb⟩ := hconn j i₀
    have hab : a + b ∈ S₀ := ⟨Nat.add_pos_left ha_pos b, hmul_pos ha hb⟩
    have harb : a + r + b ∈ S₀ := ⟨by omega, hmul_pos (hmul_pos ha hr) hb⟩
    have h2 : p ∣ (a + b) + r := by
      simpa [Nat.add_assoc, Nat.add_comm r b] using Nat.setGcd_dvd_of_mem harb
    exact (Nat.dvd_add_right (Nat.setGcd_dvd_of_mem hab)).mp h2
  have hp_eq_one : p = 1 := by
    by_contra hp1; have hp2 : 2 ≤ p := by omega
    let m := M₀ * p + 1
    have htr : 0 < (M ^ m).trace := hM₀ m (by have := Nat.le_mul_of_pos_right M₀ hp_pos; omega)
    have hex : ∃ j : α, 0 < (M ^ m) j j := by
      by_contra! hall
      have h0 : (M ^ m).trace = 0 := Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
      omega
    obtain ⟨j, hj⟩ := hex
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one
      ((Nat.dvd_add_right (dvd_mul_left p M₀)).mp (hp_dvd_diag j m hj))) (by omega)
  obtain ⟨N₁, hN₁⟩ := Nat.exists_mem_closure_of_ge S₀
  have hclosure_sub : ∀ m ∈ AddSubmonoid.closure S₀, 0 < m → m ∈ S₀ := by
    let T : AddSubmonoid ℕ :=
      { carrier := {n : ℕ | n = 0 ∨ n ∈ S₀}, zero_mem' := Or.inl rfl
        add_mem' := fun {x y} hx hy ↦ by
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact Or.inl rfl
          · simpa using Or.inr hy
          · simpa using Or.inr hx
          · exact Or.inr ⟨Nat.add_pos_left hx.1 y, hmul_pos hx.2 hy.2⟩ }
    have hle : AddSubmonoid.closure S₀ ≤ T := AddSubmonoid.closure_le.mpr fun _ hx ↦ Or.inr hx
    intro m hm hmpos; rcases hle hm with rfl | hmS
    · omega
    · exact hmS
  have hdiag_ge : ∀ m ≥ max N₁ 1, 0 < (M ^ m) i₀ i₀ := fun m hm ↦
    (hclosure_sub m (hN₁ m ((le_max_left N₁ 1).trans hm)
      (by rw [show Nat.setGcd S₀ = 1 from hp_eq_one]; exact one_dvd m))
      (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₁ 1).trans hm))).2
  choose a _ ha using fun u : α ↦ hconn u i₀; choose b _ hb using fun v : α ↦ hconn i₀ v
  let A := Finset.univ.sup a; let B := Finset.univ.sup b; let K := A + max N₁ 1 + B
  refine isPrimitive_iff_exists_pow_pos.mpr ⟨hne, K, by omega, fun u v ↦ ?_⟩
  have hau : a u ≤ A := Finset.le_sup (Finset.mem_univ u)
  have hbv : b v ≤ B := Finset.le_sup (Finset.mem_univ v)
  let m := K - a u - b v; rw [show K = a u + m + b v by omega]
  exact hmul_pos (hmul_pos (ha u) (hdiag_ge m (by omega))) (hb v)
end IrreduciblePisotPrimitive

/-! ### 3. Fixed Points, Uniform Recurrence, and Prolongable Substitutions -/

section FixedPoints
open InfiniteWord
variable {α : Type*}

/-- Starting index in `u` of the `n`-th substituted block `φ (u n)`. -/
def blockStart (φ : α → List α) (u : ℕ → α) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (φ (u i)).length

theorem blockStart_def (φ : α → List α) (u : ℕ → α) (n : ℕ) :
    blockStart φ u n = ∑ i ∈ Finset.range n, (φ (u i)).length := rfl

@[simp, grind =] theorem blockStart_zero (φ : α → List α) (u : ℕ → α) :
    blockStart φ u 0 = 0 := rfl

@[simp, grind =] theorem blockStart_succ (φ : α → List α) (u : ℕ → α) (n : ℕ) :
    blockStart φ u (n + 1) = blockStart φ u n + (φ (u n)).length := by
  simp [blockStart_def, Finset.sum_range_succ]

/-- A one-sided infinite word `u : ℕ → α` is a *fixed point* of `φ : α → List α` if for every
`n : ℕ`, `infSlice u (blockStart φ u n) (φ (u n)).length = φ (u n)`. -/
def IsFixedPoint (φ : α → List α) (u : ℕ → α) : Prop :=
  ∀ n : ℕ, infSlice u (blockStart φ u n) (φ (u n)).length = φ (u n)

theorem isFixedPoint_def (φ : α → List α) (u : ℕ → α) :
    IsFixedPoint φ u = ∀ n : ℕ, infSlice u (blockStart φ u n) (φ (u n)).length = φ (u n) := rfl

@[simp, grind =] theorem isFixedPoint_iff {φ : α → List α} {u : ℕ → α} :
    IsFixedPoint φ u ↔ ∀ n : ℕ, infSlice u (blockStart φ u n) (φ (u n)).length = φ (u n) := Iff.rfl

/-- Applying `applyWord φ` to the length-`N` prefix of a fixed point `u` yields the prefix of `u`
of length `blockStart φ u N`. -/
theorem IsFixedPoint.applyWord_infSlice {φ : α → List α} {u : ℕ → α} (hu : IsFixedPoint φ u)
    (N : ℕ) : applyWord φ (infSlice u 0 N) = infSlice u 0 (blockStart φ u N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [infSlice_add, zero_add, infSlice_one, applyWord_append, applyWord_singleton, ih,
      blockStart_succ, infSlice_add, zero_add, hu N]

private lemma isFixedPoint_applyWord_iterate_infSlice {φ : α → List α} {u : ℕ → α}
    (hu : IsFixedPoint φ u) (k N : ℕ) :
    (applyWord φ)^[k] (infSlice u 0 N) = infSlice u 0 ((blockStart φ u)^[k] N) := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hu.applyWord_infSlice]

/-- Every iterate `(applyWord φ)^[k] [u 0]` occurs as an initial prefix of any fixed point `u`. -/
theorem IsFixedPoint.applyWord_iterate_prefix {φ : α → List α} {u : ℕ → α}
    (hu : IsFixedPoint φ u) (k : ℕ) :
    infSlice u 0 (((applyWord φ)^[k] [u 0]).length) = (applyWord φ)^[k] [u 0] := by
  have h := isFixedPoint_applyWord_iterate_infSlice hu k 1; rw [infSlice_one] at h
  rw [show ((applyWord φ)^[k] [u 0]).length = (blockStart φ u)^[k] 1 by rw [h, length_infSlice], h]

private lemma isFixedPoint_infSlice_block_iterate {φ : α → List α} {u : ℕ → α}
    (hu : IsFixedPoint φ u) (k a : ℕ) :
    (blockStart φ u)^[k] (a + 1) = (blockStart φ u)^[k] a + ((applyWord φ)^[k] [u a]).length ∧
      infSlice u ((blockStart φ u)^[k] a) (((applyWord φ)^[k] [u a]).length) =
        (applyWord φ)^[k] [u a] := by
  have h1 := isFixedPoint_applyWord_iterate_infSlice hu k (a + 1)
  rw [infSlice_add, zero_add, infSlice_one, applyWord_iterate_append,
    isFixedPoint_applyWord_iterate_infSlice hu k a] at h1
  have hlen : (blockStart φ u)^[k] (a + 1) =
      (blockStart φ u)^[k] a + ((applyWord φ)^[k] [u a]).length := by
    simpa [List.length_append, length_infSlice] using (congrArg List.length h1).symm
  refine ⟨hlen, ?_⟩; rw [hlen, infSlice_add, zero_add] at h1
  exact (List.append_cancel_left h1).symm

/-- **Uniform recurrence of primitive substitution fixed points**: every one-sided fixed point `u`
of a primitive substitution `φ` is uniformly recurrent. -/
theorem IsPrimitive.isUniformlyRecurrentOneSided_of_isFixedPoint [Fintype α] [DecidableEq α]
    {φ : α → List α} (hprim : IsPrimitive φ) {u : ℕ → α} (hu : IsFixedPoint φ u) :
    IsUniformlyRecurrentOneSided u := by
  classical
  by_cases hsub : Subsingleton α
  · intro w ⟨i₀, hi₀⟩; refine ⟨w.length, fun j ↦ ⟨j, le_rfl, le_rfl, ?_⟩⟩; rw [← hi₀]
    exact List.ext_getElem (by simp) fun _ _ _ ↦ by
      rw [getElem_infSlice, getElem_infSlice]; exact Subsingleton.elim _ _
  · have hcard2 : 2 ≤ Fintype.card α := by
      rw [not_subsingleton_iff_nontrivial] at hsub; exact Fintype.one_lt_card
    obtain ⟨hne, K, _, hK⟩ := isPrimitive_iff_exists_pow_pos.mp hprim
    have hpow_ge : ∀ (r : ℕ) (a : α), 2 ^ r ≤ ((applyWord φ)^[r * K] [a]).length := fun r ↦ by
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro a; rw [length_applyWord_iterate_singleton_eq_sum, Nat.succ_mul,
          pow_add (incidenceMatrix φ)]
        have hsum : ∑ j : α, (incidenceMatrix φ ^ (r * K) * incidenceMatrix φ ^ K) a j =
            ∑ c : α, (incidenceMatrix φ ^ K) a c *
              ∑ j : α, (incidenceMatrix φ ^ (r * K)) c j := by
          rw [show incidenceMatrix φ ^ (r * K) * incidenceMatrix φ ^ K =
            incidenceMatrix φ ^ K * incidenceMatrix φ ^ (r * K) by
              rw [← pow_add, ← pow_add, add_comm]]
          simp_rw [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hsum]
        calc 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
          _ ≤ Fintype.card α * 2 ^ r := Nat.mul_le_mul_right _ hcard2
          _ = ∑ _c : α, 1 * 2 ^ r := by simp
          _ ≤ _ := Finset.sum_le_sum fun c _ ↦ Nat.mul_le_mul (hK a c)
              (by rw [← length_applyWord_iterate_singleton_eq_sum]; exact ih c)
    intro w ⟨i₀, hi₀⟩; let r := i₀ + w.length
    have hr_len : i₀ + w.length ≤ ((applyWord φ)^[r * K] [u 0]).length :=
      (Nat.lt_two_pow_self (n := r)).le.trans (hpow_ge r (u 0))
    have hw_in_pref : w <:+: (applyWord φ)^[r * K] [u 0] := by
      rw [← hu.applyWord_iterate_prefix (r * K), ← hi₀]
      set L₀ := ((applyWord φ)^[r * K] [u 0]).length
      refine ⟨infSlice u 0 i₀, infSlice u (i₀ + w.length) (L₀ - (i₀ + w.length)), ?_⟩
      conv_rhs => rw [show L₀ = i₀ + w.length + (L₀ - (i₀ + w.length)) by omega]
      rw [infSlice_add, zero_add, infSlice_add, zero_add]
    let k := (r + 1) * K
    have hw_in_all : ∀ b : α, w <:+: (applyWord φ)^[k] [b] := fun b ↦ by
      have hu0_mem : u 0 ∈ (applyWord φ)^[K] [b] := by
        rw [← List.count_pos_iff, count_applyWord_iterate_singleton]; exact hK b (u 0)
      obtain ⟨s, t, hst⟩ := List.append_of_mem hu0_mem
      have hstep := applyWord_iterate_isInfix_of_isInfix φ (r * K)
        (⟨s, t, by simpa [List.append_assoc] using hst.symm⟩ : [u 0] <:+: (applyWord φ)^[K] [b])
      rw [← iterate_add_apply, ← Nat.succ_mul] at hstep; exact hw_in_pref.trans hstep
    let L := Finset.univ.sup fun b : α ↦ ((applyWord φ)^[k] [b]).length
    refine ⟨2 * L, fun j ↦ ?_⟩
    have hbs0 : (blockStart φ u)^[k] 0 = 0 := by
      induction k with | zero => rfl | succ _ ihm => rw [iterate_succ_apply', ihm, blockStart_zero]
    have hbs_strict : StrictMono ((blockStart φ u)^[k]) :=
      strictMono_nat_of_lt_succ fun a ↦ by
        rw [(isFixedPoint_infSlice_block_iterate hu k a).1]
        exact Nat.lt_add_of_pos_right
          (List.length_pos_of_ne_nil (hne.applyWord_iterate_ne_nil k (List.cons_ne_nil (u a) [])))
    have hex : ∃ a : ℕ, j < (blockStart φ u)^[k] (a + 1) :=
      ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hbs_strict.id_le (j + 1))⟩
    let a := Nat.find hex; have ha_lt : j < (blockStart φ u)^[k] (a + 1) := Nat.find_spec hex
    have ha_le : (blockStart φ u)^[k] a ≤ j := by
      cases ha0 : a with
      | zero => rw [hbs0]; exact Nat.zero_le j
      | succ a' => have := Nat.find_min hex (show a' < a by omega); omega
    have hstep1 := (isFixedPoint_infSlice_block_iterate hu k a).1
    have hstep2 := isFixedPoint_infSlice_block_iterate hu k (a + 1)
    have hlen1 : ((applyWord φ)^[k] [u a]).length ≤ L :=
      Finset.le_sup (f := fun b : α ↦ ((applyWord φ)^[k] [b]).length) (Finset.mem_univ (u a))
    have hlen2 : ((applyWord φ)^[k] [u (a + 1)]).length ≤ L :=
      Finset.le_sup (f := fun b : α ↦ ((applyWord φ)^[k] [b]).length) (Finset.mem_univ (u (a + 1)))
    obtain ⟨s, t, hst⟩ := hw_in_all (u (a + 1))
    have hst_len : s.length + w.length + t.length = ((applyWord φ)^[k] [u (a + 1)]).length := by
      simpa [List.length_append, Nat.add_assoc] using congrArg List.length hst
    refine ⟨(blockStart φ u)^[k] (a + 1) + s.length, by omega, by omega, ?_⟩
    have hdrop := congrArg (List.drop s.length) (hst.trans hstep2.2.symm)
    rw [List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
      infSlice_drop] at hdrop
    have htake := congrArg (List.take w.length) hdrop
    rw [List.take_append_of_le_length le_rfl, List.take_length, infSlice_take,
      Nat.min_eq_left (by omega)] at htake
    exact htake.symm

/-- A substitution `φ : α → List α` is *prolongable at `a₀`* if `φ` is non-erasing, `φ a₀` starts
with `a₀`, and `(φ a₀).length ≥ 2`. -/
def IsProlongableAt (φ : α → List α) (a₀ : α) : Prop :=
  IsNonErasing φ ∧ (φ a₀).head? = some a₀ ∧ 2 ≤ (φ a₀).length

theorem isProlongableAt_def (φ : α → List α) (a₀ : α) :
    IsProlongableAt φ a₀ =
      (IsNonErasing φ ∧ (φ a₀).head? = some a₀ ∧ 2 ≤ (φ a₀).length) := rfl

@[simp, grind =] theorem isProlongableAt_iff {φ : α → List α} {a₀ : α} :
    IsProlongableAt φ a₀ ↔
      IsNonErasing φ ∧ (φ a₀).head? = some a₀ ∧ 2 ≤ (φ a₀).length := Iff.rfl

/-- Canonical computable one-sided infinite word obtained by iterating `φ` from `[a₀]`, with
totalized default `a₀` outside the prolongable regime. -/
def prolongFixedPoint (φ : α → List α) (a₀ : α) (k : ℕ) : α :=
  (((applyWord φ)^[k] [a₀])[k]?).getD a₀

theorem prolongFixedPoint_def (φ : α → List α) (a₀ : α) (k : ℕ) :
    prolongFixedPoint φ a₀ k = (((applyWord φ)^[k] [a₀])[k]?).getD a₀ := rfl

@[simp] theorem prolongFixedPoint_zero (φ : α → List α) (a₀ : α) :
    prolongFixedPoint φ a₀ 0 = a₀ := rfl

private lemma IsProlongableAt.prefix_of_le {φ : α → List α} {a₀ : α} (h : IsProlongableAt φ a₀)
    {m n : ℕ} (hmn : m ≤ n) : (applyWord φ)^[m] [a₀] <+: (applyWord φ)^[n] [a₀] := by
  have hsucc : ∀ k : ℕ, (applyWord φ)^[k] [a₀] <+: (applyWord φ)^[k + 1] [a₀] := fun k ↦ by
    induction k with
    | zero =>
      cases hφ : φ a₀ with
      | nil => simp [hφ] at h
      | cons c tail => have hc : c = a₀ := by simpa [hφ] using h.2.1
                       subst hc; exact ⟨tail, by simp [hφ]⟩
    | succ _ ih =>
      rw [iterate_succ_apply', iterate_succ_apply']; exact applyWord_isPrefix_of_isPrefix φ ih
  induction hmn with | refl => exact List.prefix_rfl | step _ ih => exact ih.trans (hsucc _)

private lemma IsProlongableAt.lt_length_iterate {φ : α → List α} {a₀ : α}
    (h : IsProlongableAt φ a₀) (n : ℕ) : n < ((applyWord φ)^[n] [a₀]).length := by
  obtain ⟨hne, hhead, hlen⟩ := h
  cases hφ : φ a₀ with
  | nil => simp [hφ] at hhead
  | cons c tail =>
    simp only [hφ, List.head?_cons, Option.some.injEq] at hhead; rcases hhead with rfl
    have htail_ne : tail ≠ [] := fun ht ↦ by simp [hφ, ht] at hlen
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply, applyWord_singleton, hφ, show c :: tail = [c] ++ tail from rfl,
        applyWord_iterate_append, List.length_append]
      have := List.length_pos_of_ne_nil (hne.applyWord_iterate_ne_nil n htail_ne); omega

/-- Every iterate `(applyWord φ)^[n] [a₀]` agrees entrywise with `prolongFixedPoint φ a₀` on its
indices when `φ` is prolongable at `a₀`. -/
theorem prolongFixedPoint_eq_getElem {φ : α → List α} {a₀ : α} (h : IsProlongableAt φ a₀)
    {n k : ℕ} (hk : k < ((applyWord φ)^[n] [a₀]).length) :
    prolongFixedPoint φ a₀ k = ((applyWord φ)^[n] [a₀])[k] := by
  rw [prolongFixedPoint_def, List.getElem?_eq_getElem (h.lt_length_iterate k), Option.getD_some]
  rcases le_total k n with hkn | hnk
  · exact (h.prefix_of_le hkn).getElem _
  · exact ((h.prefix_of_le hnk).getElem hk).symm

/-- For prolongable `φ` at `a₀`, the initial prefix of `prolongFixedPoint φ a₀` of length
`((applyWord φ)^[n] [a₀]).length` equals `(applyWord φ)^[n] [a₀]`. -/
theorem infSlice_prolongFixedPoint_eq_iterate {φ : α → List α} {a₀ : α} (h : IsProlongableAt φ a₀)
    (n : ℕ) : infSlice (prolongFixedPoint φ a₀) 0 (((applyWord φ)^[n] [a₀]).length) =
      (applyWord φ)^[n] [a₀] :=
  List.ext_getElem (by simp) fun _ _ hk₂ ↦ by
    rw [getElem_infSlice, zero_add, prolongFixedPoint_eq_getElem h hk₂]

/-- Whenever `φ` is prolongable at `a₀`, `prolongFixedPoint φ a₀` is a fixed point of `φ`. -/
theorem isFixedPoint_prolongFixedPoint {φ : α → List α} {a₀ : α} (h : IsProlongableAt φ a₀) :
    IsFixedPoint φ (prolongFixedPoint φ a₀) := by
  set u := prolongFixedPoint φ a₀
  have happ_len : ∀ N, (applyWord φ (infSlice u 0 N)).length = blockStart φ u N := fun N ↦ by
    induction N with
    | zero => simp
    | succ _ ihm =>
      rw [infSlice_add, zero_add, infSlice_one, applyWord_append, applyWord_singleton,
        List.length_append, ihm, blockStart_succ]
  have hpref : ∀ N, applyWord φ (infSlice u 0 N) = infSlice u 0 (blockStart φ u N) := fun N ↦ by
    have hNlt := h.lt_length_iterate N
    have hslice_pref : infSlice u 0 N <+: (applyWord φ)^[N] [a₀] := by
      rw [← infSlice_prolongFixedPoint_eq_iterate h N]
      refine ⟨infSlice u N (((applyWord φ)^[N] [a₀]).length - N), ?_⟩
      have hadd := infSlice_add u 0 N (((applyWord φ)^[N] [a₀]).length - N)
      rw [zero_add, Nat.add_sub_cancel' hNlt.le] at hadd; exact hadd.symm
    rcases applyWord_isPrefix_of_isPrefix φ hslice_pref with ⟨t, ht⟩
    rw [← iterate_succ_apply' (applyWord φ) N,
      ← infSlice_prolongFixedPoint_eq_iterate h (N + 1)] at ht
    have hle : blockStart φ u N ≤ ((applyWord φ)^[N + 1] [a₀]).length := by
      have := congrArg List.length ht
      rw [List.length_append, happ_len N, length_infSlice] at this; omega
    have htake := congrArg (List.take (blockStart φ u N)) ht
    rw [List.take_append_of_le_length (le_of_eq (happ_len N).symm), infSlice_take,
      Nat.min_eq_left hle] at htake
    simpa [← happ_len N] using htake
  intro n; have h1 := hpref (n + 1)
  rw [infSlice_add, zero_add, infSlice_one, applyWord_append, applyWord_singleton, hpref n,
    blockStart_succ, infSlice_add, zero_add] at h1
  exact (List.append_cancel_left h1).symm
end FixedPoints

/-! ### 4. Substitution Subshifts, Pure Discrete Spectrum, and the Pisot Substitution Conjecture -/

section SubshiftAndConjecture
open MeasureTheory
/-- The *substitution language* of `φ : α → List α`, consisting of all finite words occurring as
contiguous factors of `(applyWord φ)^[n] [a]` for some `n : ℕ` and `a : α`. -/
def substitutionLanguage {α : Type*} (φ : α → List α) : Set (List α) :=
  {w | ∃ (n : ℕ) (a : α), w <:+: (applyWord φ)^[n] [a]}

theorem substitutionLanguage_def {α : Type*} (φ : α → List α) :
    substitutionLanguage φ = {w | ∃ (n : ℕ) (a : α), w <:+: (applyWord φ)^[n] [a]} := rfl

@[simp, grind =] theorem mem_substitutionLanguage_iff {α : Type*} {φ : α → List α} {w : List α} :
    w ∈ substitutionLanguage φ ↔ ∃ (n : ℕ) (a : α), w <:+: (applyWord φ)^[n] [a] := Iff.rfl
section DiscreteSubshift
variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
/-- The two-sided *substitution subshift* `X_φ ⊆ α^ℤ` associated with `φ : α → List α`. -/
def substitutionSubshift (φ : α → List α) : SymbolicDynamics.FullShift.Subshift α ℤ :=
  SymbolicDynamics.FullShift.Subshift.ofBiFactors (substitutionLanguage φ)

theorem substitutionSubshift_def (φ : α → List α) :
    substitutionSubshift φ =
      SymbolicDynamics.FullShift.Subshift.ofBiFactors (substitutionLanguage φ) := rfl

@[simp, grind =] theorem mem_substitutionSubshift_iff {φ : α → List α} {x : ℤ → α} :
    x ∈ substitutionSubshift φ ↔
      ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ substitutionLanguage φ := Iff.rfl

/-- A substitution `φ : α → List α` over a discrete alphabet has *pure discrete spectrum* if its
two-sided substitution subshift is uniquely ergodic (for `⊤ : MeasurableSpace α`) and has discrete
Koopman spectrum with respect to its unique invariant probability measure. -/
def HasPureDiscreteSpectrum (φ : α → List α) : Prop :=
  let _ : MeasurableSpace α := ⊤
  ∃ h : IsUniquelyErgodic ((substitutionSubshift φ).restrictShift (1 : ℤ)),
    HasDiscreteSpectrum ((substitutionSubshift φ).restrictShift (1 : ℤ)) h.uniqueErgodicMeasure

theorem hasPureDiscreteSpectrum_def (φ : α → List α) :
    HasPureDiscreteSpectrum φ =
      (let _ : MeasurableSpace α := ⊤
        ∃ h : IsUniquelyErgodic ((substitutionSubshift φ).restrictShift (1 : ℤ)),
          HasDiscreteSpectrum ((substitutionSubshift φ).restrictShift (1 : ℤ))
            h.uniqueErgodicMeasure) := rfl

@[simp, grind =] theorem hasPureDiscreteSpectrum_iff {φ : α → List α} :
    HasPureDiscreteSpectrum φ ↔
      (let _ : MeasurableSpace α := ⊤
        ∃ h : IsUniquelyErgodic ((substitutionSubshift φ).restrictShift (1 : ℤ)),
          HasDiscreteSpectrum ((substitutionSubshift φ).restrictShift (1 : ℤ))
            h.uniqueErgodicMeasure) := Iff.rfl

/-- Over any discrete alphabet with `[MeasurableSpace α] [BorelSpace α]`, `HasPureDiscreteSpectrum`
agrees with `IsUniquelyErgodic` and `HasDiscreteSpectrum` for that `MeasurableSpace` instance. -/
theorem hasPureDiscreteSpectrum_iff_of_borelSpace [m : MeasurableSpace α] [BorelSpace α]
    {φ : α → List α} :
    HasPureDiscreteSpectrum φ ↔
      ∃ h : IsUniquelyErgodic ((substitutionSubshift φ).restrictShift (1 : ℤ)),
        HasDiscreteSpectrum ((substitutionSubshift φ).restrictShift (1 : ℤ))
          h.uniqueErgodicMeasure := by
  have hm : m = ⊤ := by
    rw [BorelSpace.measurable_eq (α := α)]
    exact eq_top_iff.mpr fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
  subst hm; rfl
end DiscreteSubshift
/-- The **Pisot Substitution Conjecture** specialized to a finite discrete alphabet `α`
(Akiyama–Barge–Berthé–Lee–Siegel 2015, "On the Pisot substitution conjecture", in *Mathematics of
Aperiodic Order*, Progress in Math. 309, pp. 33–72, Birkhäuser; Queffélec 2010, *Substitution
Dynamical Systems — Spectral Analysis*, 2nd ed., Lecture Notes in Math. 1294, §6.3): every
irreducible Pisot substitution `φ : α → List α` has pure discrete spectrum. -/
def PisotSubstitutionConjectureFor (α : Type*) [Fintype α] [DecidableEq α] [TopologicalSpace α]
    [DiscreteTopology α] : Prop :=
  ∀ φ : α → List α, IsIrreduciblePisot φ → HasPureDiscreteSpectrum φ

theorem pisotSubstitutionConjectureFor_def (α : Type*) [Fintype α] [DecidableEq α]
    [TopologicalSpace α] [DiscreteTopology α] :
    PisotSubstitutionConjectureFor α =
      ∀ φ : α → List α, IsIrreduciblePisot φ → HasPureDiscreteSpectrum φ := rfl

@[simp, grind =] theorem pisotSubstitutionConjectureFor_iff (α : Type*) [Fintype α]
    [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α] :
    PisotSubstitutionConjectureFor α ↔
      ∀ φ : α → List α, IsIrreduciblePisot φ → HasPureDiscreteSpectrum φ := Iff.rfl

/-- The **Pisot Substitution Conjecture** (Akiyama–Barge–Berthé–Lee–Siegel 2015, "On the Pisot
substitution conjecture", in *Mathematics of Aperiodic Order*, Progress in Math. 309, pp. 33–72,
Birkhäuser; Queffélec 2010, *Substitution Dynamical Systems — Spectral Analysis*, 2nd ed., §6.3):
for every `n : ℕ`, every irreducible Pisot substitution on `Fin n` has pure discrete spectrum. -/
def PisotSubstitutionConjecture : Prop := ∀ n : ℕ, PisotSubstitutionConjectureFor (Fin n)

theorem pisotSubstitutionConjecture_def :
    PisotSubstitutionConjecture = ∀ n : ℕ, PisotSubstitutionConjectureFor (Fin n) := rfl

@[simp, grind =] theorem pisotSubstitutionConjecture_iff :
    PisotSubstitutionConjecture ↔ ∀ n : ℕ, PisotSubstitutionConjectureFor (Fin n) := Iff.rfl

private lemma hasDiscreteSpectrum_of_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (hconj : Semiconj e T S)
    (hS_mp : MeasurePreserving S ν ν) (hds : HasDiscreteSpectrum T μ) :
    HasDiscreteSpectrum S ν := by
  have : IsFiniteMeasure μ := hds.isFiniteMeasure
  have : IsFiniteMeasure ν := he.map_eq ▸ Measure.isFiniteMeasure_map μ e
  obtain ⟨hT_mp, hdense⟩ := hasDiscreteSpectrum_iff_of_isFiniteMeasure.mp hds
  refine hasDiscreteSpectrum_iff_of_isFiniteMeasure.mpr ⟨hS_mp, ?_⟩
  have hsymm_mp : MeasurePreserving e.symm ν μ := he.symm e
  have hsymm_conj : Semiconj e.symm S T := fun y ↦
    e.injective (by rw [e.apply_symm_apply, hconj (e.symm y), e.apply_symm_apply])
  have hcomp_id : e.symm ∘ e =ᵐ[μ] id := Eventually.of_forall fun x ↦ e.symm_apply_apply x
  let U := Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := 2) ℂ hsymm_mp he hcomp_id
  have hU_inter : ∀ v : Lp ℂ 2 μ,
      Lp.compMeasurePreservingₗᵢ ℂ S hS_mp (U v) = U (Lp.compMeasurePreservingₗᵢ ℂ T hT_mp v) :=
    fun v ↦ by
      apply Lp.ext
      have h1 := (Lp.coeFn_compMeasurePreserving (U v) hS_mp).trans
        (hS_mp.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hsymm_mp he hcomp_id v))
      have h2 := (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hsymm_mp he hcomp_id
        (Lp.compMeasurePreservingₗᵢ ℂ T hT_mp v)).trans
          (hsymm_mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v hT_mp))
      filter_upwards [h1, h2] with y hy1 hy2
      simp only [Lp.compMeasurePreservingₗᵢ_apply] at hy1 hy2 ⊢
      rw [hy1, hy2, comp_apply, comp_apply, comp_apply, comp_apply, hsymm_conj y]
  let A : Submodule ℂ (Lp ℂ 2 μ) :=
    Submodule.span ℂ {v | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT_mp v = c • v}
  let B : Submodule ℂ (Lp ℂ 2 ν) :=
    Submodule.span ℂ {w | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ S hS_mp w = c • w}
  have hmap_le : A.map U.toLinearEquiv.toLinearMap ≤ B := by
    rw [Submodule.map_span_le]; rintro v ⟨c, hvc⟩
    exact Submodule.subset_span ⟨c, by
      change Lp.compMeasurePreservingₗᵢ ℂ S hS_mp (U v) = c • U v; rw [hU_inter v, hvc, map_smul]⟩
  refine top_unique fun w _ ↦ ?_
  have hw_pre : U.symm w ∈ closure (A : Set (Lp ℂ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, hdense]; trivial
  change w ∈ closure (B : Set (Lp ℂ 2 ν)); rw [mem_closure_iff] at hw_pre ⊢
  intro V hVo hwV
  obtain ⟨v, hvV, hvA⟩ := hw_pre (U ⁻¹' V) (hVo.preimage U.continuous) (by simpa using hwV)
  exact ⟨U v, hvV, hmap_le ⟨v, hvA, rfl⟩⟩

open PaperLib.SymbolicDynamics.Substitution in
private lemma pisotSubstitutionConjectureFor_of_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [TopologicalSpace α] [DiscreteTopology α] [Fintype β] [DecidableEq β] [TopologicalSpace β]
    [DiscreteTopology β] (e : α ≃ β) (hβ : PisotSubstitutionConjectureFor β) :
    PisotSubstitutionConjectureFor α := by
  intro φ hφ
  let ψ := renameSubstitution e φ
  have hmap : Semiconj (List.map e) (applyWord φ) (applyWord ψ) :=
    map_applyWord_eq_applyWord_renameSubstitution e φ
  have hmap_iter (n : ℕ) (a : α) :
      (applyWord ψ)^[n] [e a] = ((applyWord φ)^[n] [a]).map e :=
    (hmap.iterate_right n [a]).symm
  have hψ_pds := hβ ψ (isIrreduciblePisot_renameSubstitution e hφ)
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace β := ⊤
  have hlang : ∀ w : List α, w.map e ∈ substitutionLanguage ψ ↔ w ∈ substitutionLanguage φ :=
    fun w ↦ ⟨fun ⟨n, b, hinf⟩ ↦ by
      rw [show b = e (e.symm b) from (e.apply_symm_apply b).symm, hmap_iter] at hinf
      rcases hinf with ⟨s, t, hst⟩; refine ⟨n, e.symm b, s.map e.symm, t.map e.symm, ?_⟩
      simpa [List.map_append, List.map_map, comp_def] using congrArg (List.map e.symm) hst,
      fun ⟨n, a, s, t, hst⟩ ↦ ⟨n, e a, s.map e, t.map e, by
        rw [hmap_iter, ← hst]; simp [List.map_append]⟩⟩
  have hmem_iff : ∀ x : ℤ → α, (e ∘ x) ∈ substitutionSubshift ψ ↔ x ∈ substitutionSubshift φ :=
    fun x ↦ forall₂_congr fun i n ↦ by
      rw [show InfiniteWord.biSlice (e ∘ x) i n = (InfiniteWord.biSlice x i n).map e by
        simp [InfiniteWord.biSlice_def, List.map_ofFn, comp_def], hlang]
  let hpi : (ℤ → α) ≃ₜ (ℤ → β) := Homeomorph.piCongrRight fun _ ↦
    ⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  let hsub : substitutionSubshift φ ≃ₜ substitutionSubshift ψ :=
    { toFun := fun x ↦ ⟨hpi x.val, (hmem_iff x.val).mpr x.property⟩
      invFun := fun y ↦ ⟨hpi.symm y.val, (hmem_iff (hpi.symm y.val)).mp (by
        rw [show e ∘ (hpi.symm y.val) = y.val from funext fun k ↦ e.apply_symm_apply (y.val k)]
        exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext (hpi.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (hpi.apply_symm_apply y.val)
      continuous_toFun := (hpi.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (hpi.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  have hconj : Semiconj hsub ((substitutionSubshift φ).restrictShift (1 : ℤ))
      ((substitutionSubshift ψ).restrictShift (1 : ℤ)) := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
  have hconj_symm : Semiconj hsub.symm ((substitutionSubshift ψ).restrictShift (1 : ℤ))
      ((substitutionSubshift φ).restrictShift (1 : ℤ)) := fun y ↦
    hsub.injective (by rw [hsub.apply_symm_apply, hconj (hsub.symm y), hsub.apply_symm_apply])
  have : BorelSpace α := DiscreteMeasurableSpace.toBorelSpace
  have : BorelSpace β := DiscreteMeasurableSpace.toBorelSpace
  have : BorelSpace (ℤ → α) := Pi.borelSpace; have : BorelSpace (ℤ → β) := Pi.borelSpace
  have : BorelSpace (substitutionSubshift φ) := Subtype.borelSpace _
  have : BorelSpace (substitutionSubshift ψ) := Subtype.borelSpace _
  obtain ⟨hψ_ue, hψ_ds⟩ := hψ_pds
  have hφ_ue := (hsub.isUniquelyErgodic_iff_of_semiconj hconj).mpr hψ_ue
  exact ⟨hφ_ue, hasDiscreteSpectrum_of_measurableEquiv hsub.symm.toMeasurableEquiv
    ⟨hsub.symm.continuous.measurable,
      (hsub.symm.map_uniqueErgodicMeasure_of_semiconj hconj_symm hψ_ue).trans (by congr 1)⟩
    hconj_symm hφ_ue.measurePreserving_uniqueErgodicMeasure hψ_ds⟩

/-- **Alphabet invariance of the Pisot Substitution Conjecture**: `PisotSubstitutionConjecture`
is equivalent to `PisotSubstitutionConjectureFor α` for every finite discrete alphabet `α` in any
universe. -/
theorem pisotSubstitutionConjecture_iff_forall_fintype.{u} :
    PisotSubstitutionConjecture ↔
      ∀ (α : Type u) [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α],
        PisotSubstitutionConjectureFor α :=
  ⟨fun h α _ _ _ _ ↦ pisotSubstitutionConjectureFor_of_equiv (Fintype.equivFin α)
    (h (Fintype.card α)), fun h n ↦
    pisotSubstitutionConjectureFor_of_equiv Equiv.ulift.symm (h (ULift.{u} (Fin n)))⟩
end SubshiftAndConjecture

/-! ### 5. Base Cases and Hypothesis-Sharpness Witnesses -/

section BaseCasesAndWitnesses
open MeasureTheory

/-- **One-letter base case of the Pisot Substitution Conjecture**: every irreducible Pisot
substitution on `Fin 1` has pure discrete spectrum. -/
theorem pisotSubstitutionConjectureFor_fin_one : PisotSubstitutionConjectureFor (Fin 1) := by
  intro φ ⟨_, _, β, hβ1, hmult, _⟩; set d := (φ 0).length
  have hmat_nat : incidenceMatrix φ = Matrix.diagonal (fun _ : Fin 1 ↦ d) := by
    ext i j; fin_cases i; fin_cases j
    have hcnt := list_length_eq_sum_count (φ 0); simp only [Fin.sum_univ_one] at hcnt
    simpa [d] using hcnt.symm
  let Mℝ : Matrix (Fin 1) (Fin 1) ℝ :=
    ((incidenceMatrix φ).map (Nat.cast : ℕ → ℤ)).map (Int.cast : ℤ → ℝ)
  have hmatR : Mℝ = Matrix.diagonal (fun _ : Fin 1 ↦ (d : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [Mℝ, hmat_nat]
  have hroot : Mℝ.charpoly.IsRoot β :=
    (rootMultiplicity_pos Mℝ.charpoly_monic.ne_zero).mp (by rw [hmult]; exact zero_lt_one)
  have hβ_eq : β = (d : ℝ) := by
    rw [hmatR, Matrix.charpoly_diagonal, Fin.prod_univ_one, IsRoot.def, eval_sub, eval_X,
      eval_C] at hroot; linarith
  have hd2 : 2 ≤ d := by
    have : 1 < d := by exact_mod_cast (hβ_eq ▸ hβ1 : (1 : ℝ) < (d : ℝ))
    omega
  have hlen_iter : ∀ n, ((applyWord φ)^[n] [(0 : Fin 1)]).length = d ^ n := fun n ↦ by
    rw [length_applyWord_iterate_singleton_eq_sum, Fin.sum_univ_one, hmat_nat, Matrix.diagonal_pow]
    simp
  let X := substitutionSubshift φ
  have : Subsingleton X := ⟨fun _ _ ↦ Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
  let pt : X := ⟨fun _ ↦ 0, fun _ n ↦ ⟨n, 0, [], List.replicate (d ^ n - n) (0 : Fin 1),
    List.ext_getElem (by
      have hle : n ≤ d ^ n := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hd2 n)
      simp [hlen_iter n, hle]) fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  have hT_meas : Measurable (X.restrictShift (1 : ℤ)) := (X.continuous_restrictShift 1).measurable
  have hue : IsUniquelyErgodic (X.restrictShift (1 : ℤ)) := by
    refine ⟨Measure.dirac pt, ⟨⟨hT_meas, by
      rw [Measure.map_dirac' hT_meas, Subsingleton.elim (X.restrictShift 1 pt) pt]⟩,
      inferInstance⟩, fun μ ⟨_, hprob⟩ ↦ ?_⟩
    have : IsProbabilityMeasure μ := hprob; ext s _
    by_cases hpt : pt ∈ s
    · rw [show s = Set.univ from eq_univ_of_forall fun z ↦ Subsingleton.elim pt z ▸ hpt,
        measure_univ, measure_univ]
    · rw [show s = ∅ from eq_empty_of_forall_notMem fun z hz ↦ hpt (Subsingleton.elim z pt ▸ hz),
        measure_empty, measure_empty]
  have : IsProbabilityMeasure hue.uniqueErgodicMeasure :=
    hue.isProbabilityMeasure_uniqueErgodicMeasure
  refine ⟨hue, hasDiscreteSpectrum_iff.mpr
    ⟨inferInstance, hue.measurePreserving_uniqueErgodicMeasure, top_unique fun v _ ↦
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(1 : ℂ), by
        rw [one_smul]; apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving v
          hue.measurePreserving_uniqueErgodicMeasure] with x hx
        simp only [Lp.compMeasurePreservingₗᵢ_apply]
        exact hx.trans (congrArg (⇑v) (Subsingleton.elim (X.restrictShift (1 : ℤ) x) x))⟩)⟩⟩

/-- The binary Fibonacci substitution `0 ↦ [0, 1]`, `1 ↦ [0]` on `Fin 2`. -/
def fibonacciSubstitution : Fin 2 → List (Fin 2) | 0 => [0, 1] | 1 => [0]

theorem fibonacciSubstitution_def (a : Fin 2) :
    fibonacciSubstitution a = match a with | 0 => [0, 1] | 1 => [0] := by fin_cases a <;> rfl

@[simp, grind =] theorem fibonacciSubstitution_zero : fibonacciSubstitution 0 = [0, 1] := rfl

@[simp, grind =] theorem fibonacciSubstitution_one : fibonacciSubstitution 1 = [0] := rfl

/-- The integer incidence matrix of `fibonacciSubstitution` equals `Matrix.fibonacciMatrix`. -/
theorem incidenceMatrix_fibonacciSubstitution_int :
    (incidenceMatrix fibonacciSubstitution).map (Nat.cast : ℕ → ℤ) = Matrix.fibonacciMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `fibonacciSubstitution` is prolongable at `0`. -/
theorem isProlongableAt_fibonacciSubstitution : IsProlongableAt fibonacciSubstitution 0 :=
  ⟨fun a ↦ by fin_cases a <;> decide, rfl, by decide⟩

/-- `fibonacciSubstitution` is primitive. -/
theorem isPrimitive_fibonacciSubstitution : IsPrimitive fibonacciSubstitution :=
  ⟨fun a ↦ by fin_cases a <;> decide,
    by rw [incidenceMatrix_fibonacciSubstitution_int]; exact Matrix.isPrimitive_fibonacciMatrix⟩

/-- `fibonacciSubstitution` is an irreducible Pisot substitution. -/
theorem isIrreduciblePisot_fibonacciSubstitution : IsIrreduciblePisot fibonacciSubstitution := by
  have hcharQ : ((incidenceMatrix fibonacciSubstitution).map (Nat.cast : ℕ → ℚ)).charpoly =
      (X ^ 2 - X - 1 : ℚ[X]) := by
    rw [show (incidenceMatrix fibonacciSubstitution).map (Nat.cast : ℕ → ℚ) =
      Matrix.fibonacciMatrix.map (algebraMap ℤ ℚ) by
        rw [← incidenceMatrix_fibonacciSubstitution_int]; ext i j; simp,
      Matrix.charpoly_map, Matrix.charpoly_fibonacciMatrix]; simp
  have hrew : (X ^ 2 - X - 1 : ℚ[X]) = X ^ 2 + (-X - 1) := by ring
  have hmonic : (X ^ 2 - X - 1 : ℚ[X]).Monic := by
    rw [hrew]; exact (monic_X_pow 2).add_of_left
      (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (by simp) (by simp)))
  have hdeg2 : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by
    rw [hrew, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (by simp) (by simp))
  have haeval : aeval Real.goldenRatio (X ^ 2 - X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]; linarith [Real.goldenRatio_sq]
  have hint : IsIntegral ℚ Real.goldenRatio := ⟨X ^ 2 - X - 1, hmonic, haeval⟩
  have hdvd := minpoly.dvd ℚ _ haeval
  have hmd_le := (natDegree_le_of_dvd hdvd hmonic.ne_zero).trans_eq hdeg2
  have hmd_pos := minpoly.natDegree_pos hint
  have hmd_ne1 : (minpoly ℚ Real.goldenRatio).natDegree ≠ 1 := fun h1 ↦ by
    have hlc : (minpoly ℚ Real.goldenRatio).coeff 1 = 1 := by
      rw [← h1]; exact (minpoly.monic hint).leadingCoeff
    have h0 := congrArg (aeval Real.goldenRatio)
      (eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le h1.le))
    simp only [hlc, map_add, map_one, one_mul, aeval_X, aeval_C, minpoly.aeval, eq_ratCast] at h0
    exact Real.goldenRatio_irrational
      ⟨-((minpoly ℚ Real.goldenRatio).coeff 0), by push_cast; linarith⟩
  have heq : minpoly ℚ Real.goldenRatio = X ^ 2 - X - 1 := by
    obtain ⟨q, hq⟩ := hdvd; have hq0 : q ≠ 0 := fun h ↦ hmonic.ne_zero (by simp [hq, h])
    have hqdeg : q.natDegree = 0 := by
      have := natDegree_mul (minpoly.ne_zero hint) hq0; rw [← hq, hdeg2] at this; omega
    simpa [eq_one_of_monic_natDegree_zero ((minpoly.monic hint).of_mul_monic_left (hq ▸ hmonic))
      hqdeg] using hq.symm
  exact ⟨fun a ↦ by fin_cases a <;> decide, by rw [hcharQ, ← heq]; exact minpoly.irreducible hint,
    by rw [incidenceMatrix_fibonacciSubstitution_int]; exact Matrix.isPisotMatrix_fibonacciMatrix⟩

/-- The reducible two-constant substitution `0 ↦ [0, 0]`, `1 ↦ [1, 1]` on `Fin 2`. -/
def twoConstSubstitution : Fin 2 → List (Fin 2) | 0 => [0, 0] | 1 => [1, 1]

theorem twoConstSubstitution_def (a : Fin 2) :
    twoConstSubstitution a = match a with | 0 => [0, 0] | 1 => [1, 1] := by fin_cases a <;> rfl

@[simp, grind =] theorem twoConstSubstitution_zero : twoConstSubstitution 0 = [0, 0] := rfl

@[simp, grind =] theorem twoConstSubstitution_one : twoConstSubstitution 1 = [1, 1] := rfl

/-- `twoConstSubstitution` is not primitive. -/
theorem not_isPrimitive_twoConstSubstitution : ¬ IsPrimitive twoConstSubstitution := by
  rw [isPrimitive_iff_exists_pow_pos]; rintro ⟨_, k, _, hk⟩
  have hmat : incidenceMatrix twoConstSubstitution = 2 • (1 : Matrix (Fin 2) (Fin 2) ℕ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h01 := hk 0 1
  rw [hmat, smul_pow, one_pow, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at h01
  exact lt_irrefl 0 h01

/-- `twoConstSubstitution` is not an irreducible Pisot substitution. -/
theorem not_isIrreduciblePisot_twoConstSubstitution : ¬ IsIrreduciblePisot twoConstSubstitution :=
  fun h ↦ not_isPrimitive_twoConstSubstitution h.isPrimitive

/-- `twoConstSubstitution` fails pure discrete spectrum because its substitution subshift admits
two distinct shift-invariant Dirac probability measures. -/
theorem not_hasPureDiscreteSpectrum_twoConstSubstitution :
    ¬ HasPureDiscreteSpectrum twoConstSubstitution := by
  rintro ⟨hue, _⟩
  have hiter : ∀ (a : Fin 2) (n : ℕ),
      (applyWord twoConstSubstitution)^[n] [a] = List.replicate (2 ^ n) a := fun a n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih]
      have hrep : ∀ m, applyWord twoConstSubstitution (List.replicate m a) =
          List.replicate (2 * m) a := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.replicate_succ, applyWord_cons, ihm, show 2 * (m + 1) = 2 + 2 * m by omega,
            List.replicate_add]; fin_cases a <;> rfl
      rw [hrep, pow_succ, mul_comm]
  have hmem : ∀ a : Fin 2, (fun _ : ℤ ↦ a) ∈ substitutionSubshift twoConstSubstitution :=
    fun a _ n ↦ ⟨n, a, [], List.replicate (2 ^ n - n) a, by
      rw [hiter a n, List.nil_append]
      refine List.ext_getElem (by simp [(Nat.lt_two_pow_self (n := n)).le]) fun _ _ _ ↦ ?_
      rw [List.getElem_append]; split_ifs <;> simp⟩
  let X := substitutionSubshift twoConstSubstitution
  let x₀ : X := ⟨fun _ ↦ 0, hmem 0⟩; let x₁ : X := ⟨fun _ ↦ 1, hmem 1⟩
  have hne : x₀ ≠ x₁ := fun h ↦ by simpa [x₀, x₁] using congrArg (fun z : X ↦ z.val 0) h
  have hT_meas : Measurable (X.restrictShift (1 : ℤ)) := (X.continuous_restrictShift 1).measurable
  have hmp : ∀ x : X, X.restrictShift (1 : ℤ) x = x →
      MeasurePreserving (X.restrictShift (1 : ℤ)) (Measure.dirac x) (Measure.dirac x) :=
    fun x hx ↦ ⟨hT_meas, by rw [Measure.map_dirac' hT_meas, hx]⟩
  have hval := congrArg (fun μ : Measure X ↦ μ {x₀})
    (hue.measure_eq (hmp x₀ rfl) Measure.dirac.isProbabilityMeasure
      (hmp x₁ rfl) Measure.dirac.isProbabilityMeasure)
  simp [Measure.dirac_apply' _ isClosed_singleton.measurableSet, hne.symm] at hval

/-- The binary Thue–Morse substitution `0 ↦ [0, 1]`, `1 ↦ [1, 0]` on `Fin 2`. -/
def thueMorseSubstitution : Fin 2 → List (Fin 2) | 0 => [0, 1] | 1 => [1, 0]

theorem thueMorseSubstitution_def (a : Fin 2) :
    thueMorseSubstitution a = match a with | 0 => [0, 1] | 1 => [1, 0] := by fin_cases a <;> rfl

@[simp, grind =] theorem thueMorseSubstitution_zero : thueMorseSubstitution 0 = [0, 1] := rfl

@[simp, grind =] theorem thueMorseSubstitution_one : thueMorseSubstitution 1 = [1, 0] := rfl

/-- `thueMorseSubstitution` is primitive. -/
theorem isPrimitive_thueMorseSubstitution : IsPrimitive thueMorseSubstitution :=
  isPrimitive_iff_exists_pow_pos.mpr ⟨fun a ↦ by fin_cases a <;> decide, 1, zero_lt_one,
    fun i j ↦ by rw [pow_one]; fin_cases i <;> fin_cases j <;> decide⟩

/-- `thueMorseSubstitution` is not an irreducible Pisot substitution because its rational
characteristic polynomial `X ^ 2 - 2 * X = X * (X - 2)` is reducible. -/
theorem not_isIrreduciblePisot_thueMorseSubstitution :
    ¬ IsIrreduciblePisot thueMorseSubstitution := by
  rintro ⟨_, hirr, _⟩
  let M : Matrix (Fin 2) (Fin 2) ℚ := (incidenceMatrix thueMorseSubstitution).map (Nat.cast : ℕ → ℚ)
  have hchar : M.charpoly = X * (X - 2) := by
    have htr : M.trace = 2 := by rw [Matrix.trace, Fin.sum_univ_two]; norm_num [M]
    rw [Matrix.charpoly_fin_two, htr, show M.det = 0 by rw [Matrix.det_fin_two]; norm_num [M]]
    simp [map_ofNat]; ring
  rcases hirr.isUnit_or_isUnit hchar with h1 | h2
  · simpa using natDegree_eq_zero_of_isUnit h1
  · have := natDegree_eq_zero_of_isUnit h2
    have : (X - (2 : ℚ[X])).natDegree = 1 := natDegree_X_sub_C 2; omega
end BaseCasesAndWitnesses
end SymbolicDynamics.Substitution
