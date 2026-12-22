module

public import PaperLib.Geometry.Convex.MixedVolume.MixedDiscriminant
public import PaperLib.LinearAlgebra.BilinearForm.HyperbolicSignature

import PaperLib.Geometry.Convex.MixedVolume.PolytopeHyperbolicity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Aleksandrov's Mixed-Discriminant Hyperbolicity Theorem

This module proves **Aleksandrov's Mixed-Discriminant Hyperbolicity Theorem** for real symmetric
`m × m` matrices (`2 ≤ m`) and self-adjoint endomorphisms of finite-dimensional real inner product
spaces:

- **`Matrix.symmetricSubmodule`, `Matrix.mdTuple`, `Matrix.mixedDiscriminantBilinForm`**: the
  submodule of symmetric matrices, the `(X, Y, P₁, ..., P_{m-2})` tuple constructor, and the
  associated symmetric bilinear form `β_P(X, Y) = D(X, Y, P₁, ..., P_{m-2})` on
  `Matrix.symmetricSubmodule (Fin m) ℝ`.
- **Identity-parameter trace formula (`Matrix.mul_mixedDiscriminant_mdTuple_one`)**: exact
  closed form `m * (m - 1) * D(X, Y, I, ..., I) = tr(X) tr(Y) - tr(X Y)` for `2 ≤ m`, yielding
  nondegeneracy and positive index of inertia `1` at `P = fun _ ↦ 1`.
- **Positive definite hyperbolicity (`Matrix.mixedDiscriminantBilinForm_nondegenerate`,
  `Matrix.sigPos_mixedDiscriminantBilinForm`,
  `Matrix.isHyperbolicForm_mixedDiscriminantBilinForm_of_posDef`)**: proved simultaneously by
  induction on `m ≥ 2` via spectral diagonalization, rank-one cofactor expansion, and homotopy
  invariance of `sigPos` along `(1 - t) • 1 + t • P r`.
- **Positive semidefinite hyperbolicity and reversed Cauchy–Schwarz
  (`Matrix.isHyperbolicForm_mixedDiscriminantBilinForm`,
  `Matrix.mixedDiscriminant_mdTuple_mul_le_sq`,
  `Matrix.mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef`)**: deduced by `P r + ε • 1`
  regularization as `ε → 0⁺`.
- **Equality characterization (`Matrix.mixedDiscriminant_mdTuple_mul_eq_sq_iff`)**: for symmetric
  `X` and strictly positive definite `H` and `P r`, equality
  `D(X, X, P) * D(H, H, P) = D(X, H, P) ^ 2` holds if and only if `∃ c : ℝ, X = c • H`.
- **Coordinate-free endomorphism counterparts (`LinearMap.mdTuple`,
  `LinearMap.mixedDiscriminant_mdTuple_mul_le_sq`,
  `LinearMap.mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef`,
  `LinearMap.mixedDiscriminant_mdTuple_mul_eq_sq_iff`)** and concrete `[Nontrivial]` witnesses on
  `Fin 2` and `Fin 3`.

## Main declarations

- `Matrix.symmetricSubmodule`
- `Matrix.mdTuple`
- `Matrix.mixedDiscriminantBilinForm`
- `Matrix.mul_mixedDiscriminant_mdTuple_one`
- `Matrix.mixedDiscriminantBilinForm_nondegenerate`
- `Matrix.sigPos_mixedDiscriminantBilinForm`
- `Matrix.isHyperbolicForm_mixedDiscriminantBilinForm_of_posDef`
- `Matrix.isHyperbolicForm_mixedDiscriminantBilinForm`
- `Matrix.mixedDiscriminant_mdTuple_mul_le_sq`
- `Matrix.mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef`
- `Matrix.mixedDiscriminant_mdTuple_mul_eq_sq_iff`
- `LinearMap.mdTuple`
- `LinearMap.mixedDiscriminant_mdTuple_mul_le_sq`
- `LinearMap.mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef`
- `LinearMap.mixedDiscriminant_mdTuple_mul_eq_sq_iff`

## References

* Mohammad N. Ivaki, Emanuel Milman, *Uniqueness of solutions to a class of isotropic curvature
  problems*, arXiv:2304.12839 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Matrix

/-! ### Symmetric matrix submodule, `mdTuple`, and `mixedDiscriminantBilinForm` -/

section SymmetricSubmodule

variable (n : Type*) (R : Type*) [Semiring R]

/-- The `R`-submodule of symmetric `n × n` matrices `{A : Matrix n n R | A.IsSymm}`. -/
def symmetricSubmodule : Submodule R (Matrix n n R) where
  carrier := {A | A.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := isSymm_zero
  smul_mem' c _ hA := hA.smul c

/-- Explicit carrier set of `Matrix.symmetricSubmodule`. -/
theorem symmetricSubmodule_def :
    (symmetricSubmodule n R : Set (Matrix n n R)) = {A | A.IsSymm} :=
  rfl

end SymmetricSubmodule

section MemSymmetricSubmodule

variable {n : Type*} {R : Type*} [Semiring R]

/-- Membership in `Matrix.symmetricSubmodule n R` is equivalent to `Matrix.IsSymm`. -/
@[simp, grind =]
theorem mem_symmetricSubmodule {A : Matrix n n R} :
    A ∈ symmetricSubmodule n R ↔ A.IsSymm :=
  Iff.rfl

end MemSymmetricSubmodule

section TupleAndBilinForm

/-- The `m`-tuple of `m × m` real matrices placing `X` in slot `0`, `Y` in slot `1`, and `P r`
in slot `r + 2` for `r : Fin (m - 2)`. -/
def mdTuple {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) : Fin m → Matrix (Fin m) (Fin m) ℝ :=
  fun i ↦ if hi0 : i.val = 0 then X else if hi1 : i.val = 1 then Y else P ⟨i.val - 2, by omega⟩

/-- Definitional unfolding of `Matrix.mdTuple`. -/
theorem mdTuple_def {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mdTuple X Y P =
      fun i ↦ if hi0 : i.val = 0 then X else if hi1 : i.val = 1 then Y
        else P ⟨i.val - 2, by omega⟩ :=
  rfl

/-- Evaluating `Matrix.mdTuple X Y P` at index `0` returns `X`. -/
@[simp, grind =]
theorem mdTuple_zero {m : ℕ} (hm : 0 < m) (X Y : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mdTuple X Y P ⟨0, hm⟩ = X := by
  simp [mdTuple]

/-- Evaluating `Matrix.mdTuple X Y P` at index `1` returns `Y`. -/
@[simp, grind =]
theorem mdTuple_one {m : ℕ} (hm : 1 < m) (X Y : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mdTuple X Y P ⟨1, hm⟩ = Y := by
  simp [mdTuple]

/-- Evaluating `Matrix.mdTuple X Y P` at index `r + 2` returns `P r`. -/
@[simp, grind =]
theorem mdTuple_add_two {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) (r : Fin (m - 2)) (hr : r.val + 2 < m) :
    mdTuple X Y P ⟨r.val + 2, hr⟩ = P r := by
  simp [mdTuple]

private lemma mdTuple_eq_update_zero {m : ℕ} (hm : 2 ≤ m) (X Y : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mdTuple X Y P = Function.update (mdTuple 0 Y P) ⟨0, by omega⟩ X := by
  funext i
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi; simp [mdTuple]
  · simp [mdTuple, hi, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]

private lemma mdTuple_eq_update_one {m : ℕ} (hm : 2 ≤ m) (X Y : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mdTuple X Y P = Function.update (mdTuple X 0 P) ⟨1, by omega⟩ Y := by
  funext i
  by_cases hi : i = ⟨1, by omega⟩
  · subst hi; simp [mdTuple]
  · have hi1 : i.val ≠ 1 := fun h ↦ hi (Fin.ext h)
    by_cases hi0 : i.val = 0 <;> simp [mdTuple, hi, hi0, hi1]

/-- Additivity of `Matrix.mixedDiscriminant` in the first slot of `mdTuple` (`2 ≤ m`). -/
theorem mixedDiscriminant_mdTuple_add_left {m : ℕ} (hm : 2 ≤ m)
    (X₁ X₂ Y : Matrix (Fin m) (Fin m) ℝ) (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (mdTuple (X₁ + X₂) Y P) =
      mixedDiscriminant (mdTuple X₁ Y P) + mixedDiscriminant (mdTuple X₂ Y P) := by
  rw [mdTuple_eq_update_zero hm (X₁ + X₂), mdTuple_eq_update_zero hm X₁,
    mdTuple_eq_update_zero hm X₂, mixedDiscriminant_update_add]

/-- Scalar homogeneity of `Matrix.mixedDiscriminant` in the first slot of `mdTuple` (`2 ≤ m`). -/
theorem mixedDiscriminant_mdTuple_smul_left {m : ℕ} (hm : 2 ≤ m) (c : ℝ)
    (X Y : Matrix (Fin m) (Fin m) ℝ) (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (mdTuple (c • X) Y P) = c * mixedDiscriminant (mdTuple X Y P) := by
  rw [mdTuple_eq_update_zero hm (c • X), mdTuple_eq_update_zero hm X,
    mixedDiscriminant_update_smul]

/-- Additivity of `Matrix.mixedDiscriminant` in the second slot of `mdTuple` (`2 ≤ m`). -/
theorem mixedDiscriminant_mdTuple_add_right {m : ℕ} (hm : 2 ≤ m)
    (X Y₁ Y₂ : Matrix (Fin m) (Fin m) ℝ) (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (mdTuple X (Y₁ + Y₂) P) =
      mixedDiscriminant (mdTuple X Y₁ P) + mixedDiscriminant (mdTuple X Y₂ P) := by
  rw [mdTuple_eq_update_one hm X (Y₁ + Y₂), mdTuple_eq_update_one hm X Y₁,
    mdTuple_eq_update_one hm X Y₂, mixedDiscriminant_update_add]

/-- Scalar homogeneity of `Matrix.mixedDiscriminant` in the second slot of `mdTuple` (`2 ≤ m`). -/
theorem mixedDiscriminant_mdTuple_smul_right {m : ℕ} (hm : 2 ≤ m) (c : ℝ)
    (X Y : Matrix (Fin m) (Fin m) ℝ) (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (mdTuple X (c • Y) P) = c * mixedDiscriminant (mdTuple X Y P) := by
  rw [mdTuple_eq_update_one hm X (c • Y), mdTuple_eq_update_one hm X Y,
    mixedDiscriminant_update_smul]

/-- Swapping `X` and `Y` in `mdTuple X Y P` leaves the mixed discriminant unchanged (`2 ≤ m`). -/
theorem mixedDiscriminant_mdTuple_swap {m : ℕ} (hm : 2 ≤ m)
    (X Y : Matrix (Fin m) (Fin m) ℝ) (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    mixedDiscriminant (mdTuple X Y P) = mixedDiscriminant (mdTuple Y X P) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hcomp : mdTuple Y X P ∘ Equiv.swap i0 i1 = mdTuple X Y P := by
    funext i; simp only [Function.comp_apply]
    by_cases hi0 : i = i0
    · subst hi0; rw [Equiv.swap_apply_left]; simp [mdTuple, i0, i1]
    · by_cases hi1 : i = i1
      · subst hi1; rw [Equiv.swap_apply_right]; simp [mdTuple, i0, i1]
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        simp [mdTuple, show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h),
          show i.val ≠ 1 from fun h ↦ hi1 (Fin.ext h)]
  rw [← hcomp, mixedDiscriminant_comp_perm]

/-- The symmetric bilinear form `(X, Y) ↦ D(X, Y, P₁, ..., P_{m-2})` on the real vector space
`Matrix.symmetricSubmodule (Fin m) ℝ` of `m × m` real symmetric matrices (`2 ≤ m`). -/
def mixedDiscriminantBilinForm {m : ℕ} (hm : 2 ≤ m)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    LinearMap.BilinForm ℝ (Matrix.symmetricSubmodule (Fin m) ℝ) :=
  LinearMap.mk₂ ℝ (fun X Y ↦ mixedDiscriminant (mdTuple X.val Y.val P))
    (fun X₁ X₂ Y ↦ mixedDiscriminant_mdTuple_add_left hm X₁.val X₂.val Y.val P)
    (fun c X Y ↦ mixedDiscriminant_mdTuple_smul_left hm c X.val Y.val P)
    (fun X Y₁ Y₂ ↦ mixedDiscriminant_mdTuple_add_right hm X.val Y₁.val Y₂.val P)
    (fun c X Y ↦ mixedDiscriminant_mdTuple_smul_right hm c X.val Y.val P)

/-- Definitional evaluation formula for `Matrix.mixedDiscriminantBilinForm`. -/
theorem mixedDiscriminantBilinForm_def {m : ℕ} (hm : 2 ≤ m)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ)
    (X Y : Matrix.symmetricSubmodule (Fin m) ℝ) :
    mixedDiscriminantBilinForm hm P X Y = mixedDiscriminant (mdTuple X.val Y.val P) :=
  rfl

/-- Evaluating `Matrix.mixedDiscriminantBilinForm hm P` on `(X, Y)` returns
`Matrix.mixedDiscriminant (mdTuple X.1 Y.1 P)`. -/
@[simp, grind =]
theorem mixedDiscriminantBilinForm_apply {m : ℕ} (hm : 2 ≤ m)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ)
    (X Y : Matrix.symmetricSubmodule (Fin m) ℝ) :
    mixedDiscriminantBilinForm hm P X Y = mixedDiscriminant (mdTuple X.val Y.val P) :=
  rfl

/-- Symmetry of `Matrix.mixedDiscriminantBilinForm`. -/
theorem mixedDiscriminantBilinForm_isSymm {m : ℕ} (hm : 2 ≤ m)
    (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ) :
    (mixedDiscriminantBilinForm hm P).IsSymm :=
  ⟨fun X Y ↦ mixedDiscriminant_mdTuple_swap hm X.val Y.val P⟩

end TupleAndBilinForm

/-! ### Identity-parameter trace formula and signature at `P = fun _ ↦ 1` -/

section IdentityEndpoint

private lemma perm_eq_one_or_swap_of_fix_compl {m : ℕ} {p q : Fin m} (hpq : p ≠ q)
    {σ : Equiv.Perm (Fin m)} (hfix : ∀ k : Fin m, k ≠ p → k ≠ q → σ k = k) :
    σ = 1 ∨ σ = Equiv.swap p q := by
  have hmem : ∀ x : Fin m, x = p ∨ x = q → σ x = p ∨ σ x = q := by
    intro x hx; by_contra hnot; push Not at hnot
    have hxx : σ x = x := σ.injective (hfix (σ x) hnot.1 hnot.2)
    rcases hx with rfl | rfl
    · exact hnot.1 hxx
    · exact hnot.2 hxx
  rcases hmem p (Or.inl rfl) with hp | hp
  · left; ext k
    by_cases hkp : k = p
    · simp [hkp, hp]
    · by_cases hkq : k = q
      · subst hkq
        rcases hmem k (Or.inr rfl) with hq | hq
        · exact (hpq (σ.injective (hp.trans hq.symm))).elim
        · simp [hq]
      · simp [hfix k hkp hkq]
  · right; ext k
    by_cases hkp : k = p
    · subst hkp; simp [hp]
    · by_cases hkq : k = q
      · subst hkq
        rcases hmem k (Or.inr rfl) with hq | hq
        · simp [Equiv.swap_apply_right, hq]
        · exact (hpq (σ.injective (hp.trans hq.symm))).elim
      · rw [hfix k hkp hkq, Equiv.swap_apply_of_ne_of_ne hkp hkq]

private lemma prod_mdTuple_one_eq {m : ℕ} (hm : 2 ≤ m) (X Y : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) :
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin m, mdTuple X Y (fun _ ↦ 1) (τ k) (σ k) k =
      X (τ.symm i0) (τ.symm i0) * Y (τ.symm i1) (τ.symm i1) -
        X (τ.symm i1) (τ.symm i0) * Y (τ.symm i0) (τ.symm i1) := by
  intro i0 i1
  let p : Fin m := τ.symm i0
  let q : Fin m := τ.symm i1
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hpq : p ≠ q := fun h ↦ hi01 (τ.symm.injective h)
  let A := mdTuple X Y (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ))
  have hAp : A (τ p) = X := by simp [A, p, i0]
  have hAq : A (τ q) = Y := by simp [A, q, i1]
  have hAother : ∀ k : Fin m, k ≠ p → k ≠ q → A (τ k) = 1 := by
    intro k hkp hkq
    have h0 : (τ k).val ≠ 0 :=
        fun h ↦ hkp (τ.injective (by rw [τ.apply_symm_apply]; exact Fin.ext h))
    have h1 : (τ k).val ≠ 1 :=
        fun h ↦ hkq (τ.injective (by rw [τ.apply_symm_apply]; exact Fin.ext h))
    simp [A, mdTuple, h0, h1]
  have hpair_ne : (1 : Equiv.Perm (Fin m)) ≠ Equiv.swap p q := fun h ↦ by
    have := congrArg (fun e : Equiv.Perm (Fin m) ↦ e p) h
    simp [Equiv.swap_apply_left, hpq] at this
  have hsub : ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, A (τ k) (σ k) k =
      ∑ σ ∈ ({1, Equiv.swap p q} : Finset (Equiv.Perm (Fin m))),
        (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin m, A (τ k) (σ k) k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hex : ∃ k : Fin m, k ≠ p ∧ k ≠ q ∧ σ k ≠ k := by
      by_contra hall; push Not at hall
      rcases perm_eq_one_or_swap_of_fix_compl hpq hall with rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2 rfl
    rcases hex with ⟨k, hkp, hkq, hσk⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ k)
      (by rw [hAother k hkp hkq, Matrix.one_apply_ne hσk]), mul_zero]
  rw [hsub, Finset.sum_pair hpair_ne]
  have hprod_erase : ∀ σ : Equiv.Perm (Fin m), (∀ k, k ≠ p → k ≠ q → σ k = k) →
      ∏ k : Fin m, A (τ k) (σ k) k = A (τ p) (σ p) p * A (τ q) (σ q) q := by
    intro σ hfix
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase (Finset.univ.erase p) _
        (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
    have hone : ∏ k ∈ (Finset.univ.erase p).erase q, A (τ k) (σ k) k = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkq : k ≠ q := (Finset.mem_erase.mp hk).1
      have hkp : k ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [hAother k hkp hkq, hfix k hkp hkq, Matrix.one_apply_eq]
    rw [hone, mul_one]
  rw [hprod_erase 1 (fun _ _ _ ↦ rfl),
    hprod_erase (Equiv.swap p q) (fun k hkp hkq ↦ Equiv.swap_apply_of_ne_of_ne hkp hkq),
    hAp, hAq, map_one, Units.val_one, Int.cast_one, one_mul,
    Equiv.Perm.sign_swap hpq, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    Equiv.Perm.one_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Exact closed form for the mixed discriminant against `m - 2` copies of the identity matrix
(`2 ≤ m`): `m * (m - 1) * D(X, Y, 1, ..., 1) = X.trace * Y.trace - (X * Y).trace`. -/
theorem mul_mixedDiscriminant_mdTuple_one {m : ℕ} (hm : 2 ≤ m)
    (X Y : Matrix (Fin m) (Fin m) ℝ) :
    (m : ℝ) * ((m : ℝ) - 1) * mixedDiscriminant (mdTuple X Y (fun _ ↦ 1)) =
      X.trace * Y.trace - (X * Y).trace := by
  have hm_fac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let f : Fin m → Fin m → ℝ := fun a b ↦ X a a * Y b b - X b a * Y a b
  rw [mixedDiscriminant_eq_sum_perm]
  simp_rw [prod_mdTuple_one_eq hm X Y]
  change (m : ℝ) * ((m : ℝ) - 1) *
      ((1 / (m.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin m), f (τ.symm i0) (τ.symm i1)) =
    X.trace * Y.trace - (X * Y).trace
  have hinv : ∑ τ : Equiv.Perm (Fin m), f (τ.symm i0) (τ.symm i1) =
      ∑ τ : Equiv.Perm (Fin m), f (τ i0) (τ i1) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun τ ↦ f (τ i0) (τ i1))
  rw [hinv]
  have hindep : ∀ p q : Fin m, p ≠ q →
      ∑ τ : Equiv.Perm (Fin m), f (τ p) (τ q) = ∑ τ : Equiv.Perm (Fin m), f (τ i0) (τ i1) := by
    intro p q hpq
    have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    let α : Equiv.Perm (Fin m) := Equiv.swap i0 p
    have hαp : α i1 ≠ p := fun h ↦ hi01 (α.injective (by simpa [α] using h.symm))
    let β : Equiv.Perm (Fin m) := Equiv.swap (α i1) q
    let ρ : Equiv.Perm (Fin m) := α.trans β
    have hρ0 : ρ i0 = p := by simp [ρ, α, β, Equiv.swap_apply_of_ne_of_ne hαp.symm hpq]
    have hρ1 : ρ i1 = q := by simp [ρ, α, β]
    have hcomp := Equiv.sum_comp (Equiv.mulRight ρ) (fun τ : Equiv.Perm (Fin m) ↦ f (τ i0) (τ i1))
    simpa [Equiv.Perm.mul_apply, hρ0, hρ1] using hcomp
  have hoff_card : ((Finset.univ : Finset (Fin m)).offDiag.card : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have hle : m ≤ m * m := Nat.le_mul_self m
    rw [Nat.cast_sub hle, Nat.cast_mul]; ring
  have hsum_off : ((m : ℝ) * ((m : ℝ) - 1)) * ∑ τ : Equiv.Perm (Fin m), f (τ i0) (τ i1) =
      (m.factorial : ℝ) * (X.trace * Y.trace - (X * Y).trace) := by
    calc
      ((m : ℝ) * ((m : ℝ) - 1)) * ∑ τ : Equiv.Perm (Fin m), f (τ i0) (τ i1)
          = ∑ _pq ∈ (Finset.univ : Finset (Fin m)).offDiag,
              ∑ τ : Equiv.Perm (Fin m), f (τ i0) (τ i1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hoff_card]
      _ = ∑ pq ∈ (Finset.univ : Finset (Fin m)).offDiag,
            ∑ τ : Equiv.Perm (Fin m), f (τ pq.1) (τ pq.2) :=
            Finset.sum_congr rfl fun pq hpq ↦
              (hindep pq.1 pq.2 (Finset.mem_offDiag.mp hpq).2.2).symm
      _ = ∑ τ : Equiv.Perm (Fin m),
            ∑ pq ∈ (Finset.univ : Finset (Fin m)).offDiag, f (τ pq.1) (τ pq.2) := Finset.sum_comm
      _ = ∑ _τ : Equiv.Perm (Fin m), (X.trace * Y.trace - (X * Y).trace) := by
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            have hfull : ∑ pq ∈ (Finset.univ : Finset (Fin m)).offDiag, f (τ pq.1) (τ pq.2) =
                ∑ p : Fin m, ∑ q : Fin m, f (τ p) (τ q) := by
              rw [← Fintype.sum_prod_type']
              refine Finset.sum_subset (Finset.subset_univ _) fun pq _ hnot ↦ ?_
              have hpq_eq : pq.1 = pq.2 := by
                by_contra hne
                exact hnot (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
              simp [f, hpq_eq]
            have hτsum : ∑ p : Fin m, ∑ q : Fin m, f (τ p) (τ q) =
                ∑ a : Fin m, ∑ b : Fin m, f a b :=
              (Equiv.sum_comp τ fun a ↦ ∑ q : Fin m, f a (τ q)).trans
                (Finset.sum_congr rfl fun a _ ↦ Equiv.sum_comp τ (fun b ↦ f a b))
            rw [hfull, hτsum]
            simp only [f, Finset.sum_sub_distrib]
            have htr1 : ∑ a : Fin m, ∑ b : Fin m, X a a * Y b b = X.trace * Y.trace := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, Matrix.diag]
            have htr2 : ∑ a : Fin m, ∑ b : Fin m, X b a * Y a b = (X * Y).trace := by
              rw [Finset.sum_comm]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
            rw [htr1, htr2]
      _ = (m.factorial : ℝ) * (X.trace * Y.trace - (X * Y).trace) := by
            simp [Fintype.card_perm]; ring
  calc
    (m : ℝ) * ((m : ℝ) - 1) *
        ((1 / (m.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin m), f (τ i0) (τ i1))
        = (1 / (m.factorial : ℝ)) *
            (((m : ℝ) * ((m : ℝ) - 1)) * ∑ τ : Equiv.Perm (Fin m), f (τ i0) (τ i1)) := by ring
    _ = (1 / (m.factorial : ℝ)) * ((m.factorial : ℝ) * (X.trace * Y.trace - (X * Y).trace)) := by
          rw [hsum_off]
    _ = X.trace * Y.trace - (X * Y).trace := by field_simp [hm_fac_ne]

private lemma trace_mul_self_eq_sum_sq {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm) :
    (X * X).trace = ∑ i : Fin m, ∑ j : Fin m, X i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hX.apply i j, sq]

private lemma mixedDiscriminantBilinForm_one_nondegenerate {m : ℕ} (hm : 2 ≤ m) :
    (mixedDiscriminantBilinForm hm (fun _ ↦ 1)).Nondegenerate := by
  have hleft : (mixedDiscriminantBilinForm hm (fun _ ↦ 1)).SeparatingLeft := by
    intro X hX
    have hpair : ∀ Y : symmetricSubmodule (Fin m) ℝ,
        X.val.trace * Y.val.trace - (X.val * Y.val).trace = 0 := fun Y ↦ by
      have h0 : mixedDiscriminant (mdTuple X.val Y.val (fun _ ↦ 1)) = 0 := hX Y
      rw [← mul_mixedDiscriminant_mdTuple_one hm X.val Y.val, h0, mul_zero]
    have htrX : X.val.trace = 0 := by
      have h1 := hpair ⟨1, isSymm_one⟩
      simp only [Matrix.trace_one, Fintype.card_fin, Matrix.mul_one] at h1
      have hm1 : (m : ℝ) - 1 ≠ 0 := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      exact (mul_eq_zero.mp (show ((m : ℝ) - 1) * X.val.trace = 0 by linarith)).resolve_left hm1
    have hsq : ∑ i : Fin m, ∑ j : Fin m, X.val i j ^ 2 = 0 := by
      have hXX := hpair X
      rwa [htrX, zero_mul, zero_sub, neg_eq_zero, trace_mul_self_eq_sum_sq X.property] at hXX
    ext i j
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦
      Finset.sum_nonneg fun c _ ↦ sq_nonneg (X.val r c))).mp hsq i (Finset.mem_univ i)
    exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ ↦ sq_nonneg (X.val i c))).mp hrow j (Finset.mem_univ j))
  exact ⟨hleft, fun Y hY ↦ hleft Y fun X ↦
    ((mixedDiscriminantBilinForm_isSymm hm (fun _ ↦ 1)).eq Y X).trans (hY X)⟩

private lemma sigPos_mixedDiscriminantBilinForm_one {m : ℕ} (hm : 2 ≤ m) :
    _root_.sigPos (mixedDiscriminantBilinForm hm (fun _ ↦ 1)).toQuadraticMap = 1 := by
  let B := mixedDiscriminantBilinForm hm (fun _ ↦ 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  let φ : symmetricSubmodule (Fin m) ℝ →ₗ[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin m) ℝ ℝ).comp (symmetricSubmodule (Fin m) ℝ).subtype
  have hker : ∀ X ∈ LinearMap.ker φ, B X X ≤ 0 := by
    intro X hX
    have htr : X.val.trace = 0 := hX
    have hmul : (m : ℝ) * ((m : ℝ) - 1) * B X X ≤ 0 := by
      change (m : ℝ) * ((m : ℝ) - 1) * mixedDiscriminant (mdTuple X.val X.val (fun _ ↦ 1)) ≤ 0
      rw [mul_mixedDiscriminant_mdTuple_one hm X.val X.val, htr, zero_mul, zero_sub,
        trace_mul_self_eq_sum_sq X.property, neg_nonpos]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    exact nonpos_of_mul_nonpos_right hmul hm_pos
  have hAF : B.IsHyperbolicForm :=
    fun X Y hY ↦ (mixedDiscriminantBilinForm_isSymm hm (fun _ ↦ 1)).mul_self_le_sq_of_nonpos_ker
      hker hY
  have hle : _root_.sigPos B.toQuadraticMap ≤ 1 :=
    (mixedDiscriminantBilinForm_isSymm hm
      (fun _ ↦ 1)).sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm.mpr hAF
  let e₀ : symmetricSubmodule (Fin m) ℝ := ⟨1, isSymm_one⟩
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun M : symmetricSubmodule (Fin m) ℝ ↦ M.val ⟨0, by omega⟩ ⟨0, by omega⟩) h0
    simp [e₀] at this
  have hmd1 : mdTuple (1 : Matrix (Fin m) (Fin m) ℝ) 1 (fun _ ↦ 1) = fun _ ↦ 1 := by
    funext i; by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;> simp [mdTuple, hi0, hi1]
  have hposDef : (B.toQuadraticMap.restrict (ℝ ∙ e₀)).PosDef := by
    rintro ⟨v, hv⟩ hv0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c ≠ 0 := by rintro rfl; exact hv0 (by simp)
    rw [QuadraticMap.restrict_apply, B.toQuadraticMap.map_smul,
      LinearMap.BilinMap.toQuadraticMap_apply, mixedDiscriminantBilinForm_apply, smul_eq_mul]
    simp only [e₀, hmd1, mixedDiscriminant_one, mul_one]
    exact mul_self_pos.mpr hc
  have hge : 1 ≤ _root_.sigPos B.toQuadraticMap := by
    rw [← finrank_span_singleton (K := ℝ) he₀_ne]
    exact le_sigPos_of_posDef B.toQuadraticMap hposDef
  exact le_antisymm hle hge

end IdentityEndpoint

/-! ### Simultaneous inductive proof for positive definite parameters -/

section PositiveDefiniteInduction

private lemma isSymm_of_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    A.IsSymm := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian

private lemma isSymm_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    A.IsSymm :=
  isSymm_of_posSemidef hA.posSemidef

private lemma mixedDiscriminant_mdTuple_pos_of_posDef {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (hP : ∀ r, (P r).PosDef) :
    0 < mixedDiscriminant (mdTuple H H P) := by
  refine mixedDiscriminant_pos_of_posDef fun i ↦ ?_
  by_cases hi0 : i.val = 0
  · simpa [mdTuple, hi0] using hH
  · by_cases hi1 : i.val = 1
    · simpa [mdTuple, hi0, hi1] using hH
    · simpa [mdTuple, hi0, hi1] using hP ⟨i.val - 2, by omega⟩

private lemma eq_smul_of_nondeg_and_hyperbolic {m : ℕ} (hm : 2 ≤ m)
    {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ}
    (hnondeg : (mixedDiscriminantBilinForm hm P).Nondegenerate)
    (hAF : (mixedDiscriminantBilinForm hm P).IsHyperbolicForm)
    (hP : ∀ r, (P r).PosDef) {X H : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) (hH : H.PosDef)
    (heq : mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple H H P) =
      mixedDiscriminant (mdTuple X H P) ^ 2) :
    ∃ c : ℝ, X = c • H := by
  let B := mixedDiscriminantBilinForm hm P
  have hBsymm : B.IsSymm := mixedDiscriminantBilinForm_isSymm hm P
  let x : symmetricSubmodule (Fin m) ℝ := ⟨X, hX⟩
  let h : symmetricSubmodule (Fin m) ℝ := ⟨H, isSymm_of_posDef hH⟩
  have hhh : 0 < B h h := mixedDiscriminant_mdTuple_pos_of_posDef hH hP
  let c : ℝ := B x h / B h h
  let z : symmetricSubmodule (Fin m) ℝ := x - c • h
  have hzh : B z h = 0 := by
    simp only [z, c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hhh.ne', sub_self]
  have hzz : B z z = 0 := by
    have hexp : B z z = B x x - 2 * c * B x h + c ^ 2 * B h h := by
      simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hBsymm.eq h x]; ring
    have heq' : B x x * B h h = (B x h) ^ 2 := heq
    have hne : B h h ≠ 0 := hhh.ne'
    rw [hexp]; dsimp only [c]; field_simp [hne]; linarith
  have horth : ∀ w : symmetricSubmodule (Fin m) ℝ, B w h = 0 → B w w ≤ 0 := fun w hwh ↦ by
    have hle := hAF w h hhh.le
    rw [hwh, zero_pow two_ne_zero] at hle
    exact nonpos_of_mul_nonpos_left hle hhh
  have hz0 : z = 0 := hnondeg.1 z (hBsymm.eq_zero_of_nonpos_ker_of_self_eq_zero hhh horth hzh hzz)
  exact ⟨c, congrArg Subtype.val (sub_eq_zero.mp hz0)⟩

private lemma mixedDiscriminant_update_single_aux {n : ℕ}
    (A : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) :
    mixedDiscriminant (Function.update A 0 (Matrix.single j j 1)) =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        mixedDiscriminant
          (fun i : Fin n ↦
            (A i.succ).submatrix (Equiv.swap 0 j ∘ Fin.succ) (Equiv.swap 0 j ∘ Fin.succ)) := by
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
  rw [← mixedDiscriminant_submatrix_equiv _ e]
  have hfun :
      (fun i ↦ (Function.update A 0 (Matrix.single j j 1) i).submatrix e e) =
        Function.update (fun i ↦ (A i).submatrix e e) 0 (Matrix.single 0 0 1) := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp only [Function.update_self]
      have hsw : ∀ x : Fin (n + 1), j = Equiv.swap 0 j x ↔ x = 0 := fun x ↦
        ⟨fun h ↦ by simpa using congrArg (Equiv.swap 0 j) h.symm, fun h ↦ by simp [h]⟩
      ext r c; simp only [e, Matrix.single, Matrix.submatrix_apply, Matrix.of_apply, hsw]; grind
    · simp [Function.update_of_ne hi]
  rw [hfun, mixedDiscriminant_update_single_zero]; rfl

private lemma diagonal_eq_sum_single_aux {m : ℕ} (d : Fin m → ℝ) :
    Matrix.diagonal d = ∑ j : Fin m, d j • Matrix.single j j (1 : ℝ) := by
  ext r c
  simp only [Matrix.diagonal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single, Matrix.of_apply]
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hrc, ↓reduceIte]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    by_cases hj : j = r
    · subst hj; simp [hrc]
    · simp [hj]

private lemma exists_swap_succ_eq {n : ℕ} (j a : Fin (n + 1)) (haj : a ≠ j) :
    ∃ r : Fin n, Equiv.swap 0 j r.succ = a := by
  let b : Fin (n + 1) := Equiv.swap 0 j a
  have hb0 : b ≠ 0 := fun h0 ↦ haj (by simpa [b] using congrArg (Equiv.swap 0 j) h0)
  obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hb0
  exact ⟨r, by simp [hr, b]⟩

private lemma continuous_sum_aux {X α : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_prod_aux {X α : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_mixedDiscriminant {m : ℕ} :
    Continuous (mixedDiscriminant (m := m)) := by
  have hcont_det : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M.det) := by
    have hfun : (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M.det) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, M (σ i) i := by
      ext M; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    exact continuous_sum_aux _ fun σ _ ↦ continuous_const.mul
      (continuous_prod_aux _ fun i _ ↦ (continuous_apply i).comp (continuous_apply (σ i)))
  rw [funext mixedDiscriminant_def]
  refine continuous_const.mul (continuous_sum_aux _ fun I _ ↦ continuous_const.mul ?_)
  have hsum_mat : Continuous (fun A : Fin m → Matrix (Fin m) (Fin m) ℝ ↦ ∑ i ∈ I, A i) :=
    continuous_pi fun r ↦ continuous_pi fun c ↦ by
      simp_rw [Matrix.sum_apply]
      exact continuous_sum_aux _ fun i _ ↦
        (continuous_apply c).comp ((continuous_apply r).comp (continuous_apply i))
  exact hcont_det.comp hsum_mat

private lemma sigPos_eq_one_of_forall_posDef_nondeg {m : ℕ} (hm : 2 ≤ m)
    (hnondeg_all : ∀ Q : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ,
      (∀ r, (Q r).PosDef) → (mixedDiscriminantBilinForm hm Q).Nondegenerate)
    {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ} (hP : ∀ r, (P r).PosDef) :
    _root_.sigPos (mixedDiscriminantBilinForm hm P).toQuadraticMap = 1 := by
  open scoped Matrix.Norms.Elementwise in
  let Pt : ℝ → Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ :=
    fun t r ↦ (1 - t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • P r
  let Q : ℝ → _root_.QuadraticForm ℝ (symmetricSubmodule (Fin m) ℝ) :=
    fun t ↦ (mixedDiscriminantBilinForm hm (Pt t)).toQuadraticMap
  have hPt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin (m - 2), (Pt t r).PosDef := by
    rintro t ⟨ht0, ht1⟩ r
    rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
    · simpa [Pt] using Matrix.PosDef.one
    · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
      · simpa [Pt] using hP r
      · exact (Matrix.PosDef.one.smul (sub_pos.mpr ht1_lt)).add ((hP r).smul ht0_pos)
  have hQ_nondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Q t).Nondegenerate := by
    intro t ht
    have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    have hflip : (mixedDiscriminantBilinForm hm (Pt t)).flip =
        mixedDiscriminantBilinForm hm (Pt t) :=
      LinearMap.ext₂ fun X Y ↦ (mixedDiscriminantBilinForm_isSymm hm (Pt t)).eq Y X
    exact (hnondeg_all (Pt t) (hPt_pos t ht)).toQuadraticMap hflip
  have hcont : Continuous (fun p : ℝ × symmetricSubmodule (Fin m) ℝ ↦ Q p.1 p.2) := by
    refine continuous_mixedDiscriminant.comp (continuous_pi fun i ↦ ?_)
    by_cases hi0 : i.val = 0
    · simp only [mdTuple, hi0, ↓reduceDIte]
      exact continuous_subtypeVal.comp continuous_snd
    · by_cases hi1 : i.val = 1
      · simp only [mdTuple, hi1, ↓reduceDIte]
        exact continuous_subtypeVal.comp continuous_snd
      · simp only [mdTuple, hi0, hi1, ↓reduceDIte, Pt]
        exact ((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_fst.smul continuous_const)
  have h01 := QuadraticForm.sigPos_eq_of_continuous_nondegenerate_Icc hcont hQ_nondeg
  have hPt0 : Pt 0 = fun _ ↦ 1 := by ext r i j; simp [Pt]
  have hPt1 : Pt 1 = P := by ext r i j; simp [Pt]
  have hQ0 : Q 0 = (mixedDiscriminantBilinForm hm (fun _ ↦ 1)).toQuadraticMap := by simp [Q, hPt0]
  have hQ1 : Q 1 = (mixedDiscriminantBilinForm hm P).toQuadraticMap := by simp [Q, hPt1]
  rw [hQ0, hQ1, sigPos_mixedDiscriminantBilinForm_one hm] at h01
  exact h01.symm

private lemma cofactor_orth_and_sum_eq_zero {n : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ n + 1)
    {X' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {P' : Fin ((n + 1) - 2) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {μ : Fin (n + 1) → ℝ} (hX' : X'.IsSymm)
    (hP'0 : P' ⟨0, by omega⟩ = Matrix.diagonal μ)
    (hker' : ∀ Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Z.IsSymm → mixedDiscriminant (mdTuple X' Z P') = 0) :
    let ι : Fin (n + 1) → Fin n → Fin (n + 1) := fun j ↦ Equiv.swap 0 j ∘ Fin.succ
    let Xsub : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ := fun j ↦ X'.submatrix (ι j) (ι j)
    let Hsub : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ :=
      fun j ↦ (P' ⟨0, by omega⟩).submatrix (ι j) (ι j)
    let Psub : Fin (n + 1) → Fin (n - 2) → Matrix (Fin n) (Fin n) ℝ :=
      fun j s ↦ (P' ⟨s.val + 1, by omega⟩).submatrix (ι j) (ι j)
    (∀ j : Fin (n + 1), mixedDiscriminant (mdTuple (Xsub j) (Hsub j) (Psub j)) = 0) ∧
      ∑ j : Fin (n + 1),
        μ j * ((1 / ((n + 1 : ℕ) : ℝ)) *
          mixedDiscriminant (mdTuple (Xsub j) (Xsub j) (Psub j))) = 0 := by
  intro ι Xsub Hsub Psub
  have hnp1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hsingle_symm : (Matrix.single j j (1 : ℝ)).IsSymm := by
      ext r c; simp [Matrix.single]; grind
    have h0 := hker' (Matrix.single j j 1) hsingle_symm
    rw [mixedDiscriminant_mdTuple_swap hm] at h0
    have hupd : mdTuple (Matrix.single j j (1 : ℝ)) X' P' =
        Function.update (mdTuple 0 X' P') 0 (Matrix.single j j 1) := by
      simpa using mdTuple_eq_update_zero hm (Matrix.single j j 1) X' P'
    rw [hupd, mixedDiscriminant_update_single_aux] at h0
    have htail : (fun i : Fin n ↦
          ((mdTuple (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) X' P') i.succ).submatrix
            (ι j) (ι j)) =
        mdTuple (Xsub j) (Hsub j) (Psub j) := by
      funext i
      by_cases hi0 : i.val = 0
      · simp only [mdTuple, Fin.val_succ, hi0]; simp [Xsub]
      · by_cases hi1 : i.val = 1
        · simp only [mdTuple, Fin.val_succ, hi1, ↓reduceDIte]; rfl
        · have hs0 : (i.succ).val ≠ 0 := Nat.succ_ne_zero i.val
          have hs1 : (i.succ).val ≠ 1 := fun h ↦ hi0 (Nat.succ.inj h)
          simp only [mdTuple, hi0, hi1, hs0, hs1, ↓reduceDIte, Psub]
          congr 2; ext; simp only [Fin.val_succ]; omega
    rw [htail] at h0
    exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero hnp1_ne)
  · have hXX0 : mixedDiscriminant (mdTuple X' X' P') = 0 := hker' X' hX'
    let i₂ : Fin (n + 1) := ⟨2, by omega⟩
    let M := mdTuple X' X' P' ∘ Equiv.swap 0 i₂
    have hM_eq : mixedDiscriminant M = 0 := by rw [mixedDiscriminant_comp_perm, hXX0]
    have hM0 : M 0 = Matrix.diagonal μ := by
      simp only [M, Function.comp_apply, Equiv.swap_apply_left, mdTuple, i₂]
      exact hP'0
    rw [← Function.update_eq_self 0 M, hM0, diagonal_eq_sum_single_aux,
      mixedDiscriminant_update_sum] at hM_eq
    rw [← hM_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mixedDiscriminant_update_smul, mixedDiscriminant_update_single_aux]
    congr 3
    funext i
    by_cases hi0 : i.val = 0
    · have hs : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi0])
      have hne0 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      have hne2 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ i₂ := fun h ↦ by
        have := congrArg Fin.val h; simp [i₂] at this
      simp [M, hs, Equiv.swap_apply_of_ne_of_ne hne0 hne2, mdTuple, hi0, Xsub, ι]
    · by_cases hi1 : i.val = 1
      · have hs : i.succ = i₂ := Fin.ext (by simp [hi1, i₂])
        simp [M, hs, Equiv.swap_apply_right, mdTuple, hi1, Xsub, ι]
      · have hs0 : i.succ ≠ 0 := Fin.succ_ne_zero i
        have hs2 : i.succ ≠ i₂ := fun h ↦ hi1 (Nat.succ.inj (congrArg Fin.val h))
        have hsw : Equiv.swap 0 i₂ i.succ = i.succ := Equiv.swap_apply_of_ne_of_ne hs0 hs2
        have hv0 : (i.succ).val ≠ 0 := Nat.succ_ne_zero i.val
        have hv1 : (i.succ).val ≠ 1 := fun h ↦ hi0 (Nat.succ.inj h)
        simp only [M, Function.comp_apply, hsw, mdTuple, hi0, hi1, hv0, hv1, ↓reduceDIte, Psub]
        congr 2; ext; simp only [Fin.val_succ]; omega

private lemma eq_zero_of_kernel_step {n : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ n + 1)
    (ih : ∀ P₀ : Fin (n - 2) → Matrix (Fin n) (Fin n) ℝ,
      (∀ s, (P₀ s).PosDef) →
        (mixedDiscriminantBilinForm hn P₀).Nondegenerate ∧
          _root_.sigPos (mixedDiscriminantBilinForm hn P₀).toQuadraticMap = 1)
    {P : Fin ((n + 1) - 2) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP : ∀ r, (P r).PosDef)
    {X : symmetricSubmodule (Fin (n + 1)) ℝ}
    (hker : ∀ Y : symmetricSubmodule (Fin (n + 1)) ℝ, mixedDiscriminantBilinForm hm P X Y = 0) :
    X = 0 := by
  let r₀ : Fin ((n + 1) - 2) := ⟨0, by omega⟩
  have hQ_herm : (P r₀).IsHermitian := (hP r₀).isHermitian
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := hQ_herm.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hQ_herm.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hQ_herm.eigenvectorUnitary
  have hU_orth_t : Uᵀ ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
    ⟨by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hUUt,
     by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hUtU⟩
  have hU_inj : Function.Injective U.mulVec :=
    Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := hQ_herm.eigenvectorUnitary))
  let X' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Uᵀ * X.val * U
  let P' : Fin ((n + 1) - 2) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun r ↦ Uᵀ * P r * U
  have hX'_symm : X'.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, X.property.eq, ← Matrix.mul_assoc]
  have hP'_pos : ∀ r, (P' r).PosDef := fun r ↦ by
    simpa [P', Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hP r).conjTranspose_mul_mul_same hU_inj
  let μ : Fin (n + 1) → ℝ := hQ_herm.eigenvalues
  have hμ_pos : ∀ j, 0 < μ j := fun j ↦ (hP r₀).eigenvalues_pos j
  have hP'0 : P' r₀ = Matrix.diagonal μ := by
    simpa [P', μ, U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hQ_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hker' : ∀ Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Z.IsSymm → mixedDiscriminant (mdTuple X' Z P') = 0 := by
    intro Z hZ
    let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := U * Z * Uᵀ
    have hY_symm : Y.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hZ.eq, ← Matrix.mul_assoc]
    have hZY : Uᵀ * Y * U = Z := by
      calc
        Uᵀ * (U * Z * Uᵀ) * U = (Uᵀ * U) * Z * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Z := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
    have htuple : mdTuple X' Z P' = fun i ↦ Uᵀ * mdTuple X.val Y P i * U := by
      funext i
      by_cases hi0 : i.val = 0
      · simp [mdTuple, hi0, X']
      · by_cases hi1 : i.val = 1
        · simp [mdTuple, hi1, hZY]
        · simp [mdTuple, hi0, hi1, P']
    have hconj := mixedDiscriminant_orthogonal_conj (mdTuple X.val Y P) hU_orth_t
    simp only [Matrix.transpose_transpose] at hconj
    rw [htuple, hconj]
    exact hker ⟨Y, hY_symm⟩
  let ι : Fin (n + 1) → Fin n → Fin (n + 1) := fun j ↦ Equiv.swap 0 j ∘ Fin.succ
  have hι_inj : ∀ j, Function.Injective (ι j) := fun j ↦
    (Equiv.swap (0 : Fin (n + 1)) j).injective.comp (Fin.succ_injective n)
  let Xsub : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ := fun j ↦ X'.submatrix (ι j) (ι j)
  let Hsub : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ := fun j ↦ (P' r₀).submatrix (ι j) (ι j)
  let Psub : Fin (n + 1) → Fin (n - 2) → Matrix (Fin n) (Fin n) ℝ :=
    fun j s ↦ (P' ⟨s.val + 1, by omega⟩).submatrix (ι j) (ι j)
  obtain ⟨horth_raw, hsum_raw⟩ := cofactor_orth_and_sum_eq_zero hn hm hX'_symm hP'0 hker'
  have horth_sub : ∀ j : Fin (n + 1),
      mixedDiscriminant (mdTuple (Xsub j) (Hsub j) (Psub j)) = 0 := horth_raw
  have hsum_zero : ∑ j : Fin (n + 1),
      μ j * ((1 / ((n + 1 : ℕ) : ℝ)) *
        mixedDiscriminant (mdTuple (Xsub j) (Xsub j) (Psub j))) = 0 := hsum_raw
  have hnp1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hd_nonpos : ∀ j : Fin (n + 1),
      mixedDiscriminant (mdTuple (Xsub j) (Xsub j) (Psub j)) ≤ 0 := by
    intro j
    have hPsub_pos : ∀ s, (Psub j s).PosDef := fun s ↦ (hP'_pos _).submatrix (hι_inj j)
    have hHsub_pos : (Hsub j).PosDef := (hP'_pos r₀).submatrix (hι_inj j)
    obtain ⟨_, hsig_j⟩ := ih (Psub j) hPsub_pos
    have hAF_j : (mixedDiscriminantBilinForm hn (Psub j)).IsHyperbolicForm :=
      (mixedDiscriminantBilinForm_isSymm hn
        (Psub j)).sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm.mp hsig_j.le
    have hHH_pos : 0 < mixedDiscriminant (mdTuple (Hsub j) (Hsub j) (Psub j)) :=
      mixedDiscriminant_mdTuple_pos_of_posDef hHsub_pos hPsub_pos
    have hcs := hAF_j ⟨Xsub j, hX'_symm.submatrix (ι j)⟩
      ⟨Hsub j, isSymm_of_posDef hHsub_pos⟩ hHH_pos.le
    simp only [mixedDiscriminantBilinForm_apply, horth_sub j, zero_pow two_ne_zero] at hcs
    exact nonpos_of_mul_nonpos_left hcs hHH_pos
  have hXsub_zero : ∀ j : Fin (n + 1), Xsub j = 0 := by
    intro j
    have hterm_nonpos : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        μ k * ((1 / ((n + 1 : ℕ) : ℝ)) *
          mixedDiscriminant (mdTuple (Xsub k) (Xsub k) (Psub k))) ≤ 0 := fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hμ_pos k).le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hd_nonpos k))
    have hj0 := (Finset.sum_eq_zero_iff_of_nonpos hterm_nonpos).mp
      hsum_zero j (Finset.mem_univ j)
    have hd_eq0 : mixedDiscriminant (mdTuple (Xsub j) (Xsub j) (Psub j)) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_left (hμ_pos j).ne')).resolve_left
        (one_div_ne_zero hnp1_ne)
    have hPsub_pos : ∀ s, (Psub j s).PosDef := fun s ↦ (hP'_pos _).submatrix (hι_inj j)
    have hHsub_pos : (Hsub j).PosDef := (hP'_pos r₀).submatrix (hι_inj j)
    obtain ⟨hnondeg_j, hsig_j⟩ := ih (Psub j) hPsub_pos
    have hAF_j : (mixedDiscriminantBilinForm hn (Psub j)).IsHyperbolicForm :=
      (mixedDiscriminantBilinForm_isSymm hn
        (Psub j)).sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm.mp hsig_j.le
    have heq_j :
        mixedDiscriminant (mdTuple (Xsub j) (Xsub j) (Psub j)) *
          mixedDiscriminant (mdTuple (Hsub j) (Hsub j) (Psub j)) =
        mixedDiscriminant (mdTuple (Xsub j) (Hsub j) (Psub j)) ^ 2 := by
      rw [hd_eq0, zero_mul, horth_sub j, zero_pow two_ne_zero]
    obtain ⟨c, hc⟩ := eq_smul_of_nondeg_and_hyperbolic hn hnondeg_j hAF_j hPsub_pos
      (hX'_symm.submatrix (ι j)) hHsub_pos heq_j
    change Xsub j = c • Hsub j at hc
    have hHH_pos : 0 < mixedDiscriminant (mdTuple (Hsub j) (Hsub j) (Psub j)) :=
      mixedDiscriminant_mdTuple_pos_of_posDef hHsub_pos hPsub_pos
    have hc0 : c = 0 := by
      have horth_c := horth_sub j
      rw [hc, mixedDiscriminant_mdTuple_smul_left hn] at horth_c
      exact (mul_eq_zero.mp horth_c).resolve_right hHH_pos.ne'
    rw [hc, hc0, zero_smul]
  have hX'_zero : X' = 0 := by
    ext a b
    have hex_j : ∃ j : Fin (n + 1), a ≠ j ∧ b ≠ j := by
      by_cases h0 : a.val ≠ 0 ∧ b.val ≠ 0
      · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congrArg Fin.val h),
          fun h ↦ h0.2 (congrArg Fin.val h)⟩
      · by_cases h1 : a.val ≠ 1 ∧ b.val ≠ 1
        · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congrArg Fin.val h),
            fun h ↦ h1.2 (congrArg Fin.val h)⟩
        · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp only at this; omega
          · intro h; have := congrArg Fin.val h; simp only at this; omega
    obtain ⟨j, haj, hbj⟩ := hex_j
    obtain ⟨r, hr⟩ := exists_swap_succ_eq j a haj
    obtain ⟨c, hc⟩ := exists_swap_succ_eq j b hbj
    have hrc := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r c) (hXsub_zero j)
    simpa [Xsub, ι, Matrix.submatrix_apply, hr, hc] using hrc
  apply Subtype.ext
  calc
    X.val = (U * Uᵀ) * X.val * (U * Uᵀ) := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
    _ = U * X' * Uᵀ := by simp only [X', Matrix.mul_assoc]
    _ = 0 := by rw [hX'_zero, Matrix.mul_zero, Matrix.zero_mul]

private lemma nondeg_and_sigPos_aux :
    ∀ (m : ℕ) (hm : 2 ≤ m) (P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ),
      (∀ r, (P r).PosDef) →
        (mixedDiscriminantBilinForm hm P).Nondegenerate ∧
          _root_.sigPos (mixedDiscriminantBilinForm hm P).toQuadraticMap = 1 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ n ih =>
    intro hm
    by_cases hn : 2 ≤ n
    · have hnondeg_all : ∀ P : Fin ((n + 1) - 2) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          (∀ r, (P r).PosDef) → (mixedDiscriminantBilinForm hm P).Nondegenerate := fun P hP ↦ by
        have hleft : (mixedDiscriminantBilinForm hm P).SeparatingLeft :=
          fun X hker ↦ eq_zero_of_kernel_step hn hm (ih hn) hP hker
        exact ⟨hleft, fun Y hY ↦ hleft Y fun X ↦
          ((mixedDiscriminantBilinForm_isSymm hm P).eq Y X).trans (hY X)⟩
      exact fun P hP ↦ ⟨hnondeg_all P hP, sigPos_eq_one_of_forall_posDef_nondeg hm hnondeg_all hP⟩
    · intro P _
      have hn1 : n = 1 := by omega
      subst hn1
      have hP1 : P = fun _ ↦ 1 := funext fun r ↦ Fin.elim0 r
      rw [hP1]
      exact ⟨mixedDiscriminantBilinForm_one_nondegenerate hm,
        sigPos_mixedDiscriminantBilinForm_one hm⟩

/-- **Aleksandrov's Mixed-Discriminant Nondegeneracy**: when `2 ≤ m` and `P r` is strictly positive
definite for every `r : Fin (m - 2)`, `mixedDiscriminantBilinForm hm P` is nondegenerate on
`Matrix.symmetricSubmodule (Fin m) ℝ`. -/
theorem mixedDiscriminantBilinForm_nondegenerate {m : ℕ} (hm : 2 ≤ m)
    {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ} (hP : ∀ r, (P r).PosDef) :
    (mixedDiscriminantBilinForm hm P).Nondegenerate :=
  (nondeg_and_sigPos_aux m hm P hP).1

/-- **Aleksandrov's Mixed-Discriminant Positive Inertia**: when `2 ≤ m` and `P r` is strictly
positive definite for every `r : Fin (m - 2)`, `mixedDiscriminantBilinForm hm P` has positive index
of inertia equal to `1` on `Matrix.symmetricSubmodule (Fin m) ℝ`. -/
theorem sigPos_mixedDiscriminantBilinForm {m : ℕ} (hm : 2 ≤ m)
    {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ} (hP : ∀ r, (P r).PosDef) :
    _root_.sigPos (mixedDiscriminantBilinForm hm P).toQuadraticMap = 1 :=
  (nondeg_and_sigPos_aux m hm P hP).2

/-- When `2 ≤ m` and `P r` is strictly positive definite for every `r : Fin (m - 2)`,
`mixedDiscriminantBilinForm hm P` is an Aleksandrov–Fenchel hyperbolic bilinear form on
`Matrix.symmetricSubmodule (Fin m) ℝ`. -/
theorem isHyperbolicForm_mixedDiscriminantBilinForm_of_posDef {m : ℕ} (hm : 2 ≤ m)
    {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ} (hP : ∀ r, (P r).PosDef) :
    (mixedDiscriminantBilinForm hm P).IsHyperbolicForm :=
  (mixedDiscriminantBilinForm_isSymm hm P).sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm.mp
    (sigPos_mixedDiscriminantBilinForm hm hP).le

end PositiveDefiniteInduction

/-! ### Reversed Cauchy–Schwarz for PSD parameters and equality characterization -/

section SemidefiniteAndEquality

/-- **Aleksandrov's Mixed-Discriminant Hyperbolicity**: when `2 ≤ m` and `P r` is positive
semidefinite for every `r : Fin (m - 2)`, `mixedDiscriminantBilinForm hm P` is an
Aleksandrov–Fenchel hyperbolic bilinear form on `Matrix.symmetricSubmodule (Fin m) ℝ`. -/
theorem isHyperbolicForm_mixedDiscriminantBilinForm {m : ℕ} (hm : 2 ≤ m)
    {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ} (hP : ∀ r, (P r).PosSemidef) :
    (mixedDiscriminantBilinForm hm P).IsHyperbolicForm := by
  intro X Y hYY
  rcases eq_or_lt_of_le hYY with hYY0 | hYY_pos
  · rw [← hYY0, mul_zero]; exact sq_nonneg _
  · let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let Pε : ℕ → Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ := fun k r ↦ P r + ε k • 1
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
    have hPε_pos : ∀ k r, (Pε k r).PosDef := fun k r ↦
      Matrix.PosDef.posSemidef_add (hP r) (Matrix.PosDef.one.smul (hε_pos k))
    have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_pair : ∀ A B : symmetricSubmodule (Fin m) ℝ,
        Tendsto (fun k ↦ mixedDiscriminantBilinForm hm (Pε k) A B) atTop
          (𝓝 (mixedDiscriminantBilinForm hm P A B)) := by
      intro A B
      have hcont_t : Continuous (fun t : ℝ ↦
          mixedDiscriminant (mdTuple A.val B.val (fun r ↦ P r + t • 1))) := by
        refine continuous_mixedDiscriminant.comp (continuous_pi fun i ↦ ?_)
        by_cases hi0 : i.val = 0
        · simpa [mdTuple, hi0] using continuous_const
        · by_cases hi1 : i.val = 1
          · simpa [mdTuple, hi1] using continuous_const
          · simp only [mdTuple, hi0, hi1, ↓reduceDIte]
            exact continuous_const.add (continuous_id.smul continuous_const)
      have h0 : Tendsto (fun k ↦ mixedDiscriminant (mdTuple A.val B.val (Pε k))) atTop
          (𝓝 (mixedDiscriminant (mdTuple A.val B.val (fun r ↦ P r + (0 : ℝ) • 1)))) :=
        (hcont_t.tendsto 0).comp hε_tend
      have hP0 : (fun r ↦ P r + (0 : ℝ) • 1) = P := by ext r i j; simp
      rw [hP0] at h0
      exact h0
    have hev_pos : ∀ᶠ k in atTop, 0 < mixedDiscriminantBilinForm hm (Pε k) Y Y :=
      (tendsto_order.mp (htend_pair Y Y)).1 0 hYY_pos
    have hev_le : ∀ᶠ k in atTop,
        mixedDiscriminantBilinForm hm (Pε k) X X *
            mixedDiscriminantBilinForm hm (Pε k) Y Y ≤
          (mixedDiscriminantBilinForm hm (Pε k) X Y) ^ 2 := by
      filter_upwards [hev_pos] with k hk
      exact isHyperbolicForm_mixedDiscriminantBilinForm_of_posDef hm (hPε_pos k) X Y hk.le
    exact le_of_tendsto_of_tendsto
      ((htend_pair X X).mul (htend_pair Y Y))
      ((htend_pair X Y).pow 2)
      hev_le

/-- **Aleksandrov's Reversed Cauchy–Schwarz Inequality for Mixed Discriminants**: if `2 ≤ m`,
`X` and `Y` are real symmetric `m × m` matrices, `P r` is positive semidefinite for every `r`, and
`0 ≤ mixedDiscriminant (mdTuple Y Y P)`, then
`mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple Y Y P) ≤
  mixedDiscriminant (mdTuple X Y P) ^ 2`. -/
theorem mixedDiscriminant_mdTuple_mul_le_sq {m : ℕ} (hm : 2 ≤ m)
    {X Y : Matrix (Fin m) (Fin m) ℝ} {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (hP : ∀ r, (P r).PosSemidef)
    (hYY : 0 ≤ mixedDiscriminant (mdTuple Y Y P)) :
    mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple Y Y P) ≤
      mixedDiscriminant (mdTuple X Y P) ^ 2 :=
  isHyperbolicForm_mixedDiscriminantBilinForm hm hP ⟨X, hX⟩ ⟨Y, hY⟩ hYY

/-- **Aleksandrov's Reversed Cauchy–Schwarz Inequality for Positive Semidefinite `Y`**: if `2 ≤ m`,
`X` is a real symmetric `m × m` matrix, and `Y` and every `P r` are positive semidefinite, then
`mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple Y Y P) ≤
  mixedDiscriminant (mdTuple X Y P) ^ 2`. -/
theorem mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef {m : ℕ} (hm : 2 ≤ m)
    {X Y : Matrix (Fin m) (Fin m) ℝ} {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) (hY : Y.PosSemidef) (hP : ∀ r, (P r).PosSemidef) :
    mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple Y Y P) ≤
      mixedDiscriminant (mdTuple X Y P) ^ 2 := by
  refine mixedDiscriminant_mdTuple_mul_le_sq hm hX (isSymm_of_posSemidef hY) hP
    (mixedDiscriminant_nonneg_of_posSemidef fun i ↦ ?_)
  by_cases hi0 : i.val = 0
  · simpa [mdTuple, hi0] using hY
  · by_cases hi1 : i.val = 1
    · simpa [mdTuple, hi1] using hY
    · simpa [mdTuple, hi0, hi1] using hP ⟨i.val - 2, by omega⟩

/-- **Equality Characterization in Aleksandrov's Mixed-Discriminant Inequality**: for `2 ≤ m`,
symmetric `X`, and strictly positive definite `H` and `P r`, equality
`mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple H H P) =
  mixedDiscriminant (mdTuple X H P) ^ 2` holds if and only if `∃ c : ℝ, X = c • H`. -/
theorem mixedDiscriminant_mdTuple_mul_eq_sq_iff {m : ℕ} (hm : 2 ≤ m)
    {X H : Matrix (Fin m) (Fin m) ℝ} {P : Fin (m - 2) → Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) (hH : H.PosDef) (hP : ∀ r, (P r).PosDef) :
    mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple H H P) =
        mixedDiscriminant (mdTuple X H P) ^ 2 ↔
      ∃ c : ℝ, X = c • H := by
  constructor
  · exact eq_smul_of_nondeg_and_hyperbolic hm
      (mixedDiscriminantBilinForm_nondegenerate hm hP)
      (isHyperbolicForm_mixedDiscriminantBilinForm_of_posDef hm hP)
      hP hX hH
  · rintro ⟨c, rfl⟩
    rw [mixedDiscriminant_mdTuple_smul_left hm, mixedDiscriminant_mdTuple_smul_right hm,
      mixedDiscriminant_mdTuple_smul_left hm]
    ring

end SemidefiniteAndEquality

/-! ### Concrete `[Nontrivial]` witnesses and sharpness counterexamples -/

section Witnesses

/-- Active positive membership witness: `1 ∈ symmetricSubmodule (Fin 2) ℝ`. -/
theorem one_mem_symmetricSubmodule_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ symmetricSubmodule (Fin 2) ℝ :=
  isSymm_one

/-- Negative membership witness: `Matrix.single 0 1 1 ∉ symmetricSubmodule (Fin 2) ℝ`. -/
theorem single_zero_one_notMem_symmetricSubmodule_fin_two :
    Matrix.single (0 : Fin 2) 1 (1 : ℝ) ∉ symmetricSubmodule (Fin 2) ℝ := by
  rw [mem_symmetricSubmodule, Matrix.IsSymm.ext_iff]
  intro h; have h01 := h 0 1; simp [Matrix.single] at h01

/-- Strict inequality witness on `Fin 2`: non-proportional positive definite diagonal matrices
`diag(2, 1)` and `diag(1, 2)` satisfy strict reversed Cauchy–Schwarz `4 < (5 / 2) ^ 2`. -/
theorem mixedDiscriminant_mdTuple_mul_lt_sq_fin_two_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let P : Fin (2 - 2) → Matrix (Fin 2) (Fin 2) ℝ := Fin.elim0
    X.PosDef ∧ H.PosDef ∧
      mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple H H P) <
        mixedDiscriminant (mdTuple X H P) ^ 2 := by
  refine ⟨Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num,
    Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  have hfun : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      mdTuple A B Fin.elim0 = fun i : Fin 2 ↦ if i = 0 then A else B := by
    intro A B; funext i; fin_cases i <;> rfl
  rw [hfun, hfun, hfun, mixedDiscriminant_fin_two, mixedDiscriminant_fin_two,
    mixedDiscriminant_fin_two]
  simp; norm_num

/-- Equality witness on `Fin 2`: proportional symmetric matrices `X = 3 • diag(1, 2)` and
`H = diag(1, 2)` achieve equality in Aleksandrov's reversed Cauchy–Schwarz inequality. -/
theorem mixedDiscriminant_mdTuple_mul_eq_sq_fin_two_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let X : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • H
    let P : Fin (2 - 2) → Matrix (Fin 2) (Fin 2) ℝ := Fin.elim0
    mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple H H P) =
      mixedDiscriminant (mdTuple X H P) ^ 2 := by
  intro H X P
  exact (mixedDiscriminant_mdTuple_mul_eq_sq_iff (by decide)
    ((isSymm_diagonal ![1, 2]).smul 3)
    (Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num)
    fun r ↦ Fin.elim0 r).mpr ⟨3, rfl⟩

/-- Sharpness witness for `H.PosDef` in `mixedDiscriminant_mdTuple_mul_eq_sq_iff` on `Fin 2`:
for the degenerate positive semidefinite rank-one matrix `H = single 0 0 1` (`¬ H.PosDef`) and
off-diagonal symmetric `X`, equality `D(X, X) * D(H, H) = 0 = D(X, H) ^ 2` holds without `X`
being a scalar multiple of `H`. -/
theorem mixedDiscriminant_mdTuple_eq_sq_not_smul_of_not_posDef_fin_two :
    ∃ X H : Matrix (Fin 2) (Fin 2) ℝ,
      X.IsSymm ∧ H.IsSymm ∧ ¬ H.PosDef ∧
        mixedDiscriminant (mdTuple X X Fin.elim0) * mixedDiscriminant (mdTuple H H Fin.elim0) =
          mixedDiscriminant (mdTuple X H Fin.elim0) ^ 2 ∧
        ¬ ∃ c : ℝ, X = c • H := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  refine ⟨X, H, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simp [X, eq_comm]
  · ext i j; simp [H, Matrix.single]; grind
  · intro hH
    have h11 : 0 < H 1 1 := hH.diag_pos
    simp [H, Matrix.single] at h11
  · have hfun : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
        mdTuple A B Fin.elim0 = fun i : Fin 2 ↦ if i = 0 then A else B := by
      intro A B; funext i; fin_cases i <;> rfl
    rw [hfun, hfun, hfun, mixedDiscriminant_fin_two, mixedDiscriminant_fin_two,
      mixedDiscriminant_fin_two]
    simp [X, H, Matrix.single]
  · rintro ⟨c, hc⟩
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hc
    simp [X, H, Matrix.single] at h01

/-- Sharpness counterexample on `Fin 2` for the `0 ≤ D(Y, Y, P)` guard in
`mixedDiscriminant_mdTuple_mul_le_sq`: for `X = diag(1, -1)` and off-diagonal `Y`, both symmetric,
`D(X, X) * D(Y, Y) = 1 > 0 = D(X, Y) ^ 2`. -/
theorem mixedDiscriminant_mdTuple_mul_gt_sq_fin_two_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      X.IsSymm ∧ Y.IsSymm ∧
        mixedDiscriminant (mdTuple X Y Fin.elim0) ^ 2 <
          mixedDiscriminant (mdTuple X X Fin.elim0) *
            mixedDiscriminant (mdTuple Y Y Fin.elim0) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine ⟨X, Y, isSymm_diagonal _, ?_, ?_⟩
  · ext i j; simp [Y, eq_comm]
  · have hfun : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
        mdTuple A B Fin.elim0 = fun i : Fin 2 ↦ if i = 0 then A else B := by
      intro A B; funext i; fin_cases i <;> rfl
    rw [hfun, hfun, hfun, mixedDiscriminant_fin_two, mixedDiscriminant_fin_two,
      mixedDiscriminant_fin_two]
    simp [X, Y]; norm_num

/-- Sharpness counterexample on `Fin 3` with strictly positive definite parameter `P = fun _ ↦ 1`:
for `X = diag(1, -1, 0)` and `Y = diag(1, 1, -2)`, every `P r` is `PosDef` and `X, Y` are symmetric,
yet `D(X, X, I₃) * D(Y, Y, I₃) = 1 / 3 > 0 = D(X, Y, I₃) ^ 2`. -/
theorem mixedDiscriminant_mdTuple_mul_gt_sq_fin_three_witness :
    ∃ (X Y : Matrix (Fin 3) (Fin 3) ℝ) (P : Fin (3 - 2) → Matrix (Fin 3) (Fin 3) ℝ),
      X.IsSymm ∧ Y.IsSymm ∧ (∀ r, (P r).PosDef) ∧
        mixedDiscriminant (mdTuple X Y P) ^ 2 <
          mixedDiscriminant (mdTuple X X P) * mixedDiscriminant (mdTuple Y Y P) := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 0]
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -2]
  let P : Fin (3 - 2) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  refine ⟨X, Y, P, isSymm_diagonal _, isSymm_diagonal _, fun _ ↦ Matrix.PosDef.one, ?_⟩
  have hXX := mul_mixedDiscriminant_mdTuple_one (by decide : 2 ≤ 3) X X
  have hYY := mul_mixedDiscriminant_mdTuple_one (by decide : 2 ≤ 3) Y Y
  have hXY := mul_mixedDiscriminant_mdTuple_one (by decide : 2 ≤ 3) X Y
  have htrX : X.trace = 0 := by simp [X, Matrix.trace_diagonal, Fin.sum_univ_three]
  have htrY : Y.trace = 0 := by simp [Y, Matrix.trace_diagonal, Fin.sum_univ_three]; ring
  have htrXX : (X * X).trace = 2 := by
    simp [X, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  have htrYY : (Y * Y).trace = 6 := by
    simp [Y, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  have htrXY : (X * Y).trace = 0 := by
    simp [X, Y, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
  rw [htrX, htrXX] at hXX
  rw [htrY, htrYY] at hYY
  rw [htrX, htrY, htrXY] at hXY
  norm_num at hXX hYY hXY
  have vdXX : mixedDiscriminant (mdTuple X X P) = -1 / 3 := by dsimp [P]; linarith
  have vdYY : mixedDiscriminant (mdTuple Y Y P) = -1 := by dsimp [P]; linarith
  have vdXY : mixedDiscriminant (mdTuple X Y P) = 0 := by dsimp [P]; linarith
  rw [vdXX, vdYY, vdXY]; norm_num

end Witnesses

end Matrix

/-! ### Coordinate-free endomorphism counterparts (`namespace LinearMap`) -/

namespace LinearMap

section Tuple

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The `(finrank ℝ W)`-tuple of endomorphisms of `W` placing `X` in slot `0`, `Y` in slot `1`,
and `P r` in slot `r + 2` for `r : Fin (Module.finrank ℝ W - 2)`. -/
def mdTuple (X Y : W →ₗ[ℝ] W) (P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W) :
    Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W :=
  fun i ↦ if hi0 : i.val = 0 then X else if hi1 : i.val = 1 then Y else P ⟨i.val - 2, by omega⟩

/-- Definitional unfolding of `LinearMap.mdTuple`. -/
theorem mdTuple_def (X Y : W →ₗ[ℝ] W) (P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W) :
    mdTuple X Y P =
      fun i ↦ if hi0 : i.val = 0 then X else if hi1 : i.val = 1 then Y
        else P ⟨i.val - 2, by omega⟩ :=
  rfl

/-- Evaluating `LinearMap.mdTuple X Y P` at index `0` returns `X`. -/
@[simp, grind =]
theorem mdTuple_zero (hm : 0 < Module.finrank ℝ W) (X Y : W →ₗ[ℝ] W)
    (P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W) :
    mdTuple X Y P ⟨0, hm⟩ = X := by
  simp [mdTuple]

/-- Evaluating `LinearMap.mdTuple X Y P` at index `1` returns `Y`. -/
@[simp, grind =]
theorem mdTuple_one (hm : 1 < Module.finrank ℝ W) (X Y : W →ₗ[ℝ] W)
    (P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W) :
    mdTuple X Y P ⟨1, hm⟩ = Y := by
  simp [mdTuple]

/-- Evaluating `LinearMap.mdTuple X Y P` at index `r + 2` returns `P r`. -/
@[simp, grind =]
theorem mdTuple_add_two (X Y : W →ₗ[ℝ] W) (P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W)
    (r : Fin (Module.finrank ℝ W - 2)) (hr : r.val + 2 < Module.finrank ℝ W) :
    mdTuple X Y P ⟨r.val + 2, hr⟩ = P r := by
  simp [mdTuple]

private lemma toMatrix_comp_mdTuple (b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W)
    (X Y : W →ₗ[ℝ] W) (P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W) :
    (fun i ↦ LinearMap.toMatrix b b (mdTuple X Y P i)) =
      Matrix.mdTuple (LinearMap.toMatrix b b X) (LinearMap.toMatrix b b Y)
        (fun r ↦ LinearMap.toMatrix b b (P r)) := by
  funext i
  by_cases hi0 : i.val = 0
  · simp [mdTuple, Matrix.mdTuple, hi0]
  · by_cases hi1 : i.val = 1
    · simp [mdTuple, Matrix.mdTuple, hi1]
    · simp [mdTuple, Matrix.mdTuple, hi0, hi1]

end Tuple

section InnerProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma isSymm_toMatrix_stdOrthonormalBasis {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric) :
    (LinearMap.toMatrix (stdOrthonormalBasis ℝ W).toBasis
      (stdOrthonormalBasis ℝ W).toBasis T).IsSymm := by
  let b := stdOrthonormalBasis ℝ W
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  have h1 : LinearMap.toMatrix b.toBasis b.toBasis T j i = ⟪b j, T (b i)⟫_ℝ := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  have h2 : LinearMap.toMatrix b.toBasis b.toBasis T i j = ⟪b i, T (b j)⟫_ℝ := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rw [h1, h2, real_inner_comm, hT (b i) (b j)]

private lemma posSemidef_toMatrix_stdOrthonormalBasis {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    (hnn : ∀ v : W, 0 ≤ ⟪v, T v⟫_ℝ) :
    (LinearMap.toMatrix (stdOrthonormalBasis ℝ W).toBasis
      (stdOrthonormalBasis ℝ W).toBasis T).PosSemidef :=
  (LinearMap.posSemidef_toMatrix_iff (stdOrthonormalBasis ℝ W)).mpr
    ⟨hT, fun v ↦ by rw [real_inner_comm]; exact hnn v⟩

private lemma posDef_toMatrix_stdOrthonormalBasis {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    (hp : ∀ v : W, v ≠ 0 → 0 < ⟪v, T v⟫_ℝ) :
    (LinearMap.toMatrix (stdOrthonormalBasis ℝ W).toBasis
      (stdOrthonormalBasis ℝ W).toBasis T).PosDef := by
  let b := stdOrthonormalBasis ℝ W
  have hpsd : (LinearMap.toMatrix b.toBasis b.toBasis T).PosSemidef :=
    posSemidef_toMatrix_stdOrthonormalBasis hT fun v ↦ by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hp v hv).le
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  let v : W := b.repr.symm (WithLp.toLp 2 x)
  have hv : v ≠ 0 := fun h0 ↦ hx (by
    have h1 := congrArg (fun w ↦ WithLp.ofLp (b.repr w)) h0
    simpa [v] using h1)
  have hbv : (b.toBasis.repr v : Fin (Module.finrank ℝ W) → ℝ) = x :=
    funext fun j ↦ by rw [OrthonormalBasis.coe_toBasis_repr_apply, b.repr.apply_symm_apply]
  have hmul :
      LinearMap.toMatrix b.toBasis b.toBasis T *ᵥ x =
        (b.toBasis.repr (T v) : Fin (Module.finrank ℝ W) → ℝ) := by
    simpa [hbv] using LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T v
  have hinner :
      star x ⬝ᵥ (LinearMap.toMatrix b.toBasis b.toBasis T *ᵥ x) = ⟪v, T v⟫_ℝ := by
    rw [hmul, star_trivial, ← b.repr.inner_map_map v (T v),
      EuclideanSpace.inner_eq_star_dotProduct, b.repr.apply_symm_apply]
    simp only [dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [OrthonormalBasis.coe_toBasis_repr_apply, mul_comm]
  rw [hinner]
  exact hp v hv

/-- **Coordinate-Free Reversed Cauchy–Schwarz Inequality for Endomorphism Mixed Discriminants**:
on a finite-dimensional real inner product space `W` with `2 ≤ finrank ℝ W`, for self-adjoint
endomorphisms `X, Y`, positive semidefinite self-adjoint endomorphisms `P r`, and
`0 ≤ LinearMap.mixedDiscriminant (mdTuple Y Y P)`,
`LinearMap.mixedDiscriminant (mdTuple X X P) * LinearMap.mixedDiscriminant (mdTuple Y Y P) ≤
  LinearMap.mixedDiscriminant (mdTuple X Y P) ^ 2`. -/
theorem mixedDiscriminant_mdTuple_mul_le_sq (hm : 2 ≤ Module.finrank ℝ W)
    {X Y : W →ₗ[ℝ] W} {P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W}
    (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    (hP : ∀ r, (P r).IsSymmetric ∧ ∀ v : W, 0 ≤ ⟪v, P r v⟫_ℝ)
    (hYY : 0 ≤ LinearMap.mixedDiscriminant (mdTuple Y Y P)) :
    LinearMap.mixedDiscriminant (mdTuple X X P) *
        LinearMap.mixedDiscriminant (mdTuple Y Y P) ≤
      LinearMap.mixedDiscriminant (mdTuple X Y P) ^ 2 := by
  rw [mixedDiscriminant_eq_stdOrthonormalBasis, toMatrix_comp_mdTuple] at hYY ⊢
  rw [mixedDiscriminant_eq_stdOrthonormalBasis, toMatrix_comp_mdTuple,
    mixedDiscriminant_eq_stdOrthonormalBasis, toMatrix_comp_mdTuple]
  exact Matrix.mixedDiscriminant_mdTuple_mul_le_sq hm
    (isSymm_toMatrix_stdOrthonormalBasis hX)
    (isSymm_toMatrix_stdOrthonormalBasis hY)
    (fun r ↦ posSemidef_toMatrix_stdOrthonormalBasis (hP r).1 (hP r).2)
    hYY

/-- **Coordinate-Free Reversed Cauchy–Schwarz Inequality for Positive Semidefinite `Y`**:
on a finite-dimensional real inner product space `W` with `2 ≤ finrank ℝ W`, for a self-adjoint
endomorphism `X` and positive semidefinite self-adjoint endomorphisms `Y` and `P r`,
`LinearMap.mixedDiscriminant (mdTuple X X P) * LinearMap.mixedDiscriminant (mdTuple Y Y P) ≤
  LinearMap.mixedDiscriminant (mdTuple X Y P) ^ 2`. -/
theorem mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef (hm : 2 ≤ Module.finrank ℝ W)
    {X Y : W →ₗ[ℝ] W} {P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W}
    (hX : X.IsSymmetric) (hY : Y.IsSymmetric) (hY_pos : ∀ v : W, 0 ≤ ⟪v, Y v⟫_ℝ)
    (hP : ∀ r, (P r).IsSymmetric ∧ ∀ v : W, 0 ≤ ⟪v, P r v⟫_ℝ) :
    LinearMap.mixedDiscriminant (mdTuple X X P) *
        LinearMap.mixedDiscriminant (mdTuple Y Y P) ≤
      LinearMap.mixedDiscriminant (mdTuple X Y P) ^ 2 := by
  rw [mixedDiscriminant_eq_stdOrthonormalBasis, toMatrix_comp_mdTuple,
    mixedDiscriminant_eq_stdOrthonormalBasis, toMatrix_comp_mdTuple,
    mixedDiscriminant_eq_stdOrthonormalBasis, toMatrix_comp_mdTuple]
  exact Matrix.mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef hm
    (isSymm_toMatrix_stdOrthonormalBasis hX)
    (posSemidef_toMatrix_stdOrthonormalBasis hY hY_pos)
    fun r ↦ posSemidef_toMatrix_stdOrthonormalBasis (hP r).1 (hP r).2

/-- **Coordinate-Free Equality Characterization in Aleksandrov's Mixed-Discriminant Inequality**:
on a finite-dimensional real inner product space `W` with `2 ≤ finrank ℝ W`, for a self-adjoint
endomorphism `X` and strictly positive definite self-adjoint endomorphisms `H` and `P r`, equality
`LinearMap.mixedDiscriminant (mdTuple X X P) * LinearMap.mixedDiscriminant (mdTuple H H P) =
  LinearMap.mixedDiscriminant (mdTuple X H P) ^ 2` holds if and only if `∃ c : ℝ, X = c • H`. -/
theorem mixedDiscriminant_mdTuple_mul_eq_sq_iff (hm : 2 ≤ Module.finrank ℝ W)
    {X H : W →ₗ[ℝ] W} {P : Fin (Module.finrank ℝ W - 2) → W →ₗ[ℝ] W}
    (hX : X.IsSymmetric) (hH : H.IsSymmetric) (hH_pos : ∀ v : W, v ≠ 0 → 0 < ⟪v, H v⟫_ℝ)
    (hP : ∀ r, (P r).IsSymmetric ∧ ∀ v : W, v ≠ 0 → 0 < ⟪v, P r v⟫_ℝ) :
    LinearMap.mixedDiscriminant (mdTuple X X P) *
        LinearMap.mixedDiscriminant (mdTuple H H P) =
      LinearMap.mixedDiscriminant (mdTuple X H P) ^ 2 ↔
    ∃ c : ℝ, X = c • H := by
  let b := (stdOrthonormalBasis ℝ W).toBasis
  rw [mixedDiscriminant_eq_stdOrthonormalBasis, toMatrix_comp_mdTuple,
    mixedDiscriminant_eq_stdOrthonormalBasis, toMatrix_comp_mdTuple,
    mixedDiscriminant_eq_stdOrthonormalBasis, toMatrix_comp_mdTuple,
    Matrix.mixedDiscriminant_mdTuple_mul_eq_sq_iff hm
      (isSymm_toMatrix_stdOrthonormalBasis hX)
      (posDef_toMatrix_stdOrthonormalBasis hH hH_pos)
      (fun r ↦ posDef_toMatrix_stdOrthonormalBasis (hP r).1 (hP r).2)]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, (LinearMap.toMatrix b b).injective ?_⟩
    rw [map_smul]
    exact hc
  · rintro ⟨c, rfl⟩
    exact ⟨c, map_smul _ c H⟩

end InnerProduct

end LinearMap
