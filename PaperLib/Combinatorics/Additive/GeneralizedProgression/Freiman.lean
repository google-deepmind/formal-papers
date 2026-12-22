module

public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.ProperEmbedding
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Additive.Bohr
import PaperLib.Combinatorics.Additive.GeneralizedProgression.BohrProgression
import PaperLib.Combinatorics.Additive.GeneralizedProgression.RuzsaModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Algebra.Order.BigOperators.Factorial
import TauCeti.Analysis.Convex.Body
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Freiman's Theorem for Torsion-Free Abelian Groups

This module proves Freiman's theorem for finite subsets with bounded doubling `#(A + A) ≤ K * #A`
in arbitrary torsion-free additive abelian groups (`Finset.freiman_torsionFree` and
`AddCommGroup.exists_proper_generalizedProgression_of_doubling`), together with proper compression
for centered progressions (`AddCommGroup.CenteredProgression.exists_drop_dim_of_not_isProper` and
`AddCommGroup.CenteredProgression.exists_isProper_subset_le_dim`), the centered-progression
Freiman theorem (`Finset.exists_proper_centeredProgression_of_doubling` and
`AddCommGroup.exists_proper_centeredProgression_of_doubling`), explicit doubling-dependent bounds,
and non-vacuity and `2`-torsion sharpness witnesses.

## Main declarations

- `AddCommGroup.freimanSpectrumBound`, `AddCommGroup.freimanCoverBound`,
  `AddCommGroup.freimanDimBound`, `AddCommGroup.freimanVolBound`,
  `AddCommGroup.freimanCenteredVolBound`: explicit `K`-dependent bounds.
- `Finset.freiman_torsionFree`, `AddCommGroup.exists_proper_generalizedProgression_of_doubling`:
  Freiman's theorem for torsion-free abelian groups (explicit-bound and uniform forms).
- `AddCommGroup.CenteredProgression.exists_drop_dim_of_not_isProper`,
  `AddCommGroup.CenteredProgression.exists_isProper_subset_le_dim`: proper compression for
  centered generalized arithmetic progressions in torsion-free abelian groups.
- `Finset.exists_proper_centeredProgression_of_doubling`,
  `AddCommGroup.exists_proper_centeredProgression_of_doubling`: proper centered progression
  containing `A - A` (and covering `A ⊆ {x} + Q.toFinset` for every `x ∈ A`).
- `AddCommGroup.freiman_interval_int_witness`,
  `AddCommGroup.not_exists_freiman_without_torsionFree`: integer-interval witness at `K = 2`
  and `2`-torsion sharpness obstruction at `K = 1`.

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

open Finset
open scoped BigOperators Pointwise

namespace AddCommGroup

/-! ### Explicit Doubling Bounds -/

/-- Explicit upper bound `⌈512 * (max 1 K) ^ 32⌉₊` on `#Γ + 1` in `ZMod N`. -/
noncomputable def freimanSpectrumBound (K : ℝ) : ℕ := Nat.ceil (512 * (max 1 K) ^ 32)

theorem freimanSpectrumBound_def (K : ℝ) :
    freimanSpectrumBound K = Nat.ceil (512 * (max 1 K) ^ 32) := by rfl

@[simp] theorem one_le_freimanSpectrumBound (K : ℝ) : 1 ≤ freimanSpectrumBound K := by
  have hp : (1 : ℝ) ≤ (max 1 K) ^ 32 := one_le_pow₀ (le_max_left 1 K)
  rw [freimanSpectrumBound_def]
  exact Nat.one_le_cast.mp ((by linarith : (1 : ℝ) ≤ 512 * (max 1 K) ^ 32).trans (Nat.le_ceil _))

theorem freimanSpectrumBound_mono : Monotone freimanSpectrumBound := fun _ _ hK ↦ by
  rw [freimanSpectrumBound_def, freimanSpectrumBound_def]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_trans zero_le_one (le_max_left 1 _)) (max_le_max_left 1 hK) 32) (by norm_num))

/-- Explicit Ruzsa covering multiplicity bound `3 * r₀ * (8 * r₀) ^ r₀` in `ZMod N`. -/
noncomputable def freimanCoverBound (K : ℝ) : ℕ :=
  3 * freimanSpectrumBound K * (8 * freimanSpectrumBound K) ^ freimanSpectrumBound K

theorem freimanCoverBound_def (K : ℝ) : freimanCoverBound K =
    3 * freimanSpectrumBound K * (8 * freimanSpectrumBound K) ^ freimanSpectrumBound K := by rfl

theorem freimanCoverBound_mono : Monotone freimanCoverBound := fun _ K₂ hK ↦ by
  rw [freimanCoverBound_def, freimanCoverBound_def]
  have hr := freimanSpectrumBound_mono hK
  have h8 : 1 ≤ 8 * freimanSpectrumBound K₂ := by have := one_le_freimanSpectrumBound K₂; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hr)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hr) _).trans (Nat.pow_le_pow_right h8 hr))

/-- Explicit `K`-dependent dimension bound in Freiman's theorem. -/
noncomputable def freimanDimBound (K : ℝ) : ℕ :=
  Nat.ceil (8 * max 1 K) * freimanCoverBound K ^ 2 + freimanSpectrumBound K

theorem freimanDimBound_def (K : ℝ) : freimanDimBound K =
    Nat.ceil (8 * max 1 K) * freimanCoverBound K ^ 2 + freimanSpectrumBound K := by rfl

@[simp] theorem one_le_freimanDimBound (K : ℝ) : 1 ≤ freimanDimBound K :=
  (one_le_freimanSpectrumBound K).trans (Nat.le_add_left _ _)

theorem freimanDimBound_mono : Monotone freimanDimBound := fun _ _ hK ↦ by
  rw [freimanDimBound_def, freimanDimBound_def]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (max_le_max_left 1 hK) (by norm_num : (0 : ℝ) ≤ 8)))
    (Nat.pow_le_pow_left (freimanCoverBound_mono hK) 2)) (freimanSpectrumBound_mono hK)

/-- Explicit `K`-dependent volume multiplier `#P.toFinset ≤ freimanVolBound K * #A`. -/
noncomputable def freimanVolBound (K : ℝ) : ℝ :=
  2 * (GeneralizedProgression.properCompressionBound (freimanDimBound K) : ℝ) *
    (2 : ℝ) ^ (Nat.ceil (8 * max 1 K) * freimanCoverBound K ^ 2) *
    (4 : ℝ) ^ freimanSpectrumBound K * (max 1 K) ^ 16

theorem freimanVolBound_def (K : ℝ) : freimanVolBound K =
    2 * (GeneralizedProgression.properCompressionBound (freimanDimBound K) : ℝ) *
      (2 : ℝ) ^ (Nat.ceil (8 * max 1 K) * freimanCoverBound K ^ 2) *
      (4 : ℝ) ^ freimanSpectrumBound K * (max 1 K) ^ 16 := by rfl

@[simp] theorem freimanVolBound_pos (K : ℝ) : 0 < freimanVolBound K := by
  have := GeneralizedProgression.one_le_properCompressionBound (freimanDimBound K)
  rw [freimanVolBound_def]; positivity

theorem freimanVolBound_mono : Monotone freimanVolBound := fun K₁ K₂ hK ↦ by
  have hm := max_le_max_left 1 hK
  have hcomp : (GeneralizedProgression.properCompressionBound (freimanDimBound K₁) : ℝ) ≤
      GeneralizedProgression.properCompressionBound (freimanDimBound K₂) := by
    exact_mod_cast GeneralizedProgression.properCompressionBound_mono (freimanDimBound_mono hK)
  have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 8)))
    (Nat.pow_le_pow_left (freimanCoverBound_mono hK) 2))
  have h4 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (freimanSpectrumBound_mono hK)
  have h16 := pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 K₁)) hm 16
  rw [freimanVolBound_def, freimanVolBound_def]; gcongr

/-- Explicit `K`-dependent volume multiplier `#Q.toFinset ≤ freimanCenteredVolBound K * #A`
for proper centered progressions covering `A - A`. -/
noncomputable def freimanCenteredVolBound (K : ℝ) : ℝ :=
  (GeneralizedProgression.properCompressionBound (freimanDimBound K) : ℝ) *
    (2 : ℝ) ^ freimanDimBound K * freimanVolBound K

theorem freimanCenteredVolBound_def (K : ℝ) : freimanCenteredVolBound K =
    (GeneralizedProgression.properCompressionBound (freimanDimBound K) : ℝ) *
      (2 : ℝ) ^ freimanDimBound K * freimanVolBound K := by rfl

@[simp] theorem freimanCenteredVolBound_pos (K : ℝ) : 0 < freimanCenteredVolBound K := by
  have := GeneralizedProgression.one_le_properCompressionBound (freimanDimBound K)
  have := freimanVolBound_pos K; rw [freimanCenteredVolBound_def]; positivity

theorem freimanCenteredVolBound_mono : Monotone freimanCenteredVolBound := fun K₁ K₂ hK ↦ by
  have hcomp : (GeneralizedProgression.properCompressionBound (freimanDimBound K₁) : ℝ) ≤
      GeneralizedProgression.properCompressionBound (freimanDimBound K₂) := by
    exact_mod_cast GeneralizedProgression.properCompressionBound_mono (freimanDimBound_mono hK)
  have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (freimanDimBound_mono hK)
  have hV := freimanVolBound_mono hK; have hV0 := (freimanVolBound_pos K₁).le
  rw [freimanCenteredVolBound_def, freimanCenteredVolBound_def]; gcongr

end AddCommGroup

namespace Finset

section FreimanLifting
open AddCommGroup (CenteredProgression GeneralizedProgression freimanSpectrumBound
  freimanCoverBound freimanDimBound freimanVolBound)

/-! ### Freiman Lifting Helpers via `IsAddFreimanIso 8` -/

private theorem isAddFreimanIso_fin_sum_eq {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {B₁ : Finset (ZMod N)} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) (B₁ : Set (ZMod N)) φ)
    {n : ℕ} (hn : n ≤ 8) (u v : Fin n → G) (hu : ∀ i, u i ∈ A₁) (hv : ∀ i, v i ∈ A₁) :
    ∑ i, φ (u i) = ∑ i, φ (v i) ↔ ∑ i, u i = ∑ i, v i := by
  let s : Multiset G := Finset.univ.val.map u; let t : Multiset G := Finset.univ.val.map v
  have hs : ∀ ⦃x⦄, x ∈ s → x ∈ (A₁ : Set G) := by simpa [s] using fun i ↦ hu i
  have ht : ∀ ⦃x⦄, x ∈ t → x ∈ (A₁ : Set G) := by simpa [t] using fun i ↦ hv i
  have h := (hiso.mono (hmn := hn)).map_sum_eq_map_sum hs ht (by simp [s]) (by simp [t])
  have hms : (s.map φ).sum = ∑ i, φ (u i) := by dsimp only [s]; rw [Multiset.map_map]; rfl
  have hmt : (t.map φ).sum = ∑ i, φ (v i) := by dsimp only [t]; rw [Multiset.map_map]; rfl
  rwa [hms, hmt] at h

private theorem exists_rep4_of_mem_add_sub_add {G : Type*} {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N} {x : ZMod N}
    (hx : x ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ)) :
    ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₁, ∃ a₃ ∈ A₁, ∃ a₄ ∈ A₁, (φ a₁ + φ a₂) - (φ a₃ + φ a₄) = x := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hu
  obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨a₁, ha₁, rfl⟩ := mem_image.mp hb₁; obtain ⟨a₂, ha₂, rfl⟩ := mem_image.mp hb₂
  obtain ⟨a₃, ha₃, rfl⟩ := mem_image.mp hb₃; obtain ⟨a₄, ha₄, rfl⟩ := mem_image.mp hb₄
  exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩

private noncomputable def liftDiff4 {G : Type*} [AddCommGroup G] {N : ℕ}
    (A₁ : Finset G) (φ : G → ZMod N) (x : ZMod N) : G := by
  classical
  exact if hx : x ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ) then
    let h := exists_rep4_of_mem_add_sub_add hx
    (h.choose + h.choose_spec.2.choose) -
      (h.choose_spec.2.choose_spec.2.choose + h.choose_spec.2.choose_spec.2.choose_spec.2.choose)
  else 0

private theorem liftDiff4_eq_of_rep {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ)
    {a₁ a₂ a₃ a₄ : G} (ha₁ : a₁ ∈ A₁) (ha₂ : a₂ ∈ A₁) (ha₃ : a₃ ∈ A₁) (ha₄ : a₄ ∈ A₁) :
    liftDiff4 A₁ φ ((φ a₁ + φ a₂) - (φ a₃ + φ a₄)) = (a₁ + a₂) - (a₃ + a₄) := by
  classical
  have hx : (φ a₁ + φ a₂) - (φ a₃ + φ a₄) ∈
      (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ) :=
    Finset.sub_mem_sub (Finset.add_mem_add (mem_image_of_mem φ ha₁) (mem_image_of_mem φ ha₂))
      (Finset.add_mem_add (mem_image_of_mem φ ha₃) (mem_image_of_mem φ ha₄))
  simp only [liftDiff4, hx, ↓reduceDIte]
  let h1 := exists_rep4_of_mem_add_sub_add hx
  let h2 := h1.choose_spec.2; let h3 := h2.choose_spec.2; let h4 := h3.choose_spec.2
  have hu₁ := h1.choose_spec.1; have hu₂ := h2.choose_spec.1
  have hu₃ := h3.choose_spec.1; have hu₄ := h4.choose_spec.1
  have hsum_zmod : φ h1.choose + φ h2.choose + φ a₃ + φ a₄ =
      φ a₁ + φ a₂ + φ h3.choose + φ h4.choose := by
    have hrep := h4.choose_spec.2
    rw [sub_eq_sub_iff_add_eq_add] at hrep; abel_nf at hrep ⊢; exact hrep
  have h4eq := isAddFreimanIso_fin_sum_eq hiso (by decide : 4 ≤ 8)
    ![h1.choose, h2.choose, a₃, a₄] ![a₁, a₂, h3.choose, h4.choose]
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc] at h4eq
  rw [← sub_eq_zero, show (h1.choose + h2.choose - (h3.choose + h4.choose)) -
      (a₁ + a₂ - (a₃ + a₄)) = (h1.choose + h2.choose + a₃ + a₄) -
      (a₁ + a₂ + h3.choose + h4.choose) by abel, sub_eq_zero]
  simpa [add_assoc] using h4eq.mp (by simpa [add_assoc] using hsum_zmod)

private theorem liftDiff4_zero {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N} (hA₁ : A₁.Nonempty)
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ) :
    liftDiff4 A₁ φ 0 = 0 := by
  obtain ⟨a₀, ha₀⟩ := hA₁
  rw [← sub_self (φ a₀ + φ a₀), liftDiff4_eq_of_rep hiso ha₀ ha₀ ha₀ ha₀, sub_self]

private theorem neg_mem_add_sub_add {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G}
    {x : G} (hx : x ∈ (B + B) - (B + B)) : -x ∈ (B + B) - (B + B) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx; rw [neg_sub]; exact Finset.sub_mem_sub hv hu

private theorem liftDiff4_neg {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ)
    {x : ZMod N} (hx : x ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ)) :
    liftDiff4 A₁ φ (-x) = -liftDiff4 A₁ φ x := by
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩ := exists_rep4_of_mem_add_sub_add hx
  rw [neg_sub, liftDiff4_eq_of_rep hiso ha₃ ha₄ ha₁ ha₂,
    liftDiff4_eq_of_rep hiso ha₁ ha₂ ha₃ ha₄, neg_sub]

private theorem liftDiff4_add {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ)
    {x y : ZMod N} (hx : x ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ))
    (hy : y ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ))
    (hxy : x + y ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ)) :
    liftDiff4 A₁ φ (x + y) = liftDiff4 A₁ φ x + liftDiff4 A₁ φ y := by
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩ := exists_rep4_of_mem_add_sub_add hx
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, rfl⟩ := exists_rep4_of_mem_add_sub_add hy
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, hceq⟩ := exists_rep4_of_mem_add_sub_add hxy
  rw [liftDiff4_eq_of_rep hiso ha₁ ha₂ ha₃ ha₄, liftDiff4_eq_of_rep hiso hb₁ hb₂ hb₃ hb₄,
    ← hceq, liftDiff4_eq_of_rep hiso hc₁ hc₂ hc₃ hc₄]
  have h6eq := isAddFreimanIso_fin_sum_eq hiso (by decide : 6 ≤ 8)
    ![c₁, c₂, a₃, a₄, b₃, b₄] ![a₁, a₂, b₁, b₂, c₃, c₄]
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc] at h6eq
  rw [← sub_eq_zero, show (c₁ + c₂ - (c₃ + c₄)) - ((a₁ + a₂ - (a₃ + a₄)) +
      (b₁ + b₂ - (b₃ + b₄))) = (c₁ + c₂ + a₃ + a₄ + b₃ + b₄) -
      (a₁ + a₂ + b₁ + b₂ + c₃ + c₄) by abel, sub_eq_zero]
  simpa [add_assoc] using h6eq.mp (by simpa [add_assoc] using (by linear_combination hceq :
    φ c₁ + φ c₂ + φ a₃ + φ a₄ + φ b₃ + φ b₄ = φ a₁ + φ a₂ + φ b₁ + φ b₂ + φ c₃ + φ c₄))

private theorem cp_eval_single {H : Type*} [AddCommGroup H]
    (P : CenteredProgression H) (j₀ : Fin P.dim) (s : ℤ) :
    P.eval (Pi.single j₀ s) = s • P.step j₀ := by
  rw [CenteredProgression.eval_def,
    Finset.sum_eq_single j₀ (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (mem_univ j₀) h)]
  simp

private theorem liftDiff4_eval_centeredProgression {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N} (hA₁ : A₁.Nonempty)
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ)
    (Q : CenteredProgression (ZMod N))
    (hQsub : Q.toFinset ⊆ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ))
    {ℓ : Fin Q.dim → ℤ} (hℓ : ℓ ∈ Q.box) :
    liftDiff4 A₁ φ (Q.eval ℓ) =
      (⟨Q.dim, fun j ↦ liftDiff4 A₁ φ (Q.step j), Q.length⟩ : CenteredProgression G).eval ℓ := by
  let Q_G : CenteredProgression G := ⟨Q.dim, fun j ↦ liftDiff4 A₁ φ (Q.step j), Q.length⟩
  have hmain : ∀ n : ℕ, ∀ ℓ : Fin Q.dim → ℤ, ℓ ∈ Q.box →
      (∑ j : Fin Q.dim, (ℓ j).natAbs) = n → liftDiff4 A₁ φ (Q.eval ℓ) = Q_G.eval ℓ := by
    intro n; induction n with
    | zero =>
      intro ℓ _ hsum
      have h0 : ℓ = 0 := funext fun j ↦
        Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp hsum j (mem_univ j))
      rw [h0, CenteredProgression.eval_zero, CenteredProgression.eval_zero]
      exact liftDiff4_zero hA₁ hiso
    | succ n ih =>
      intro ℓ hℓ hsum
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin Q.dim, ℓ j₀ ≠ 0 := by
        by_contra h0; push Not at h0; simp [h0] at hsum
      let s : ℤ := if 0 < ℓ j₀ then 1 else -1; let ℓ' : Fin Q.dim → ℤ := ℓ - Pi.single j₀ s
      have hℓ'_j₀ : (ℓ' j₀).natAbs + 1 = (ℓ j₀).natAbs ∧ |ℓ' j₀| ≤ (Q.length j₀ : ℤ) := by
        have hbd := abs_le.mp (CenteredProgression.mem_box.mp hℓ j₀)
        dsimp [ℓ', s]; split_ifs with hpos
        · simp only [Pi.single_eq_same]; rw [abs_of_nonneg (by omega)]; exact ⟨by omega, by omega⟩
        · have hneg : ℓ j₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj₀
          simp only [Pi.single_eq_same, sub_neg_eq_add]
          rw [abs_of_nonpos (by omega)]; exact ⟨by omega, by omega⟩
      have hℓ'_box : ℓ' ∈ Q.box := CenteredProgression.mem_box.mpr fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; exact hℓ'_j₀.2
        · simpa [ℓ', hj] using CenteredProgression.mem_box.mp hℓ j
      have hsum' : ∑ j : Fin Q.dim, (ℓ' j).natAbs = n := by
        have h1 := (Finset.add_sum_erase univ (fun j ↦ (ℓ j).natAbs) (mem_univ j₀)).symm
        have h2 := (Finset.add_sum_erase univ (fun j ↦ (ℓ' j).natAbs) (mem_univ j₀)).symm
        have hrest : ∑ j ∈ univ.erase j₀, (ℓ' j).natAbs = ∑ j ∈ univ.erase j₀, (ℓ j).natAbs :=
          Finset.sum_congr rfl fun j hj ↦ by simp [ℓ', (mem_erase.mp hj).1]
        omega
      have h1_mem : Q.step j₀ ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ) := by
        have hj0_len : (1 : ℤ) ≤ (Q.length j₀ : ℤ) := by
          have := abs_le.mp (CenteredProgression.mem_box.mp hℓ j₀); omega
        have hev : Q.eval (Pi.single j₀ 1) = Q.step j₀ := by simpa using cp_eval_single Q j₀ 1
        exact hQsub (hev ▸ CenteredProgression.eval_mem_toFinset fun j ↦ by
          by_cases hj : j = j₀ <;> simp [hj, hj0_len])
      have hs_mem : s • Q.step j₀ ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ) := by
        dsimp [s]; split_ifs <;> [simpa using h1_mem; simpa using neg_mem_add_sub_add h1_mem]
      have hlifts : liftDiff4 A₁ φ (s • Q.step j₀) = s • Q_G.step j₀ := by
        dsimp [s]; split_ifs <;> [simp [Q_G]; simpa [Q_G] using liftDiff4_neg hiso h1_mem]
      have hℓ_split : ℓ = ℓ' + Pi.single j₀ s := by simp [ℓ']
      have hℓ_mem := hQsub (CenteredProgression.eval_mem_toFinset
        (CenteredProgression.mem_box.mp hℓ))
      have hℓ'_mem := hQsub (CenteredProgression.eval_mem_toFinset
        (CenteredProgression.mem_box.mp hℓ'_box))
      rw [show Q.eval ℓ = Q.eval ℓ' + s • Q.step j₀ by
        conv_lhs => rw [hℓ_split, CenteredProgression.eval_add, cp_eval_single]] at hℓ_mem ⊢
      rw [liftDiff4_add hiso hℓ'_mem hs_mem hℓ_mem, ih ℓ' hℓ'_box hsum', hlifts,
        show Q_G.eval ℓ = Q_G.eval ℓ' + s • Q_G.step j₀ by
          conv_lhs => rw [hℓ_split, CenteredProgression.eval_add, cp_eval_single]]
  exact hmain _ ℓ hℓ rfl

private theorem liftDiff4_covering_mem {G : Type*} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ)
    (Q : CenteredProgression (ZMod N))
    (hQsub : Q.toFinset ⊆ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ))
    {F₁ : Finset (ZMod N)} (hF₁ : F₁ ⊆ A₁.image φ)
    (hcov : A₁.image φ ⊆ F₁ + (Q.toFinset - Q.toFinset)) :
    let Q_G : CenteredProgression G := ⟨Q.dim, fun j ↦ liftDiff4 A₁ φ (Q.step j), Q.length⟩
    A₁ ⊆ (A₁.filter fun a ↦ φ a ∈ F₁) + (Q_G.dilate 2).toFinset := by
  intro Q_G a ha; have hA₁ : A₁.Nonempty := ⟨a, ha⟩
  obtain ⟨f, hfF₁, d, hdQ, hfd⟩ := Finset.mem_add.mp (hcov (mem_image_of_mem φ ha))
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Finset.mem_sub.mp hdQ
  obtain ⟨a', ha', hfa'⟩ := mem_image.mp (hF₁ hfF₁)
  obtain ⟨ℓ₁, hℓ₁, rfl⟩ := CenteredProgression.mem_toFinset.mp hq₁
  obtain ⟨ℓ₂, hℓ₂, rfl⟩ := CenteredProgression.mem_toFinset.mp hq₂
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, hu_eq⟩ :=
    exists_rep4_of_mem_add_sub_add (hQsub (CenteredProgression.eval_mem_toFinset hℓ₁))
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, hv_eq⟩ :=
    exists_rep4_of_mem_add_sub_add (hQsub (CenteredProgression.eval_mem_toFinset hℓ₂))
  have h5eq := isAddFreimanIso_fin_sum_eq hiso (by decide : 5 ≤ 8)
    ![a, u₃, u₄, v₁, v₂] ![a', u₁, u₂, v₃, v₄]
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc] at h5eq
  have h5_G := h5eq.mp (by
    have hfd' : φ a = φ a' + (Q.eval ℓ₁ - Q.eval ℓ₂) := by rw [hfa']; exact hfd.symm
    simpa [add_assoc] using (by rw [hfd', ← hu_eq, ← hv_eq]; ring :
      φ a + φ u₃ + φ u₄ + φ v₁ + φ v₂ = φ a' + φ u₁ + φ u₂ + φ v₃ + φ v₄))
  have hQG1 : Q_G.eval ℓ₁ = (u₁ + u₂) - (u₃ + u₄) := by
    rw [← liftDiff4_eval_centeredProgression hA₁ hiso Q hQsub
      (CenteredProgression.mem_box.mpr hℓ₁), ← hu_eq, liftDiff4_eq_of_rep hiso hu₁ hu₂ hu₃ hu₄]
  have hQG2 : Q_G.eval ℓ₂ = (v₁ + v₂) - (v₃ + v₄) := by
    rw [← liftDiff4_eval_centeredProgression hA₁ hiso Q hQsub
      (CenteredProgression.mem_box.mpr hℓ₂), ← hv_eq, liftDiff4_eq_of_rep hiso hv₁ hv₂ hv₃ hv₄]
  have ha_eq : a = a' + (Q_G.eval ℓ₁ - Q_G.eval ℓ₂) := by
    rw [hQG1, hQG2, ← sub_eq_zero, show a - (a' + ((u₁ + u₂) - (u₃ + u₄) -
        ((v₁ + v₂) - (v₃ + v₄)))) = (a + u₃ + u₄ + v₁ + v₂) -
        (a' + u₁ + u₂ + v₃ + v₄) by abel, sub_eq_zero]
    simpa [add_assoc] using h5_G
  exact ha_eq ▸ Finset.add_mem_add (mem_filter.mpr ⟨ha', hfa' ▸ hfF₁⟩)
    (Q_G.toFinset_sub_toFinset ▸ Finset.sub_mem_sub (CenteredProgression.eval_mem_toFinset hℓ₁)
      (CenteredProgression.eval_mem_toFinset hℓ₂))

private theorem dilated_four_volume_le {G : Type*} (Q : CenteredProgression G) :
    (Q.dilate 4).volume ≤ 4 ^ Q.dim * Q.volume := by
  rw [CenteredProgression.volume_def, CenteredProgression.volume_def]
  exact (Finset.prod_le_prod fun _ _ ↦ by omega : ∏ j : Fin Q.dim, (2 * (4 * Q.length j) + 1) ≤
    ∏ j : Fin Q.dim, 4 * (2 * Q.length j + 1)).trans_eq
    (by rw [Finset.prod_mul_distrib, prod_const, card_fin])

private theorem add_centered_subset_gap {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (Q : CenteredProgression G) :
    ∃ P₀ : GeneralizedProgression G,
      F + Q.toFinset ⊆ P₀.toFinset ∧ P₀.dim = #F + Q.dim ∧ P₀.volume = 2 ^ #F * Q.volume := by
  let R := Q.toGeneralizedProgression; let e : Fin #F ≃ F := F.equivFin.symm
  let P₀ : GeneralizedProgression G :=
    ⟨#F + R.dim, R.base, Fin.append (fun j : Fin #F ↦ (e j : G)) R.step,
      Fin.append (fun _ : Fin #F ↦ 1) R.length⟩
  refine ⟨P₀, fun x hx ↦ ?_, rfl, ?_⟩
  · obtain ⟨f, hf, q, hq, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨ℓR, hℓR, hq_eq⟩ := GeneralizedProgression.mem_toFinset.mp (by
      simpa [R, CenteredProgression.toGeneralizedProgression_toFinset] using hq : q ∈ R.toFinset)
    let j₀ := e.symm ⟨f, hf⟩
    let ℓ := Fin.append (fun j : Fin #F ↦ if j = j₀ then 1 else 0) ℓR
    refine GeneralizedProgression.mem_toFinset.mpr ⟨ℓ, fun k ↦ by
      induction k using Fin.addCases with
      | left j => simp only [ℓ, P₀, Fin.append_left]; split_ifs <;> omega
      | right i => simpa [ℓ, P₀] using hℓR i, ?_⟩
    rw [GeneralizedProgression.eval_def]
    change R.base + ∑ k : Fin (#F + R.dim), ℓ k • P₀.step k = f + q
    rw [Fin.sum_univ_add]
    have hleft : ∑ j : Fin #F, ℓ (Fin.castAdd R.dim j) • P₀.step (Fin.castAdd R.dim j) = f := by
      have hterm : ∑ j : Fin #F, ℓ (Fin.castAdd R.dim j) • P₀.step (Fin.castAdd R.dim j) =
          ∑ j : Fin #F, if j = j₀ then (e j₀ : G) else 0 := Finset.sum_congr rfl fun j _ ↦ by
        simp only [ℓ, P₀, Fin.append_left]; by_cases hj : j = j₀ <;> simp [hj]
      rw [hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ j₀) h]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨f, hf⟩)
    have hright : ∑ i : Fin R.dim, ℓ (Fin.natAdd #F i) • P₀.step (Fin.natAdd #F i) =
        ∑ i : Fin R.dim, ℓR i • R.step i := Finset.sum_congr rfl fun i _ ↦ by simp [ℓ, P₀]
    rw [hleft, hright, ← hq_eq, GeneralizedProgression.eval_def]; abel
  · rw [GeneralizedProgression.volume_def]
    change ∏ k : Fin (#F + R.dim), (P₀.length k + 1) = 2 ^ #F * Q.volume
    rw [Fin.prod_univ_add, Finset.prod_congr rfl (fun j _ ↦ by simp [P₀] : ∀ j ∈ univ,
      P₀.length (Fin.castAdd R.dim j) + 1 = 2), prod_const, card_fin,
      Finset.prod_congr rfl (fun i _ ↦ by simp [P₀] : ∀ i ∈ univ,
        P₀.length (Fin.natAdd #F i) + 1 = R.length i + 1),
      ← GeneralizedProgression.volume_def, Q.toGeneralizedProgression_volume]

/-! ### Bogolyubov–Bohr Covering Helper on `ZMod N` -/

private theorem bohr_prod_lower_bound (r₀ g : ℕ) (hr₀ : 1 ≤ r₀) (hg : g + 1 ≤ r₀) :
    (1 / (3 * (r₀ : ℝ))) * (1 / (8 * (r₀ : ℝ))) ^ r₀ ≤
      (1 / (3 * ((g : ℝ) + 1))) *
        (min (1 / (3 * ((g : ℝ) + 1))) (Real.sqrt 2 / (2 * Real.pi * ((g : ℝ) + 1)))) ^ g := by
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr₀
  have hg_le : (g : ℝ) + 1 ≤ (r₀ : ℝ) := by exact_mod_cast hg
  have h3g_pos : 0 < 3 * ((g : ℝ) + 1) := by positivity
  have h8r_pos : 0 < 8 * (r₀ : ℝ) := by linarith
  have h2pig_pos : 0 < 2 * Real.pi * ((g : ℝ) + 1) := by positivity
  have hδ : 1 / (3 * (r₀ : ℝ)) ≤ 1 / (3 * ((g : ℝ) + 1)) :=
    div_le_div_of_nonneg_left zero_le_one h3g_pos (by linarith)
  have hη_left : 1 / (8 * (r₀ : ℝ)) ≤ 1 / (3 * ((g : ℝ) + 1)) :=
    div_le_div_of_nonneg_left zero_le_one h3g_pos (by linarith)
  have hη_right : 1 / (8 * (r₀ : ℝ)) ≤ Real.sqrt 2 / (2 * Real.pi * ((g : ℝ) + 1)) := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have h2pi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    rw [div_le_div_iff₀ h8r_pos h2pig_pos]; nlinarith [Real.pi_pos]
  have h8r_inv_nn : 0 ≤ 1 / (8 * (r₀ : ℝ)) := div_nonneg zero_le_one h8r_pos.le
  have hη_pow := (pow_le_pow_of_le_one h8r_inv_nn (by rw [div_le_one h8r_pos]; linarith)
    (Nat.le_of_succ_le hg)).trans (pow_le_pow_left₀ h8r_inv_nn (le_min hη_left hη_right) g)
  exact mul_le_mul hδ hη_pow (pow_nonneg h8r_inv_nn r₀) (div_nonneg zero_le_one h3g_pos.le)

private theorem zmod_bohr_covering_of_density {N : ℕ} [NeZero N] {B₁ : Finset (ZMod N)}
    (hB₁ : B₁.Nonempty) {K : ℝ} (hK1 : 1 ≤ K)
    (hα_lb : 1 / (16 * K ^ 16) ≤ (#B₁ : ℝ) / (Fintype.card (ZMod N) : ℝ)) :
    ∃ (Q : CenteredProgression (ZMod N)) (F₁ : Finset (ZMod N)),
      Q.dim ≤ freimanSpectrumBound K ∧ Q.toFinset ⊆ (B₁ + B₁) - (B₁ + B₁) ∧
      Q.volume ≤ N ∧ F₁ ⊆ B₁ ∧ #F₁ ≤ freimanCoverBound K ∧
      B₁ ⊆ F₁ + (Q.toFinset - Q.toFinset) := by
  let Γ := AddChar.bogolyubovSpectrum B₁; obtain ⟨hΓ_card, _, hbohr_sub⟩ := AddChar.bogolyubov hB₁
  let r₀ := freimanSpectrumBound K
  have hr₀_ge : (#Γ : ℝ) + 1 ≤ (r₀ : ℝ) := by
    have h16_pos : (0 : ℝ) < 1 / (16 * K ^ 16) := by positivity
    have h1 : (#Γ : ℝ) + 1 ≤ 2 / (1 / (16 * K ^ 16)) ^ 2 := hΓ_card.trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h16_pos)
        (pow_le_pow_left₀ h16_pos.le hα_lb 2))
    rw [show (2 : ℝ) / (1 / (16 * K ^ 16)) ^ 2 = 512 * K ^ 32 by
      rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]; ring] at h1
    rw [show r₀ = Nat.ceil (512 * (max 1 K) ^ 32) from
      AddCommGroup.freimanSpectrumBound_def K, max_eq_right hK1]
    exact h1.trans (Nat.le_ceil _)
  have hΓ_add1_le : #Γ + 1 ≤ r₀ := by exact_mod_cast hr₀_ge
  have hr₀_pos : 1 ≤ r₀ := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hΓ_add1_le
  obtain ⟨Q, hQ_dim, _, hQ_bohr, hQ_card_vol, hQ_lb⟩ :=
    AddChar.exists_centeredProgression_subset_bohrFinset Γ (Real.sqrt_pos.mpr two_pos)
  let c₁ := freimanCoverBound K
  have hc₁_real : (c₁ : ℝ) = 3 * (r₀ : ℝ) * (8 * (r₀ : ℝ)) ^ r₀ := by
    dsimp only [c₁, r₀]; rw [AddCommGroup.freimanCoverBound_def]; push_cast; ring
  have hN_le_Q : (N : ℝ) ≤ (c₁ : ℝ) * (#Q.toFinset : ℝ) := by
    have hr₀_real : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr₀_pos
    have hprod_lb : (N : ℝ) * ((1 / (3 * (r₀ : ℝ))) * (1 / (8 * (r₀ : ℝ))) ^ r₀) ≤
        (#Q.toFinset : ℝ) :=
      ((mul_le_mul_of_nonneg_left (bohr_prod_lower_bound r₀ #Γ hr₀_pos hΓ_add1_le)
        (Nat.cast_nonneg N)).trans_eq (by ring)).trans hQ_lb
    rw [show (N : ℝ) = (c₁ : ℝ) * ((N : ℝ) * ((1 / (3 * (r₀ : ℝ))) *
        (1 / (8 * (r₀ : ℝ))) ^ r₀)) by rw [hc₁_real, div_pow, one_pow, mul_pow]; field_simp]
    exact mul_le_mul_of_nonneg_left hprod_lb (by rw [hc₁_real]; positivity)
  have hcard_ZMod : Fintype.card (ZMod N) = N := ZMod.card N
  have hcov1_bd : (#(B₁ + Q.toFinset) : ℝ) ≤ (c₁ : ℝ) * (#Q.toFinset : ℝ) :=
    (Nat.cast_le.mpr (by simpa [hcard_ZMod] using card_le_univ (B₁ + Q.toFinset))).trans hN_le_Q
  obtain ⟨F₁, hF₁_sub, hF₁_card_real, hB₁_cov⟩ := ruzsa_covering_add Q.toFinset_nonempty hcov1_bd
  exact ⟨Q, F₁, hQ_dim ▸ hΓ_add1_le, hQ_bohr.trans hbohr_sub,
    hQ_card_vol ▸ (card_le_univ _).trans_eq hcard_ZMod, hF₁_sub, by exact_mod_cast hF₁_card_real,
    hB₁_cov⟩

/-! ### Main Freiman Theorems -/

private theorem freiman_torsionFree_of_mod {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : (#(A + A) : ℝ) ≤ K * #A) {N : ℕ} [NeZero N]
    (hN_lb : 2 * #(8 • A - 8 • A) ≤ N + 1) (hN_ub : (N : ℝ) ≤ 2 * K ^ 16 * (#A : ℝ)) :
    ∃ P : GeneralizedProgression G, P.dim ≤ freimanDimBound K ∧ P.IsProper ∧
      A ⊆ P.toFinset ∧ (#P.toFinset : ℝ) ≤ freimanVolBound K * #A := by
  have hK_max : max 1 K = K := max_eq_right hK1
  obtain ⟨A₁, φ, hA₁_sub, hA_card, hiso⟩ :=
    exists_isAddFreimanIso_zmod hA (by decide : 1 ≤ 8) hN_lb
  let B₁ := A₁.image φ
  have hA₁_ne : A₁.Nonempty := card_pos.mp (by have := hA.card_pos; omega)
  have hB₁_card : #B₁ = #A₁ := card_image_of_injOn hiso.bijOn.injOn
  have hα_lb : 1 / (16 * K ^ 16) ≤ (#B₁ : ℝ) / (Fintype.card (ZMod N) : ℝ) := by
    rw [ZMod.card N, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (NeZero.pos N)), one_mul]
    exact hN_ub.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hB₁_card ▸ hA_card :
      (#A : ℝ) ≤ 8 * (#B₁ : ℝ)) (by positivity)).trans_eq (by ring))
  obtain ⟨Q, F₁, hQ_dim_le, hQ_sub_SB, hQ_vol_le, hF₁_sub, hF₁_card, hB₁_cov⟩ :=
    zmod_bohr_covering_of_density (hA₁_ne.image φ) hK1 hα_lb
  let Q_G : CenteredProgression G := ⟨Q.dim, fun j ↦ liftDiff4 A₁ φ (Q.step j), Q.length⟩
  let F₁' := A₁.filter fun a ↦ φ a ∈ F₁
  have hF₁'_card : #F₁' ≤ freimanCoverBound K := by
    have himg : F₁'.image φ ⊆ F₁ := fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp ha).2
    have hinj := hiso.bijOn.injOn.mono (coe_subset.mpr (filter_subset (fun a ↦ φ a ∈ F₁) A₁))
    exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card himg).trans hF₁_card)
  have hA₁_cov := liftDiff4_covering_mem hiso Q hQ_sub_SB hF₁_sub hB₁_cov
  have hcov2_bd : (#(A + A₁) : ℝ) ≤ (8 * K) * (#A₁ : ℝ) :=
    ((Nat.cast_le.mpr (card_le_card (Finset.add_subset_add_left hA₁_sub)) :
      (#(A + A₁) : ℝ) ≤ #(A + A)).trans hK).trans
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hA_card : (#A : ℝ) ≤ 8 * (#A₁ : ℝ))
        (by positivity)).trans_eq (by ring))
  obtain ⟨F₂, _, hF₂_card_real, hA_cov⟩ := ruzsa_covering_add hA₁_ne hcov2_bd
  have hF₂_card : #F₂ ≤ Nat.ceil (8 * K) := by exact_mod_cast hF₂_card_real.trans (Nat.le_ceil _)
  let F := F₂ + (F₁' - F₁')
  have hF_card : #F ≤ Nat.ceil (8 * K) * freimanCoverBound K ^ 2 :=
    (card_add_le.trans ((Nat.mul_le_mul_left _ card_sub_le).trans_eq (by ring))).trans
      (Nat.mul_le_mul hF₂_card (Nat.pow_le_pow_left hF₁'_card 2))
  have hA_sub_FQ : A ⊆ F + (Q_G.dilate 4).toFinset := fun a ha ↦ by
    obtain ⟨f₂, hf₂, d, hdA₁, rfl⟩ := Finset.mem_add.mp (hA_cov ha)
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Finset.mem_sub.mp hdA₁
    obtain ⟨u₁, hu₁, q₁, hq₁, rfl⟩ := Finset.mem_add.mp (hA₁_cov ha₁)
    obtain ⟨u₂, hu₂, q₂, hq₂, rfl⟩ := Finset.mem_add.mp (hA₁_cov ha₂)
    have hsub_eq :
        (Q_G.dilate 2).toFinset - (Q_G.dilate 2).toFinset = (Q_G.dilate 4).toFinset := by
      rw [← coe_inj, coe_sub, CenteredProgression.coe_toFinset, CenteredProgression.coe_toFinset]
      exact CenteredProgression.dilate_toSet_sub_dilate_toSet Q_G 2 2
    exact (by abel : f₂ + ((u₁ + q₁) - (u₂ + q₂)) = (f₂ + (u₁ - u₂)) + (q₁ - q₂)) ▸
      Finset.add_mem_add (Finset.add_mem_add hf₂ (Finset.sub_mem_sub hu₁ hu₂))
        (hsub_eq ▸ Finset.sub_mem_sub hq₁ hq₂)
  obtain ⟨P₀, hFQ_sub, hP₀_dim, hP₀_vol⟩ := add_centered_subset_gap F (Q_G.dilate 4)
  have hP₀_dim_le : P₀.dim ≤ freimanDimBound K := by
    rw [AddCommGroup.freimanDimBound_def, hK_max, hP₀_dim, CenteredProgression.dilate_dim]
    exact Nat.add_le_add hF_card hQ_dim_le
  have hP₀_vol_le : (P₀.volume : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (8 * K) * freimanCoverBound K ^ 2) *
      (4 : ℝ) ^ freimanSpectrumBound K * (2 * K ^ 16 * (#A : ℝ)) := by
    have hQG4_vol : (Q_G.dilate 4).volume ≤ 4 ^ Q.dim * Q.volume :=
      (dilated_four_volume_le Q_G).trans_eq
        (by rw [CenteredProgression.volume_def, CenteredProgression.volume_def])
    have hP₀_real : (P₀.volume : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (8 * K) * freimanCoverBound K ^ 2) *
        ((4 : ℝ) ^ freimanSpectrumBound K * (N : ℝ)) := by
      exact_mod_cast hP₀_vol ▸ Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hF_card)
        (hQG4_vol.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 1 ≤ 4) hQ_dim_le)
          hQ_vol_le))
    exact hP₀_real.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hN_ub (by positivity)) (by positivity)).trans_eq (by ring))
  obtain ⟨P, hP₀_sub, _, hP_prop, hP_dim, _, hP_vol⟩ :=
    GeneralizedProgression.exists_isProper_subset_le_dim P₀
  refine ⟨P, hP_dim.trans hP₀_dim_le, hP_prop, hA_sub_FQ.trans (hFQ_sub.trans hP₀_sub), ?_⟩
  rw [hP_prop.card_toFinset_eq_volume, AddCommGroup.freimanVolBound_def, hK_max]
  exact (by exact_mod_cast hP_vol : (P.volume : ℝ) ≤
      (GeneralizedProgression.properCompressionBound P₀.dim : ℝ) * (P₀.volume : ℝ)).trans
    ((mul_le_mul (by exact_mod_cast GeneralizedProgression.properCompressionBound_mono hP₀_dim_le)
      hP₀_vol_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring))

end FreimanLifting

/-- **Freiman's theorem for torsion-free abelian groups**: every nonempty finite subset `A` of a
torsion-free abelian group `G` satisfying `#(A + A) ≤ K * #A` is contained in a proper generalized
arithmetic progression `P` of formal dimension `P.dim ≤ AddCommGroup.freimanDimBound K` and
cardinality `#P.toFinset ≤ AddCommGroup.freimanVolBound K * #A`. -/
theorem freiman_torsionFree {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : (#(A + A) : ℝ) ≤ K * #A) :
    ∃ P : AddCommGroup.GeneralizedProgression G,
      P.dim ≤ AddCommGroup.freimanDimBound K ∧ P.IsProper ∧ A ⊆ P.toFinset ∧
      (#P.toFinset : ℝ) ≤ AddCommGroup.freimanVolBound K * #A := by
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hA_le_add : #A ≤ #(A + A) := by
    obtain ⟨a₀, ha₀⟩ := hA; rw [← card_image_of_injective A (add_right_injective a₀)]
    exact card_le_card fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; exact Finset.add_mem_add ha₀ ha
  have hK1 : 1 ≤ K := by
    have : (#A : ℝ) ≤ K * (#A : ℝ) := (Nat.cast_le.mpr hA_le_add).trans hK; nlinarith
  have hPR_real : (#(8 • A - 8 • A) : ℝ) ≤ K ^ 16 * (#A : ℝ) := by
    have h1 : ((#(8 • A - 8 • A) : ℕ) : ℝ) ≤
        (((#(A + A) / #A : ℚ≥0) ^ 16 * (#A : ℚ≥0) : ℚ≥0) : ℝ) := by
      exact_mod_cast pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A 8 8
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hA_pos).mpr hK) 16) (by positivity))
  let N : ℕ := 2 * #(8 • A - 8 • A)
  have : NeZero N := ⟨by have := ((hA.nsmul (n := 8)).sub (hA.nsmul (n := 8))).card_pos; omega⟩
  exact freiman_torsionFree_of_mod hA hK1 hK (Nat.le_succ N)
    (by dsimp only [N]; push_cast; linarith)

end Finset

namespace AddCommGroup

/-- **Universe-polymorphic uniform Freiman theorem**: for every `K : ℝ`, there exist `d : ℕ` and
`F > 0` depending only on `K` such that every nonempty finite subset `A` of any torsion-free
abelian group `G : Type u` with `#(A + A) ≤ K * #A` is contained in a proper generalized
arithmetic progression `P` of dimension `P.dim ≤ d` and cardinality `#P.toFinset ≤ F * #A`. -/
theorem exists_proper_generalizedProgression_of_doubling (K : ℝ) :
    ∃ (d : ℕ) (F : ℝ), 0 < F ∧
      ∀ {G : Type u} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
        {A : Finset G}, A.Nonempty → (#(A + A) : ℝ) ≤ K * #A →
        ∃ P : GeneralizedProgression G,
          P.dim ≤ d ∧ P.IsProper ∧ A ⊆ P.toFinset ∧ (#P.toFinset : ℝ) ≤ F * #A :=
  ⟨freimanDimBound K, freimanVolBound K, freimanVolBound_pos K,
    fun hA hAK ↦ Finset.freiman_torsionFree hA hAK⟩

/-! ### Non-Vacuity and `2`-Torsion Sharpness Witnesses -/

/-- **Non-vacuity witness on integer intervals**: `A = Finset.Ico (0 : ℤ) N` (`N ≥ 1`) satisfies
`#(A + A) ≤ 2 * #A` and embeds into a proper GAP with `K = 2` bounds. -/
theorem freiman_interval_int_witness {N : ℕ} (hN : 1 ≤ N) :
    let A : Finset ℤ := Finset.Ico (0 : ℤ) (N : ℤ)
    A.Nonempty ∧ (#(A + A) : ℝ) ≤ 2 * (#A : ℝ) ∧
    ∃ P : GeneralizedProgression ℤ, P.dim ≤ freimanDimBound 2 ∧ P.IsProper ∧
      A ⊆ P.toFinset ∧ (#P.toFinset : ℝ) ≤ freimanVolBound 2 * (#A : ℝ) := by
  intro A
  have hAne : A.Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hN⟩⟩
  have hAcard : #A = N := by rw [Int.card_Ico]; omega
  have hAA_sub : A + A ⊆ Finset.Ico (0 : ℤ) (2 * (N : ℤ)) := fun z hz ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz; rw [mem_Ico] at hx hy ⊢; omega
  have hdoub : (#(A + A) : ℝ) ≤ 2 * (#A : ℝ) := by
    exact_mod_cast (show #(A + A) ≤ 2 * #A from hAcard ▸
      (card_le_card hAA_sub).trans_eq (by rw [Int.card_Ico]; omega))
  exact ⟨hAne, hdoub, Finset.freiman_torsionFree hAne hdoub⟩

/-- **`2`-torsion sharpness for Freiman's theorem**: `[IsAddTorsionFree G]` cannot be dropped
even at `K = 1`, as witnessed in every universe `u` by `ULift.{u} (Fin (d + 1) → ZMod 2)`. -/
theorem not_exists_freiman_without_torsionFree :
    ¬ ∃ (d : ℕ) (F : ℝ), 0 < F ∧
      ∀ {G : Type u} [AddCommGroup G] [DecidableEq G]
        {A : Finset G}, A.Nonempty → (#(A + A) : ℝ) ≤ 1 * #A →
        ∃ P : GeneralizedProgression G,
          P.dim ≤ d ∧ P.IsProper ∧ A ⊆ P.toFinset ∧ (#P.toFinset : ℝ) ≤ F * #A := by
  rintro ⟨d, F, _, h⟩
  let G₀ := Fin (d + 1) → ZMod 2; let G := ULift.{u} G₀; let A : Finset G := univ
  have hAne : A.Nonempty := ⟨0, mem_univ _⟩
  have hAA_card : #(A + A) = #A := by
    rw [show A + A = A from by ext x; simp [A]]
  obtain ⟨P, hPdim, _, hAsub, _⟩ := h hAne (by rw [hAA_card, one_mul] : (#(A + A) : ℝ) ≤ 1 * #A)
  let P₀ : GeneralizedProgression G₀ := ⟨P.dim, P.base.down, fun j ↦ (P.step j).down, P.length⟩
  have hP₀_sub : (univ : Finset G₀) ⊆ P₀.toFinset := fun x _ ↦ by
    obtain ⟨ℓ, hℓ, hev⟩ := GeneralizedProgression.mem_toFinset.mp (hAsub (mem_univ (ULift.up x)))
    have hdown := congrArg AddEquiv.ulift hev
    rw [GeneralizedProgression.eval_def, map_add, map_sum] at hdown; simp_rw [map_nsmul] at hdown
    exact GeneralizedProgression.mem_toFinset.mpr ⟨ℓ, hℓ, by
      rw [GeneralizedProgression.eval_def]; exact hdown⟩
  exact not_exists_generalizedProgression_univ_fin_zmod_two d ⟨P₀, hPdim, hP₀_sub⟩

end AddCommGroup

section CenteredCompression

open Module Submodule
open scoped RealInnerProductSpace

namespace AddCommGroup.CenteredProgression

private theorem cp_zsmul_eq_zero {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {n : ℤ} (hn : n ≠ 0) {g : G} (hg : n • g = 0) : g = 0 := by
  have hnat : n.natAbs • g = 0 := by
    rcases Int.natAbs_eq n with h | h
    · rwa [← natCast_zsmul, ← h]
    · rwa [h, neg_smul, natCast_zsmul, neg_eq_zero] at hg
  exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (Int.natAbs_ne_zero.mpr hn)
    (AddCommute.all g 0) (by simpa using hnat)

private theorem cp_isProper_of_dim_zero {G : Type*} [AddCommGroup G]
    {Q : CenteredProgression G} (_hdim : Q.dim = 0) : Q.IsProper := by
  rw [isProper_def]; intro ℓ₁ _ ℓ₂ _ _; ext j; exact absurd j.isLt (by omega)

private theorem cp_drop_length_zero {G : Type*} [AddCommGroup G]
    (Q : CenteredProgression G) (hpos : 0 < Q.dim) (j₀ : Fin Q.dim) (hj₀ : Q.length j₀ = 0) :
    ∃ Q' : CenteredProgression G,
      Q.toFinset ⊆ Q'.toFinset ∧ Q'.dim < Q.dim ∧ Q'.volume = Q.volume := by
  cases Q with | mk dim step length =>
    dsimp only at hpos hj₀; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let Q' : CenteredProgression G :=
      ⟨n, fun i ↦ step (j₀.succAbove i), fun i ↦ length (j₀.succAbove i)⟩
    refine ⟨Q', fun x hx ↦ ?_, Nat.lt_succ_self n, ?_⟩
    · obtain ⟨ℓ, hℓ, rfl⟩ := mem_toFinset.mp hx
      have hev : Q'.eval (fun i ↦ ℓ (j₀.succAbove i)) =
          (⟨n.succ, step, length⟩ : CenteredProgression G).eval ℓ := by
        rw [eval_def, eval_def, Fin.sum_univ_succAbove _ j₀]
        simp [Q', abs_nonpos_iff.mp ((hℓ j₀).trans (by simp [hj₀]))]
      exact hev ▸ eval_mem_toFinset (P := Q') fun i ↦ hℓ (j₀.succAbove i)
    · rw [volume_def, volume_def]; dsimp only [Q']
      rw [Fin.prod_univ_succAbove _ j₀, hj₀, mul_zero, zero_add, one_mul]

private theorem cp_drop_dim_one {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (Q : CenteredProgression G) (hdim : Q.dim = 1) (hnot : ¬ Q.IsProper) :
    ∃ Q' : CenteredProgression G, Q.toFinset ⊆ Q'.toFinset ∧ Q'.dim = 0 ∧ Q'.volume = 1 := by
  cases Q with | mk dim step length =>
    dsimp only at hdim; subst hdim; let Q₁ : CenteredProgression G := ⟨1, step, length⟩
    rw [isProper_def] at hnot
    obtain ⟨ℓ₁, _, ℓ₂, _, heval, hne⟩ :
        ∃ ℓ₁ ∈ Q₁.box, ∃ ℓ₂ ∈ Q₁.box, Q₁.eval ℓ₁ = Q₁.eval ℓ₂ ∧ ℓ₁ ≠ ℓ₂ := by
      by_contra h; push Not at h; exact hnot fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ h ℓ₁ h₁ ℓ₂ h₂ heq
    have hstep0 : step 0 = 0 := cp_zsmul_eq_zero
      (fun h0 ↦ hne <| funext fun j ↦ by rw [Fin.eq_zero j]; omega : ℓ₁ 0 - ℓ₂ 0 ≠ 0)
      (by rw [eval_def, eval_def, Fin.sum_univ_one, Fin.sum_univ_one] at heval
          rw [sub_smul, heval, sub_self])
    refine ⟨⟨0, finZeroElim, finZeroElim⟩, fun x hx ↦ ?_, rfl, by simp [volume_def]⟩
    obtain ⟨ℓ, _, rfl⟩ := mem_toFinset.mp hx
    rw [show (⟨1, step, length⟩ : CenteredProgression G).eval ℓ = 0 by simp [eval_def, hstep0]]
    exact CenteredProgression.zero_mem_toFinset _

private theorem cp_exists_primitive_relation {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (m : ℕ) (step : Fin (m + 1) → G) (length : Fin (m + 1) → ℕ)
    (hnot : ¬ (⟨m + 1, step, length⟩ : CenteredProgression G).IsProper) :
    ∃ b' : Fin (m + 1) → ℤ, b' ≠ 0 ∧ Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1 ∧
      (∀ j, |b' j| ≤ 2 * (length j : ℤ)) ∧ ∑ j : Fin (m + 1), b' j • step j = 0 := by
  let Q : CenteredProgression G := ⟨m + 1, step, length⟩; rw [isProper_def] at hnot
  obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, heval, hne⟩ :
      ∃ ℓ₁ ∈ Q.box, ∃ ℓ₂ ∈ Q.box, Q.eval ℓ₁ = Q.eval ℓ₂ ∧ ℓ₁ ≠ ℓ₂ := by
    by_contra h; push Not at h; exact hnot fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ h ℓ₁ h₁ ℓ₂ h₂ heq
  rw [mem_box] at hℓ₁ hℓ₂; let b : Fin (m + 1) → ℤ := fun j ↦ ℓ₁ j - ℓ₂ j
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), b j₀ ≠ 0 := by
    by_contra h0; push Not at h0
    exact hne (funext fun j ↦ by have hj := h0 j; dsimp only [b] at hj; omega)
  let g := Finset.univ.gcd fun j ↦ (b j).natAbs
  have hg_ne : g ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨j₀, Finset.mem_univ j₀, Int.natAbs_ne_zero.mpr hj₀⟩
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
  let b' : Fin (m + 1) → ℤ := fun j ↦ b j / (g : ℤ)
  have hb_eq : ∀ j, b j = (g : ℤ) * b' j := fun j ↦
    (Int.mul_ediv_cancel' (show (g : ℤ) ∣ b j from
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j)))).symm
  have hb'_natAbs : ∀ j, (b' j).natAbs = (b j).natAbs / g := fun j ↦ by
    have hmul : (b j).natAbs = g * (b' j).natAbs := by
      have := congr_arg Int.natAbs (hb_eq j); rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [hmul, Nat.mul_div_right _ hg_pos]
  have hb'_prim : Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1 := by
    rw [Finset.gcd_congr rfl fun j _ ↦ hb'_natAbs j]
    exact Finset.gcd_div_eq_one (Finset.mem_univ j₀) (Int.natAbs_ne_zero.mpr hj₀)
  have hb'_ne : b' ≠ 0 := fun h0 ↦ absurd hb'_prim
    (by rw [Finset.gcd_eq_zero_iff.mpr fun j _ ↦ by simp [h0]]; exact zero_ne_one)
  have hb'_bd : ∀ j, |b' j| ≤ 2 * (length j : ℤ) := fun j ↦ by
    have h1 := abs_le.mp (show |ℓ₁ j| ≤ (length j : ℤ) from hℓ₁ j)
    have h2 := abs_le.mp (show |ℓ₂ j| ≤ (length j : ℤ) from hℓ₂ j)
    have hbj : |b j| ≤ 2 * (length j : ℤ) := by dsimp only [b]; rw [abs_le]; omega
    have hmul : |b j| = (g : ℤ) * |b' j| := by
      rw [hb_eq j, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
    nlinarith [abs_nonneg (b' j), Int.ofNat_le.mpr hg_pos]
  have hb_sum : ∑ j : Fin (m + 1), b j • step j = 0 := by
    rw [eval_def, eval_def] at heval; simp only [b, sub_smul, Finset.sum_sub_distrib]
    change ∑ j : Fin (m + 1), ℓ₁ j • step j = ∑ j : Fin (m + 1), ℓ₂ j • step j at heval
    rw [heval, sub_self]
  exact ⟨b', hb'_ne, hb'_prim, hb'_bd, cp_zsmul_eq_zero (Int.natCast_ne_zero.mpr hg_ne) (by
    rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← hb_eq j]).trans hb_sum)⟩

private theorem cp_exists_basis_complement {m : ℕ} (b' : Fin (m + 1) → ℤ)
    (hb'_ne : b' ≠ 0) (hb'_prim : Finset.univ.gcd (fun j ↦ (b' j).natAbs) = 1) :
    ∃ bZ : Basis (Fin (m + 1)) ℤ (Fin (m + 1) → ℤ), bZ 0 = b' := by
  let Z := Fin (m + 1) → ℤ; let S : Submodule ℤ Z := Submodule.span ℤ {b'}
  have : Module.IsTorsionFree ℤ (Z ⧸ S) :=
    Module.IsTorsionFree.of_smul_eq_zero fun n q hnq ↦ by
      by_cases hn0 : n = 0; · exact Or.inl hn0
      refine Or.inr ?_; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_span_singleton] at hnq
      obtain ⟨k, hk⟩ := hnq
      have hkj : ∀ j, k * b' j = n * x j := fun j ↦ congr_fun hk j
      have hdvd_nat : n.natAbs ∣ k.natAbs := by
        have hdvd_each : ∀ j : Fin (m + 1), n.natAbs ∣ k.natAbs * (b' j).natAbs := fun j ↦
          ⟨(x j).natAbs, by rw [← Int.natAbs_mul, ← Int.natAbs_mul, hkj j]⟩
        have hgcd := Finset.dvd_gcd (s := Finset.univ) fun j _ ↦ hdvd_each j
        rwa [Finset.gcd_mul_left, normalize_eq, hb'_prim, mul_one] at hgcd
      obtain ⟨q', hq'⟩ := Int.natAbs_dvd_natAbs.mp hdvd_nat
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      refine ⟨q', funext fun j ↦ mul_left_cancel₀ hn0 ?_⟩
      have hm : n * (q' • b') j = (n * q') * b' j := by change n * (q' * b' j) = _; ring
      rw [hm, ← hq', hkj j]
  have : Module.Finite ℤ (Z ⧸ S) := Module.Finite.quotient ℤ S
  obtain ⟨r, bQ⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Z ⧸ S)
  choose w hw using fun i : Fin r ↦ Submodule.Quotient.mk_surjective S (bQ i)
  let ψ : (ℤ × (Fin r → ℤ)) →ₗ[ℤ] Z :=
    { toFun := fun p ↦ p.1 • b' + ∑ i : Fin r, p.2 i • w i
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul,
        Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum, smul_smul] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨c₀, c⟩ hc
    have hq0 : S.mkQ (ψ (c₀, c)) = 0 := by rw [hc, map_zero]
    have hb'0 : S.mkQ b' = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton b'))
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zsmul, map_sum,
      hb'0, smul_zero, zero_add] at hq0
    have hq1 : ∑ i : Fin r, c i • bQ i = 0 := by
      rw [← hq0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change c i • bQ i = c i • (Submodule.Quotient.mk (w i) : Z ⧸ S); rw [hw i]
    have hc_zero := Fintype.linearIndependent_iff.mp bQ.linearIndependent c hq1
    have hc0 : c₀ = 0 := by
      by_contra hne; have hc' : c₀ • b' + ∑ i, c i • w i = 0 := hc
      exact hb'_ne (cp_zsmul_eq_zero hne (by simpa [hc_zero] using hc'))
    ext <;> simp [hc0, hc_zero]
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    let c : Fin r → ℤ := fun i ↦ bQ.repr (S.mkQ x) i
    have hsub : x - ∑ i : Fin r, c i • w i ∈ S := by
      have hsum_eq : ∑ i : Fin r, S.mkQ (c i • w i) = ∑ i : Fin r, c i • bQ i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [map_zsmul]; change c i • (Submodule.Quotient.mk (w i) : Z ⧸ S) = _; rw [hw i]
      rw [← Submodule.Quotient.mk_eq_zero]; change S.mkQ (x - ∑ i : Fin r, c i • w i) = 0
      rw [map_sub, map_sum, hsum_eq,
        show (∑ i : Fin r, c i • bQ i) = S.mkQ x from bQ.sum_repr (S.mkQ x), sub_self]
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hsub
    exact ⟨(c₀, c), by change c₀ • b' + ∑ i, c i • w i = x; rw [hc₀, sub_add_cancel]⟩
  let eFin : (Fin (r + 1) → ℤ) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)) :=
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ), invFun := fun p ↦ Fin.cases p.1 p.2
      left_inv := fun f ↦ funext fun j ↦ by induction j using Fin.cases <;> simp
      right_inv := fun _ ↦ by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let eAll := eFin.trans (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  have hrank : r + 1 = m + 1 :=
    ((Module.finrank_fin_fun ℤ).symm.trans eAll.finrank_eq).trans (Module.finrank_fin_fun ℤ)
  let eFinEq : Fin (r + 1) ≃ Fin (m + 1) := finCongr (congrArg Nat.succ (Nat.succ.inj hrank))
  let eCast := LinearEquiv.funCongrLeft ℤ ℤ eFinEq
  refine ⟨(Pi.basisFun ℤ (Fin (m + 1))).map (eCast.trans eAll), ?_⟩
  let x₀ : Fin (m + 1) → ℤ := Pi.single (0 : Fin (m + 1)) 1
  rw [Basis.map_apply, Pi.basisFun_apply]; change ψ (eFin (eCast x₀)) = b'
  have h0 : (eCast x₀) (0 : Fin (r + 1)) = 1 := by
    change x₀ (eFinEq (0 : Fin (r + 1))) = 1
    rw [show eFinEq (0 : Fin (r + 1)) = (0 : Fin (m + 1)) from Fin.ext rfl]; simp [x₀]
  have hs : ∀ i : Fin r, (eCast x₀) i.succ = 0 := fun i ↦ by
    change x₀ (eFinEq i.succ) = 0
    exact Pi.single_eq_of_ne
      (fun h ↦ by have hv := congr_arg Fin.val h; simp [eFinEq] at hv) _
  simp [ψ, eFin, h0, hs]

private noncomputable def cpToEuclid (d : ℕ) : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (fun k ↦ (z k : ℝ))
  map_zero' := by ext k; simp
  map_add' _ _ := by ext k; simp

private theorem cpToEuclid_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (z : ι → (Fin d → ℤ)) :
    cpToEuclid d (∑ i ∈ s, c i • z i) = ∑ i ∈ s, (c i : ℝ) • cpToEuclid d (z i) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ext k; simp [cpToEuclid, zsmul_eq_mul]

private theorem cpToEuclid_single (d : ℕ) (k : Fin d) :
    cpToEuclid d (Pi.single k 1) = EuclideanSpace.basisFun (Fin d) ℝ k := by
  ext j; rw [EuclideanSpace.basisFun_apply]
  rcases eq_or_ne j k with rfl | hjk <;> simp [cpToEuclid, EuclideanSpace.single, *]

private theorem cp_abs_det_toEuclid_basis {d : ℕ} (bZ : Basis (Fin d) ℤ (Fin d → ℤ)) :
    |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (fun k ↦ cpToEuclid d (bZ k))| = 1 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ; let eZ := Pi.basisFun ℤ (Fin d)
  have hmat : e.toBasis.toMatrix (fun k ↦ cpToEuclid d (bZ k)) =
      (eZ.toMatrix bZ).map (fun x : ℤ ↦ (x : ℝ)) := by
    ext r k; simp only [Basis.toMatrix_apply, Matrix.map_apply, e, eZ,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      Pi.basisFun_repr]; rfl
  rw [Basis.det_apply, hmat, ← Int.cast_det]
  rcases Int.isUnit_iff.mp (eZ.isUnit_det bZ) with h | h <;> · rw [Basis.det_apply] at h; simp [h]

private theorem cp_isCompact_boxSet (d : ℕ) (bound : Fin d → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ bound j} := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ bound j} =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹' Set.Icc (-bound) bound := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  rw [hpre, (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage, ← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private noncomputable def cpBoxBody (d : ℕ) (length : Fin d → ℕ) :
    ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ (length j : ℝ)}
  convex' := fun x hx y hy a b ha hb hab j ↦
    ((abs_add_le (a * x j) (b * y j)).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
        (mul_le_mul_of_nonneg_left (hy j) hb)).trans_eq (by rw [← add_mul, hab, one_mul]))
  isCompact' := cp_isCompact_boxSet d (fun j ↦ (length j : ℝ))
  nonempty' := ⟨0, fun _ ↦ by simp⟩

private theorem cp_zero_mem_interior_boxBody {d : ℕ} {length : Fin d → ℕ}
    (hlen : ∀ j, 1 ≤ length j) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (cpBoxBody d length : Set (EuclideanSpace ℝ (Fin d))) :=
  mem_interior.mpr ⟨(PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
      Set.pi Set.univ fun j ↦ Set.Ioo (-(length j : ℝ)) (length j : ℝ),
    fun _ hx j ↦ abs_le.mpr ⟨(hx j (Set.mem_univ j)).1.le, (hx j (Set.mem_univ j)).2.le⟩,
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).continuous,
    fun j _ ↦ ⟨neg_lt_zero.mpr (Nat.cast_pos.mpr (hlen j)), Nat.cast_pos.mpr (hlen j)⟩⟩

private theorem cp_volume_scaled_le (d : ℕ) (length : Fin d → ℕ) :
    MeasureTheory.volume.real {z : EuclideanSpace ℝ (Fin d) | ∀ j, |z j| ≤ 2 * (length j : ℝ)} ≤
      3 ^ d * (∏ j : Fin d, (2 * (length j : ℝ) + 1)) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ j, |z j| ≤ 2 * (length j : ℝ)}
  let bound : Fin d → ℝ := fun j ↦ 2 * (length j : ℝ)
  have hpre : S = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc (-bound) bound := by
    ext z; simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  have hvol : MeasureTheory.volume.real S = ∏ j : Fin d, (4 * (length j : ℝ)) := by
    rw [MeasureTheory.measureReal_def, hpre,
      (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
        measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi_toReal (fun j ↦ by simp only [bound, Pi.neg_apply]; linarith)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp only [bound, Pi.neg_apply]; ring
  rw [hvol]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by linarith :
    ∏ j : Fin d, (4 * (length j : ℝ)) ≤ ∏ j : Fin d, (3 * (2 * (length j : ℝ) + 1))).trans_eq
    (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])

private theorem cp_basis_det_replace_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (U : Basis ι ℝ W) (i : ι) (y : W) (c : ι → ℤ) (hy : y = ∑ j : ι, (c j : ℝ) • U j) :
    U.det (fun j ↦ if j = i then y else U j) = (c i : ℝ) := by
  let b : ι → W := fun j ↦ if j = i then y else U j
  have hmat : U.toMatrix b =
      (1 : Matrix ι ι ℝ).updateCol i (fun r ↦ ∑ j, (c j : ℝ) • (1 : Matrix ι ι ℝ) r j) := by
    ext r k; rw [Basis.toMatrix_apply]
    by_cases hki : k = i
    · subst hki; rw [Matrix.updateCol_self]; simp only [b, ↓reduceIte]
      change U.repr y r = _; rw [hy, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Basis.repr_self, smul_apply, smul_eq_mul, Finsupp.single_apply,
        Matrix.one_apply]
      by_cases hrj : r = j <;> simp [hrj]
    · rw [Matrix.updateCol_ne hki, show b k = U k from by simp [b, hki], Basis.repr_self]
      by_cases hrk : r = k <;> simp [Finsupp.single_eq_of_ne, Matrix.one_apply, *]
  rw [Basis.det_apply, hmat, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]

private theorem cp_minkowski_coord_bound {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : ConvexBody W) (hK0 : (0 : W) ∈ interior (K : Set W)) (hKs : ∀ x ∈ K, -x ∈ K)
    (u : Basis (Fin (Module.finrank ℝ W)) ℤ Λ)
    (hu : ∀ i : Fin (Module.finrank ℝ W), (u i : W) ∈
      (max 1 ((((i : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin Λ K i) • (K : Set W))
    {y : W} (hyK : y ∈ (K : Set W)) (hyΛ : y ∈ Λ) (i : Fin (Module.finrank ℝ W)) :
    |(u.repr ⟨y, hyΛ⟩ i : ℝ)| ≤
      ((Module.finrank ℝ W).factorial : ℝ) ^ 2 / ZLattice.successiveMin Λ K i := by
  let d := Module.finrank ℝ W; let lam := ZLattice.successiveMin Λ K
  let μ : MeasureTheory.Measure W := MeasureTheory.volume
  have hlam_pos : ∀ j, 0 < lam j := ZLattice.successiveMin_pos Λ hK0
  let c : Fin d → ℤ := fun j ↦ u.repr ⟨y, hyΛ⟩ j; change |(c i : ℝ)| ≤ _
  rcases eq_or_ne (c i) 0 with hci0 | hci_ne
  · rw [hci0, Int.cast_zero, abs_zero]; exact div_nonneg (sq_nonneg _) (hlam_pos i).le
  · let U : Basis (Fin d) ℝ W := u.ofZLatticeBasis ℝ Λ
    have hU_coe : ∀ j, U j = (u j : W) := fun j ↦ u.ofZLatticeBasis_apply ℝ Λ j
    let b : Fin d → W := fun j ↦ if j = i then y else (u j : W)
    have hy_exp : y = ∑ j, (c j : ℝ) • U j := by
      have hsum := congr_arg Subtype.val (u.sum_repr ⟨y, hyΛ⟩).symm
      change y = (∑ j, u.repr ⟨y, hyΛ⟩ j • u j : Λ) at hsum
      rw [Submodule.coe_sum] at hsum; rw [hsum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [coe_smul_of_tower, Int.cast_smul_eq_zsmul ℝ, hU_coe j]
    have hU_det : U.det b = (c i : ℝ) := by
      rw [show b = fun j ↦ if j = i then y else U j from funext fun j ↦ by simp [b, hU_coe]]
      exact cp_basis_det_replace_col U i y c hy_exp
    have hb_basis :=
      (U.is_basis_iff_det).mpr (by rw [hU_det]; exact (Int.cast_ne_zero.mpr hci_ne).isUnit)
    let B_w : Basis (Fin d) ℝ W := Basis.mk hb_basis.1 hb_basis.2.ge
    have hB_w_coe : ⇑B_w = b := Basis.coe_mk hb_basis.1 hb_basis.2.ge
    let L' : Submodule ℤ W := Submodule.span ℤ (Set.range B_w)
    have hcov_L' : ZLattice.covolume L' μ = |(c i : ℝ)| * ZLattice.covolume Λ μ := by
      have hcov_Λ_U : ZLattice.covolume Λ μ = μ.real (ZSpan.fundamentalDomain U) := by
        rw [ZLattice.covolume_eq_det_mul_measureReal Λ μ u U,
          show ((↑) ∘ u : Fin d → W) = ⇑U from funext fun j ↦ (hU_coe j).symm,
          Basis.det_self, abs_one, one_mul]
      rw [ZLattice.covolume_eq_det_mul_measureReal L' μ (B_w.restrictScalars ℤ) U, hcov_Λ_U,
        show ((↑) ∘ (B_w.restrictScalars ℤ) : Fin d → W) = b from
          funext fun j ↦ by rw [Function.comp_apply, Basis.restrictScalars_apply, hB_w_coe],
        hU_det]
    let M : Fin d → ℝ := fun j ↦ max 1 ((((j : ℕ) : ℝ) + 1) / 2)
    let a : Fin d → ℝ := fun j ↦ if j = i then 1 else M j * lam j
    have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
      by_cases hji : j = i <;> simp [a, M, hji, (hlam_pos j).le]
    have hB_mem : ∀ j, B_w j ∈ a j • (K : Set W) := fun j ↦ by
      rw [hB_w_coe]; by_cases hji : j = i
      · subst hji; simpa [b, a] using hyK
      · simpa [b, a, hji, M] using hu j
    have hmink_low_real :
        2 ^ d / (d.factorial : ℝ) * ZLattice.covolume L' μ ≤ (∏ j, a j) * μ.real (K : Set W) := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.isCompact.measure_lt_top.ne)
        (ZLattice.two_pow_div_factorial_mul_covolume_le_prod_mul_measure L' μ K.convex
          (interior_subset hK0) hKs B_w (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) ha_nn hB_mem)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ ha_nn j),
        ENNReal.toReal_ofReal (mul_nonneg (by positivity) (ZLattice.covolume_pos L' μ).le),
        ← MeasureTheory.measureReal_def] at h1
    have hprod_a : ∏ j, a j =
        (∏ j ∈ Finset.univ.erase i, M j) * (∏ j ∈ Finset.univ.erase i, lam j) := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
        show a i = 1 from by simp [a], one_mul, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [a, (Finset.mem_erase.mp hj).1]
    have hprod_M : ∏ j ∈ Finset.univ.erase i, M j ≤ (d.factorial : ℝ) := by
      have hle : ∏ j ∈ Finset.univ.erase i, M j ≤ M i * ∏ j ∈ Finset.univ.erase i, M j :=
        le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity) (le_max_left _ _)
      rw [Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i),
        TauCeti.prod_max_one_add_one_div_two d] at hle
      exact hle.trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
    have hcomb : (2 ^ d / (d.factorial : ℝ) * (|(c i : ℝ)| * ZLattice.covolume Λ μ)) * lam i ≤
        (d.factorial : ℝ) * (2 ^ d * ZLattice.covolume Λ μ) := by
      have h1 : (2 ^ d / (d.factorial : ℝ) * (|(c i : ℝ)| * ZLattice.covolume Λ μ)) * lam i ≤
          (∏ j ∈ Finset.univ.erase i, M j) * ((∏ j, lam j) * μ.real (K : Set W)) := by
        rw [← hcov_L']
        refine (mul_le_mul_of_nonneg_right hmink_low_real (hlam_pos i).le).trans_eq ?_
        rw [hprod_a, ← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i)]; ring
      exact h1.trans (mul_le_mul hprod_M
        (ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ μ hKs)
        (mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hlam_pos j).le)
          MeasureTheory.measureReal_nonneg) (by positivity))
    have hdiv : (2 ^ d * ZLattice.covolume Λ μ) * (|(c i : ℝ)| * lam i / (d.factorial : ℝ)) ≤
        (2 ^ d * ZLattice.covolume Λ μ) * (d.factorial : ℝ) :=
      (by ring : _ = (2 ^ d / (d.factorial : ℝ) *
        (|(c i : ℝ)| * ZLattice.covolume Λ μ)) * lam i).trans_le (hcomb.trans_eq (by ring))
    have hcancel := le_of_mul_le_mul_left hdiv (mul_pos (by positivity) (ZLattice.covolume_pos Λ μ))
    rw [le_div_iff₀ (hlam_pos i)]; rwa [div_le_iff₀ (by positivity), ← sq] at hcancel

private theorem cp_drop_dim_succ {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (m : ℕ) (step : Fin (m + 1) → G) (length : Fin (m + 1) → ℕ) (hlen : ∀ j, 1 ≤ length j)
    (hnot : ¬ (⟨m + 1, step, length⟩ : CenteredProgression G).IsProper) :
    ∃ Q' : CenteredProgression G, (⟨m + 1, step, length⟩ : CenteredProgression G).toFinset ⊆
      Q'.toFinset ∧ Q'.dim < m + 1 ∧
      Q'.volume ≤ GeneralizedProgression.singleStepCompressionBound (m + 1) *
        (⟨m + 1, step, length⟩ : CenteredProgression G).volume := by
  let Q : CenteredProgression G := ⟨m + 1, step, length⟩
  let E := EuclideanSpace ℝ (Fin (m + 1)); let e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  obtain ⟨b', hb'_ne, hb'_prim, hb'_bd, hb'_sum⟩ :=
    cp_exists_primitive_relation m step length hnot
  obtain ⟨bZ, hbZ0⟩ := cp_exists_basis_complement b' hb'_ne hb'_prim
  let b'_R : E := cpToEuclid (m + 1) b'
  have hb'_R_ne : b'_R ≠ 0 := fun h0 ↦ hb'_ne <| funext fun j ↦
    (Int.cast_eq_zero (α := ℝ)).mp (by change b'_R j = 0; rw [h0]; rfl)
  have hnb'_pos : 0 < ‖b'_R‖ := norm_pos_iff.mpr hb'_R_ne
  let u_b : E := ‖b'_R‖⁻¹ • b'_R
  have hu_b_norm : ‖u_b‖ = 1 := norm_smul_inv_norm hb'_R_ne
  have hu_b_ne : u_b ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_b_norm]; exact one_ne_zero)
  have hb'_eq_smul : b'_R = ‖b'_R‖ • u_b := by
    rw [smul_smul, mul_inv_cancel₀ hnb'_pos.ne', one_smul]
  let W : Submodule ℝ E := (ℝ ∙ u_b)ᗮ
  have : Fact (Module.finrank ℝ E = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  let o_W : OrthonormalBasis (Fin m) ℝ W := OrthonormalBasis.fromOrthogonalSpanSingleton m hu_b_ne
  have hmW : Module.finrank ℝ W = m := Submodule.finrank_orthogonal_span_singleton hu_b_ne
  let o_E_vec : Fin (m + 1) → E := Fin.cases u_b (fun i ↦ (o_W i : E))
  have ho_E_ortho : Orthonormal ℝ o_E_vec := by
    rw [orthonormal_iff_ite]; intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp [o_E_vec, hu_b_norm]
    · simpa [o_E_vec, (Fin.succ_ne_zero _).symm] using
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (o_W _).property
    · simpa [o_E_vec, Fin.succ_ne_zero] using
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o_W _).property
    · simp only [o_E_vec, Fin.cases_succ, Fin.succ_inj]
      exact orthonormal_iff_ite.mp o_W.orthonormal _ _
  have ho_E_span : ⊤ ≤ Submodule.span ℝ (Set.range o_E_vec) := by
    have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℝ E := by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
    exact (coe_basisOfLinearIndependentOfCardEqFinrank' o_E_vec ho_E_ortho.linearIndependent
      hcard) ▸ (basisOfLinearIndependentOfCardEqFinrank'
        o_E_vec ho_E_ortho.linearIndependent hcard).span_eq.ge
  let o_E := OrthonormalBasis.mk ho_E_ortho ho_E_span
  have ho_E_coe : ⇑o_E = o_E_vec := OrthonormalBasis.coe_mk ho_E_ortho ho_E_span
  let π_W : E →L[ℝ] W := W.orthogonalProjectionOnto
  have hπ_b' : π_W b'_R = 0 := by
    rw [hb'_eq_smul, map_smul]; change ‖b'_R‖ • W.orthogonalProjectionOnto u_b = 0
    rw [Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero]
  let B_vec : Fin (m + 1) → E := fun k ↦ cpToEuclid (m + 1) (bZ k)
  let v_W : Fin m → W := fun i ↦ π_W (B_vec i.succ)
  have hdet_factor : o_E.toBasis.det B_vec = ‖b'_R‖ * o_W.toBasis.det v_W := by
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := o_E.toBasis.toMatrix B_vec
    have hM00 : M 0 0 = ‖b'_R‖ := by
      simp only [M, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ho_E_coe, o_E_vec, Fin.cases_zero, B_vec, hbZ0]
      change ⟪u_b, b'_R⟫ = ‖b'_R‖; conv_lhs => rw [hb'_eq_smul]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_b_norm, one_pow, mul_one]
    have hM_succ0 : ∀ j : Fin m, M j.succ 0 = 0 := fun j ↦ by
      simp only [M, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ho_E_coe, o_E_vec, Fin.cases_succ, B_vec, hbZ0]
      change ⟪(o_W j : E), b'_R⟫ = 0; conv_lhs => rw [hb'_eq_smul]
      rw [real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o_W j).property, mul_zero]
    have hM_sub : M.submatrix Fin.succ Fin.succ = o_W.toBasis.toMatrix v_W := by
      ext j i; simp only [Matrix.submatrix_apply, M, Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, ho_E_coe,
        o_E_vec, Fin.cases_succ, v_W]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (o_W j) (B_vec i.succ)).symm
    rw [Basis.det_apply]; change M.det = _
    rw [Matrix.det_succ_column_zero M, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun j _ ↦ by rw [hM_succ0 j, mul_zero, zero_mul], add_zero,
      Fin.val_zero, pow_zero, one_mul, hM00, Fin.succAbove_zero, hM_sub, ← Basis.det_apply]
  have hdet_E_abs : |o_E.toBasis.det B_vec| = 1 := by
    have hsq : |o_E.toBasis.det B_vec| ^ 2 = 1 := by
      have h1 := o_E.det_gram_eq_norm_det_sq B_vec; have h2 := e.det_gram_eq_norm_det_sq B_vec
      simp only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq] at h1 h2
      rw [← h1, h2, cp_abs_det_toEuclid_basis bZ, one_pow]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [abs_nonneg (o_E.toBasis.det B_vec)])
  have hdet_W_abs : |o_W.toBasis.det v_W| = 1 / ‖b'_R‖ := eq_one_div_of_mul_eq_one_right
    (by rw [← abs_of_pos hnb'_pos, ← abs_mul, ← hdet_factor, hdet_E_abs])
  have hv_W_basis : LinearIndependent ℝ v_W ∧ Submodule.span ℝ (Set.range v_W) = ⊤ :=
    (o_W.toBasis.is_basis_iff_det).mpr (Ne.isUnit fun hz ↦ by
      rw [hz, abs_zero] at hdet_W_abs; linarith [one_div_pos.mpr hnb'_pos])
  let bW : Basis (Fin m) ℝ W := Basis.mk hv_W_basis.1 hv_W_basis.2.ge
  have hbW_coe : ⇑bW = v_W := Basis.coe_mk hv_W_basis.1 hv_W_basis.2.ge
  let Λ : Submodule ℤ W := Submodule.span ℤ (Set.range bW)
  let μW : MeasureTheory.Measure W := MeasureTheory.volume
  let μE : MeasureTheory.Measure E := MeasureTheory.volume
  have hcov_Λ : ZLattice.covolume Λ μW = 1 / ‖b'_R‖ := by
    let bΛ : Basis (Fin m) ℤ Λ := bW.restrictScalars ℤ
    rw [ZLattice.covolume_eq_det_mul_measureReal Λ μW bΛ o_W.toBasis,
      o_W.volume_real_fundamentalDomain, mul_one,
      show ((↑) ∘ bΛ : Fin m → W) = v_W from funext fun i ↦ by
        rw [Function.comp_apply, Basis.restrictScalars_apply, hbW_coe], hdet_W_abs]
  have hproj_mem_Λ : ∀ w : Fin (m + 1) → ℤ, π_W (cpToEuclid (m + 1) w) ∈ Λ := fun w ↦ by
    have hsum : π_W (cpToEuclid (m + 1) w) =
        ∑ k : Fin (m + 1), (bZ.repr w k : ℝ) • π_W (B_vec k) := by
      conv_lhs => rw [(bZ.sum_repr w).symm, cpToEuclid_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [hsum, Fin.sum_univ_succ,
      show (bZ.repr w 0 : ℝ) • π_W (B_vec 0) = 0 from by
        rw [show B_vec 0 = b'_R from by simp [B_vec, hbZ0, b'_R], hπ_b', smul_zero], zero_add]
    exact Submodule.sum_mem Λ fun j _ ↦ by
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact Λ.smul_mem _ (Submodule.subset_span ⟨j, by simp [hbW_coe, v_W]⟩)
  let B_R := cpBoxBody (m + 1) length; let K : ConvexBody W := B_R.map π_W
  have hB0 : (0 : E) ∈ interior (B_R : Set E) := cp_zero_mem_interior_boxBody hlen
  have hπ_surj : Function.Surjective π_W := fun y ↦
    ⟨(y : E), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hK0 : (0 : W) ∈ interior (K : Set W) := by
    refine mem_interior.mpr ⟨π_W '' interior (B_R : Set E), ?_,
      (π_W.toLinearMap.isOpenMap_of_finiteDimensional hπ_surj) _ isOpen_interior,
      ⟨0, hB0, map_zero π_W⟩⟩
    rintro y ⟨x, hx, rfl⟩; rw [ConvexBody.coe_map]; exact ⟨x, interior_subset hx, rfl⟩
  have hKs : ∀ y ∈ K, -y ∈ K := fun y hy ↦ by
    rw [ConvexBody.mem_map] at hy ⊢; obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨-x, fun j ↦ by rw [WithLp.ofLp_neg, Pi.neg_apply, abs_neg]; exact hx j, map_neg π_W x⟩
  have hvol_K_cov :
      μW.real (K : Set W) ≤ 3 ^ (m + 1) * (Q.volume : ℝ) * ZLattice.covolume Λ μW := by
    let S : Set E := {z : E | ∀ j, |z j| ≤ 2 * (length j : ℝ)}
    have hS_comp := cp_isCompact_boxSet (m + 1) fun j ↦ 2 * (length j : ℝ)
    have hslice : ENNReal.ofReal ‖b'_R‖ * μW (K : Set W) ≤ μE S := by
      rw [TauCeti.volume_eq_lintegral_volume_lineSection u_b hu_b_norm
        hS_comp.isClosed.measurableSet.nullMeasurableSet,
        ← MeasureTheory.lintegral_indicator_const K.isCompact.measurableSet]
      refine MeasureTheory.lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ (K : Set W)
      · rw [Set.indicator_of_mem hy]; obtain ⟨x, hx, hxy⟩ := (ConvexBody.mem_map).mp hy
        have hdiff := W.sub_starProjection_mem_orthogonal x
        rw [Submodule.orthogonal_orthogonal] at hdiff
        obtain ⟨t₀, ht₀⟩ := Submodule.mem_span_singleton.mp
          ((show (y : E) = W.starProjection x from by rw [← hxy]; rfl) ▸ hdiff)
        have hshift := TauCeti.volume_lineSection_add_smul u_b S (y : E) t₀
        rw [show (y : E) + t₀ • u_b = x from by rw [ht₀]; abel] at hshift; rw [← hshift]
        have hIcc_sub : Set.Icc (-(‖b'_R‖ / 2)) (‖b'_R‖ / 2) ⊆ {t : ℝ | x + t • u_b ∈ S} :=
          fun t ht j ↦ by
          have ht_bd : |t / ‖b'_R‖| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hnb'_pos, div_le_iff₀ hnb'_pos, abs_le]
            exact ⟨by linarith [(Set.mem_Icc.mp ht).1], by linarith [(Set.mem_Icc.mp ht).2]⟩
          rw [show (x + t • u_b) j = x j + (t / ‖b'_R‖) * (b' j : ℝ) from by
            rw [show t • u_b = (t / ‖b'_R‖) • b'_R from by
              simp [u_b, smul_smul, div_eq_mul_inv]]; rfl]
          have hbj : |(b' j : ℝ)| ≤ 2 * (length j : ℝ) := by exact_mod_cast hb'_bd j
          exact ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans
            ((add_le_add (hx j) (mul_le_mul ht_bd hbj (abs_nonneg _) (by positivity))).trans_eq
              (by ring))
        exact (by rw [Real.volume_Icc]; congr 1; ring : ENNReal.ofReal ‖b'_R‖ =
          MeasureTheory.volume (Set.Icc (-(‖b'_R‖ / 2)) (‖b'_R‖ / 2))).le.trans
          (MeasureTheory.measure_mono hIcc_sub)
      · simp [hy]
    have hreal := ENNReal.toReal_mono hS_comp.measure_lt_top.ne hslice
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnb'_pos.le, ← MeasureTheory.measureReal_def,
      ← MeasureTheory.measureReal_def] at hreal
    rw [hcov_Λ, mul_one_div, le_div_iff₀ hnb'_pos, mul_comm (μW.real (K : Set W))]
    exact hreal.trans (by simpa [Q, volume_def] using cp_volume_scaled_le (m + 1) length)
  let dW := Module.finrank ℝ W; let lam := ZLattice.successiveMin Λ K
  have hlam_pos : ∀ i, 0 < lam i := ZLattice.successiveMin_pos Λ hK0
  have hlam_le_one : ∀ i, lam i ≤ 1 := fun i ↦ by
    rw [ZLattice.successiveMin_le_iff_finrank Λ hK0 zero_le_one]
    have hspan_top : Submodule.span ℝ (Set.range fun j : Fin (m + 1) ↦ π_W (e j)) = ⊤ := by
      have he_top : Submodule.span ℝ (Set.range e) = ⊤ := by simpa using e.toBasis.span_eq
      change Submodule.span ℝ (Set.range (π_W.toLinearMap ∘ e)) = ⊤
      rw [Set.range_comp, ← Submodule.map_span, he_top, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr hπ_surj
    have hsub_span : ⊤ ≤ Submodule.span ℝ ((Λ : Set W) ∩ (1 : ℝ) • (K : Set W)) := by
      refine hspan_top.ge.trans (Submodule.span_mono ?_); rintro _ ⟨j, rfl⟩; refine ⟨?_, ?_⟩
      · change π_W (e j) ∈ Λ; rw [← cpToEuclid_single (m + 1) j]; exact hproj_mem_Λ _
      · rw [one_smul, ConvexBody.coe_map]; refine ⟨e j, fun k ↦ ?_, rfl⟩
        rw [EuclideanSpace.basisFun_apply]; rcases eq_or_ne k j with rfl | hkj
        · simpa [EuclideanSpace.single] using (by exact_mod_cast hlen k : (1 : ℝ) ≤ length k)
        · simp [EuclideanSpace.single, hkj]
    rw [top_le_iff.mp hsub_span, finrank_top]; exact i.isLt
  obtain ⟨u, hu⟩ := ZLattice.exists_basis_mem_smul_successiveMin Λ hK0 hKs
  have hlift : ∀ i : Fin dW,
      ∃ z_i : Fin (m + 1) → ℤ, π_W (cpToEuclid (m + 1) z_i) = (u i : W) := fun i ↦ by
    obtain ⟨α, hα⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (u i).property
    have hα' : ∑ j : Fin m, α j • bW j = (u i : W) :=
      (Finsupp.sum_fintype α (fun j a ↦ a • bW j) (fun _ ↦ zero_smul _ _)).symm.trans hα
    refine ⟨∑ j : Fin m, α j • bZ j.succ, ?_⟩
    rw [cpToEuclid_sum, map_sum, ← hα']
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Int.cast_smul_eq_zsmul ℝ, hbW_coe]
  choose z hz using hlift
  let step' : Fin dW → G := fun i ↦ ∑ k : Fin (m + 1), z i k • step k
  let L' : Fin dW → ℕ := fun i ↦ ⌊(dW.factorial : ℝ) ^ 2 / lam i⌋₊
  let Q' : CenteredProgression G := ⟨dW, step', L'⟩
  refine ⟨Q', fun x hx ↦ ?_, hmW.symm ▸ Nat.lt_succ_self m, ?_⟩
  · obtain ⟨ℓ, hℓ, rfl⟩ := mem_toFinset.mp hx
    let y : W := π_W (cpToEuclid (m + 1) ℓ)
    have hyK : y ∈ (K : Set W) := by
      rw [ConvexBody.coe_map]
      exact ⟨cpToEuclid (m + 1) ℓ, fun k ↦ by
        change |(ℓ k : ℝ)| ≤ (length k : ℝ); exact_mod_cast hℓ k, rfl⟩
    have hyΛ : y ∈ Λ := hproj_mem_Λ ℓ
    let c : Fin dW → ℤ := fun i ↦ u.repr ⟨y, hyΛ⟩ i
    have hc_le : ∀ i, |c i| ≤ (L' i : ℤ) := fun i ↦ by
      have h1 : ((c i).natAbs : ℝ) ≤ (dW.factorial : ℝ) ^ 2 / lam i :=
        (by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] :
          ((c i).natAbs : ℝ) = |(c i : ℝ)|) ▸ cp_minkowski_coord_bound Λ K hK0 hKs u hu hyK hyΛ i
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr
        ((Nat.le_floor_iff (div_nonneg (sq_nonneg _) (hlam_pos i).le)).mpr h1)
    let δ : Fin (m + 1) → ℤ := ℓ - ∑ i, c i • z i
    have hδ_proj : π_W (cpToEuclid (m + 1) δ) = 0 := by
      have hy_sum : y = ∑ i, c i • (u i : W) := by
        have hsum := congr_arg Subtype.val (u.sum_repr ⟨y, hyΛ⟩); rw [Submodule.coe_sum] at hsum
        exact hsum.symm
      dsimp only [δ]; rw [map_sub, cpToEuclid_sum, map_sub, map_sum]
      rw [show ∑ i, π_W ((c i : ℝ) • cpToEuclid (m + 1) (z i)) = y from by
        rw [hy_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, Int.cast_smul_eq_zsmul ℝ, hz i], sub_self]
    have hδ_span : ∃ d₀ : ℤ, δ = d₀ • b' := by
      have hproj_exp : ∑ j : Fin m, (bZ.repr δ j.succ : ℝ) • v_W j = 0 := by
        have h0 := hδ_proj
        conv_lhs at h0 => rw [(bZ.sum_repr δ).symm, cpToEuclid_sum, map_sum, Fin.sum_univ_succ]
        rw [show π_W ((bZ.repr δ 0 : ℝ) • cpToEuclid (m + 1) (bZ 0)) = 0 from by
          rw [hbZ0, map_smul]; change (bZ.repr δ 0 : ℝ) • π_W b'_R = 0; rw [hπ_b', smul_zero],
          zero_add] at h0
        simpa [v_W, B_vec, map_smul] using h0
      have hd_zero : ∀ j : Fin m, bZ.repr δ j.succ = 0 := fun j ↦
        Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_W_basis.1 _ hproj_exp j)
      refine ⟨bZ.repr δ 0, ?_⟩
      conv_lhs => rw [(bZ.sum_repr δ).symm, Fin.sum_univ_succ, hbZ0]
      simp only [hd_zero, zero_smul, Finset.sum_const_zero, add_zero]
    let evalG : (Fin (m + 1) → ℤ) →+ G :=
      { toFun := fun a ↦ ∑ k : Fin (m + 1), a k • step k, map_zero' := by simp
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib] }
    have hevalG_δ : evalG δ = 0 := by
      obtain ⟨d₀, hd₀⟩ := hδ_span; rw [hd₀]; change ∑ k, (d₀ * b' k) • step k = 0
      simp_rw [mul_smul, ← Finset.smul_sum]; change d₀ • evalG b' = 0
      rw [show evalG b' = 0 from hb'_sum, smul_zero]
    have heval_eq : (⟨m + 1, step, length⟩ : CenteredProgression G).eval ℓ = Q'.eval c := by
      rw [eval_def, show (∑ k, ℓ k • step k) = evalG ℓ from rfl,
        sub_eq_zero.mp (by rw [← map_sub]; exact hevalG_δ : evalG ℓ - evalG (∑ i, c i • z i) = 0),
        map_sum, eval_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change ∑ k, (c i * z i k) • step k = c i • step' i
        simp_rw [mul_smul, ← Finset.smul_sum]; rfl
    exact heval_eq ▸ eval_mem_toFinset (P := Q') hc_le
  · have hmink_low :=
      ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal
        Λ μW hK0 hKs
    have hprod_pos : 0 < ∏ i, lam i := Finset.prod_pos fun i _ ↦ hlam_pos i
    have hcov_pos := ZLattice.covolume_pos Λ μW
    have hK_pos : 0 < μW.real (K : Set W) := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK0)
      rw [MeasureTheory.measureReal_def] at *
      exact (ENNReal.toReal_pos (Metric.measure_ball_pos μW (0 : W) hr).ne'
        Metric.isBounded_ball.measure_lt_top.ne).trans_le
        (MeasureTheory.measureReal_mono hball K.isCompact.measure_lt_top.ne)
    have hprod_inv : (∏ i, lam i)⁻¹ ≤
        (dW.factorial : ℝ) / 2 ^ dW * (μW.real (K : Set W) / ZLattice.covolume Λ μW) := by
      rw [inv_le_iff_one_le_mul₀ hprod_pos]
      exact (by field_simp [hK_pos.ne', hcov_pos.ne'] : (1 : ℝ) = ((dW.factorial : ℝ) / 2 ^ dW *
          (μW.real (K : Set W) / ZLattice.covolume Λ μW)) * ((2 ^ dW / (dW.factorial : ℝ) *
            ZLattice.covolume Λ μW) / μW.real (K : Set W))) ▸
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hK_pos).mpr hmink_low) (by positivity)
    have hfactor : ∀ i : Fin dW,
        2 * (L' i : ℝ) + 1 ≤ (2 * (dW.factorial : ℝ) ^ 2 + 1) * (lam i)⁻¹ := fun i ↦ by
      have hfl : (L' i : ℝ) ≤ (dW.factorial : ℝ) ^ 2 * (lam i)⁻¹ :=
        (Nat.floor_le (div_nonneg (sq_nonneg _) (hlam_pos i).le)).trans_eq (div_eq_mul_inv _ _)
      have hlam1 := (one_le_inv₀ (hlam_pos i)).mpr (hlam_le_one i)
      linarith
    have hvol_real : (Q'.volume : ℝ) ≤
        (GeneralizedProgression.singleStepCompressionBound (m + 1) : ℝ) * (Q.volume : ℝ) := by
      rw [volume_def]; dsimp only [Q']; push_cast
      have h1 : ∏ i : Fin dW, (2 * (L' i : ℝ) + 1) ≤
          (2 * (dW.factorial : ℝ) ^ 2 + 1) ^ dW * (∏ i, lam i)⁻¹ := by
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hfactor i).trans_eq ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_inv_distrib]
      have h2 : (2 * (dW.factorial : ℝ) ^ 2 + 1) ^ dW * (∏ i, lam i)⁻¹ ≤
          (2 * (dW.factorial : ℝ) ^ 2 + 1) ^ dW *
            ((dW.factorial : ℝ) * (3 ^ (m + 1) * (Q.volume : ℝ))) :=
        (mul_le_mul_of_nonneg_left hprod_inv (by positivity)).trans (by
          gcongr
          · exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
          · exact (div_le_iff₀ hcov_pos).mpr hvol_K_cov)
      refine h1.trans (h2.trans_eq ?_)
      rw [show dW = m from hmW, GeneralizedProgression.singleStepCompressionBound_def]
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
        Nat.cast_ofNat, Nat.cast_one]; ring
    exact_mod_cast hvol_real

/-- **Single-step dimension reduction for centered progressions**: every non-proper centered
progression `Q` in a torsion-free abelian group `G` embeds into a centered progression `Q'` of
strictly smaller dimension `Q'.dim < Q.dim` and volume
`Q'.volume ≤ GeneralizedProgression.singleStepCompressionBound Q.dim * Q.volume`. -/
theorem exists_drop_dim_of_not_isProper {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (Q : CenteredProgression G) (hnot : ¬ Q.IsProper) :
    ∃ Q' : CenteredProgression G, Q.toFinset ⊆ Q'.toFinset ∧ Q.toSet ⊆ Q'.toSet ∧
      Q'.dim < Q.dim ∧
      Q'.volume ≤ GeneralizedProgression.singleStepCompressionBound Q.dim * Q.volume := by
  have hsub_toSet : ∀ {Q₁ Q₂ : CenteredProgression G},
      Q₁.toFinset ⊆ Q₂.toFinset → Q₁.toSet ⊆ Q₂.toSet := fun h ↦ by
    rw [← coe_toFinset, ← coe_toFinset]; exact Finset.coe_subset.mpr h
  by_cases h0 : Q.dim = 0
  · exact absurd (cp_isProper_of_dim_zero h0) hnot
  by_cases hlen0 : ∃ j : Fin Q.dim, Q.length j = 0
  · obtain ⟨j₀, hj₀⟩ := hlen0
    obtain ⟨Q', hsub, hdim, hvol⟩ := cp_drop_length_zero Q (Nat.pos_of_ne_zero h0) j₀ hj₀
    exact ⟨Q', hsub, hsub_toSet hsub, hdim, hvol ▸ Nat.le_mul_of_pos_left _
      (GeneralizedProgression.one_le_singleStepCompressionBound Q.dim)⟩
  push Not at hlen0
  have hlen1 : ∀ j : Fin Q.dim, 1 ≤ Q.length j := fun j ↦ Nat.pos_of_ne_zero (hlen0 j)
  by_cases h1 : Q.dim = 1
  · obtain ⟨Q', hsub, _, hvol⟩ := cp_drop_dim_one Q h1 hnot
    exact ⟨Q', hsub, hsub_toSet hsub, by omega, hvol ▸ Nat.succ_le_of_lt
      (Nat.mul_pos (GeneralizedProgression.one_le_singleStepCompressionBound Q.dim) Q.volume_pos)⟩
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero h0
  cases Q with | mk dim step length =>
    dsimp only at hm_eq hlen1 hnot ⊢; subst hm_eq
    obtain ⟨Q', hsub, hdim, hvol⟩ := cp_drop_dim_succ m step length hlen1 hnot
    exact ⟨Q', hsub, hsub_toSet hsub, hdim, hvol⟩

/-- **Proper embedding of centered progressions in torsion-free abelian groups**: every centered
progression `Q` in a torsion-free abelian group `G` embeds into a proper centered progression `Q'`
with `Q'.dim ≤ Q.dim` (and `Q'.dim < Q.dim` when `¬ Q.IsProper`) and formal volume
`Q'.volume ≤ GeneralizedProgression.properCompressionBound Q.dim * Q.volume`. -/
theorem exists_isProper_subset_le_dim {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (Q : CenteredProgression G) :
    ∃ Q' : CenteredProgression G, Q.toFinset ⊆ Q'.toFinset ∧ Q.toSet ⊆ Q'.toSet ∧ Q'.IsProper ∧
      Q'.dim ≤ Q.dim ∧ (¬ Q.IsProper → Q'.dim < Q.dim) ∧
      Q'.volume ≤ GeneralizedProgression.properCompressionBound Q.dim * Q.volume := by
  have hstrong : ∀ d : ℕ, ∀ R : CenteredProgression G, R.dim ≤ d →
      ∃ Q' : CenteredProgression G, R.toFinset ⊆ Q'.toFinset ∧ R.toSet ⊆ Q'.toSet ∧ Q'.IsProper ∧
        Q'.dim ≤ R.dim ∧ (¬ R.IsProper → Q'.dim < R.dim) ∧
        Q'.volume ≤ GeneralizedProgression.properCompressionBound R.dim * R.volume := by
    intro d; induction d with
    | zero =>
      intro R hRd; have hR0 : R.dim = 0 := Nat.eq_zero_of_le_zero hRd
      have hRprop := cp_isProper_of_dim_zero hR0
      exact ⟨R, Subset.rfl, Set.Subset.rfl, hRprop, le_rfl, fun h ↦ absurd hRprop h, by
        rw [hR0, GeneralizedProgression.properCompressionBound_zero, one_mul]⟩
    | succ d ih =>
      intro R hRd; by_cases hRprop : R.IsProper
      · exact ⟨R, Subset.rfl, Set.Subset.rfl, hRprop, le_rfl, fun h ↦ absurd hRprop h,
          Nat.le_mul_of_pos_left _ (GeneralizedProgression.one_le_properCompressionBound R.dim)⟩
      · obtain ⟨Q₁, hsub₁, _, hdim₁, hvol₁⟩ := exists_drop_dim_of_not_isProper R hRprop
        obtain ⟨Q', hsub', _, hprop', hdim', _, hvol'⟩ := ih Q₁ (by omega)
        have hsub_fin := hsub₁.trans hsub'
        have hsub_set : R.toSet ⊆ Q'.toSet := by
          rw [← coe_toFinset, ← coe_toFinset]; exact Finset.coe_subset.mpr hsub_fin
        have hdim_lt := hdim'.trans_lt hdim₁
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.one_le_of_lt hdim₁))
        rw [Nat.succ_eq_add_one] at hk
        refine ⟨Q', hsub_fin, hsub_set, hprop', hdim_lt.le, fun _ ↦ hdim_lt,
          hvol'.trans ((Nat.mul_le_mul (GeneralizedProgression.properCompressionBound_mono
            (by omega : Q₁.dim ≤ k)) (hk ▸ hvol₁)).trans_eq ?_)⟩
        rw [← mul_assoc, mul_comm (GeneralizedProgression.properCompressionBound k),
          ← GeneralizedProgression.properCompressionBound_succ k, hk]
  exact hstrong Q.dim Q le_rfl

end AddCommGroup.CenteredProgression

end CenteredCompression

/-- **Centered Freiman theorem for torsion-free abelian groups**: every nonempty finite subset `A`
of a torsion-free abelian group `G` with `#(A + A) ≤ K * #A` satisfies `A - A ⊆ Q.toFinset` (and
`A ⊆ {x} + Q.toFinset` for every `x ∈ A`) for a proper centered progression `Q` with
`Q.dim ≤ AddCommGroup.freimanDimBound K` and
`#Q.toFinset ≤ AddCommGroup.freimanCenteredVolBound K * #A`. -/
theorem Finset.exists_proper_centeredProgression_of_doubling {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hK : (#(A + A) : ℝ) ≤ K * #A) :
    ∃ Q : AddCommGroup.CenteredProgression G, Q.dim ≤ AddCommGroup.freimanDimBound K ∧
      Q.IsProper ∧ A - A ⊆ Q.toFinset ∧ (∀ x ∈ A, A ⊆ {x} + Q.toFinset) ∧
      (#Q.toFinset : ℝ) ≤ AddCommGroup.freimanCenteredVolBound K * #A := by
  obtain ⟨P, hP_dim, hP_prop, hA_sub, hP_card⟩ := Finset.freiman_torsionFree hA hK
  obtain ⟨Q, hQ_sub, _, hQ_prop, hQ_dim, _, hQ_vol⟩ :=
    AddCommGroup.CenteredProgression.exists_isProper_subset_le_dim P.diffCentered
  have hAA_sub : A - A ⊆ Q.toFinset := (Finset.sub_subset_sub hA_sub hA_sub).trans
    (by rw [AddCommGroup.GeneralizedProgression.toFinset_sub_toFinset]; exact hQ_sub)
  refine ⟨Q, hQ_dim.trans hP_dim, hQ_prop, hAA_sub, fun x hx a ha ↦ Finset.mem_add.mpr ⟨x,
    Finset.mem_singleton_self x, a - x, hAA_sub (Finset.sub_mem_sub ha hx), add_sub_cancel x a⟩,
    ?_⟩
  rw [hQ_prop.card_toFinset_eq_volume, AddCommGroup.freimanCenteredVolBound_def]
  let c := AddCommGroup.GeneralizedProgression.properCompressionBound
  have hcomp : (c P.dim : ℝ) ≤ c (AddCommGroup.freimanDimBound K) := by
    exact_mod_cast AddCommGroup.GeneralizedProgression.properCompressionBound_mono hP_dim
  have h2 : (2 : ℝ) ^ P.dim ≤ (2 : ℝ) ^ AddCommGroup.freimanDimBound K :=
    pow_le_pow_right₀ (by norm_num) hP_dim
  have hQ_vol_r : (Q.volume : ℝ) ≤ (c P.dim : ℝ) * ((2 : ℝ) ^ P.dim * (#P.toFinset : ℝ)) := by
    rw [hP_prop.card_toFinset_eq_volume]
    exact_mod_cast hQ_vol.trans (Nat.mul_le_mul_left _ P.diffCentered_volume_le)
  exact hQ_vol_r.trans ((by gcongr : (c P.dim : ℝ) * ((2 : ℝ) ^ P.dim * (#P.toFinset : ℝ)) ≤
    (c (AddCommGroup.freimanDimBound K) : ℝ) * ((2 : ℝ) ^ AddCommGroup.freimanDimBound K *
      (AddCommGroup.freimanVolBound K * (#A : ℝ)))).trans_eq (by ring))

/-- **Universe-polymorphic centered Freiman theorem**: for every `K : ℝ`, there exist `d : ℕ` and
`F > 0` depending only on `K` such that every nonempty finite subset `A` of any torsion-free
abelian group `G : Type u` with `#(A + A) ≤ K * #A` satisfies `A - A ⊆ Q.toFinset` and
`∀ x ∈ A, A ⊆ {x} + Q.toFinset` for a proper centered progression `Q` with `Q.dim ≤ d` and
`#Q.toFinset ≤ F * #A`. -/
theorem AddCommGroup.exists_proper_centeredProgression_of_doubling (K : ℝ) :
    ∃ (d : ℕ) (F : ℝ), 0 < F ∧
      ∀ {G : Type u} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
        {A : Finset G}, A.Nonempty → (#(A + A) : ℝ) ≤ K * #A →
        ∃ Q : AddCommGroup.CenteredProgression G, Q.dim ≤ d ∧ Q.IsProper ∧ A - A ⊆ Q.toFinset ∧
          (∀ x ∈ A, A ⊆ {x} + Q.toFinset) ∧ (#Q.toFinset : ℝ) ≤ F * #A :=
  ⟨AddCommGroup.freimanDimBound K, AddCommGroup.freimanCenteredVolBound K,
    AddCommGroup.freimanCenteredVolBound_pos K,
    fun hA hAK ↦ Finset.exists_proper_centeredProgression_of_doubling hA hAK⟩
