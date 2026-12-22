module

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic

/-!
# Leibniz Bimodules, Semidirect Products, and Symmetric Filtration

This module develops Loday's theory of Leibniz bimodules over a left Leibniz `R`-algebra `L`,
including symmetric and antisymmetric bimodules, the trivial and adjoint bimodules, the semidirect
split characterization on `L × M`, and the canonical antisymmetric sub-bimodule and symmetric
quotient bimodule filtration.

## Main declarations

- `LeibnizBimodule`, `LeibnizBimodule.IsSymmetric`, `LeibnizBimodule.IsAntisymmetric`: Leibniz
  bimodules and their symmetric/antisymmetric subclasses.
- `LeibnizBimodule.trivial`, `LeibnizBimodule.adjoint`: trivial and adjoint Leibniz bimodules.
- `LeibnizBimodule.semidirectBracket`, `LeibnizBimodule.semidirectBracket_leibniz_iff`: semidirect
  split characterization of the three Leibniz bimodule axioms.
- `LeibnizBimodule.symKerSubmodule`, `LeibnizBimodule.symKerBimodule`,
  `LeibnizBimodule.quotientSym`: canonical antisymmetric sub-bimodule and symmetric quotient
  bimodule.

## References

* Bibhash Mondal, Ripan Saha, *Nijenhuis operators on Leibniz algebras*, arXiv:2306.06428 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### Leibniz bimodules, semidirect split criterion, and symmetric filtration -/

/-- A Leibniz bimodule over a left Leibniz `R`-algebra `L` is an `R`-module `M` equipped with
`R`-bilinear left and right actions `lact : L →ₗ[R] M →ₗ[R] M` and `ract : M →ₗ[R] L →ₗ[R] M`
satisfying the three Loday Leibniz bimodule identities. -/
@[ext]
structure LeibnizBimodule (R : Type u) (L : Type v) (M : Type w) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M] where
  /-- Left `R`-bilinear action `L × M → M` of `L` on `M`. -/
  lact : L →ₗ[R] M →ₗ[R] M
  /-- Right `R`-bilinear action `M × L → M` of `L` on `M`. -/
  ract : M →ₗ[R] L →ₗ[R] M
  /-- Left-left derivation identity `lact x (lact y m) = lact ⁅x, y⁆ m + lact y (lact x m)`. -/
  lact_lact : ∀ (x y : L) (m : M), lact x (lact y m) = lact ⁅x, y⁆ m + lact y (lact x m)
  /-- Left-right derivation identity `lact x (ract m y) = ract (lact x m) y + ract m ⁅x, y⁆`. -/
  lact_ract : ∀ (x y : L) (m : M), lact x (ract m y) = ract (lact x m) y + ract m ⁅x, y⁆
  /-- Right bracket expansion `ract m ⁅x, y⁆ = ract (ract m x) y + lact x (ract m y)`. -/
  ract_lie : ∀ (x y : L) (m : M), ract m ⁅x, y⁆ = ract (ract m x) y + lact x (ract m y)

namespace LeibnizBimodule

section BasicAndSemidirect

variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]

/-- A Leibniz bimodule is symmetric if `lact x m + ract m x = 0` for all `x : L` and `m : M`. -/
def IsSymmetric (B : LeibnizBimodule R L M) : Prop := ∀ (x : L) (m : M), B.lact x m + B.ract m x = 0

/-- Definitional equality unfolding `LeibnizBimodule.IsSymmetric`. -/
theorem isSymmetric_def (B : LeibnizBimodule R L M) :
    B.IsSymmetric = ∀ (x : L) (m : M), B.lact x m + B.ract m x = 0 := rfl

/-- Characterization of symmetric Leibniz bimodules by `lact x m + ract m x = 0`. -/
@[simp, grind =] theorem isSymmetric_iff (B : LeibnizBimodule R L M) :
    B.IsSymmetric ↔ ∀ (x : L) (m : M), B.lact x m + B.ract m x = 0 := Iff.rfl

/-- On a symmetric Leibniz bimodule, the right action equals the negated left action. -/
theorem ract_eq_neg_lact_of_isSymmetric {B : LeibnizBimodule R L M} (h : B.IsSymmetric)
    (x : L) (m : M) : B.ract m x = -B.lact x m := eq_neg_of_add_eq_zero_right (h x m)

/-- A Leibniz bimodule is antisymmetric if `ract m x = 0` for all `x : L` and `m : M`. -/
def IsAntisymmetric (B : LeibnizBimodule R L M) : Prop := ∀ (x : L) (m : M), B.ract m x = 0

/-- Definitional equality unfolding `LeibnizBimodule.IsAntisymmetric`. -/
theorem isAntisymmetric_def (B : LeibnizBimodule R L M) :
    B.IsAntisymmetric = ∀ (x : L) (m : M), B.ract m x = 0 := rfl

/-- Characterization of antisymmetric Leibniz bimodules by `ract m x = 0`. -/
@[simp, grind =] theorem isAntisymmetric_iff (B : LeibnizBimodule R L M) :
    B.IsAntisymmetric ↔ ∀ (x : L) (m : M), B.ract m x = 0 := Iff.rfl

variable (R L M) in
/-- The trivial Leibniz bimodule structure on `M` with vanishing left and right actions. -/
def trivial : LeibnizBimodule R L M where
  lact := 0
  ract := 0
  lact_lact _ _ _ := by simp
  lact_ract _ _ _ := by simp
  ract_lie _ _ _ := by simp

/-- The left action of the trivial Leibniz bimodule is `0`. -/
@[simp] theorem trivial_lact : (trivial R L M).lact = 0 := rfl

/-- The right action of the trivial Leibniz bimodule is `0`. -/
@[simp] theorem trivial_ract : (trivial R L M).ract = 0 := rfl

/-- The trivial Leibniz bimodule is symmetric. -/
theorem isSymmetric_trivial : (trivial R L M).IsSymmetric := fun _ _ ↦ by simp

/-- The trivial Leibniz bimodule is antisymmetric. -/
theorem isAntisymmetric_trivial : (trivial R L M).IsAntisymmetric := fun _ _ ↦ rfl

/-- `LeibnizBimodule R L M` is inhabited by `trivial R L M`. -/
instance instInhabited : Inhabited (LeibnizBimodule R L M) := ⟨trivial R L M⟩

variable (R L) in
/-- Every left Leibniz algebra is a Leibniz bimodule over itself via the adjoint actions. -/
def adjoint : LeibnizBimodule R L L where
  lact := LeftLeibnizAlgebra.bracketBil R L
  ract := LeftLeibnizAlgebra.bracketBil R L
  lact_lact x y m := leibniz_lie x y m
  lact_ract x y m := leibniz_lie x m y
  ract_lie x y m := leibniz_lie m x y

/-- The left action of the adjoint Leibniz bimodule is the left Leibniz bracket. -/
@[simp] theorem adjoint_lact_apply (x y : L) : (adjoint R L).lact x y = ⁅x, y⁆ := rfl

/-- The right action of the adjoint Leibniz bimodule is the left Leibniz bracket. -/
@[simp] theorem adjoint_ract_apply (x y : L) : (adjoint R L).ract x y = ⁅x, y⁆ := rfl

/-- In any Leibniz bimodule, symmetrized action elements `lact x m + ract m x` are killed on the
right by `L`. -/
theorem ract_lact_add_ract (B : LeibnizBimodule R L M) (x y : L) (m : M) :
    B.ract (B.lact x m + B.ract m x) y = 0 := by
  apply add_right_cancel (b := B.lact x (B.ract m y) + B.ract m ⁅x, y⁆)
  rw [zero_add, LinearMap.map_add₂]
  have h1 := B.lact_ract x y m; have h2 := B.ract_lie x y m
  calc
    B.ract (B.lact x m) y + B.ract (B.ract m x) y + (B.lact x (B.ract m y) + B.ract m ⁅x, y⁆) =
        (B.ract (B.lact x m) y + B.ract m ⁅x, y⁆) +
          (B.ract (B.ract m x) y + B.lact x (B.ract m y)) := by abel
    _ = B.lact x (B.ract m y) + B.ract m ⁅x, y⁆ := by rw [← h1, ← h2]

/-- Diagonal brackets `⁅x, x⁆` act trivially from the left on any Leibniz bimodule. -/
@[simp] theorem lact_lie_self (B : LeibnizBimodule R L M) (x : L) (m : M) : B.lact ⁅x, x⁆ m = 0 :=
  add_right_cancel (b := B.lact x (B.lact x m)) (by rw [zero_add, ← B.lact_lact x x m])

/-- The Leibniz kernel `leibnizKernel R L` annihilates every Leibniz bimodule from the left. -/
theorem lact_eq_zero_of_mem_leibnizKernel (B : LeibnizBimodule R L M)
    {u : L} (hu : u ∈ LeftLeibnizAlgebra.leibnizKernel R L) (m : M) : B.lact u m = 0 := by
  induction hu using Submodule.span_induction with
  | mem _ ha => rcases ha with ⟨x, rfl⟩; exact B.lact_lie_self x m
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

/-- On a symmetric Leibniz bimodule, `leibnizKernel R L` also annihilates `M` from the right. -/
theorem ract_eq_zero_of_mem_leibnizKernel_of_isSymmetric {B : LeibnizBimodule R L M}
    (hsym : B.IsSymmetric) {u : L} (hu : u ∈ LeftLeibnizAlgebra.leibnizKernel R L) (m : M) :
    B.ract m u = 0 := by
  rw [ract_eq_neg_lact_of_isSymmetric hsym, B.lact_eq_zero_of_mem_leibnizKernel hu, neg_zero]

/-- Candidate semidirect bracket `(x, m), (y, n) ↦ (⁅x, y⁆, lact x n + ract m y)` on `L × M`
determined by two `R`-bilinear maps `lact` and `ract`. -/
def semidirectBracket (lact : L →ₗ[R] M →ₗ[R] M) (ract : M →ₗ[R] L →ₗ[R] M)
    (u v : L × M) : L × M := (⁅u.1, v.1⁆, lact u.1 v.2 + ract u.2 v.1)

/-- Explicit pair formula for `LeibnizBimodule.semidirectBracket`. -/
theorem semidirectBracket_def (lact : L →ₗ[R] M →ₗ[R] M) (ract : M →ₗ[R] L →ₗ[R] M)
    (u v : L × M) : semidirectBracket lact ract u v = (⁅u.1, v.1⁆, lact u.1 v.2 + ract u.2 v.1) :=
  rfl

/-- First coordinate of `semidirectBracket lact ract u v`. -/
@[simp] theorem semidirectBracket_fst (lact : L →ₗ[R] M →ₗ[R] M) (ract : M →ₗ[R] L →ₗ[R] M)
    (u v : L × M) : (semidirectBracket lact ract u v).1 = ⁅u.1, v.1⁆ := rfl

/-- Second coordinate of `semidirectBracket lact ract u v`. -/
@[simp] theorem semidirectBracket_snd (lact : L →ₗ[R] M →ₗ[R] M) (ract : M →ₗ[R] L →ₗ[R] M)
    (u v : L × M) : (semidirectBracket lact ract u v).2 = lact u.1 v.2 + ract u.2 v.1 := rfl

/-- Semidirect split criterion: for arbitrary `R`-bilinear maps `lact : L →ₗ[R] M →ₗ[R] M` and
`ract : M →ₗ[R] L →ₗ[R] M`, the bracket `(x, m), (y, n) ↦ (⁅x, y⁆, lact x n + ract m y)` on
`L × M` satisfies the left Leibniz identity on all triples if and only if `(lact, ract)` satisfies
the three `LeibnizBimodule` axioms. -/
theorem semidirectBracket_leibniz_iff
    (lact : L →ₗ[R] M →ₗ[R] M) (ract : M →ₗ[R] L →ₗ[R] M) :
    (∀ u v w : L × M,
      semidirectBracket lact ract u (semidirectBracket lact ract v w) =
        semidirectBracket lact ract (semidirectBracket lact ract u v) w +
          semidirectBracket lact ract v (semidirectBracket lact ract u w)) ↔
      (∀ (x y : L) (m : M), lact x (lact y m) = lact ⁅x, y⁆ m + lact y (lact x m)) ∧
        (∀ (x y : L) (m : M), lact x (ract m y) = ract (lact x m) y + ract m ⁅x, y⁆) ∧
        (∀ (x y : L) (m : M), ract m ⁅x, y⁆ = ract (ract m x) y + lact x (ract m y)) := by
  constructor
  · intro h
    refine ⟨fun x y m ↦ ?_, fun x y m ↦ ?_, fun x y m ↦ ?_⟩
    · simpa using congrArg Prod.snd (h (x, 0) (y, 0) (0, m))
    · simpa [add_comm] using congrArg Prod.snd (h (x, 0) (0, m) (y, 0))
    · simpa using congrArg Prod.snd (h (0, m) (x, 0) (y, 0))
  · rintro ⟨h1, h2, h3⟩ ⟨x₁, m₁⟩ ⟨x₂, m₂⟩ ⟨x₃, m₃⟩
    ext
    · exact leibniz_lie x₁ x₂ x₃
    · simp only [semidirectBracket_snd, semidirectBracket_fst, Prod.snd_add, map_add,
        LinearMap.add_apply, h1 x₁ x₂ m₃, h2 x₁ x₃ m₂, h3 x₂ x₃ m₁]; abel

/-! ### Antisymmetric sub-bimodule `symKerSubmodule` and symmetric quotient bimodule -/

/-- The `R`-submodule `M_sym` of `M` spanned by all symmetrized action elements
`B.lact x m + B.ract m x` (`x : L`, `m : M`). -/
def symKerSubmodule (B : LeibnizBimodule R L M) : Submodule R M :=
  Submodule.span R (Set.range fun p : L × M ↦ B.lact p.1 p.2 + B.ract p.2 p.1)

/-- Definitional span expression for `B.symKerSubmodule`. -/
theorem symKerSubmodule_def (B : LeibnizBimodule R L M) :
    B.symKerSubmodule =
      Submodule.span R (Set.range fun p : L × M ↦ B.lact p.1 p.2 + B.ract p.2 p.1) := rfl

/-- Every element of the form `B.lact x m + B.ract m x` lies in `B.symKerSubmodule`. -/
theorem lact_add_ract_mem_symKerSubmodule (B : LeibnizBimodule R L M) (x : L) (m : M) :
    B.lact x m + B.ract m x ∈ B.symKerSubmodule := Submodule.subset_span ⟨(x, m), rfl⟩

/-- `B.symKerSubmodule` vanishes if and only if `B` is symmetric. -/
theorem symKerSubmodule_eq_bot_iff (B : LeibnizBimodule R L M) :
    B.symKerSubmodule = ⊥ ↔ B.IsSymmetric := by
  rw [symKerSubmodule_def, Submodule.span_eq_bot, Set.forall_mem_range, Prod.forall,
    isSymmetric_iff]

/-- The right action of `L` vanishes identically on `B.symKerSubmodule`. -/
theorem ract_eq_zero_of_mem_symKerSubmodule (B : LeibnizBimodule R L M)
    {n : M} (hn : n ∈ B.symKerSubmodule) (y : L) : B.ract n y = 0 := by
  induction hn using Submodule.span_induction with
  | mem _ ha => rcases ha with ⟨⟨x, m⟩, rfl⟩; exact B.ract_lact_add_ract x y m
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

/-- `B.symKerSubmodule` is invariant under the left action of `L`. -/
theorem lact_mem_symKerSubmodule (B : LeibnizBimodule R L M)
    (y : L) {n : M} (hn : n ∈ B.symKerSubmodule) : B.lact y n ∈ B.symKerSubmodule := by
  induction hn using Submodule.span_induction with
  | mem _ ha =>
    rcases ha with ⟨⟨x, m⟩, rfl⟩
    have hEq : B.lact y (B.lact x m + B.ract m x) =
        (B.lact ⁅y, x⁆ m + B.ract m ⁅y, x⁆) +
          (B.lact x (B.lact y m) + B.ract (B.lact y m) x) := by
      rw [map_add, B.lact_lact y x m, B.lact_ract y x m]; abel
    rw [hEq]
    exact Submodule.add_mem _
      (B.lact_add_ract_mem_symKerSubmodule ⁅y, x⁆ m)
      (B.lact_add_ract_mem_symKerSubmodule x (B.lact y m))
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- Induced antisymmetric `LeibnizBimodule` structure on the submodule `B.symKerSubmodule`. -/
def symKerBimodule (B : LeibnizBimodule R L M) : LeibnizBimodule R L B.symKerSubmodule where
  lact :=
    { toFun := fun x ↦ (B.lact x).restrict (fun _ hn ↦ B.lact_mem_symKerSubmodule x hn)
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; simp
      map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; simp }
  ract := 0
  lact_lact x y m := Subtype.ext (B.lact_lact x y m.val)
  lact_ract _ _ _ := by simp
  ract_lie _ _ _ := by simp

/-- The left action on `B.symKerBimodule` coerces to the ambient left action `B.lact`. -/
@[simp] theorem symKerBimodule_lact_coe (B : LeibnizBimodule R L M) (x : L)
    (n : B.symKerSubmodule) : (B.symKerBimodule.lact x n : M) = B.lact x n := rfl

/-- The right action on `B.symKerBimodule` is identically zero. -/
@[simp] theorem symKerBimodule_ract (B : LeibnizBimodule R L M) : B.symKerBimodule.ract = 0 := rfl

/-- `B.symKerBimodule` is an antisymmetric Leibniz bimodule over `L`. -/
theorem isAntisymmetric_symKerBimodule (B : LeibnizBimodule R L M) :
    B.symKerBimodule.IsAntisymmetric := fun _ _ ↦ rfl

/-- Induced symmetric `LeibnizBimodule` structure on the quotient `M ⧸ B.symKerSubmodule`. -/
def quotientSym (B : LeibnizBimodule R L M) : LeibnizBimodule R L (M ⧸ B.symKerSubmodule) where
  lact :=
    { toFun := fun x ↦
        Submodule.mapQ B.symKerSubmodule B.symKerSubmodule (B.lact x)
          (fun _ hn ↦ B.lact_mem_symKerSubmodule x hn)
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
  ract :=
    LinearMap.flip
      { toFun := fun x ↦
          Submodule.mapQ B.symKerSubmodule B.symKerSubmodule (B.ract.flip x)
            (fun n hn ↦ by
              change B.ract n x ∈ B.symKerSubmodule
              rw [B.ract_eq_zero_of_mem_symKerSubmodule hn x]; exact Submodule.zero_mem _)
        map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
  lact_lact x y q := by
    induction q using Submodule.Quotient.induction_on with | _ m =>
    exact congrArg Submodule.Quotient.mk (B.lact_lact x y m)
  lact_ract x y q := by
    induction q using Submodule.Quotient.induction_on with | _ m =>
    exact congrArg Submodule.Quotient.mk (B.lact_ract x y m)
  ract_lie x y q := by
    induction q using Submodule.Quotient.induction_on with | _ m =>
    exact congrArg Submodule.Quotient.mk (B.ract_lie x y m)

/-- The left action on `B.quotientSym` descends from `B.lact` on coset representatives. -/
@[simp] theorem quotientSym_lact_mk (B : LeibnizBimodule R L M) (x : L) (m : M) :
    B.quotientSym.lact x (Submodule.Quotient.mk m) = Submodule.Quotient.mk (B.lact x m) := rfl

/-- The right action on `B.quotientSym` descends from `B.ract` on coset representatives. -/
@[simp] theorem quotientSym_ract_mk (B : LeibnizBimodule R L M) (m : M) (x : L) :
    B.quotientSym.ract (Submodule.Quotient.mk m) x = Submodule.Quotient.mk (B.ract m x) := rfl

/-- The quotient Leibniz bimodule `M ⧸ B.symKerSubmodule` is symmetric. -/
theorem isSymmetric_quotientSym (B : LeibnizBimodule R L M) : B.quotientSym.IsSymmetric := by
  intro x q; induction q using Submodule.Quotient.induction_on with | _ m =>
  rw [quotientSym_lact_mk, quotientSym_ract_mk, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero]
  exact B.lact_add_ract_mem_symKerSubmodule x m

/-- `leibnizKernel R L` annihilates `M ⧸ B.symKerSubmodule` from the left. -/
theorem quotientSym_lact_eq_zero_of_mem_leibnizKernel (B : LeibnizBimodule R L M)
    {u : L} (hu : u ∈ LeftLeibnizAlgebra.leibnizKernel R L) (q : M ⧸ B.symKerSubmodule) :
    B.quotientSym.lact u q = 0 := B.quotientSym.lact_eq_zero_of_mem_leibnizKernel hu q

/-- `leibnizKernel R L` annihilates `M ⧸ B.symKerSubmodule` from the right. -/
theorem quotientSym_ract_eq_zero_of_mem_leibnizKernel (B : LeibnizBimodule R L M)
    {u : L} (hu : u ∈ LeftLeibnizAlgebra.leibnizKernel R L) (q : M ⧸ B.symKerSubmodule) :
    B.quotientSym.ract q u = 0 :=
  B.quotientSym.ract_eq_zero_of_mem_leibnizKernel_of_isSymmetric B.isSymmetric_quotientSym hu q

end BasicAndSemidirect

end LeibnizBimodule
