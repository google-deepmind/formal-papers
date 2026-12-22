module

public import PaperLib.KnotTheory.TwinGroup.Basic
public import PaperLib.KnotTheory.TwinGroup.LocalRep
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.FinCases

/-!
# Homogeneous Two-Local Representations and Semidirect Splittings of Twin Groups

This module connects the presented twin and virtual twin groups (`KnotTheory.TwinGroup`,
`KnotTheory.VirtualTwinGroup`) with `2`-local block embeddings
(`Matrix.GeneralLinearGroup.blockTwo`), homogeneous `2`-local representations
(`Representation.IsHomogeneousTwoLocalRep`), and split semidirect product decompositions
(`MonoidHom.mulEquivSemidirectOfSection`).

## Main declarations

* `MonoidHom.sectionConjHom`, `MonoidHom.mulEquivSemidirectOfSection`: generic split-extension
  semidirect product isomorphism $G \simeq^* \ker(\pi) \rtimes Q$ induced by a right-inverse section
  of $\pi : G \to^* Q$.
* `Matrix.IsTwoLocalBraid2x2` and `Matrix.IsTwoLocalMixedBraid2x2`: the nine-equation polynomial
  identities on $2 \times 2$ matrices characterizing the adjacent triple product
  $B_i(M) B_{i+1}(M) B_i(M) = B_{i+1}(M) B_i(M) B_{i+1}(M)$ and mixed detour product
  $B_i(B) B_{i+1}(B) B_i(A) = B_{i+1}(A) B_i(B) B_{i+1}(B)$ in `GL (Fin n) R`.
* `Matrix.GeneralLinearGroup.swapTwo`, `Matrix.GeneralLinearGroup.swapTwo_mul_self`,
  `Matrix.GeneralLinearGroup.isTwoLocalBraid2x2_swapTwo`,
  `Matrix.GeneralLinearGroup.isTwoLocalMixedBraid2x2_swapTwo_self`, and
  `Matrix.GeneralLinearGroup.isTwoLocalMixedBraid2x2_one_swapTwo`: the $2 \times 2$ transposition
  involution and its braid and mixed detour identities.
* `KnotTheory.TwinGroup.blockTwoHom`, `KnotTheory.TwinGroup.isHomogeneousTwoLocalRep_blockTwoHom`,
  `KnotTheory.TwinGroup.gaugeDiag_conj_blockTwoHom`, and
  `KnotTheory.TwinGroup.isHomogeneousTwoLocalRep_iff_exists_blockTwoHom`: construction, diagonal
  gauge equivariance, and complete classification of homogeneous `2`-local representations of
  `TwinGroup n` over commutative rings.
* `KnotTheory.VirtualTwinGroup.blockTwoHom`, `KnotTheory.VirtualTwinGroup.blockTwoHomOfTwoByTwo`,
  `KnotTheory.VirtualTwinGroup.isHomogeneousTwoLocalRep_blockTwoHom`,
  `KnotTheory.VirtualTwinGroup.gaugeDiag_conj_blockTwoHom`,
  `KnotTheory.VirtualTwinGroup.isHomogeneousTwoLocalRep_iff_exists_blockTwoHomOfTwoByTwo`,
  `KnotTheory.VirtualTwinGroup.mulEquivPureSemidirect`, and
  `KnotTheory.VirtualTwinGroup.mulEquivSemiPureSemidirect`: construction, $2 \times 2$ polynomial
  realization, diagonal gauge equivariance, complete classification (for `3 ≤ n`) of homogeneous
  `2`-local representations, and semidirect product decompositions of `VirtualTwinGroup n`.

## References

* Vaibhav Keshari, Taher I. Mayassi, Madeti Prabhakar, Mohamad N. Nasser, *Presentations and
  Representations of the Multi-Virtual Twin Group and Associated Subgroups*, arXiv:2605.13090
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace MonoidHom

section SplitSemidirect

variable {G Q : Type*} [Group G] [Group Q]

/-- Conjugation action of `Q` on `π.ker` induced by a homomorphism `sec : Q →* G`. -/
def sectionConjHom (π : G →* Q) (sec : Q →* G) : Q →* MulAut π.ker where
  toFun q :=
    { toFun := fun n ↦ ⟨sec q * n.val * (sec q)⁻¹, by
        rw [mem_ker, map_mul, map_mul, map_inv, mem_ker.mp n.property, mul_one, mul_inv_cancel]⟩
      invFun := fun n ↦ ⟨(sec q)⁻¹ * n.val * sec q, by
        rw [mem_ker, map_mul, map_mul, map_inv, mem_ker.mp n.property, mul_one, inv_mul_cancel]⟩
      left_inv := fun n ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun n ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun m n ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := by ext n; simp
  map_mul' q₁ q₂ := by ext n; simp [mul_assoc]

/-- Underlying conjugation formula for `MonoidHom.sectionConjHom`. -/
@[simp, grind =]
theorem coe_sectionConjHom_apply (π : G →* Q) (sec : Q →* G) (q : Q) (n : π.ker) :
    ((sectionConjHom π sec q n : π.ker) : G) = sec q * n.val * (sec q)⁻¹ :=
  rfl

/-- Given a group homomorphism `π : G →* Q` and a section `sec : Q →* G` satisfying
`π.comp sec = MonoidHom.id Q`, construct the split-extension isomorphism
`G ≃* π.ker ⋊[sectionConjHom π sec] Q`. -/
def mulEquivSemidirectOfSection (π : G →* Q) (sec : Q →* G) (hsec : π.comp sec = MonoidHom.id Q) :
    G ≃* π.ker ⋊[sectionConjHom π sec] Q where
  toFun g := ⟨⟨g * (sec (π g))⁻¹, by
    rw [mem_ker, map_mul, map_inv, ← comp_apply, hsec, id_apply, mul_inv_cancel]⟩, π g⟩
  invFun x := x.left.val * sec x.right
  left_inv g := by simp
  right_inv := by
    rintro ⟨⟨n, hn⟩, q⟩
    have hq : π (sec q) = q := DFunLike.congr_fun hsec q
    ext
    · simp [map_mul, mem_ker.mp hn, hq]
    · simp [map_mul, mem_ker.mp hn, hq]
  map_mul' g₁ g₂ := by
    ext
    · simp [mul_assoc]
    · simp [map_mul]

/-- Definitional equation for `MonoidHom.mulEquivSemidirectOfSection`. -/
theorem mulEquivSemidirectOfSection_def (π : G →* Q) (sec : Q →* G)
    (hsec : π.comp sec = MonoidHom.id Q) :
    (mulEquivSemidirectOfSection π sec hsec : G → π.ker ⋊[sectionConjHom π sec] Q) =
      fun g ↦ ⟨⟨g * (sec (π g))⁻¹, by
        rw [mem_ker, map_mul, map_inv, ← comp_apply, hsec, id_apply, mul_inv_cancel]⟩, π g⟩ :=
  rfl

/-- Evaluation of `MonoidHom.mulEquivSemidirectOfSection` on an element of `G`. -/
@[simp, grind =]
theorem mulEquivSemidirectOfSection_apply (π : G →* Q) (sec : Q →* G)
    (hsec : π.comp sec = MonoidHom.id Q) (g : G) :
    mulEquivSemidirectOfSection π sec hsec g =
      ⟨⟨g * (sec (π g))⁻¹, by
        rw [mem_ker, map_mul, map_inv, ← comp_apply, hsec, id_apply, mul_inv_cancel]⟩, π g⟩ :=
  rfl

/-- Evaluation of the inverse of `MonoidHom.mulEquivSemidirectOfSection` on a pair in the
semidirect product. -/
@[simp, grind =]
theorem mulEquivSemidirectOfSection_symm_apply (π : G →* Q) (sec : Q →* G)
    (hsec : π.comp sec = MonoidHom.id Q) (x : π.ker ⋊[sectionConjHom π sec] Q) :
    (mulEquivSemidirectOfSection π sec hsec).symm x = x.left.val * sec x.right :=
  rfl

/-- Composing `MonoidHom.mulEquivSemidirectOfSection` with `SemidirectProduct.rightHom` recovers
`π`. -/
@[simp]
theorem rightHom_comp_mulEquivSemidirectOfSection (π : G →* Q) (sec : Q →* G)
    (hsec : π.comp sec = MonoidHom.id Q) :
    SemidirectProduct.rightHom.comp
      (mulEquivSemidirectOfSection π sec hsec : G →* π.ker ⋊[sectionConjHom π sec] Q) = π := by
  ext g
  simp

/-- The inverse of `MonoidHom.mulEquivSemidirectOfSection` restricts on `SemidirectProduct.inl`
to the inclusion of `π.ker`. -/
theorem mulEquivSemidirectOfSection_symm_inl (π : G →* Q) (sec : Q →* G)
    (hsec : π.comp sec = MonoidHom.id Q) (n : π.ker) :
    (mulEquivSemidirectOfSection π sec hsec).symm (SemidirectProduct.inl n) = n.val := by
  simp

/-- The inverse of `MonoidHom.mulEquivSemidirectOfSection` restricts on `SemidirectProduct.inr`
to the section `sec`. -/
theorem mulEquivSemidirectOfSection_symm_inr (π : G →* Q) (sec : Q →* G)
    (hsec : π.comp sec = MonoidHom.id Q) (q : Q) :
    (mulEquivSemidirectOfSection π sec hsec).symm (SemidirectProduct.inr q) = sec q := by
  simp

end SplitSemidirect

end MonoidHom

namespace Matrix

section Semiring

variable {R : Type*} [Semiring R]

/-- Nine-equation polynomial condition on a `2 × 2` matrix `B` characterizing when the
adjacent triple braid relation
`blockTwo n i B * blockTwo n j B * blockTwo n i B =`
`blockTwo n j B * blockTwo n i B * blockTwo n j B`
holds for adjacent indices `(i : ℕ) + 1 = j`. -/
def IsTwoLocalBraid2x2 (B : Matrix (Fin 2) (Fin 2) R) : Prop :=
  B 0 0 * B 0 0 + B 0 1 * B 0 0 * B 1 0 = B 0 0 ∧
  B 0 0 * B 0 1 + B 0 1 * B 0 0 * B 1 1 = B 0 1 * B 0 0 ∧
  B 0 1 * B 0 1 = B 0 1 * B 0 1 ∧
  B 1 0 * B 0 0 + B 1 1 * B 0 0 * B 1 0 = B 0 0 * B 1 0 ∧
  B 1 0 * B 0 1 + B 1 1 * B 0 0 * B 1 1 = B 0 0 * B 1 1 * B 0 0 + B 0 1 * B 1 0 ∧
  B 1 1 * B 0 1 = B 0 0 * B 1 1 * B 0 1 + B 0 1 * B 1 1 ∧
  B 1 0 * B 1 0 = B 1 0 * B 1 0 ∧
  B 1 0 * B 1 1 = B 1 0 * B 1 1 * B 0 0 + B 1 1 * B 1 0 ∧
  B 1 1 = B 1 0 * B 1 1 * B 0 1 + B 1 1 * B 1 1

/-- Nine-equation polynomial condition on `2 × 2` matrices `A` and `B` characterizing when the
adjacent mixed detour relation
`blockTwo n i B * blockTwo n j B * blockTwo n i A =`
`blockTwo n j A * blockTwo n i B * blockTwo n j B`
holds for adjacent indices `(i : ℕ) + 1 = j`. -/
def IsTwoLocalMixedBraid2x2 (A B : Matrix (Fin 2) (Fin 2) R) : Prop :=
  B 0 0 * A 0 0 + B 0 1 * B 0 0 * A 1 0 = B 0 0 ∧
  B 0 0 * A 0 1 + B 0 1 * B 0 0 * A 1 1 = B 0 1 * B 0 0 ∧
  B 0 1 * B 0 1 = B 0 1 * B 0 1 ∧
  B 1 0 * A 0 0 + B 1 1 * B 0 0 * A 1 0 = A 0 0 * B 1 0 ∧
  B 1 0 * A 0 1 + B 1 1 * B 0 0 * A 1 1 = A 0 0 * B 1 1 * B 0 0 + A 0 1 * B 1 0 ∧
  B 1 1 * B 0 1 = A 0 0 * B 1 1 * B 0 1 + A 0 1 * B 1 1 ∧
  B 1 0 * A 1 0 = A 1 0 * B 1 0 ∧
  B 1 0 * A 1 1 = A 1 0 * B 1 1 * B 0 0 + A 1 1 * B 1 0 ∧
  B 1 1 = A 1 0 * B 1 1 * B 0 1 + A 1 1 * B 1 1

/-- Definitional expansion of `Matrix.IsTwoLocalBraid2x2`. -/
theorem isTwoLocalBraid2x2_def (B : Matrix (Fin 2) (Fin 2) R) :
    IsTwoLocalBraid2x2 B = (
      B 0 0 * B 0 0 + B 0 1 * B 0 0 * B 1 0 = B 0 0 ∧
      B 0 0 * B 0 1 + B 0 1 * B 0 0 * B 1 1 = B 0 1 * B 0 0 ∧
      B 0 1 * B 0 1 = B 0 1 * B 0 1 ∧
      B 1 0 * B 0 0 + B 1 1 * B 0 0 * B 1 0 = B 0 0 * B 1 0 ∧
      B 1 0 * B 0 1 + B 1 1 * B 0 0 * B 1 1 = B 0 0 * B 1 1 * B 0 0 + B 0 1 * B 1 0 ∧
      B 1 1 * B 0 1 = B 0 0 * B 1 1 * B 0 1 + B 0 1 * B 1 1 ∧
      B 1 0 * B 1 0 = B 1 0 * B 1 0 ∧
      B 1 0 * B 1 1 = B 1 0 * B 1 1 * B 0 0 + B 1 1 * B 1 0 ∧
      B 1 1 = B 1 0 * B 1 1 * B 0 1 + B 1 1 * B 1 1) :=
  rfl

/-- Definitional expansion of `Matrix.IsTwoLocalMixedBraid2x2`. -/
theorem isTwoLocalMixedBraid2x2_def (A B : Matrix (Fin 2) (Fin 2) R) :
    IsTwoLocalMixedBraid2x2 A B = (
      B 0 0 * A 0 0 + B 0 1 * B 0 0 * A 1 0 = B 0 0 ∧
      B 0 0 * A 0 1 + B 0 1 * B 0 0 * A 1 1 = B 0 1 * B 0 0 ∧
      B 0 1 * B 0 1 = B 0 1 * B 0 1 ∧
      B 1 0 * A 0 0 + B 1 1 * B 0 0 * A 1 0 = A 0 0 * B 1 0 ∧
      B 1 0 * A 0 1 + B 1 1 * B 0 0 * A 1 1 = A 0 0 * B 1 1 * B 0 0 + A 0 1 * B 1 0 ∧
      B 1 1 * B 0 1 = A 0 0 * B 1 1 * B 0 1 + A 0 1 * B 1 1 ∧
      B 1 0 * A 1 0 = A 1 0 * B 1 0 ∧
      B 1 0 * A 1 1 = A 1 0 * B 1 1 * B 0 0 + A 1 1 * B 1 0 ∧
      B 1 1 = A 1 0 * B 1 1 * B 0 1 + A 1 1 * B 1 1) :=
  rfl

end Semiring

namespace GeneralLinearGroup

section Semiring

variable {R : Type*} [Semiring R]

/-- Adjacent `blockTwo` braid relation in `GL (Fin n) R` characterized by
`Matrix.IsTwoLocalBraid2x2`. -/
theorem blockTwo_braid_iff_isTwoLocalBraid2x2 {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    (B : Matrix.GeneralLinearGroup (Fin 2) R) :
    blockTwo n i B * blockTwo n j B * blockTwo n i B =
      blockTwo n j B * blockTwo n i B * blockTwo n j B ↔
      Matrix.IsTwoLocalBraid2x2 (B : Matrix (Fin 2) (Fin 2) R) :=
  blockTwo_adjacent_three_eq_iff hij

/-- Adjacent `blockTwo` mixed detour relation in `GL (Fin n) R` characterized by
`Matrix.IsTwoLocalMixedBraid2x2`. -/
theorem blockTwo_mixed_braid_iff_isTwoLocalMixedBraid2x2 {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) (A B : Matrix.GeneralLinearGroup (Fin 2) R) :
    blockTwo n i B * blockTwo n j B * blockTwo n i A =
      blockTwo n j A * blockTwo n i B * blockTwo n j B ↔
      Matrix.IsTwoLocalMixedBraid2x2
        (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) (Fin 2) R) :=
  blockTwo_adjacent_three_eq_iff hij

end Semiring

section Ring

variable (R : Type*) [Ring R]

/-- The `2 × 2` transposition matrix in `GL (Fin 2) R` swapping the two standard basis vectors. -/
def swapTwo : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem coe_swapTwo_apply (i j : Fin 2) :
    (swapTwo R : Matrix (Fin 2) (Fin 2) R) i j = if i = j then 0 else 1 :=
  rfl

/-- `swapTwo R` is an involution in `GL (Fin 2) R`. -/
@[simp]
theorem swapTwo_mul_self : swapTwo R * swapTwo R = 1 :=
  Units.ext (swapTwo R).val_inv

/-- `swapTwo R` satisfies the `2 × 2` braid equations `Matrix.IsTwoLocalBraid2x2`. -/
theorem isTwoLocalBraid2x2_swapTwo :
    Matrix.IsTwoLocalBraid2x2 (swapTwo R : Matrix (Fin 2) (Fin 2) R) := by
  simp [Matrix.IsTwoLocalBraid2x2]

/-- `(swapTwo R, swapTwo R)` satisfies the `2 × 2` mixed detour equations
`Matrix.IsTwoLocalMixedBraid2x2`. -/
theorem isTwoLocalMixedBraid2x2_swapTwo_self :
    Matrix.IsTwoLocalMixedBraid2x2
      (swapTwo R : Matrix (Fin 2) (Fin 2) R) (swapTwo R : Matrix (Fin 2) (Fin 2) R) := by
  simp [Matrix.IsTwoLocalMixedBraid2x2]

/-- `(1, swapTwo R)` satisfies the `2 × 2` mixed detour equations
`Matrix.IsTwoLocalMixedBraid2x2`. -/
theorem isTwoLocalMixedBraid2x2_one_swapTwo :
    Matrix.IsTwoLocalMixedBraid2x2
      (1 : Matrix (Fin 2) (Fin 2) R) (swapTwo R : Matrix (Fin 2) (Fin 2) R) := by
  simp [Matrix.IsTwoLocalMixedBraid2x2]

end Ring

end GeneralLinearGroup

end Matrix

namespace KnotTheory

open Representation

/-! ### Homogeneous 2-local representations of `TwinGroup n` -/

namespace TwinGroup

section Semiring

variable {R : Type*} [Semiring R]

/-- Construct a homogeneous `2`-local representation of `TwinGroup n` from any involution
`A : GL (Fin 2) R` (`A * A = 1`), mapping each twin generator `gen i` to `blockTwo n i A`. -/
def blockTwoHom (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A * A = 1) :
    TwinGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
  lift (fun i ↦ Matrix.GeneralLinearGroup.blockTwo n i A)
    (fun i ↦ by rw [← map_mul, hA, map_one])
    (fun {_ _} h ↦ Matrix.GeneralLinearGroup.blockTwo_mul_comm h A A)

/-- `TwinGroup.blockTwoHom` evaluates on each twin generator `gen i` to `blockTwo n i A`. -/
@[simp]
theorem blockTwoHom_gen (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A * A = 1)
    (i : Fin (n - 1)) :
    blockTwoHom n A hA (gen i) = Matrix.GeneralLinearGroup.blockTwo n i A := by
  rw [blockTwoHom, lift_gen]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- `TwinGroup.blockTwoHom` is homogeneous `2`-local with respect to `TwinGroup.gen`. -/
theorem isHomogeneousTwoLocalRep_blockTwoHom (n : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A * A = 1) :
    IsHomogeneousTwoLocalRep (I := Unit) n (fun _ ↦ gen) (blockTwoHom n A hA) :=
  fun _ ↦ ⟨A, fun i ↦ blockTwoHom_gen n A hA i⟩

/-- Diagonal gauge conjugation of `TwinGroup.blockTwoHom n A` by `gaugeDiag n y` equals
`TwinGroup.blockTwoHom n ((gaugeDiag 2 y)⁻¹ * A * gaugeDiag 2 y)`. -/
theorem gaugeDiag_conj_blockTwoHom (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin 2) R)
    (hA : A * A = 1) (y : Rˣ) :
    (MulAut.conj (Matrix.GeneralLinearGroup.gaugeDiag n y)⁻¹).toMonoidHom.comp
        (blockTwoHom n A hA) =
      blockTwoHom n ((Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * A *
        Matrix.GeneralLinearGroup.gaugeDiag 2 y) (by
          calc ((Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * A *
                  Matrix.GeneralLinearGroup.gaugeDiag 2 y) *
                ((Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * A *
                  Matrix.GeneralLinearGroup.gaugeDiag 2 y)
              = (Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * (A * A) *
                  Matrix.GeneralLinearGroup.gaugeDiag 2 y := by group
            _ = 1 := by rw [hA]; group) := by
  refine hom_ext fun i ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    blockTwoHom_gen]
  exact Matrix.GeneralLinearGroup.gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag n i y A

/-- Classification of homogeneous `2`-local representations of `TwinGroup n` over a commutative
ring: `ζ : TwinGroup n →* GL (Fin n) R` is homogeneous `2`-local with respect to `TwinGroup.gen`
if and only if `ζ = TwinGroup.blockTwoHom n A hA` for some involution `A : GL (Fin 2) R`. -/
theorem isHomogeneousTwoLocalRep_iff_exists_blockTwoHom (n : ℕ)
    (ζ : TwinGroup n →* Matrix.GeneralLinearGroup (Fin n) R) :
    IsHomogeneousTwoLocalRep (I := Unit) n (fun _ ↦ gen) ζ ↔
      ∃ (A : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A * A = 1),
        ζ = blockTwoHom n A hA := by
  constructor
  · intro hζ
    rcases le_or_gt n 1 with hn | hn
    · refine ⟨1, mul_one 1, hom_ext fun i ↦ absurd i.isLt (by omega)⟩
    · obtain ⟨A, hA_gen⟩ := hζ ()
      let i₀ : Fin (n - 1) := ⟨0, by omega⟩
      have hA_sq : A * A = 1 := by
        apply Matrix.GeneralLinearGroup.blockTwo_injective i₀
        rw [map_mul, ← hA_gen i₀, ← map_mul, gen_mul_self, map_one, map_one]
      refine ⟨A, hA_sq, hom_ext fun i ↦ ?_⟩
      rw [hA_gen i, blockTwoHom_gen]
  · rintro ⟨A, hA, rfl⟩
    exact isHomogeneousTwoLocalRep_blockTwoHom n A hA

end CommRing

end TwinGroup

/-! ### Homogeneous 2-local representations of `VirtualTwinGroup n` -/

namespace VirtualTwinGroup

section Semiring

variable {R : Type*} [Semiring R]

/-- Construct a homogeneous `2`-local representation of `VirtualTwinGroup n` from pairs
`A, B : GL (Fin 2) R` satisfying `A * A = 1`, `B * B = 1`, and the adjacent `blockTwo` braid and
mixed detour identities. -/
def blockTwoHom (n : ℕ) (A B : Matrix.GeneralLinearGroup (Fin 2) R)
    (hA : A * A = 1) (hB : B * B = 1)
    (hBbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      Matrix.GeneralLinearGroup.blockTwo n i B * Matrix.GeneralLinearGroup.blockTwo n j B *
        Matrix.GeneralLinearGroup.blockTwo n i B =
      Matrix.GeneralLinearGroup.blockTwo n j B * Matrix.GeneralLinearGroup.blockTwo n i B *
        Matrix.GeneralLinearGroup.blockTwo n j B)
    (hmixed : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      Matrix.GeneralLinearGroup.blockTwo n i B * Matrix.GeneralLinearGroup.blockTwo n j B *
        Matrix.GeneralLinearGroup.blockTwo n i A =
      Matrix.GeneralLinearGroup.blockTwo n j A * Matrix.GeneralLinearGroup.blockTwo n i B *
        Matrix.GeneralLinearGroup.blockTwo n j B) :
    VirtualTwinGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
  lift (fun i ↦ Matrix.GeneralLinearGroup.blockTwo n i A)
    (fun i ↦ Matrix.GeneralLinearGroup.blockTwo n i B)
    (fun i ↦ by rw [← map_mul, hA, map_one])
    (fun {_ _} h ↦ Matrix.GeneralLinearGroup.blockTwo_mul_comm h A A)
    (fun i ↦ by rw [← map_mul, hB, map_one])
    (fun {_ _} h ↦ Matrix.GeneralLinearGroup.blockTwo_mul_comm h B B)
    hBbraid
    (fun {_ _} h ↦ Matrix.GeneralLinearGroup.blockTwo_mul_comm h B A)
    hmixed

/-- `VirtualTwinGroup.blockTwoHom` evaluates on `twinGen i` to `blockTwo n i A`. -/
@[simp]
theorem blockTwoHom_twinGen (n : ℕ) (A B : Matrix.GeneralLinearGroup (Fin 2) R)
    (hA) (hB) (hBbraid) (hmixed) (i : Fin (n - 1)) :
    blockTwoHom n A B hA hB hBbraid hmixed (twinGen i) =
      Matrix.GeneralLinearGroup.blockTwo n i A := by
  rw [blockTwoHom, lift_twinGen]

/-- `VirtualTwinGroup.blockTwoHom` evaluates on `virtualGen i` to `blockTwo n i B`. -/
@[simp]
theorem blockTwoHom_virtualGen (n : ℕ) (A B : Matrix.GeneralLinearGroup (Fin 2) R)
    (hA) (hB) (hBbraid) (hmixed) (i : Fin (n - 1)) :
    blockTwoHom n A B hA hB hBbraid hmixed (virtualGen i) =
      Matrix.GeneralLinearGroup.blockTwo n i B := by
  rw [blockTwoHom, lift_virtualGen]

/-- Construct a homogeneous `2`-local representation of `VirtualTwinGroup n` directly from
`2 × 2` matrices `A, B : GL (Fin 2) R` satisfying `A * A = 1`, `B * B = 1`,
`Matrix.IsTwoLocalBraid2x2 B`, and `Matrix.IsTwoLocalMixedBraid2x2 A B`. -/
def blockTwoHomOfTwoByTwo (n : ℕ) (A B : Matrix.GeneralLinearGroup (Fin 2) R)
    (hA : A * A = 1) (hB : B * B = 1)
    (hBbraid : Matrix.IsTwoLocalBraid2x2 (B : Matrix (Fin 2) (Fin 2) R))
    (hmixed : Matrix.IsTwoLocalMixedBraid2x2
      (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) (Fin 2) R)) :
    VirtualTwinGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
  blockTwoHom n A B hA hB
    (fun {_ _} hij ↦
      (Matrix.GeneralLinearGroup.blockTwo_braid_iff_isTwoLocalBraid2x2 hij B).mpr hBbraid)
    (fun {_ _} hij ↦
      (Matrix.GeneralLinearGroup.blockTwo_mixed_braid_iff_isTwoLocalMixedBraid2x2 hij A B).mpr
        hmixed)

/-- `VirtualTwinGroup.blockTwoHomOfTwoByTwo` evaluates on `twinGen i` to `blockTwo n i A`. -/
@[simp]
theorem blockTwoHomOfTwoByTwo_twinGen (n : ℕ) (A B : Matrix.GeneralLinearGroup (Fin 2) R)
    (hA) (hB) (hBbraid) (hmixed) (i : Fin (n - 1)) :
    blockTwoHomOfTwoByTwo n A B hA hB hBbraid hmixed (twinGen i) =
      Matrix.GeneralLinearGroup.blockTwo n i A := by
  rw [blockTwoHomOfTwoByTwo, blockTwoHom_twinGen]

/-- `VirtualTwinGroup.blockTwoHomOfTwoByTwo` evaluates on `virtualGen i` to `blockTwo n i B`. -/
@[simp]
theorem blockTwoHomOfTwoByTwo_virtualGen (n : ℕ) (A B : Matrix.GeneralLinearGroup (Fin 2) R)
    (hA) (hB) (hBbraid) (hmixed) (i : Fin (n - 1)) :
    blockTwoHomOfTwoByTwo n A B hA hB hBbraid hmixed (virtualGen i) =
      Matrix.GeneralLinearGroup.blockTwo n i B := by
  rw [blockTwoHomOfTwoByTwo, blockTwoHom_virtualGen]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- `VirtualTwinGroup.blockTwoHom` is homogeneous `2`-local with respect to `twinGen` (`true`)
and `virtualGen` (`false`). -/
theorem isHomogeneousTwoLocalRep_blockTwoHom (n : ℕ)
    (A B : Matrix.GeneralLinearGroup (Fin 2) R) (hA) (hB) (hBbraid) (hmixed) :
    IsHomogeneousTwoLocalRep (I := Bool) n (fun b ↦ cond b twinGen virtualGen)
      (blockTwoHom n A B hA hB hBbraid hmixed) := by
  rintro (_ | _)
  · exact ⟨B, fun i ↦ blockTwoHom_virtualGen n A B hA hB hBbraid hmixed i⟩
  · exact ⟨A, fun i ↦ blockTwoHom_twinGen n A B hA hB hBbraid hmixed i⟩

/-- `VirtualTwinGroup.blockTwoHomOfTwoByTwo` is homogeneous `2`-local with respect to `twinGen`
(`true`) and `virtualGen` (`false`). -/
theorem isHomogeneousTwoLocalRep_blockTwoHomOfTwoByTwo (n : ℕ)
    (A B : Matrix.GeneralLinearGroup (Fin 2) R) (hA) (hB) (hBbraid) (hmixed) :
    IsHomogeneousTwoLocalRep (I := Bool) n (fun b ↦ cond b twinGen virtualGen)
      (blockTwoHomOfTwoByTwo n A B hA hB hBbraid hmixed) :=
  isHomogeneousTwoLocalRep_blockTwoHom n A B hA hB _ _

/-- Diagonal gauge conjugation of `VirtualTwinGroup.blockTwoHom` by `gaugeDiag n y` produces a
homogeneous `2`-local representation with gauge-conjugated `2 × 2` blocks. -/
theorem gaugeDiag_conj_blockTwoHom (n : ℕ)
    (A B : Matrix.GeneralLinearGroup (Fin 2) R) (hA) (hB) (hBbraid) (hmixed) (y : Rˣ) :
    ∃ (hA' : ((Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * A *
          Matrix.GeneralLinearGroup.gaugeDiag 2 y) *
        ((Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * A *
          Matrix.GeneralLinearGroup.gaugeDiag 2 y) = 1)
      (hB' : ((Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * B *
          Matrix.GeneralLinearGroup.gaugeDiag 2 y) *
        ((Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * B *
          Matrix.GeneralLinearGroup.gaugeDiag 2 y) = 1)
      (hBbraid' : _) (hmixed' : _),
      (MulAut.conj (Matrix.GeneralLinearGroup.gaugeDiag n y)⁻¹).toMonoidHom.comp
          (blockTwoHom n A B hA hB hBbraid hmixed) =
        blockTwoHom n
          ((Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * A *
            Matrix.GeneralLinearGroup.gaugeDiag 2 y)
          ((Matrix.GeneralLinearGroup.gaugeDiag 2 y)⁻¹ * B *
            Matrix.GeneralLinearGroup.gaugeDiag 2 y)
          hA' hB' hBbraid' hmixed' := by
  let g := Matrix.GeneralLinearGroup.gaugeDiag n y
  let g₂ := Matrix.GeneralLinearGroup.gaugeDiag 2 y
  have hAconj : ∀ k : Fin (n - 1),
      Matrix.GeneralLinearGroup.blockTwo n k (g₂⁻¹ * A * g₂) =
        g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n k A * g := fun k ↦
    (Matrix.GeneralLinearGroup.gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag n k y A).symm
  have hBconj : ∀ k : Fin (n - 1),
      Matrix.GeneralLinearGroup.blockTwo n k (g₂⁻¹ * B * g₂) =
        g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n k B * g := fun k ↦
    (Matrix.GeneralLinearGroup.gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag n k y B).symm
  have hA' : (g₂⁻¹ * A * g₂) * (g₂⁻¹ * A * g₂) = 1 := by
    calc (g₂⁻¹ * A * g₂) * (g₂⁻¹ * A * g₂)
        = g₂⁻¹ * (A * A) * g₂ := by group
      _ = 1 := by rw [hA]; group
  have hB' : (g₂⁻¹ * B * g₂) * (g₂⁻¹ * B * g₂) = 1 := by
    calc (g₂⁻¹ * B * g₂) * (g₂⁻¹ * B * g₂)
        = g₂⁻¹ * (B * B) * g₂ := by group
      _ = 1 := by rw [hB]; group
  have hBbraid' : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      Matrix.GeneralLinearGroup.blockTwo n i (g₂⁻¹ * B * g₂) *
        Matrix.GeneralLinearGroup.blockTwo n j (g₂⁻¹ * B * g₂) *
        Matrix.GeneralLinearGroup.blockTwo n i (g₂⁻¹ * B * g₂) =
      Matrix.GeneralLinearGroup.blockTwo n j (g₂⁻¹ * B * g₂) *
        Matrix.GeneralLinearGroup.blockTwo n i (g₂⁻¹ * B * g₂) *
        Matrix.GeneralLinearGroup.blockTwo n j (g₂⁻¹ * B * g₂) := by
    intro i j hij
    rw [hBconj i, hBconj j]
    calc (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n i B * g) *
          (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n j B * g) *
          (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n i B * g)
        = g⁻¹ * (Matrix.GeneralLinearGroup.blockTwo n i B *
            Matrix.GeneralLinearGroup.blockTwo n j B *
            Matrix.GeneralLinearGroup.blockTwo n i B) * g := by group
      _ = g⁻¹ * (Matrix.GeneralLinearGroup.blockTwo n j B *
            Matrix.GeneralLinearGroup.blockTwo n i B *
            Matrix.GeneralLinearGroup.blockTwo n j B) * g := by rw [hBbraid hij]
      _ = (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n j B * g) *
            (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n i B * g) *
            (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n j B * g) := by group
  have hmixed' : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      Matrix.GeneralLinearGroup.blockTwo n i (g₂⁻¹ * B * g₂) *
        Matrix.GeneralLinearGroup.blockTwo n j (g₂⁻¹ * B * g₂) *
        Matrix.GeneralLinearGroup.blockTwo n i (g₂⁻¹ * A * g₂) =
      Matrix.GeneralLinearGroup.blockTwo n j (g₂⁻¹ * A * g₂) *
        Matrix.GeneralLinearGroup.blockTwo n i (g₂⁻¹ * B * g₂) *
        Matrix.GeneralLinearGroup.blockTwo n j (g₂⁻¹ * B * g₂) := by
    intro i j hij
    rw [hBconj i, hBconj j, hAconj i, hAconj j]
    calc (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n i B * g) *
          (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n j B * g) *
          (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n i A * g)
        = g⁻¹ * (Matrix.GeneralLinearGroup.blockTwo n i B *
            Matrix.GeneralLinearGroup.blockTwo n j B *
            Matrix.GeneralLinearGroup.blockTwo n i A) * g := by group
      _ = g⁻¹ * (Matrix.GeneralLinearGroup.blockTwo n j A *
            Matrix.GeneralLinearGroup.blockTwo n i B *
            Matrix.GeneralLinearGroup.blockTwo n j B) * g := by rw [hmixed hij]
      _ = (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n j A * g) *
            (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n i B * g) *
            (g⁻¹ * Matrix.GeneralLinearGroup.blockTwo n j B * g) := by group
  refine ⟨hA', hB', hBbraid', hmixed', hom_ext (fun i ↦ ?_) (fun i ↦ ?_)⟩
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      blockTwoHom_twinGen]
    exact Matrix.GeneralLinearGroup.gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag n i y A
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      blockTwoHom_virtualGen]
    exact Matrix.GeneralLinearGroup.gaugeDiag_inv_mul_blockTwo_mul_gaugeDiag n i y B

/-- Classification of homogeneous `2`-local representations of `VirtualTwinGroup n` for `3 ≤ n`:
a representation `ζ : VirtualTwinGroup n →* GL (Fin n) R` is homogeneous `2`-local with respect
to `twinGen` (`true`) and `virtualGen` (`false`) if and only if `ζ = blockTwoHomOfTwoByTwo n A B`
for some `2 × 2` matrices `A, B : GL (Fin 2) R` satisfying `A * A = 1`, `B * B = 1`,
`Matrix.IsTwoLocalBraid2x2 B`, and `Matrix.IsTwoLocalMixedBraid2x2 A B`. -/
theorem isHomogeneousTwoLocalRep_iff_exists_blockTwoHomOfTwoByTwo {n : ℕ} (hn : 3 ≤ n)
    (ζ : VirtualTwinGroup n →* Matrix.GeneralLinearGroup (Fin n) R) :
    IsHomogeneousTwoLocalRep (I := Bool) n (fun b ↦ cond b twinGen virtualGen) ζ ↔
      ∃ (A B : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A * A = 1) (hB : B * B = 1)
        (hBbraid : Matrix.IsTwoLocalBraid2x2 (B : Matrix (Fin 2) (Fin 2) R))
        (hmixed : Matrix.IsTwoLocalMixedBraid2x2
          (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) (Fin 2) R)),
        ζ = blockTwoHomOfTwoByTwo n A B hA hB hBbraid hmixed := by
  constructor
  · intro hζ
    obtain ⟨A, hA_gen⟩ := hζ true
    obtain ⟨B, hB_gen⟩ := hζ false
    dsimp only [cond] at hA_gen hB_gen
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    let i₁ : Fin (n - 1) := ⟨1, by omega⟩
    have hadj : (i₀ : ℕ) + 1 = i₁ := rfl
    have hA_sq : A * A = 1 := by
      apply Matrix.GeneralLinearGroup.blockTwo_injective i₀
      rw [map_mul, ← hA_gen i₀, ← map_mul, twinGen_mul_self, map_one, map_one]
    have hB_sq : B * B = 1 := by
      apply Matrix.GeneralLinearGroup.blockTwo_injective i₀
      rw [map_mul, ← hB_gen i₀, ← map_mul, virtualGen_mul_self, map_one, map_one]
    have hBbraid : Matrix.IsTwoLocalBraid2x2 (B : Matrix (Fin 2) (Fin 2) R) := by
      rw [← Matrix.GeneralLinearGroup.blockTwo_braid_iff_isTwoLocalBraid2x2 hadj B,
        ← hB_gen i₀, ← hB_gen i₁, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        virtualGen_braid hadj]
    have hmixed : Matrix.IsTwoLocalMixedBraid2x2
        (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) (Fin 2) R) := by
      rw [← Matrix.GeneralLinearGroup.blockTwo_mixed_braid_iff_isTwoLocalMixedBraid2x2 hadj A B,
        ← hA_gen i₀, ← hA_gen i₁, ← hB_gen i₀, ← hB_gen i₁,
        ← map_mul, ← map_mul, ← map_mul, ← map_mul, virtualGen_mixed_braid hadj]
    refine ⟨A, B, hA_sq, hB_sq, hBbraid, hmixed, hom_ext (fun i ↦ ?_) (fun i ↦ ?_)⟩
    · rw [hA_gen i, blockTwoHomOfTwoByTwo_twinGen]
    · rw [hB_gen i, blockTwoHomOfTwoByTwo_virtualGen]
  · rintro ⟨A, B, hA, hB, hBbraid, hmixed, rfl⟩
    exact isHomogeneousTwoLocalRep_blockTwoHomOfTwoByTwo n A B hA hB hBbraid hmixed

end CommRing

section Ring

variable (R : Type*) [Ring R]

/-- The canonical homogeneous `2`-local permutation-matrix representation of `VirtualTwinGroup n`,
mapping both `twinGen i` and `virtualGen i` to `blockTwo n i (swapTwo R)`. -/
def permBlockTwoHom (n : ℕ) : VirtualTwinGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
  blockTwoHomOfTwoByTwo n (Matrix.GeneralLinearGroup.swapTwo R)
    (Matrix.GeneralLinearGroup.swapTwo R)
    (Matrix.GeneralLinearGroup.swapTwo_mul_self R)
    (Matrix.GeneralLinearGroup.swapTwo_mul_self R)
    (Matrix.GeneralLinearGroup.isTwoLocalBraid2x2_swapTwo R)
    (Matrix.GeneralLinearGroup.isTwoLocalMixedBraid2x2_swapTwo_self R)

@[simp]
theorem permBlockTwoHom_twinGen (n : ℕ) (i : Fin (n - 1)) :
    permBlockTwoHom R n (twinGen i) =
      Matrix.GeneralLinearGroup.blockTwo n i (Matrix.GeneralLinearGroup.swapTwo R) :=
  blockTwoHomOfTwoByTwo_twinGen n _ _ _ _ _ _ i

@[simp]
theorem permBlockTwoHom_virtualGen (n : ℕ) (i : Fin (n - 1)) :
    permBlockTwoHom R n (virtualGen i) =
      Matrix.GeneralLinearGroup.blockTwo n i (Matrix.GeneralLinearGroup.swapTwo R) :=
  blockTwoHomOfTwoByTwo_virtualGen n _ _ _ _ _ _ i

end Ring

/-- Semidirect product decomposition `VirtualTwinGroup n ≃* pureSubgroup n ⋊ Equiv.Perm (Fin n)`
induced by `VirtualTwinGroup.permSection n`. -/
noncomputable def mulEquivPureSemidirect (n : ℕ) :
    VirtualTwinGroup n ≃*
      pureSubgroup n ⋊[MonoidHom.sectionConjHom (permHom n) (permSection n)]
        Equiv.Perm (Fin n) :=
  MonoidHom.mulEquivSemidirectOfSection
    (permHom n) (permSection n) (permHom_comp_permSection n)

/-- Semidirect product decomposition
`VirtualTwinGroup n ≃* (forgetTwinHom n).ker ⋊ Equiv.Perm (Fin n)` induced by
`VirtualTwinGroup.permSection n`. -/
noncomputable def mulEquivSemiPureSemidirect (n : ℕ) :
    VirtualTwinGroup n ≃*
      (forgetTwinHom n).ker ⋊[MonoidHom.sectionConjHom (forgetTwinHom n) (permSection n)]
        Equiv.Perm (Fin n) :=
  MonoidHom.mulEquivSemidirectOfSection
    (forgetTwinHom n) (permSection n) (forgetTwinHom_comp_permSection n)

end VirtualTwinGroup

end KnotTheory
