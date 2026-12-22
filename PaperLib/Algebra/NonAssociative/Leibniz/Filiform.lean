module

public import PaperLib.Algebra.NonAssociative.Leibniz.Biderivation
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DirectSum.Internal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Solvability Index, Natural Gradings, and $p$-Filiform Right Leibniz Algebras

Solvability index of right Leibniz algebras, associated graded right Leibniz algebras and natural
gradings, Jordan block dimension sequences of nilpotent right multiplication operators,
characteristic sequences, and $p$-filiform right Leibniz algebras.

## Main declarations

- `RightLeibnizAlgebra.solvabilityIndex`, `RightLeibnizAlgebra.IsAbelian.isSolvable`,
  `RightLeibnizAlgebra.solvabilityIndex_eq_zero_iff`,
  `RightLeibnizAlgebra.solvabilityIndex_eq_succ_iff`,
  `RightLeibnizAlgebra.derivedSeries_solvabilityIndex_eq_bot`.
- `RightLeibnizAlgebra.lowerCentralQuotient`, `RightLeibnizAlgebra.AssociatedGraded`,
  `RightLeibnizAlgebra.gradedBracketComponent`, `RightLeibnizAlgebra.gradedBracketBil`,
  `RightLeibnizAlgebra.gradedBracketBil_lof`,
  `RightLeibnizAlgebra.AssociatedGraded.instRightLeibnizRing`,
  `RightLeibnizAlgebra.AssociatedGraded.instRightLeibnizAlgebra`,
  `RightLeibnizAlgebra.AssociatedGraded.bracket_lof`,
  `RightLeibnizAlgebra.IsNaturallyGraded`,
  `RightLeibnizAlgebra.isNaturallyGraded_of_internal_grading`.
- `RightLeibnizAlgebra.rightMulJordanSeq`, `RightLeibnizAlgebra.characteristicSequence`,
  `RightLeibnizAlgebra.IsPFiliform`,
  `RightLeibnizAlgebra.rightMulJordanSeq_eq_cons_replicate_one`,
  `RightLeibnizAlgebra.isPFiliform_of_rightMul_pow_eq_zero`.

## References

* Bakhtiyor Yusupov, *Local automorphisms of $p$-filiform Leibniz algebras*, arXiv:2306.11111
  (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace RightLeibnizAlgebra

/-! ### Solvability index -/

section Solvable

variable (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- The solvability index of `A`, defined as the least `n` with `derivedSeries R A n = ⊥`
(defaulting to `0` when `A` is not solvable). -/
noncomputable def solvabilityIndex : ℕ := sInf {n : ℕ | derivedSeries R A n = ⊥}

variable {R A}

/-- Every abelian right Leibniz algebra is solvable. -/
theorem IsAbelian.isSolvable (h : IsAbelian R A) : IsSolvable R A :=
  h.isNilpotent.isSolvable

/-- For a solvable right Leibniz algebra, `solvabilityIndex R A = 0` iff `Subsingleton A`. -/
theorem solvabilityIndex_eq_zero_iff (h : IsSolvable R A) :
    solvabilityIndex R A = 0 ↔ Subsingleton A := by
  let s : Set ℕ := {n : ℕ | derivedSeries R A n = ⊥}
  have hs : s.Nonempty := h
  have htop : (⊤ : Submodule R A) = ⊥ ↔ Subsingleton A := by
    rw [eq_bot_iff]
    refine ⟨fun hle ↦ ⟨fun x y ↦ ?_⟩,
      fun _ x _ ↦ (Submodule.mem_bot R).mpr (Subsingleton.elim x 0)⟩
    exact ((Submodule.mem_bot R).mp (hle Submodule.mem_top)).trans
      ((Submodule.mem_bot R).mp (hle Submodule.mem_top)).symm
  rw [solvabilityIndex, Nat.sInf_eq_zero]
  change (derivedSeries R A 0 = ⊥ ∨ s = ∅) ↔ Subsingleton A
  rw [or_iff_left hs.ne_empty, derivedSeries_zero, htop]

/-- `solvabilityIndex R A = k + 1` iff `derivedSeries R A (k + 1) = ⊥` and
`derivedSeries R A k ≠ ⊥`. -/
theorem solvabilityIndex_eq_succ_iff (k : ℕ) :
    solvabilityIndex R A = k + 1 ↔
      derivedSeries R A (k + 1) = ⊥ ∧ derivedSeries R A k ≠ ⊥ :=
  Nat.sInf_upward_closed_eq_succ_iff
    (fun _ _ h₁₂ h₁ ↦ eq_bot_iff.mpr (h₁ ▸ derivedSeries_antitone h₁₂)) k

/-- For any solvable right Leibniz algebra, `derivedSeries R A (solvabilityIndex R A) = ⊥`. -/
theorem derivedSeries_solvabilityIndex_eq_bot (h : IsSolvable R A) :
    derivedSeries R A (solvabilityIndex R A) = ⊥ := by
  obtain ⟨n, hn⟩ := h
  exact Nat.sInf_mem (s := {m : ℕ | derivedSeries R A m = ⊥}) ⟨n, hn⟩

end Solvable

/-! ### Associated graded algebra and natural gradings -/

section NaturallyGraded

variable (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- The `i`-th lower central quotient `γ_i(A) / γ_{i+1}(A)` (corresponding to `A^{i+1}/A^{i+2}`). -/
abbrev lowerCentralQuotient (i : ℕ) : Type v :=
  lowerCentralSeries R A i ⧸
    (lowerCentralSeries R A (i + 1)).comap (lowerCentralSeries R A i).subtype

/-- The associated graded `R`-module `gr(A) = ⨁ i, γ_i(A) / γ_{i+1}(A)`. -/
abbrev AssociatedGraded : Type v := DirectSum ℕ (lowerCentralQuotient R A)

/-- The homogeneous `(i, j)` component of the graded bracket on `AssociatedGraded R A`. -/
noncomputable def gradedBracketComponent (i j : ℕ) :
    lowerCentralQuotient R A i →ₗ[R] lowerCentralQuotient R A j →ₗ[R]
      lowerCentralQuotient R A (i + j + 1) :=
  Submodule.liftQ _
    (LinearMap.flip
      (Submodule.liftQ _
        { toFun := fun y ↦
            { toFun := fun x ↦
                Submodule.Quotient.mk
                  ⟨⁅x.val, y.val⁆, bracketSubmodule_lowerCentralSeries_le i j
                    (lie_mem_bracketSubmodule x.property y.property)⟩
              map_add' := fun x₁ x₂ ↦ by
                apply (Submodule.Quotient.eq _).mpr
                rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
                change ⁅x₁.val + x₂.val, y.val⁆ - (⁅x₁.val, y.val⁆ + ⁅x₂.val, y.val⁆) ∈ _
                rw [RightLeibnizRing.add_lie, sub_self]
                exact Submodule.zero_mem _
              map_smul' := fun r x ↦ by
                apply (Submodule.Quotient.eq _).mpr
                rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
                change ⁅r • x.val, y.val⁆ - r • ⁅x.val, y.val⁆ ∈ _
                rw [RightLeibnizAlgebra.smul_lie, sub_self]
                exact Submodule.zero_mem _ }
          map_add' := fun y₁ y₂ ↦ by
            ext x
            apply (Submodule.Quotient.eq _).mpr
            rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
            change ⁅x.val, y₁.val + y₂.val⁆ - (⁅x.val, y₁.val⁆ + ⁅x.val, y₂.val⁆) ∈ _
            rw [RightLeibnizRing.lie_add, sub_self]
            exact Submodule.zero_mem _
          map_smul' := fun r y ↦ by
            ext x
            apply (Submodule.Quotient.eq _).mpr
            rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
            change ⁅x.val, r • y.val⁆ - r • ⁅x.val, y.val⁆ ∈ _
            rw [RightLeibnizAlgebra.lie_smul, sub_self]
            exact Submodule.zero_mem _ }
        (by
          intro y hy
          ext x
          change (Submodule.Quotient.mk
              (⟨⁅x.val, y.val⁆, bracketSubmodule_lowerCentralSeries_le i j
                (lie_mem_bracketSubmodule x.property y.property)⟩ :
                lowerCentralSeries R A (i + j + 1)) :
              lowerCentralQuotient R A (i + j + 1)) = 0
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
          have hmem : ⁅x.val, y.val⁆ ∈ lowerCentralSeries R A (i + (j + 1) + 1) :=
            bracketSubmodule_lowerCentralSeries_le i (j +
              1) (lie_mem_bracketSubmodule x.property hy)
          exact lowerCentralSeries_antitone (by omega) hmem)))
    (by
      intro x hx
      ext y
      change (Submodule.Quotient.mk
          (⟨⁅x.val, y.val⁆, bracketSubmodule_lowerCentralSeries_le i j
            (lie_mem_bracketSubmodule x.property y.property)⟩ :
            lowerCentralSeries R A (i + j + 1)) :
          lowerCentralQuotient R A (i + j + 1)) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      have hmem : ⁅x.val, y.val⁆ ∈ lowerCentralSeries R A ((i + 1) + j + 1) :=
        bracketSubmodule_lowerCentralSeries_le (i + 1) j (lie_mem_bracketSubmodule hx y.property)
      exact lowerCentralSeries_antitone (by omega) hmem)

private theorem gradedBracketComponent_mk (i j : ℕ)
    (x : lowerCentralSeries R A i) (y : lowerCentralSeries R A j) :
    gradedBracketComponent R A i j (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        ⟨⁅x.val, y.val⁆, bracketSubmodule_lowerCentralSeries_le i j
          (lie_mem_bracketSubmodule x.property y.property)⟩ := rfl

/-- The bilinear bracket on `AssociatedGraded R A` induced by the right Leibniz bracket on `A`. -/
noncomputable def gradedBracketBil :
    AssociatedGraded R A →ₗ[R] AssociatedGraded R A →ₗ[R] AssociatedGraded R A :=
  DirectSum.toModule R ℕ (AssociatedGraded R A →ₗ[R] AssociatedGraded R A) fun i ↦
    { toFun := fun a ↦
        DirectSum.toModule R ℕ (AssociatedGraded R A) fun j ↦
          (DirectSum.lof R ℕ (lowerCentralQuotient R A) (i + j + 1)).comp
            (gradedBracketComponent R A i j a)
      map_add' := fun a₁ a₂ ↦ DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.add_apply, map_add]
      map_smul' := fun r a ↦ DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, RingHom.id_apply,
          LinearMap.smul_apply, map_smul] }

@[simp] theorem gradedBracketBil_lof (i j : ℕ)
    (a : lowerCentralQuotient R A i) (b : lowerCentralQuotient R A j) :
    gradedBracketBil R A (DirectSum.lof R ℕ _ i a) (DirectSum.lof R ℕ _ j b) =
      DirectSum.lof R ℕ _ (i + j + 1) (gradedBracketComponent R A i j a b) := by
  dsimp [gradedBracketBil]
  rw [DirectSum.toModule_lof]
  change DirectSum.toModule R ℕ (AssociatedGraded R A)
      (fun j ↦ (DirectSum.lof R ℕ (lowerCentralQuotient R A) (i + j + 1)).comp
        (gradedBracketComponent R A i j a))
      (DirectSum.lof R ℕ _ j b) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

private theorem gradedBracketBil_of (i j : ℕ)
    (a : lowerCentralQuotient R A i) (b : lowerCentralQuotient R A j) :
    gradedBracketBil R A (DirectSum.of (lowerCentralQuotient R A) i a)
        (DirectSum.of (lowerCentralQuotient R A) j b) =
      DirectSum.lof R ℕ _ (i + j + 1) (gradedBracketComponent R A i j a b) :=
  gradedBracketBil_lof R A i j a b

private theorem gradedBracketBil_leibniz (u v w : AssociatedGraded R A) :
    gradedBracketBil R A u (gradedBracketBil R A v w) =
      gradedBracketBil R A (gradedBracketBil R A u v) w -
        gradedBracketBil R A (gradedBracketBil R A u w) v := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j b =>
      induction w using DirectSum.induction_on with
      | zero => simp
      | of k c =>
        rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ c with ⟨z, rfl⟩
        rw [gradedBracketBil_of, gradedBracketBil_of, gradedBracketBil_of]
        rw [← DirectSum.lof_eq_of R ℕ (lowerCentralQuotient R A) i,
          ← DirectSum.lof_eq_of R ℕ (lowerCentralQuotient R A) k,
          ← DirectSum.lof_eq_of R ℕ (lowerCentralQuotient R A) j]
        rw [gradedBracketBil_lof, gradedBracketBil_lof, gradedBracketBil_lof]
        simp only [gradedBracketComponent_mk]
        have hidx1 : i + (j + k + 1) + 1 = i + j + k + 2 := by omega
        have hidx2 : i + j + 1 + k + 1 = i + j + k + 2 := by omega
        have hidx3 : i + k + 1 + j + 1 = i + j + k + 2 := by omega
        have h1 : ∀ (m n : ℕ) (hm : m = n) (q : lowerCentralQuotient R A m),
            DirectSum.lof R ℕ (lowerCentralQuotient R A) m q =
              DirectSum.lof R ℕ (lowerCentralQuotient R A) n (hm ▸ q) := by
          intro m n hm q; subst hm; rfl
        rw [h1 _ (i + j + k + 2) hidx1, h1 _ (i + j + k + 2) hidx2,
          h1 _ (i + j + k + 2) hidx3, ← map_sub]
        congr 1
        have hcast : ∀ (m n : ℕ) (hm : m = n) (u : lowerCentralSeries R A m),
            (hm ▸ (Submodule.Quotient.mk u : lowerCentralQuotient R A m) :
              lowerCentralQuotient R A n) =
              Submodule.Quotient.mk ⟨u.val, hm ▸ u.property⟩ := by
          intro m n hm u; subst hm; rfl
        rw [hcast _ _ hidx1, hcast _ _ hidx2, hcast _ _ hidx3]
        apply (Submodule.Quotient.eq _).mpr
        simp only [Submodule.mem_comap, Submodule.coe_subtype]
        have hval : (⟨⁅x.val, ⁅y.val, z.val⁆⁆, hidx1 ▸ bracketSubmodule_lowerCentralSeries_le i
            (j + k + 1) (lie_mem_bracketSubmodule x.property
              (bracketSubmodule_lowerCentralSeries_le j k
              (lie_mem_bracketSubmodule y.property z.property)))⟩ :
            lowerCentralSeries R A (i + j + k + 2)).val -
          (⟨⁅⁅x.val, y.val⁆, z.val⁆, hidx2 ▸ bracketSubmodule_lowerCentralSeries_le (i + j + 1) k
            (lie_mem_bracketSubmodule (bracketSubmodule_lowerCentralSeries_le i j
              (lie_mem_bracketSubmodule x.property y.property)) z.property)⟩ -
            ⟨⁅⁅x.val, z.val⁆, y.val⁆, hidx3 ▸ bracketSubmodule_lowerCentralSeries_le (i + k + 1) j
              (lie_mem_bracketSubmodule (bracketSubmodule_lowerCentralSeries_le i k
                (lie_mem_bracketSubmodule x.property z.property)) y.property)⟩ :
            lowerCentralSeries R A (i + j + k + 2)).val = 0 := by
          change ⁅x.val, ⁅y.val, z.val⁆⁆ - (⁅⁅x.val, y.val⁆, z.val⁆ - ⁅⁅x.val, z.val⁆, y.val⁆) = 0
          rw [RightLeibnizRing.lie_leibniz, sub_self]
        change ((⟨⁅x.val, ⁅y.val, z.val⁆⁆, _⟩ : lowerCentralSeries R A (i + j + k + 2)) -
          (⟨⁅⁅x.val, y.val⁆, z.val⁆, _⟩ - ⟨⁅⁅x.val, z.val⁆, y.val⁆, _⟩)).val ∈ _
        rw [Submodule.coe_sub, hval]
        exact Submodule.zero_mem _
      | add w₁ w₂ ih₁ ih₂ =>
        simp only [map_add, LinearMap.add_apply]
        rw [ih₁, ih₂]
        abel
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [map_add, LinearMap.add_apply]
      rw [ih₁, ih₂]
      abel
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply]
    rw [ih₁, ih₂]
    abel

/-- The canonical right Leibniz ring structure on `AssociatedGraded R A`. -/
noncomputable instance AssociatedGraded.instRightLeibnizRing :
    RightLeibnizRing (AssociatedGraded R A) where
  bracket u v := gradedBracketBil R A u v
  add_lie u v w := by change gradedBracketBil R A (u + v) w = _; simp
  lie_add u v w := by change gradedBracketBil R A u (v + w) = _; simp
  lie_leibniz u v w := by exact gradedBracketBil_leibniz R A u v w

/-- The canonical right Leibniz `R`-algebra structure on `AssociatedGraded R A`. -/
noncomputable instance AssociatedGraded.instRightLeibnizAlgebra :
    RightLeibnizAlgebra R (AssociatedGraded R A) where
  smul_lie r u v := by
    change gradedBracketBil R A (r • u) v = r • gradedBracketBil R A u v
    simp
  lie_smul r u v := by
    change gradedBracketBil R A u (r • v) = r • gradedBracketBil R A u v
    simp

/-- The bracket of two homogeneous elements in `AssociatedGraded R A`. -/
@[simp] theorem AssociatedGraded.bracket_lof (i j : ℕ)
    (a : lowerCentralQuotient R A i) (b : lowerCentralQuotient R A j) :
    ⁅DirectSum.lof R ℕ (lowerCentralQuotient R A) i a,
      DirectSum.lof R ℕ (lowerCentralQuotient R A) j b⁆ =
      DirectSum.lof R ℕ (lowerCentralQuotient R A) (i + j + 1)
        (gradedBracketComponent R A i j a b) :=
  gradedBracketBil_lof R A i j a b

/-- A right Leibniz `R`-algebra `A` is naturally graded if it is isomorphic as a right Leibniz
`R`-algebra to its associated graded algebra `gr(A) = ⨁ i, γ_i(A) / γ_{i+1}(A)`. -/
def IsNaturallyGraded : Prop :=
  Nonempty (RightLeibnizEquiv R A (AssociatedGraded R A))

variable {R A}

/-- An internal direct sum decomposition `A = ⨁ i, V i` with `[V i, V j] ≤ V (i + j + 1)` and
`lowerCentralSeries R A k = ⨆ i : ℕ, ⨆ (_ : k ≤ i), V i` witnesses that `A` is naturally
graded. -/
theorem isNaturallyGraded_of_internal_grading (V : ℕ → Submodule R A)
    (hint : DirectSum.IsInternal V)
    (hbr : ∀ i j : ℕ, bracketSubmodule R A (V i) (V j) ≤ V (i + j + 1))
    (hlcs : ∀ k : ℕ, lowerCentralSeries R A k = ⨆ (i : ℕ) (_ : k ≤ i), V i) :
    IsNaturallyGraded R A := by
  have hlcs_le : ∀ k : ℕ, V k ≤ lowerCentralSeries R A k := fun k ↦ by
    rw [hlcs k]
    exact le_iSup₂_of_le k (le_refl k) le_rfl
  let inclV (i : ℕ) : V i →ₗ[R] lowerCentralSeries R A i :=
    Submodule.inclusion (hlcs_le i)
  let proj (i : ℕ) : V i →ₗ[R] lowerCentralQuotient R A i :=
    ((lowerCentralSeries R A (i + 1)).comap (lowerCentralSeries R A i).subtype).mkQ.comp (inclV i)
  have hproj_bij : ∀ i : ℕ, Function.Bijective (proj i) := by
    intro i
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro ⟨x, hx⟩ hmem
      simp only [LinearMap.mem_ker, proj, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, inclV,
        Submodule.inclusion_apply] at hmem
      have hnotMem : i ∉ ({j : ℕ | i + 1 ≤ j} : Set ℕ) := by simp
      have hdisj : Disjoint (V i) (⨆ j ∈ ({j : ℕ | i + 1 ≤ j} : Set ℕ), V j) :=
        hint.submodule_iSupIndep.disjoint_biSup hnotMem
      have hx2 : x ∈ ⨆ j ∈ ({j : ℕ | i + 1 ≤ j} : Set ℕ), V j := by
        rw [hlcs (i + 1)] at hmem
        exact hmem
      exact Subtype.ext ((Submodule.mem_bot R).mp (hdisj.le_bot ⟨hx, hx2⟩))
    · rintro ⟨⟨x, hx⟩⟩
      have hsplit_eq : lowerCentralSeries R A i = V i ⊔ lowerCentralSeries R A (i + 1) := by
        rw [hlcs i, hlcs (i + 1)]
        refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
          (sup_le (le_iSup₂_of_le i (le_refl i) le_rfl)
            (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Nat.le_of_succ_le hj) le_rfl))
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂_of_le j hlt le_rfl)
      rw [hsplit_eq, Submodule.mem_sup] at hx
      obtain ⟨v, hv, w, hw, hvw⟩ := hx
      refine ⟨⟨v, hv⟩, ?_⟩
      apply (Submodule.Quotient.eq _).mpr
      simp only [inclV, Submodule.inclusion_apply, Submodule.mem_comap, Submodule.coe_subtype]
      have hsub : v - (v + w) = -w := by abel
      rw [Submodule.coe_sub]
      change v - x ∈ lowerCentralSeries R A (i + 1)
      rw [← hvw, hsub]
      exact Submodule.neg_mem _ hw
  let compEquiv (i : ℕ) : V i ≃ₗ[R] lowerCentralQuotient R A i :=
    LinearEquiv.ofBijective (proj i) (hproj_bij i)
  let dsEquiv : (DirectSum ℕ fun i ↦ V i) ≃ₗ[R] AssociatedGraded R A :=
    DFinsupp.mapRange.linearEquiv compEquiv
  let coeEquiv : (DirectSum ℕ fun i ↦ V i) ≃ₗ[R] A :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hint
  let linEquiv : A ≃ₗ[R] AssociatedGraded R A :=
    coeEquiv.symm.trans dsEquiv
  have hof : ∀ (i : ℕ) (v : V i),
      linEquiv v.val = DirectSum.lof R ℕ (lowerCentralQuotient R A) i (proj i v) := by
    intro i v
    have h1 : coeEquiv (DirectSum.lof R ℕ (fun j ↦ V j) i v) = v.val := by
      change DirectSum.coeLinearMap V (DirectSum.lof R ℕ (fun j ↦ V j) i v) = v.val
      exact DirectSum.coeLinearMap_lof V i v
    have h2 : coeEquiv.symm v.val = DirectSum.lof R ℕ (fun j ↦ V j) i v :=
      coeEquiv.symm_apply_eq.mpr h1.symm
    change dsEquiv (coeEquiv.symm v.val) = _
    rw [h2]
    change DirectSum.lmap (fun k ↦ (compEquiv k : V k →ₗ[R] lowerCentralQuotient R A k))
      (DirectSum.lof R ℕ (fun j ↦ V j) i v) = _
    rw [DirectSum.lmap_lof]
    rfl
  refine ⟨⟨linEquiv, fun x y ↦ ?_⟩⟩
  have hpres : ∀ u w : DirectSum ℕ (fun i ↦ V i),
      linEquiv ⁅coeEquiv u, coeEquiv w⁆ = ⁅linEquiv (coeEquiv u), linEquiv (coeEquiv w)⁆ := by
    intro u w
    induction u using DirectSum.induction_on with
    | zero => simp [RightLeibnizRing.zero_lie]
    | of i v =>
      induction w using DirectSum.induction_on with
      | zero => simp [RightLeibnizRing.lie_zero]
      | of j z =>
        have hv_eq : coeEquiv (DirectSum.of (fun k ↦ V k) i v) = v.val :=
          DirectSum.coeLinearMap_of V i v
        have hz_eq : coeEquiv (DirectSum.of (fun k ↦ V k) j z) = z.val :=
          DirectSum.coeLinearMap_of V j z
        rw [hv_eq, hz_eq, hof i v, hof j z]
        have hbr_mem : ⁅v.val, z.val⁆ ∈ V (i + j + 1) :=
          hbr i j (lie_mem_bracketSubmodule v.property z.property)
        have hlhs : linEquiv ⁅v.val, z.val⁆ =
            DirectSum.lof R ℕ (lowerCentralQuotient R A) (i + j + 1)
              (proj (i + j + 1) ⟨⁅v.val, z.val⁆, hbr_mem⟩) :=
          hof (i + j + 1) ⟨⁅v.val, z.val⁆, hbr_mem⟩
        rw [hlhs, AssociatedGraded.bracket_lof]
        rfl
      | add w₁ w₂ ih₁ ih₂ =>
        simp only [map_add, RightLeibnizRing.lie_add]
        rw [ih₁, ih₂]
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [map_add, RightLeibnizRing.add_lie]
      rw [ih₁, ih₂]
  have hx_ds : x = coeEquiv (coeEquiv.symm x) := by simp
  have hy_ds : y = coeEquiv (coeEquiv.symm y) := by simp
  change linEquiv ⁅x, y⁆ = ⁅linEquiv x, linEquiv y⁆
  rw [hx_ds, hy_ds]
  exact hpres (coeEquiv.symm x) (coeEquiv.symm y)

end NaturallyGraded

/-! ### Characteristic sequence and $p$-filiform right Leibniz algebras -/

section PFiliform

variable (K : Type u) (A : Type v) [Field K] [RightLeibnizRing A] [RightLeibnizAlgebra K A]

private noncomputable def nullityIncrement (T : Module.End K A) (j : ℕ) : ℕ :=
  Module.finrank K (LinearMap.ker (T ^ (j + 1))) - Module.finrank K (LinearMap.ker (T ^ j))

private theorem ker_pow_le_succ (T : Module.End K A) (j : ℕ) :
    LinearMap.ker (T ^ j) ≤ LinearMap.ker (T ^ (j + 1)) := by
  intro x hx
  rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]

private theorem nullityIncrement_antitone [FiniteDimensional K A] (T : Module.End K A) :
    Antitone (nullityIncrement K A T) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  let f : LinearMap.ker (T ^ (j + 2)) →ₗ[K] LinearMap.ker (T ^ (j + 1)) :=
    { toFun := fun x ↦ ⟨T x.val, by
        rw [LinearMap.mem_ker]
        have hx := LinearMap.mem_ker.mp x.property
        have hpow : T ^ (j + 2) = (T ^ (j + 1)).comp T := by rw [pow_succ]; rfl
        exact LinearMap.congr_fun hpow x.val ▸ hx⟩
      map_add' := fun x y ↦ Subtype.ext (map_add T x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul T r x.val) }
  let p : LinearMap.ker (T ^ (j + 2)) →ₗ[K]
      (LinearMap.ker (T ^ (j + 1)) ⧸
        (LinearMap.ker (T ^ j)).comap (LinearMap.ker (T ^ (j + 1))).subtype) :=
    ((LinearMap.ker (T ^ j)).comap (LinearMap.ker (T ^ (j + 1))).subtype).mkQ.comp f
  have hp_ker : LinearMap.ker p =
      (LinearMap.ker (T ^ (j + 1))).comap (LinearMap.ker (T ^ (j + 2))).subtype := by
    ext ⟨x, hx⟩
    simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, f,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hpow : (T ^ (j + 1)) x = (T ^ j) (T x) := by
      rw [pow_succ, mul_apply_eq_comp]
    rw [hpow]
  have hp_null := LinearMap.finrank_range_add_finrank_ker p
  have hker_p_dim : Module.finrank K (LinearMap.ker p) =
      Module.finrank K (LinearMap.ker (T ^ (j + 1))) := by
    rw [hp_ker]
    let e : (LinearMap.ker (T ^ (j + 1))).comap (LinearMap.ker (T ^ (j + 2))).subtype ≃ₗ[K]
        LinearMap.ker (T ^ (j + 1)) :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.val, ker_pow_le_succ K A T (j + 1) y.property⟩, y.property⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact e.finrank_eq
  have hr_p_le : Module.finrank K (LinearMap.range p) ≤
      Module.finrank K (LinearMap.ker (T ^ (j + 1)) ⧸
        (LinearMap.ker (T ^ j)).comap (LinearMap.ker (T ^ (j + 1))).subtype) :=
    Submodule.finrank_le (LinearMap.range p)
  have hquot_add := Submodule.finrank_quotient_add_finrank
    ((LinearMap.ker (T ^ j)).comap (LinearMap.ker (T ^ (j + 1))).subtype)
  have hcomap_dim : Module.finrank K
      ((LinearMap.ker (T ^ j)).comap (LinearMap.ker (T ^ (j + 1))).subtype) =
      Module.finrank K (LinearMap.ker (T ^ j)) := by
    let e : (LinearMap.ker (T ^ j)).comap (LinearMap.ker (T ^ (j + 1))).subtype ≃ₗ[K]
        LinearMap.ker (T ^ j) :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.val, ker_pow_le_succ K A T j y.property⟩, y.property⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact e.finrank_eq
  have hle1 : Module.finrank K (LinearMap.ker (T ^ j)) ≤
      Module.finrank K (LinearMap.ker (T ^ (j + 1))) :=
    Submodule.finrank_mono (ker_pow_le_succ K A T j)
  have hle2 : Module.finrank K (LinearMap.ker (T ^ (j + 1))) ≤
      Module.finrank K (LinearMap.ker (T ^ (j + 2))) :=
    Submodule.finrank_mono (ker_pow_le_succ K A T (j + 1))
  change Module.finrank K (LinearMap.ker (T ^ (j + 2))) -
      Module.finrank K (LinearMap.ker (T ^ (j + 1))) ≤
    Module.finrank K (LinearMap.ker (T ^ (j + 1))) -
      Module.finrank K (LinearMap.ker (T ^ j))
  omega

/-- The descending sequence `C(x)` of Jordan block dimensions of the right multiplication
operator `R_x` when `R_x` is nilpotent, computed as the conjugate partition of nullity
increments `finrank(ker R_x^{j+1}) - finrank(ker R_x^j)`. -/
noncomputable def rightMulJordanSeq (x : A) : List ℕ :=
  let T := rightMul K A x
  let n := Module.finrank K A
  (List.range (nullityIncrement K A T 0)).map fun r ↦
    ((List.range n).filter fun j ↦ r + 1 ≤ nullityIncrement K A T j).length

private def listLexLe (l₁ l₂ : List ℕ) : Prop :=
  l₁ = l₂ ∨ List.Lex (· < ·) l₁ l₂

/-- The characteristic sequence `C(A)` of a finite-dimensional right Leibniz `K`-algebra `A`,
defined as the lexicographic maximum of `rightMulJordanSeq K A x` over `x ∉ γ_1(A)`
(defaulting to `[]` when `γ_1(A) = ⊤`). -/
noncomputable def characteristicSequence : List ℕ :=
  let S : Set (List ℕ) := {l | ∃ x : A, x ∉ lowerCentralSeries K A 1 ∧ rightMulJordanSeq K A x = l}
  Classical.epsilon fun l ↦ l ∈ S ∧ ∀ l' ∈ S, listLexLe l' l

/-- A finite-dimensional right Leibniz `K`-algebra `A` is `p`-filiform if it is nilpotent,
`p < finrank K A`, and its characteristic sequence is `(finrank K A - p, 1, ..., 1)`
with `p` trailing ones. -/
def IsPFiliform (p : ℕ) : Prop :=
  IsNilpotent K A ∧ p < Module.finrank K A ∧
    characteristicSequence K A = (Module.finrank K A - p) :: List.replicate p 1

variable {K A}

private theorem sum_nullityIncrement [FiniteDimensional K A] (T : Module.End K A) (k : ℕ) :
    ∑ j ∈ Finset.range k, nullityIncrement K A T j =
      Module.finrank K (LinearMap.ker (T ^ k)) := by
  induction k with
  | zero =>
    have hker0 : LinearMap.ker (T ^ 0) = ⊥ := by
      ext x
      simp [LinearMap.mem_ker]
    rw [Finset.sum_range_zero, hker0, finrank_bot]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : Module.finrank K (LinearMap.ker (T ^ k)) ≤
        Module.finrank K (LinearMap.ker (T ^ (k + 1))) :=
      Submodule.finrank_mono (ker_pow_le_succ K A T k)
    dsimp [nullityIncrement]
    omega

private theorem countP_range_eq_card_filter (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ((Finset.range n).filter (fun j ↦ p j = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ih,
      Finset.range_add_one, Finset.filter_insert]
    cases hp : p n with
    | false => simp
    | true =>
      have hn : n ∉ (Finset.range n).filter (fun j ↦ p j = true) := by simp
      simp [Finset.card_insert_of_notMem hn]

private theorem sum_range_count_le (n M : ℕ) (d : ℕ → ℕ) (hd : ∀ j < n, d j ≤ M) :
    ((List.range M).map fun r ↦ ((List.range n).filter fun j ↦ r + 1 ≤ d j).length).sum =
      ∑ j ∈ Finset.range n, d j := by
  induction M generalizing d with
  | zero =>
    have hd0 : ∀ j ∈ Finset.range n, d j = 0 := fun j hj ↦
      Nat.eq_zero_of_le_zero (hd j (Finset.mem_range.mp hj))
    simp [Finset.sum_eq_zero hd0]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    let d' : ℕ → ℕ := fun j ↦ min (d j) M
    have hd' : ∀ j < n, d' j ≤ M := fun j _ ↦ Nat.min_le_right _ _
    have hmap : ((List.range M).map fun r ↦ ((List.range n).filter fun j ↦ r + 1 ≤ d j).length) =
        ((List.range M).map fun r ↦ ((List.range n).filter fun j ↦ r + 1 ≤ d' j).length) := by
      refine List.map_congr_left fun r hr ↦ ?_
      have hrM : r < M := List.mem_range.mp hr
      congr 1
      refine List.filter_congr fun j _ ↦ ?_
      dsimp [d']
      by_cases h1 : r + 1 ≤ d j <;> by_cases h2 : r + 1 ≤ min (d j) M <;> simp [h1, h2] <;> omega
    rw [hmap, ih d' hd', ← List.countP_eq_length_filter, countP_range_eq_card_filter]
    have hfin : ((Finset.range n).filter (fun j ↦ decide (M + 1 ≤ d j) = true)).card =
        ∑ j ∈ Finset.range n, if M + 1 ≤ d j then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [hfin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : d j ≤ M + 1 := hd j (Finset.mem_range.mp hj)
    dsimp [d']
    split_ifs <;> omega

private theorem ker_pow_eq_top_of_le {T : Module.End K A} {m j : ℕ}
    (hm : T ^ m = 0) (hmj : m ≤ j) : LinearMap.ker (T ^ j) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [LinearMap.mem_ker]
  have hsp : j = (j - m) + m := (Nat.sub_add_cancel hmj).symm
  rw [hsp, pow_add, mul_apply_eq_comp, hm, LinearMap.zero_apply, map_zero]

private theorem sum_rightMulJordanSeq_of_pow_eq_zero [FiniteDimensional K A] {x : A} {k : ℕ}
    (hk : (rightMul K A x) ^ k = 0) (hkn : k ≤ Module.finrank K A) :
    (rightMulJordanSeq K A x).sum = Module.finrank K A := by
  let T := rightMul K A x
  let n := Module.finrank K A
  have hker_n : LinearMap.ker (T ^ n) = ⊤ := ker_pow_eq_top_of_le hk hkn
  have hsum_d : ∑ j ∈ Finset.range n, nullityIncrement K A T j = n := by
    rw [sum_nullityIncrement, hker_n, finrank_top]
  have hbound : ∀ j < n, nullityIncrement K A T j ≤ nullityIncrement K A T 0 :=
    fun j _ ↦ nullityIncrement_antitone K A T (Nat.zero_le j)
  dsimp [rightMulJordanSeq]
  rw [sum_range_count_le n (nullityIncrement K A T 0) (nullityIncrement K A T) hbound, hsum_d]

private theorem rightMulJordanSeq_pos [FiniteDimensional K A] {x : A}
    {a : ℕ} (ha : a ∈ rightMulJordanSeq K A x) : 1 ≤ a := by
  dsimp [rightMulJordanSeq] at ha
  rcases List.mem_map.mp ha with ⟨r, hr, rfl⟩
  have hr0 : r + 1 ≤ nullityIncrement K A (rightMul K A x) 0 := List.mem_range.mp hr
  have hn_pos : 0 < Module.finrank K A := by
    by_contra h0
    have hn0 : Module.finrank K A = 0 := Nat.eq_zero_of_not_pos h0
    have hsub : Subsingleton A := Module.finrank_zero_iff.mp hn0
    have hker1 : LinearMap.ker ((rightMul K A x) ^ 1) = ⊥ := Subsingleton.elim _ _
    have hker0 : LinearMap.ker ((rightMul K A x) ^ 0) = ⊥ := Subsingleton.elim _ _
    have hd0 : nullityIncrement K A (rightMul K A x) 0 = 0 := by
      dsimp [nullityIncrement]
      rw [hker1, hker0]
      simp
    omega
  refine List.length_pos_iff_exists_mem.mpr ⟨0, List.mem_filter.mpr ?_⟩
  exact ⟨List.mem_range.mpr hn_pos, decide_eq_true hr0⟩

private theorem head_rightMulJordanSeq_le {x : A} {m : ℕ}
    (hx : (rightMul K A x) ^ m = 0) : (rightMulJordanSeq K A x).headD 0 ≤ m := by
  dsimp [rightMulJordanSeq]
  cases h0 : nullityIncrement K A (rightMul K A x) 0 with
  | zero => simp
  | succ d0 =>
    rw [List.range_succ_eq_map, List.map_cons, List.headD_cons]
    have hsub : ((List.range (Module.finrank K A)).filter
        fun j ↦ 1 ≤ nullityIncrement K A (rightMul K A x) j) ⊆ List.range m := by
      intro j hj
      rcases List.mem_filter.mp hj with ⟨_, hdj⟩
      have hdj' : 1 ≤ nullityIncrement K A (rightMul K A x) j := of_decide_eq_true hdj
      refine List.mem_range.mpr ?_
      by_contra hge
      have hmj : m ≤ j := Nat.not_lt.mp hge
      have hkj : LinearMap.ker ((rightMul K A x) ^ j) = ⊤ := ker_pow_eq_top_of_le hx hmj
      have hkj1 : LinearMap.ker ((rightMul K A x) ^ (j + 1)) = ⊤ :=
        ker_pow_eq_top_of_le hx (by omega)
      dsimp [nullityIncrement] at hdj'
      rw [hkj, hkj1] at hdj'
      simp at hdj'
    calc
      ((List.range (Module.finrank K A)).filter
          fun j ↦ 1 ≤ nullityIncrement K A (rightMul K A x) j).length
          ≤ (List.range m).length :=
        List.Nodup.length_le_of_subset (List.Nodup.filter _ List.nodup_range) hsub
      _ = m := List.length_range

private theorem length_le_sum_of_one_le {bs : List ℕ} (hbs : ∀ d ∈ bs, 1 ≤ d) :
    bs.length ≤ bs.sum := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons, List.sum_cons]
    have hc : 1 ≤ c := hbs c (List.mem_cons_self ..)
    have hcs : cs.length ≤ cs.sum := ih fun d hd ↦ hbs d (List.mem_cons_of_mem _ hd)
    omega

private theorem list_eq_cons_replicate_one_of_sum {l : List ℕ} {m p : ℕ}
    (hhead : l.headD 0 = m) (hm : 1 ≤ m) (hsum : l.sum = m + p)
    (hlen : p + 1 ≤ l.length) (hpos : ∀ a ∈ l, 1 ≤ a) :
    l = m :: List.replicate p 1 := by
  cases l with
  | nil =>
    simp at hhead
    omega
  | cons a tl =>
    simp only [List.headD_cons] at hhead
    subst hhead
    simp only [List.sum_cons, List.length_cons] at hsum hlen
    have htl_sum : tl.sum = p := by omega
    have htl_len : p ≤ tl.length := by omega
    have htl_pos : ∀ b ∈ tl, 1 ≤ b := fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
    congr 1
    clear hpos hm hsum hlen
    induction tl generalizing p with
    | nil =>
      simp only [List.sum_nil, List.length_nil] at htl_sum htl_len
      have hp0 : p = 0 := by omega
      subst hp0
      rfl
    | cons b bs ih =>
      simp only [List.sum_cons, List.length_cons] at htl_sum htl_len
      have hb1 : 1 ≤ b := htl_pos b (List.mem_cons_self ..)
      have hbs_ge : bs.length ≤ bs.sum :=
        length_le_sum_of_one_le fun d hd ↦ htl_pos d (List.mem_cons_of_mem _ hd)
      have hb_eq : b = 1 := by omega
      have hlen_eq : bs.length = bs.sum := by omega
      have hp_eq : p = bs.sum + 1 := by omega
      subst hb_eq hp_eq
      simp only [List.replicate_succ, List.cons.injEq, true_and]
      exact ih rfl (by omega) fun d hd ↦ htl_pos d (List.mem_cons_of_mem _ hd)

private theorem listLexLe_cons_replicate_one {l : List ℕ} {m p : ℕ}
    (hhead : l.headD 0 ≤ m) (hm : 1 ≤ m) (hsum : l.sum = m + p)
    (hlen : p + 1 ≤ l.length) (hpos : ∀ a ∈ l, 1 ≤ a) :
    listLexLe l (m :: List.replicate p 1) := by
  rcases Nat.eq_or_lt_of_le hhead with heq | hlt
  · exact Or.inl (list_eq_cons_replicate_one_of_sum heq hm hsum hlen hpos)
  · right
    cases l with
    | nil => exact List.Lex.nil
    | cons a tl =>
      simp only [List.headD_cons] at hlt
      exact List.Lex.rel hlt

private theorem length_rightMulJordanSeq (x : A) :
    (rightMulJordanSeq K A x).length = Module.finrank K (LinearMap.ker (rightMul K A x)) := by
  dsimp [rightMulJordanSeq, nullityIncrement]
  have hker0 : LinearMap.ker ((rightMul K A x) ^ 0) = ⊥ := by
    ext y
    simp [LinearMap.mem_ker]
  rw [List.length_map, List.length_range, pow_one, hker0, finrank_bot, Nat.sub_zero]

/-- When `finrank K A = m + p` with `2 ≤ m`, `(rightMul K A x) ^ m = 0`,
`(rightMul K A x) ^ (m - 1) ≠ 0`, and `p + 1 ≤ finrank K (ker (rightMul K A x))`, the Jordan
block dimension sequence of `R_x` is `(m, 1, ..., 1)` with `p` ones. -/
theorem rightMulJordanSeq_eq_cons_replicate_one [FiniteDimensional K A] {m p : ℕ}
    (hdim : Module.finrank K A = m + p) (hm : 2 ≤ m) {x : A}
    (hpow0 : (rightMul K A x) ^ m = 0) (hpownz : (rightMul K A x) ^ (m - 1) ≠ 0)
    (hker : p + 1 ≤ Module.finrank K (LinearMap.ker (rightMul K A x))) :
    rightMulJordanSeq K A x = m :: List.replicate p 1 := by
  let T := rightMul K A x
  let n := Module.finrank K A
  have hmn : m ≤ n := by omega
  have hd_zero : ∀ j : ℕ, m ≤ j → nullityIncrement K A T j = 0 := by
    intro j hj
    have hkj : LinearMap.ker (T ^ j) = ⊤ := ker_pow_eq_top_of_le hpow0 hj
    have hkj1 : LinearMap.ker (T ^ (j + 1)) = ⊤ := ker_pow_eq_top_of_le hpow0 (by omega)
    dsimp [nullityIncrement]
    rw [hkj, hkj1]
    simp
  have hd_pos : ∀ j < m, 1 ≤ nullityIncrement K A T j := by
    intro j hj
    have hm1_lt : LinearMap.ker (T ^ (m - 1)) < LinearMap.ker (T ^ m) := by
      refine lt_of_le_of_ne (by
        have hsp : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
        rw [← hsp]
        exact ker_pow_le_succ K A T (m - 1)) fun heq ↦ hpownz ?_
      ext y
      have hy : y ∈ LinearMap.ker (T ^ m) := by
        rw [LinearMap.mem_ker, hpow0, LinearMap.zero_apply]
      rw [← heq, LinearMap.mem_ker] at hy
      exact hy
    have hdm1 : 1 ≤ nullityIncrement K A T (m - 1) := by
      have hsp : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
      have hlt_fr := Submodule.finrank_lt_finrank_of_lt hm1_lt
      dsimp [nullityIncrement]
      rw [hsp]
      omega
    exact le_trans hdm1 (nullityIncrement_antitone K A T (by omega))
  have hd0_pos : 1 ≤ nullityIncrement K A T 0 := hd_pos 0 (by omega)
  have hhead : (rightMulJordanSeq K A x).headD 0 = m := by
    dsimp [rightMulJordanSeq]
    obtain ⟨d0, hd0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nullityIncrement K A T 0 ≠ 0)
    rw [hd0, List.range_succ_eq_map, List.map_cons, List.headD_cons]
    have hfilt : ((List.range n).filter fun j ↦ 1 ≤ nullityIncrement K A T j) = List.range m := by
      have helem : ∀ j, j ∈ (List.range n).filter
          (fun j ↦ decide (1 ≤ nullityIncrement K A T j)) ↔ j ∈ List.range m := by
        intro j
        rw [List.mem_filter, List.mem_range, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨_, hdj⟩
          by_contra hge
          have := hd_zero j (Nat.not_lt.mp hge)
          omega
        · intro hjm
          exact ⟨by omega, hd_pos j hjm⟩
      have hsorted1 : ((List.range n).filter
          (fun j ↦ decide (1 ≤ nullityIncrement K A T j))).SortedLT :=
        (List.Pairwise.filter _ List.pairwise_lt_range).sortedLT
      have hsorted2 : (List.range m).SortedLT := List.pairwise_lt_range.sortedLT
      exact hsorted1.eq_of_mem_iff hsorted2 helem
    rw [hfilt, List.length_range]
  exact list_eq_cons_replicate_one_of_sum hhead (by omega)
    (hdim ▸ sum_rightMulJordanSeq_of_pow_eq_zero hpow0 hmn)
    ((length_rightMulJordanSeq (K := K) (A := A) x).symm ▸ hker)
    (fun a ha ↦ rightMulJordanSeq_pos ha)

/-- Sufficient criterion for a finite-dimensional nilpotent right Leibniz `K`-algebra of
dimension `m + p` (`2 ≤ m`) to be `p`-filiform: every `R_x` satisfies `R_x ^ m = 0` and
`p + 1 ≤ finrank K (ker R_x)`, and some `x₀ ∉ γ_1(A)` satisfies `R_{x₀} ^ (m - 1) ≠ 0`. -/
theorem isPFiliform_of_rightMul_pow_eq_zero [FiniteDimensional K A] {m p : ℕ}
    (hdim : Module.finrank K A = m + p) (hm : 2 ≤ m) (hnil : IsNilpotent K A)
    (hall : ∀ x : A, (rightMul K A x) ^ m = 0)
    (hker : ∀ x : A, p + 1 ≤ Module.finrank K (LinearMap.ker (rightMul K A x)))
    (hex : ∃ x₀ : A, x₀ ∉ lowerCentralSeries K A 1 ∧ (rightMul K A x₀) ^ (m - 1) ≠ 0) :
    IsPFiliform K A p := by
  refine ⟨hnil, by omega, ?_⟩
  have hsub_eq : Module.finrank K A - p = m := by omega
  rw [hsub_eq]
  obtain ⟨x₀, hx₀_mem, hx₀_pow⟩ := hex
  have hx₀_seq : rightMulJordanSeq K A x₀ = m :: List.replicate p 1 :=
    rightMulJordanSeq_eq_cons_replicate_one hdim hm (hall x₀) hx₀_pow (hker x₀)
  let S : Set (List ℕ) := {l | ∃ x : A, x ∉ lowerCentralSeries K A 1 ∧ rightMulJordanSeq K A x = l}
  have hmax : ∀ l' ∈ S, listLexLe l' (m :: List.replicate p 1) := by
    rintro l' ⟨x, _, rfl⟩
    have hmn : m ≤ Module.finrank K A := by omega
    exact listLexLe_cons_replicate_one (head_rightMulJordanSeq_le (hall x)) (by omega)
      (hdim ▸ sum_rightMulJordanSeq_of_pow_eq_zero (hall x) hmn)
      ((length_rightMulJordanSeq (K := K) (A := A) x).symm ▸ hker x)
      (fun a ha ↦ rightMulJordanSeq_pos ha)
  have hex_max : ∃ l, l ∈ S ∧ ∀ l' ∈ S, listLexLe l' l :=
    ⟨m :: List.replicate p 1, ⟨x₀, hx₀_mem, hx₀_seq⟩, hmax⟩
  have hspec := Classical.epsilon_spec hex_max
  change (Classical.epsilon fun l ↦ l ∈ S ∧ ∀ l' ∈ S, listLexLe l' l) = m :: List.replicate p 1
  have hle1 : listLexLe (Classical.epsilon fun l ↦ l ∈ S ∧ ∀ l' ∈ S, listLexLe l' l)
      (m :: List.replicate p 1) :=
    hmax _ hspec.1
  have hle2 : listLexLe (m :: List.replicate p 1)
      (Classical.epsilon fun l ↦ l ∈ S ∧ ∀ l' ∈ S, listLexLe l' l) :=
    hspec.2 _ ⟨x₀, hx₀_mem, hx₀_seq⟩
  rcases hle1 with heq1 | hlt1
  · exact heq1
  · rcases hle2 with heq2 | hlt2
    · exact heq2.symm
    · exfalso
      have hlt_both : (Classical.epsilon fun l ↦ l ∈ S ∧ ∀ l' ∈ S, listLexLe l' l) <
          (Classical.epsilon fun l ↦ l ∈ S ∧ ∀ l' ∈ S, listLexLe l' l) :=
        lt_trans (α := List ℕ) hlt1 hlt2
      exact lt_irrefl _ hlt_both

end PFiliform

end RightLeibnizAlgebra
