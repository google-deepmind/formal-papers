module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Reindex
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases

/-!
# Projective Multisets, Geometric Self-Orthogonality, Solomon–Stiffler, and Subspace Partitions

Develops premultisets and point multisets in `Projectivization F V`, the multiset–linear-code
correspondence, geometric binary self-orthogonality, double-point reduction, Solomon–Stiffler
multisets, binary self-orthogonal hyperplane insertion, and the Beutelspacher–Bu partition.

## Main declarations

* `TauCeti.Premultiset`, `TauCeti.PointMultiset`, `TauCeti.PointMultiset.toPremultiset`,
  `TauCeti.rep_mem_iff_submodule_le`, `TauCeti.subspaceIndicator`,
  `TauCeti.Premultiset.evalSubspace`, `TauCeti.PointMultiset.evalSubspace`,
  `TauCeti.Premultiset.card`, `TauCeti.PointMultiset.card`, `TauCeti.PointMultiset.maxMult`,
  `TauCeti.PointMultiset.IsSpanning`, `TauCeti.PointMultiset.project`.
* `TauCeti.PointMultiset.Coord`, `TauCeti.PointMultiset.evalLinearMap`,
  `TauCeti.PointMultiset.toLinearCode`, `TauCeti.PointMultiset.toFinLinearCode`,
  `TauCeti.orthHyperplane`, `TauCeti.multisetOfCols`,
  `TauCeti.PointMultiset.hammingNorm_evalLinearMap`,
  `TauCeti.PointMultiset.isSpanning_iff_injective_evalLinearMap`,
  `TauCeti.PointMultiset.finrank_toLinearCode`,
  `TauCeti.PointMultiset.forall_le_hammingNorm_toLinearCode_iff`,
  `TauCeti.exists_pointMultiset_of_binary_linearCode`.
* `TauCeti.Premultiset.IsGeomSO`,
  `TauCeti.PointMultiset.isSelfOrthogonal_toLinearCode_iff_isGeomSO`,
  `TauCeti.Premultiset.isGeomSO_two_smul`, `TauCeti.Premultiset.IsGeomSO.add`,
  `TauCeti.Premultiset.IsGeomSO.sub`, `TauCeti.Premultiset.IsGeomSO.zsmul`,
  `TauCeti.Premultiset.isGeomSO_add_iff_right`, `TauCeti.isGeomSO_subspaceIndicator`,
  `TauCeti.PointMultiset.minus_double_point`.
* `TauCeti.solomonStifflerMultiset`, `TauCeti.card_solomonStifflerMultiset`,
  `TauCeti.le_card_sub_evalSubspace_solomonStifflerMultiset`,
  `TauCeti.isGeomSO_solomonStifflerMultiset`, `TauCeti.PointMultiset.embedHyperplane`,
  `TauCeti.isGeomSO_embedHyperplane`, `TauCeti.exists_binary_so_insert`,
  `TauCeti.exists_beutelspacherBu_partition`.
-/

@[expose] public section

open Finset Function Matrix

namespace TauCeti

private lemma submodule_ne_bot {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) : P.submodule ≠ ⊥ := fun h ↦ by
  have hmem : P.rep ∈ P.submodule := by rw [P.submodule_eq]; exact Submodule.subset_span rfl
  exact P.rep_ne_zero ((Submodule.mem_bot F).mp (h ▸ hmem))

private lemma sup_eq_top_of_hyperplane_ne {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {H₁ H₂ : Submodule F V}
    (h₁ : Module.finrank F H₁ + 1 = Module.finrank F V)
    (h₂ : Module.finrank F H₂ + 1 = Module.finrank F V) (hne : H₁ ≠ H₂) : H₁ ⊔ H₂ = ⊤ := by
  by_contra hntop
  have := Submodule.finrank_lt hntop
  have := Submodule.finrank_mono (le_sup_left : H₁ ≤ H₁ ⊔ H₂)
  have := Submodule.finrank_mono (le_sup_right : H₂ ≤ H₁ ⊔ H₂)
  exact hne ((Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)).trans
    (Submodule.eq_of_le_of_finrank_eq le_sup_right (by omega)).symm)

private lemma inf_point_eq_bot_of_not_le {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {S : Submodule F V} {P : Projectivization F V} (hnot : ¬ P.submodule ≤ S) :
    S ⊓ P.submodule = ⊥ := by
  by_contra hne
  have hpos : 0 < Module.finrank F ↥(S ⊓ P.submodule) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  have hle : Module.finrank F ↥(S ⊓ P.submodule) ≤ 1 := by
    rw [← P.finrank_submodule]; exact Submodule.finrank_mono inf_le_right
  exact hnot ((Submodule.eq_of_le_of_finrank_eq (inf_le_right : S ⊓ P.submodule ≤ _)
    (by rw [P.finrank_submodule]; omega)) ▸ inf_le_left)

/-! ### Premultisets, point multisets, subspace indicators, and projections -/

section PremultisetBasic

variable (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A premultiset of points in `Projectivization F V` assigns an integer multiplicity to each
projective point. -/
abbrev Premultiset := Projectivization F V → ℤ

/-- A point multiset in `Projectivization F V` assigns a natural-number multiplicity to each
projective point. -/
abbrev PointMultiset := Projectivization F V → ℕ

variable {F V}

/-- Coerce a `PointMultiset F V` to an integer-valued `Premultiset F V`. -/
def PointMultiset.toPremultiset (M : PointMultiset F V) : Premultiset F V := fun P ↦ (M P : ℤ)

theorem PointMultiset.toPremultiset_def (M : PointMultiset F V) :
    M.toPremultiset = fun P ↦ (M P : ℤ) := rfl

@[simp, grind =]
theorem PointMultiset.toPremultiset_apply (M : PointMultiset F V) (P : Projectivization F V) :
    M.toPremultiset P = (M P : ℤ) := rfl

/-- A projective point's canonical representative lies in `S` iff its 1-dimensional submodule is
contained in `S`. -/
theorem rep_mem_iff_submodule_le (P : Projectivization F V) (S : Submodule F V) :
    P.rep ∈ S ↔ P.submodule ≤ S := by
  rw [P.submodule_eq, Submodule.span_singleton_le_iff_mem]

/-- Characteristic multiset (indicator) of a subspace `S : Submodule F V`. -/
noncomputable def subspaceIndicator (S : Submodule F V) : PointMultiset F V := by
  classical exact fun P ↦ if P.submodule ≤ S then 1 else 0

theorem subspaceIndicator_def (S : Submodule F V) (P : Projectivization F V) :
    subspaceIndicator S P = @ite ℕ (P.submodule ≤ S) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =]
theorem subspaceIndicator_apply (S : Submodule F V) (P : Projectivization F V)
    [Decidable (P.submodule ≤ S)] :
    subspaceIndicator S P = if P.submodule ≤ S then 1 else 0 := by
  classical rw [subspaceIndicator_def]; split_ifs <;> rfl

@[simp] theorem subspaceIndicator_bot (P : Projectivization F V) :
    subspaceIndicator (⊥ : Submodule F V) P = 0 := by
  classical rw [subspaceIndicator_apply]; simp [submodule_ne_bot P]

@[simp] theorem subspaceIndicator_top (P : Projectivization F V) :
    subspaceIndicator (⊤ : Submodule F V) P = 1 := by
  classical rw [subspaceIndicator_apply]; simp

section FiniteProjective

variable [Fintype (Projectivization F V)]

/-- Evaluation of a premultiset `M` on a subspace `S`: sum of `M P` over all `P ≤ S`. -/
noncomputable def Premultiset.evalSubspace (M : Premultiset F V) (S : Submodule F V) : ℤ := by
  classical exact ∑ P : Projectivization F V, if P.submodule ≤ S then M P else 0

/-- Evaluation of a point multiset `M` on a subspace `S`: sum of `M P` over all `P ≤ S`. -/
noncomputable def PointMultiset.evalSubspace (M : PointMultiset F V) (S : Submodule F V) : ℕ := by
  classical exact ∑ P : Projectivization F V, if P.submodule ≤ S then M P else 0

theorem Premultiset.evalSubspace_def (M : Premultiset F V) (S : Submodule F V)
    [DecidablePred fun P : Projectivization F V ↦ P.submodule ≤ S] :
    M.evalSubspace S = ∑ P : Projectivization F V, if P.submodule ≤ S then M P else 0 := by
  classical exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

theorem PointMultiset.evalSubspace_def (M : PointMultiset F V) (S : Submodule F V)
    [DecidablePred fun P : Projectivization F V ↦ P.submodule ≤ S] :
    M.evalSubspace S = ∑ P : Projectivization F V, if P.submodule ≤ S then M P else 0 := by
  classical exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Total cardinality of a premultiset `M`, evaluated on `⊤`. -/
noncomputable def Premultiset.card (M : Premultiset F V) : ℤ := M.evalSubspace ⊤

/-- Total cardinality of a point multiset `M`, evaluated on `⊤`. -/
noncomputable def PointMultiset.card (M : PointMultiset F V) : ℕ := M.evalSubspace ⊤

theorem Premultiset.card_def (M : Premultiset F V) : M.card = M.evalSubspace ⊤ := rfl

theorem PointMultiset.card_def (M : PointMultiset F V) : M.card = M.evalSubspace ⊤ := rfl

@[simp, grind =] theorem Premultiset.card_eq_sum (M : Premultiset F V) :
    M.card = ∑ P : Projectivization F V, M P := by
  classical rw [Premultiset.card_def, Premultiset.evalSubspace_def]; simp

@[simp, grind =] theorem PointMultiset.card_eq_sum (M : PointMultiset F V) :
    M.card = ∑ P : Projectivization F V, M P := by
  classical rw [PointMultiset.card_def, PointMultiset.evalSubspace_def]; simp

@[simp, grind =] theorem PointMultiset.toPremultiset_evalSubspace
    (M : PointMultiset F V) (S : Submodule F V) :
    M.toPremultiset.evalSubspace S = (M.evalSubspace S : ℤ) := by
  classical rw [Premultiset.evalSubspace_def, PointMultiset.evalSubspace_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

@[grind =] theorem PointMultiset.toPremultiset_card (M : PointMultiset F V) :
    M.toPremultiset.card = (M.card : ℤ) := M.toPremultiset_evalSubspace ⊤

@[simp] theorem Premultiset.evalSubspace_bot (M : Premultiset F V) :
    M.evalSubspace (⊥ : Submodule F V) = 0 := by
  classical rw [Premultiset.evalSubspace_def]
  exact Finset.sum_eq_zero fun P _ ↦ by simp [submodule_ne_bot P]

@[simp] theorem PointMultiset.evalSubspace_bot (M : PointMultiset F V) :
    M.evalSubspace (⊥ : Submodule F V) = 0 := by
  classical rw [PointMultiset.evalSubspace_def]
  exact Finset.sum_eq_zero fun P _ ↦ by simp [submodule_ne_bot P]

@[simp] theorem Premultiset.evalSubspace_zero (S : Submodule F V) :
    Premultiset.evalSubspace (0 : Premultiset F V) S = 0 := by
  classical rw [Premultiset.evalSubspace_def]; simp

@[simp] theorem Premultiset.evalSubspace_add (M₁ M₂ : Premultiset F V) (S : Submodule F V) :
    Premultiset.evalSubspace (M₁ + M₂) S = M₁.evalSubspace S + M₂.evalSubspace S := by
  classical simp_rw [Premultiset.evalSubspace_def]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

@[simp] theorem Premultiset.evalSubspace_sub (M₁ M₂ : Premultiset F V) (S : Submodule F V) :
    Premultiset.evalSubspace (M₁ - M₂) S = M₁.evalSubspace S - M₂.evalSubspace S := by
  classical simp_rw [Premultiset.evalSubspace_def]; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

theorem Premultiset.evalSubspace_zsmul (z : ℤ) (M : Premultiset F V) (S : Submodule F V) :
    Premultiset.evalSubspace (z • M) S = z * M.evalSubspace S := by
  classical simp_rw [Premultiset.evalSubspace_def]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

@[simp] theorem PointMultiset.evalSubspace_zero (S : Submodule F V) :
    PointMultiset.evalSubspace (0 : PointMultiset F V) S = 0 := by
  classical rw [PointMultiset.evalSubspace_def]; simp

@[simp] theorem PointMultiset.evalSubspace_add (M₁ M₂ : PointMultiset F V) (S : Submodule F V) :
    PointMultiset.evalSubspace (M₁ + M₂) S = M₁.evalSubspace S + M₂.evalSubspace S := by
  classical simp_rw [PointMultiset.evalSubspace_def]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

theorem PointMultiset.evalSubspace_nsmul (c : ℕ) (M : PointMultiset F V)
    (S : Submodule F V) : PointMultiset.evalSubspace (c • M) S = c * M.evalSubspace S := by
  classical simp_rw [PointMultiset.evalSubspace_def]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Evaluation of a `PointMultiset` is monotone with respect to subspace inclusion. -/
theorem PointMultiset.evalSubspace_mono (M : PointMultiset F V) {S T : Submodule F V}
    (h : S ≤ T) : M.evalSubspace S ≤ M.evalSubspace T := by
  classical
  simp_rw [PointMultiset.evalSubspace_def]
  exact Finset.sum_le_sum fun P _ ↦ by
    by_cases hP : P.submodule ≤ S <;> [simp [hP, hP.trans h]; simp [hP]]

/-- For every subspace `S`, `M.evalSubspace S ≤ M.card`. -/
theorem PointMultiset.evalSubspace_le_card (M : PointMultiset F V) (S : Submodule F V) :
    M.evalSubspace S ≤ M.card := M.evalSubspace_mono le_top

/-- Maximum point multiplicity `γ(M)` of a point multiset `M`. -/
def PointMultiset.maxMult (M : PointMultiset F V) : ℕ := Finset.univ.sup M

theorem PointMultiset.maxMult_def (M : PointMultiset F V) : M.maxMult = Finset.univ.sup M := rfl

theorem PointMultiset.le_maxMult (M : PointMultiset F V) (P : Projectivization F V) :
    M P ≤ M.maxMult := Finset.le_sup (f := M) (Finset.mem_univ P)

theorem PointMultiset.maxMult_le_iff {M : PointMultiset F V} {c : ℕ} :
    M.maxMult ≤ c ↔ ∀ P : Projectivization F V, M P ≤ c := by
  rw [PointMultiset.maxMult_def, Finset.sup_le_iff]; simp

/-- A point multiset `M` is *spanning* if `M.evalSubspace H < M.card` for every hyperplane `H`. -/
def PointMultiset.IsSpanning (M : PointMultiset F V) : Prop :=
  ∀ H : Submodule F V, Module.finrank F H + 1 = Module.finrank F V → M.evalSubspace H < M.card

theorem PointMultiset.isSpanning_def (M : PointMultiset F V) :
    M.IsSpanning = (∀ H : Submodule F V,
      Module.finrank F H + 1 = Module.finrank F V → M.evalSubspace H < M.card) := rfl

@[simp, grind =] theorem PointMultiset.isSpanning_iff {M : PointMultiset F V} :
    M.IsSpanning ↔ ∀ H : Submodule F V,
      Module.finrank F H + 1 = Module.finrank F V → M.evalSubspace H < M.card := Iff.rfl

/-- `M.evalSubspace S = M.card` iff every point with positive multiplicity lies in `S`. -/
theorem PointMultiset.evalSubspace_eq_card_iff (M : PointMultiset F V) (S : Submodule F V) :
    M.evalSubspace S = M.card ↔ ∀ P : Projectivization F V, 0 < M P → P.submodule ≤ S := by
  classical
  rw [PointMultiset.evalSubspace_def, PointMultiset.card_eq_sum]
  refine ⟨fun h P hMP ↦ by_contra fun hnot ↦ ?_, fun h ↦ Finset.sum_congr rfl fun P _ ↦ ?_⟩
  · have := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun Q : Projectivization F V ↦ if Q.submodule ≤ S then M Q else 0) (g := M)
      (fun Q _ ↦ by split_ifs <;> omega) ⟨P, Finset.mem_univ P, by simp [hnot, hMP]⟩
    omega
  · by_cases hP : P.submodule ≤ S
    · simp [hP]
    · simp only [hP, ↓reduceIte]; by_contra hne
      exact hP (h P (Nat.pos_of_ne_zero (Ne.symm hne)))

/-- Over a finite-dimensional space `V`, `M.IsSpanning` holds iff the support of `M` spans `V`. -/
theorem PointMultiset.isSpanning_iff_span_support_eq_top [FiniteDimensional F V]
    (M : PointMultiset F V) :
    M.IsSpanning ↔
      Submodule.span F {v : V | ∃ P : Projectivization F V, 0 < M P ∧ P.rep = v} = ⊤ := by
  rw [PointMultiset.isSpanning_iff]
  set W := Submodule.span F {v : V | ∃ P : Projectivization F V, 0 < M P ∧ P.rep = v}
  have hW_le : ∀ S : Submodule F V,
      W ≤ S ↔ ∀ P : Projectivization F V, 0 < M P → P.submodule ≤ S := fun S ↦ by
    rw [Submodule.span_le]
    exact ⟨fun h P hP ↦ (rep_mem_iff_submodule_le P S).mp (h ⟨P, hP, rfl⟩),
      fun h _ ⟨P, hP, hr⟩ ↦ hr ▸ (rep_mem_iff_submodule_le P S).mpr (h P hP)⟩
  refine ⟨fun hspan ↦ by_contra fun hne ↦ ?_, fun htop H hdimH ↦ by_contra fun hnotlt ↦ ?_⟩
  · have hqpos : 0 < Module.finrank F (V ⧸ W) := by
      have := Submodule.finrank_quotient_add_finrank W; have := Submodule.finrank_lt hne; omega
    let b := Module.finBasis F (V ⧸ W); let φ : V →ₗ[F] F := (b.coord ⟨0, hqpos⟩).comp W.mkQ
    have hsurj : Function.Surjective φ := fun c ↦ by
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W (b ⟨0, hqpos⟩)
      exact ⟨c • v, by simp [φ, hv]⟩
    have hdim : Module.finrank F (LinearMap.ker φ) + 1 = Module.finrank F V := by
      have h := φ.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, add_comm] at h
      exact h
    have := hspan (LinearMap.ker φ) hdim
    have := (M.evalSubspace_eq_card_iff (LinearMap.ker φ)).mpr ((hW_le _).mp fun w hw ↦ by
      simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr hw])
    omega
  · have := M.evalSubspace_le_card H
    have hWH : W ≤ H := (hW_le H).mpr ((M.evalSubspace_eq_card_iff H).mp (by omega))
    rw [htop] at hWH; rw [top_le_iff.mp hWH, finrank_top] at hdimH; omega

end FiniteProjective
end PremultisetBasic

section SubspaceIndicatorCard

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype (Projectivization F V)]

/-- Exact evaluation of `subspaceIndicator T` on `S`:
`(subspaceIndicator T).evalSubspace S = ∑ i ∈ range (finrank F (S ⊓ T)), |F| ^ i`. -/
theorem evalSubspace_subspaceIndicator (S T : Submodule F V) :
    (subspaceIndicator T).evalSubspace S =
      ∑ i ∈ Finset.range (Module.finrank F ↥(S ⊓ T)), Fintype.card F ^ i := by
  classical
  rw [PointMultiset.evalSubspace_def]
  have hterm : ∀ P : Projectivization F V,
      (if P.submodule ≤ S then subspaceIndicator T P else 0) =
        if P.submodule ≤ S ⊓ T then 1 else 0 := fun P ↦ by
    rw [subspaceIndicator_apply]
    by_cases hS : P.submodule ≤ S <;> by_cases hT : P.submodule ≤ T <;> simp [hS, hT]
  rw [Finset.sum_congr rfl fun P _ ↦ hterm P, ← Finset.card_filter]
  let W : Submodule F V := S ⊓ T; let ιW := Projectivization.map W.subtype W.subtype_injective
  have hιW_inj := Projectivization.map_injective W.subtype W.subtype_injective
  have : Finite (Projectivization F W) := Finite.of_injective ιW hιW_inj
  let _ : Fintype (Projectivization F W) := Fintype.ofFinite _
  have himg : Finset.univ.image ιW =
      Finset.univ.filter fun P : Projectivization F V ↦ P.submodule ≤ W := by
    ext P; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨Q, hQ⟩ ↦ ?_, fun hP ↦ ⟨Projectivization.mk F ⟨P.rep,
      (rep_mem_iff_submodule_le P W).mpr hP⟩ (by simpa [Subtype.ext_iff] using P.rep_ne_zero),
      by simp [ιW, Projectivization.map_mk]⟩⟩
    subst hQ; induction Q using Projectivization.ind with | h w hw =>
    simp [ιW, Projectivization.map_mk, Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem, w.property]
  rw [← himg, Finset.card_image_of_injective _ hιW_inj, Finset.card_univ,
    Fintype.card_eq_nat_card, Projectivization.card_of_finrank F W rfl, Nat.card_eq_fintype_card]

/-- Cardinality of `subspaceIndicator T`: `∑ i ∈ range (finrank F T), |F| ^ i`. -/
theorem card_subspaceIndicator (T : Submodule F V) :
    (subspaceIndicator T).card = ∑ i ∈ Finset.range (Module.finrank F T), Fintype.card F ^ i := by
  rw [PointMultiset.card_def, evalSubspace_subspaceIndicator, top_inf_eq]

/-- Over `ZMod 2`, `(subspaceIndicator T).evalSubspace S = 2 ^ finrank (S ⊓ T) - 1`. -/
theorem evalSubspace_subspaceIndicator_zmod_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype (Projectivization (ZMod 2) W)] (S T : Submodule (ZMod 2) W) :
    (subspaceIndicator T).evalSubspace S = 2 ^ Module.finrank (ZMod 2) ↥(S ⊓ T) - 1 := by
  rw [evalSubspace_subspaceIndicator, ZMod.card]
  induction Module.finrank (ZMod 2) ↥(S ⊓ T) with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]; have := Nat.one_le_pow n 2 (by omega); omega

/-- Over `ZMod 2`, `(subspaceIndicator T).card = 2 ^ finrank T - 1`. -/
theorem card_subspaceIndicator_zmod_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype (Projectivization (ZMod 2) W)] (T : Submodule (ZMod 2) W) :
    (subspaceIndicator T).card = 2 ^ Module.finrank (ZMod 2) T - 1 := by
  rw [PointMultiset.card_def, evalSubspace_subspaceIndicator_zmod_two, top_inf_eq]

end SubspaceIndicatorCard

section Projection

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [Fintype (Projectivization F V)]

/-- Projection of `M` through a subspace `K : Submodule F V` onto `Projectivization F (V ⧸ K)`. -/
noncomputable def PointMultiset.project (M : PointMultiset F V) (K : Submodule F V) :
    PointMultiset F (V ⧸ K) := by
  classical exact fun Q ↦ ∑ P : Projectivization F V,
    if h : K.mkQ P.rep ≠ 0 then if Projectivization.mk F (K.mkQ P.rep) h = Q then M P else 0 else 0

theorem PointMultiset.project_def (M : PointMultiset F V) (K : Submodule F V)
    (Q : Projectivization F (V ⧸ K)) :
    M.project K Q = by
      classical exact ∑ P : Projectivization F V,
        if h : K.mkQ P.rep ≠ 0 then
          if Projectivization.mk F (K.mkQ P.rep) h = Q then M P else 0 else 0 := rfl

/-- Evaluation of `M.project K` on `S.map K.mkQ` for `K ≤ S` satisfies
`(M.project K).evalSubspace (S.map K.mkQ) + M.evalSubspace K = M.evalSubspace S`. -/
theorem PointMultiset.evalSubspace_project_add {K S : Submodule F V}
    [Fintype (Projectivization F (V ⧸ K))] (M : PointMultiset F V) (hKS : K ≤ S) :
    (M.project K).evalSubspace (S.map K.mkQ) + M.evalSubspace K = M.evalSubspace S := by
  classical
  simp_rw [PointMultiset.evalSubspace_def, PointMultiset.project_def]
  have hite : ∀ Q : Projectivization F (V ⧸ K),
      (if Q.submodule ≤ S.map K.mkQ then ∑ P : Projectivization F V,
        if h : K.mkQ P.rep ≠ 0 then
          if Projectivization.mk F (K.mkQ P.rep) h = Q then M P else 0 else 0 else 0) =
      ∑ P : Projectivization F V, if Q.submodule ≤ S.map K.mkQ then
        if h : K.mkQ P.rep ≠ 0 then
          if Projectivization.mk F (K.mkQ P.rep) h = Q then M P else 0 else 0 else 0 :=
    fun Q ↦ by split_ifs <;> simp
  have h1 : (∑ Q : Projectivization F (V ⧸ K), if Q.submodule ≤ S.map K.mkQ then
        ∑ P : Projectivization F V, if h : K.mkQ P.rep ≠ 0 then
          if Projectivization.mk F (K.mkQ P.rep) h = Q then M P else 0 else 0 else 0) =
      ∑ P : Projectivization F V, if ¬ P.submodule ≤ K ∧ P.submodule ≤ S then M P else 0 := by
    rw [Finset.sum_congr rfl fun Q _ ↦ hite Q, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hK_iff : K.mkQ P.rep = 0 ↔ P.submodule ≤ K := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, rep_mem_iff_submodule_le]
    by_cases hPK : P.submodule ≤ K
    · simp [hK_iff.mpr hPK, hPK]
    · have hnz : K.mkQ P.rep ≠ 0 := mt hK_iff.mp hPK
      let Q₀ := Projectivization.mk F (K.mkQ P.rep) hnz
      have hsum : (∑ Q : Projectivization F (V ⧸ K),
            if Q.submodule ≤ S.map K.mkQ then if h : K.mkQ P.rep ≠ 0 then
              if Projectivization.mk F (K.mkQ P.rep) h = Q then M P else 0 else 0 else 0) =
          if Q₀.submodule ≤ S.map K.mkQ then M P else 0 := by
        rw [Finset.sum_eq_single Q₀]
        · split_ifs <;> first | rfl | contradiction
        · intro Q _ hne
          by_cases hQS : Q.submodule ≤ S.map K.mkQ
          · simp only [hQS, ↓reduceIte]; split_ifs with h1
            · exact absurd h1.symm hne
            · rfl
          · simp [hQS]
        · intro h; exact absurd (Finset.mem_univ Q₀) h
      have hQ₀_iff : Q₀.submodule ≤ S.map K.mkQ ↔ P.submodule ≤ S := by
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
          Submodule.mem_map, ← rep_mem_iff_submodule_le]
        refine ⟨fun ⟨v, hvS, hvq⟩ ↦ ?_, fun hPS ↦ ⟨P.rep, hPS, rfl⟩⟩
        have hdiff : P.rep - v ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hvq, sub_self]
        rw [show P.rep = (P.rep - v) + v by abel]; exact S.add_mem (hKS hdiff) hvS
      rw [hsum]; simp [hQ₀_iff, hPK]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases hPK : P.submodule ≤ K
  · simp [hPK, hPK.trans hKS]
  · by_cases hPS : P.submodule ≤ S <;> simp [hPK, hPS]

/-- Cardinality of `M.project K`: `(M.project K).card + M.evalSubspace K = M.card`. -/
theorem PointMultiset.card_project_add {K : Submodule F V}
    [Fintype (Projectivization F (V ⧸ K))] (M : PointMultiset F V) :
    (M.project K).card + M.evalSubspace K = M.card := by
  have htop : (⊤ : Submodule F V).map K.mkQ = ⊤ :=
    Submodule.map_top K.mkQ |>.trans (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective K))
  rw [PointMultiset.card_def, PointMultiset.card_def, ← htop]
  exact PointMultiset.evalSubspace_project_add M le_top

end Projection

/-! ### Multiset-to-linear-code correspondence -/

section MultisetCodeCorrespondence

variable {F : Type*} [Field F]

/-- The hyperplane `{v | a ⬝ᵥ v = 0}` orthogonal to `a : Fin k → F`. -/
def orthHyperplane {k : ℕ} (a : Fin k → F) : Submodule F (Fin k → F) where
  carrier := {v | a ⬝ᵥ v = 0}
  add_mem' {x y} hx hy := by
    change a ⬝ᵥ (x + y) = 0; rw [dotProduct_add, show a ⬝ᵥ x = 0 from hx,
      show a ⬝ᵥ y = 0 from hy, add_zero]
  zero_mem' := by change a ⬝ᵥ 0 = 0; simp
  smul_mem' c {x} hx := by
    change a ⬝ᵥ (c • x) = 0; rw [dotProduct_smul, show a ⬝ᵥ x = 0 from hx, smul_zero]

theorem orthHyperplane_def {k : ℕ} (a : Fin k → F) :
    (orthHyperplane a : Set (Fin k → F)) = {v | a ⬝ᵥ v = 0} := rfl

@[simp, grind =] theorem mem_orthHyperplane {k : ℕ} {a v : Fin k → F} :
    v ∈ orthHyperplane a ↔ a ⬝ᵥ v = 0 := Iff.rfl

/-- For nonzero `a : Fin k → F`, `orthHyperplane a` has codimension `1`. -/
theorem finrank_orthHyperplane_add_one {k : ℕ} {a : Fin k → F} (ha : a ≠ 0) :
    Module.finrank F (orthHyperplane a) + 1 = k := by
  let φ : (Fin k → F) →ₗ[F] F :=
    { toFun := fun v ↦ a ⬝ᵥ v, map_add' := dotProduct_add a
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  have hsurj : Function.Surjective φ := fun c ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact ⟨(c * (a i)⁻¹) • Pi.single i (1 : F), by
      simp [φ, dotProduct_single, mul_assoc, inv_mul_cancel₀ hi]⟩
  have hrk := φ.finrank_range_add_finrank_ker
  rw [show LinearMap.ker φ = orthHyperplane a by ext; rfl, LinearMap.range_eq_top.mpr hsurj,
    finrank_top, Module.finrank_self, Module.finrank_fin_fun, add_comm] at hrk; exact hrk

/-- Every hyperplane `H` of `Fin k → F` is `orthHyperplane a` for some nonzero `a`. -/
theorem exists_orthHyperplane_eq {k : ℕ} {H : Submodule F (Fin k → F)}
    (hH : Module.finrank F H + 1 = k) : ∃ a : Fin k → F, a ≠ 0 ∧ orthHyperplane a = H := by
  have hdual : Module.finrank F (Submodule.euclideanDual H) = 1 := by
    have h := Submodule.finrank_add_finrank_euclideanDual H; rw [Fintype.card_fin] at h; omega
  obtain ⟨a, haH, ha0⟩ : ∃ a ∈ Submodule.euclideanDual H, a ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : Submodule.euclideanDual H = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot F).mpr (hall x hx)
    rw [hbot, finrank_bot] at hdual; omega
  refine ⟨a, ha0, (Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) ?_).symm⟩
  · rw [mem_orthHyperplane, dotProduct_comm]; exact Submodule.mem_euclideanDual.mp haH v hv
  · have := finrank_orthHyperplane_add_one ha0; omega

/-- Every codimension-2 subspace `K` of `Fin k → F` is `orthHyperplane a ⊓ orthHyperplane b`
for two distinct nonzero vectors `a, b`. -/
theorem exists_orthHyperplane_inf_eq {k : ℕ} {K : Submodule F (Fin k → F)}
    (hK : Module.finrank F K + 2 = k) :
    ∃ a b : Fin k → F, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ orthHyperplane a ⊓ orthHyperplane b = K := by
  have hdual : Module.finrank F (Submodule.euclideanDual K) = 2 := by
    have h := Submodule.finrank_add_finrank_euclideanDual K; rw [Fintype.card_fin] at h; omega
  let e := Module.finBasisOfFinrankEq F (Submodule.euclideanDual K) hdual
  let a : Fin k → F := (e 0).val; let b : Fin k → F := (e 1).val
  refine ⟨a, b, fun h ↦ e.ne_zero 0 (Subtype.ext h), fun h ↦ e.ne_zero 1 (Subtype.ext h),
    fun h ↦ Fin.zero_ne_one (e.injective (Subtype.ext h)), ?_⟩
  have hspan : Submodule.span F {a, b} = Submodule.euclideanDual K := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ by
      rcases hx with rfl | rfl <;> exact (e _).property) fun x hx ↦ ?_
    have hxmap : x ∈ (Submodule.span F (Set.range e)).map (Submodule.euclideanDual K).subtype :=
      ⟨⟨x, hx⟩, by rw [e.span_eq]; trivial, rfl⟩
    rw [Submodule.map_span] at hxmap
    have hset : (Submodule.euclideanDual K).subtype '' Set.range e = {a, b} := by
      ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
        fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
    rwa [hset] at hxmap
  ext v; rw [show K = Submodule.euclideanDual (Submodule.span F {a, b}) by
      rw [hspan, Submodule.euclideanDual_euclideanDual],
    Submodule.mem_inf, mem_orthHyperplane, mem_orthHyperplane, Submodule.mem_euclideanDual_span]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- Coordinate index type `Σ P, Fin (M P)` associated to a point multiset `M`. -/
abbrev PointMultiset.Coord {V : Type*} [AddCommGroup V] [Module F V] (M : PointMultiset F V) :
    Type _ := Σ P : Projectivization F V, Fin (M P)

/-- Cardinality of `M.Coord` equals `M.card`. -/
theorem PointMultiset.card_coord {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype (Projectivization F V)] (M : PointMultiset F V) : Fintype.card M.Coord = M.card := by
  rw [PointMultiset.card_eq_sum]
  change Fintype.card (Σ P : Projectivization F V, Fin (M P)) = _; rw [Fintype.card_sigma]; simp

/-- Evaluation linear map `(Fin k → F) →ₗ[F] (M.Coord → F)` sending `a` to
`⟨P, _⟩ ↦ a ⬝ᵥ P.rep`. -/
noncomputable def PointMultiset.evalLinearMap {k : ℕ} (M : PointMultiset F (Fin k → F)) :
    (Fin k → F) →ₗ[F] (M.Coord → F) where
  toFun a x := a ⬝ᵥ x.1.rep
  map_add' a b := by ext x; exact add_dotProduct a b x.1.rep
  map_smul' c a := by ext x; simp [smul_dotProduct]

theorem PointMultiset.evalLinearMap_def {k : ℕ} (M : PointMultiset F (Fin k → F)) :
    M.evalLinearMap = { toFun := fun a x ↦ a ⬝ᵥ x.1.rep
                        map_add' := fun a b ↦ by ext x; exact add_dotProduct a b x.1.rep
                        map_smul' := fun c a ↦ by ext x; simp [smul_dotProduct] } := rfl

@[simp, grind =] theorem PointMultiset.evalLinearMap_apply {k : ℕ}
    (M : PointMultiset F (Fin k → F)) (a : Fin k → F) (x : M.Coord) :
    M.evalLinearMap a x = a ⬝ᵥ x.1.rep := rfl

/-- The linear code `M.toLinearCode : LinearCode F M.Coord` associated to `M`. -/
noncomputable def PointMultiset.toLinearCode {k : ℕ} (M : PointMultiset F (Fin k → F)) :
    LinearCode F M.Coord := LinearMap.range M.evalLinearMap

theorem PointMultiset.toLinearCode_def {k : ℕ} (M : PointMultiset F (Fin k → F)) :
    M.toLinearCode = LinearMap.range M.evalLinearMap := rfl

@[simp, grind =] theorem PointMultiset.mem_toLinearCode {k : ℕ} (M : PointMultiset F (Fin k → F))
    {w : M.Coord → F} :
    w ∈ M.toLinearCode ↔ ∃ a : Fin k → F, M.evalLinearMap a = w := LinearMap.mem_range

/-- Reindexed linear code on `Fin M.card` obtained from `M.toLinearCode`. -/
noncomputable def PointMultiset.toFinLinearCode {k : ℕ} [Fintype (Projectivization F (Fin k → F))]
    (M : PointMultiset F (Fin k → F)) : LinearCode F (Fin M.card) :=
  reindex M.toLinearCode (Fintype.equivFinOfCardEq M.card_coord).symm

theorem PointMultiset.toFinLinearCode_def {k : ℕ} [Fintype (Projectivization F (Fin k → F))]
    (M : PointMultiset F (Fin k → F)) :
    M.toFinLinearCode = reindex M.toLinearCode (Fintype.equivFinOfCardEq M.card_coord).symm := rfl

/-- Exact Hamming weight identity:
`hammingNorm (M.evalLinearMap a) + M.evalSubspace (orthHyperplane a) = M.card`. -/
theorem PointMultiset.hammingNorm_evalLinearMap_add [DecidableEq F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] (M : PointMultiset F (Fin k → F)) (a : Fin k → F) :
    hammingNorm (M.evalLinearMap a) + M.evalSubspace (orthHyperplane a) = M.card := by
  classical
  rw [PointMultiset.evalSubspace_def, PointMultiset.card_eq_sum]
  have hnorm : hammingNorm (M.evalLinearMap a) =
      ∑ P : Projectivization F (Fin k → F), if P.submodule ≤ orthHyperplane a then 0 else M P := by
    change (Finset.univ.filter fun x : M.Coord ↦ a ⬝ᵥ x.1.rep ≠ 0).card = _
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hiff : P.submodule ≤ orthHyperplane a ↔ a ⬝ᵥ P.rep = 0 :=
      (rep_mem_iff_submodule_le P (orthHyperplane a)).symm
    by_cases hP : a ⬝ᵥ P.rep = 0 <;> simp [hiff, hP]
  rw [hnorm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega

/-- Codeword weight formula:
`hammingNorm (M.evalLinearMap a) = M.card - M.evalSubspace (orthHyperplane a)`. -/
theorem PointMultiset.hammingNorm_evalLinearMap [DecidableEq F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] (M : PointMultiset F (Fin k → F)) (a : Fin k → F) :
    hammingNorm (M.evalLinearMap a) = M.card - M.evalSubspace (orthHyperplane a) := by
  have := M.hammingNorm_evalLinearMap_add a; omega

/-- A point multiset `M` is spanning iff `M.evalLinearMap` is injective. -/
theorem PointMultiset.isSpanning_iff_injective_evalLinearMap {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] (M : PointMultiset F (Fin k → F)) :
    M.IsSpanning ↔ Function.Injective M.evalLinearMap := by
  classical
  rw [PointMultiset.isSpanning_iff, injective_iff_map_eq_zero]
  refine ⟨fun hspan a ha ↦ by_contra fun ha0 ↦ ?_, fun hinj H hdimH ↦ ?_⟩
  · have := hspan (orthHyperplane a)
      (by rw [Module.finrank_fin_fun]; exact finrank_orthHyperplane_add_one ha0)
    have hwt := M.hammingNorm_evalLinearMap_add a; rw [ha, hammingNorm_zero, zero_add] at hwt; omega
  · rw [Module.finrank_fin_fun] at hdimH; obtain ⟨a, ha0, rfl⟩ := exists_orthHyperplane_eq hdimH
    have := hammingNorm_pos_iff.mpr fun h0 ↦ ha0 (hinj a h0)
    have := M.hammingNorm_evalLinearMap_add a; omega

/-- When `M` is spanning, `M.toLinearCode` has dimension `k`. -/
theorem PointMultiset.finrank_toLinearCode {k : ℕ} [Fintype (Projectivization F (Fin k → F))]
    {M : PointMultiset F (Fin k → F)} (hM : M.IsSpanning) :
    Module.finrank F M.toLinearCode = k := by
  rw [PointMultiset.toLinearCode_def,
    LinearMap.finrank_range_of_inj ((M.isSpanning_iff_injective_evalLinearMap).mp hM),
    Module.finrank_fin_fun]

/-- When `M` is spanning, `M.toFinLinearCode` has dimension `k`. -/
theorem PointMultiset.finrank_toFinLinearCode {k : ℕ} [Fintype (Projectivization F (Fin k → F))]
    {M : PointMultiset F (Fin k → F)} (hM : M.IsSpanning) :
    Module.finrank F M.toFinLinearCode = k := by
  rw [PointMultiset.toFinLinearCode_def, finrank_reindex, M.finrank_toLinearCode hM]

/-- Every coordinate of `M.toLinearCode` is active (not identically zero). -/
theorem PointMultiset.exists_apply_ne_zero_of_coord {k : ℕ} (M : PointMultiset F (Fin k → F))
    (x : M.Coord) : ∃ c ∈ M.toLinearCode, c x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp x.1.rep_ne_zero
  exact ⟨M.evalLinearMap (Pi.single i 1), ⟨Pi.single i 1, rfl⟩, by
    simpa [PointMultiset.evalLinearMap_apply, single_dotProduct] using hi⟩

/-- Minimum-weight characterization for spanning multisets on `M.toLinearCode`. -/
theorem PointMultiset.forall_le_hammingNorm_toLinearCode_iff [DecidableEq F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] {M : PointMultiset F (Fin k → F)}
    (hM : M.IsSpanning) (d : ℕ) :
    (∀ c ∈ M.toLinearCode, c ≠ 0 → d ≤ hammingNorm c) ↔
      ∀ H : Submodule F (Fin k → F),
        Module.finrank F H + 1 = k → M.evalSubspace H + d ≤ M.card := by
  have hinj := M.isSpanning_iff_injective_evalLinearMap.mp hM
  refine ⟨fun hd H hdimH ↦ ?_, fun hH _ ⟨a, ha⟩ hne ↦ ?_⟩
  · obtain ⟨a, ha0, rfl⟩ := exists_orthHyperplane_eq hdimH
    have := hd _ ⟨a, rfl⟩ fun h0 ↦ ha0 (hinj (by simpa using h0))
    have := M.hammingNorm_evalLinearMap_add a; omega
  · subst ha
    have := hH (orthHyperplane a) (finrank_orthHyperplane_add_one fun h0 ↦ hne (by simp [h0]))
    have := M.hammingNorm_evalLinearMap_add a; omega

/-- Minimum-weight characterization transferred to `M.toFinLinearCode`. -/
theorem PointMultiset.forall_le_hammingNorm_toFinLinearCode_iff [DecidableEq F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] {M : PointMultiset F (Fin k → F)}
    (hM : M.IsSpanning) (d : ℕ) :
    (∀ c ∈ M.toFinLinearCode, c ≠ 0 → d ≤ hammingNorm c) ↔
      ∀ H : Submodule F (Fin k → F),
        Module.finrank F H + 1 = k → M.evalSubspace H + d ≤ M.card := by
  rw [← M.forall_le_hammingNorm_toLinearCode_iff hM d]
  let e := (Fintype.equivFinOfCardEq M.card_coord).symm
  refine ⟨fun h c hc hc0 ↦ ?_, fun h c' hc' hc0' ↦ ?_⟩
  · have hc' : c ∘ e ∈ M.toFinLinearCode := by
      rw [PointMultiset.toFinLinearCode_def, mem_reindex]; exact ⟨c, hc, fun _ ↦ rfl⟩
    have hc0' : c ∘ e ≠ 0 := fun h0 ↦ hc0 (funext fun x ↦ by simpa using congrFun h0 (e.symm x))
    simpa [Equiv.hammingNorm_comp] using h (c ∘ e) hc' hc0'
  · obtain ⟨c, hc, hce⟩ := mem_reindex.mp hc'
    have hc'eq : c' = c ∘ e := funext fun j ↦ (hce j).symm
    rw [hc'eq, Equiv.hammingNorm_comp]; exact h c hc fun h0 ↦ hc0' (by rw [hc'eq, h0]; rfl)

/-- Over `ZMod 2`, every projective point `P` has unique nonzero representative `P.rep`. -/
theorem rep_eq_of_mk_eq_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v : V} (hv : v ≠ 0) {P : Projectivization (ZMod 2) V}
    (hmk : Projectivization.mk (ZMod 2) v hv = P) : P.rep = v := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v hv
  have hu1 : (u : ZMod 2) = 1 := by
    have hne : (u : ZMod 2) ≠ 0 := u.ne_zero
    generalize (u : ZMod 2) = a at hne; fin_cases a <;> [exact absurd rfl hne; rfl]
  rw [hmk] at hu; simpa [Units.smul_def, hu1] using hu.symm

/-- Column multiset of a matrix `G : Matrix (Fin k) ι F`. -/
noncomputable def multisetOfCols {k : ℕ} {ι : Type*} [Fintype ι] (G : Matrix (Fin k) ι F) :
    PointMultiset F (Fin k → F) := by
  classical exact fun P ↦ (Finset.univ.filter fun j : ι ↦
    ∃ h : G.col j ≠ 0, Projectivization.mk F (G.col j) h = P).card

theorem multisetOfCols_def {k : ℕ} {ι : Type*} [Fintype ι] (G : Matrix (Fin k) ι F)
    (P : Projectivization F (Fin k → F)) :
    multisetOfCols G P = by
      classical exact (Finset.univ.filter fun j : ι ↦
        ∃ h : G.col j ≠ 0, Projectivization.mk F (G.col j) h = P).card := rfl

/-- Converse binary correspondence: every full-length binary linear code of dimension `k`
corresponds to a spanning `PointMultiset (ZMod 2) (Fin k → ZMod 2)` of cardinality `n` whose
associated code is permutation-equivalent to `C`. -/
theorem exists_pointMultiset_of_binary_linearCode {n k : ℕ}
    [Fintype (Projectivization (ZMod 2) (Fin k → ZMod 2))]
    (C : LinearCode (ZMod 2) (Fin n)) (hk : Module.finrank (ZMod 2) C = k)
    (hfull : ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0) :
    ∃ M : PointMultiset (ZMod 2) (Fin k → ZMod 2),
      M.IsSpanning ∧ M.card = n ∧ IsPermutationEquivalent C M.toLinearCode ∧
      (C.IsSelfOrthogonal ↔ M.toLinearCode.IsSelfOrthogonal) ∧
      (∀ w, (C : Set (Fin n → ZMod 2)).weightDistribution w =
        (M.toLinearCode : Set (M.Coord → ZMod 2)).weightDistribution w) := by
  classical
  let b := Module.finBasisOfFinrankEq (ZMod 2) C hk
  let G : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of fun r ↦ (b r : Fin n → ZMod 2)
  have hGgen : G.generatedBy = C :=
    (LinearCode.isGeneratorMatrix_def C G).mp (LinearCode.isGeneratorMatrix_of_basis b)
  have hcol : ∀ j : Fin n, G.col j ≠ 0 := fun j hj0 ↦ by
    obtain ⟨c, hc, hcj⟩ := hfull j
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hGgen.symm ▸ hc)
    exact hcj (by change a ⬝ᵥ G.col j = 0; rw [hj0, dotProduct_zero])
  let M := multisetOfCols G
  let fiber : Projectivization (ZMod 2) (Fin k → ZMod 2) → Finset (Fin n) := fun P ↦
    Finset.univ.filter fun j ↦ ∃ h : G.col j ≠ 0, Projectivization.mk (ZMod 2) (G.col j) h = P
  have hM_eq : ∀ P, M P = (fiber P).card := fun P ↦ by
    rw [show M P = multisetOfCols G P from rfl, multisetOfCols_def]; congr 1; ext j; simp [fiber]
  let ef : ∀ P, fiber P ≃ Fin (M P) := fun P ↦ Fintype.equivFinOfCardEq (by simp [hM_eq])
  let σ : Fin n ≃ M.Coord :=
    { toFun := fun j ↦ let P := Projectivization.mk (ZMod 2) (G.col j) (hcol j)
        ⟨P, ef P ⟨j, by simp [fiber, P, hcol j]⟩⟩
      invFun := fun x ↦ ((ef x.1).symm x.2).val
      left_inv := fun _ ↦ by simp
      right_inv := fun ⟨P, idx⟩ ↦ by
        set j : Fin n := ((ef P).symm idx).val
        obtain ⟨_, hmk⟩ := (Finset.mem_filter.mp ((ef P).symm idx).property).2
        have haux : ∀ (Q : Projectivization (ZMod 2) (Fin k → ZMod 2)) (_ : Q = P)
            (hm : j ∈ fiber Q), (⟨Q, ef Q ⟨j, hm⟩⟩ : M.Coord) = ⟨P, idx⟩ := by
          rintro _ rfl hm; simp [j]
        exact haux _ hmk _ }
  have hvecMul : ∀ a : Fin k → ZMod 2,
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm (a ᵥ* G) = M.evalLinearMap a := fun a ↦ by
    ext ⟨P, idx⟩; obtain ⟨hcolj, hmk⟩ := (Finset.mem_filter.mp ((ef P).symm idx).property).2
    change (a ᵥ* G) ((ef P).symm idx).val = a ⬝ᵥ P.rep
    rw [rep_eq_of_mk_eq_zmod_two hcolj hmk]; rfl
  have hperm : IsPermutationEquivalent C M.toLinearCode := by
    rw [isPermutationEquivalent_iff]; refine ⟨σ, ?_⟩; ext w
    rw [Submodule.mem_map_equiv, PointMultiset.mem_toLinearCode, ← hGgen,
      Matrix.mem_generatedBy_iff]
    exact exists_congr fun a ↦ by rw [LinearEquiv.eq_symm_apply, hvecMul a]
  have hspan : M.IsSpanning := by
    rw [M.isSpanning_iff_injective_evalLinearMap]
    have hker : Module.finrank (ZMod 2) (LinearMap.ker M.evalLinearMap) = 0 := by
      have h := M.evalLinearMap.finrank_range_add_finrank_ker
      rw [← PointMultiset.toLinearCode_def, ← hperm.finrank_eq, hk, Module.finrank_fin_fun] at h
      omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  exact ⟨M, hspan, by rw [← M.card_coord, ← Fintype.card_congr σ, Fintype.card_fin], hperm,
    hperm.isSelfOrthogonal_iff, fun w ↦ hperm.weightDistribution_eq w⟩

end MultisetCodeCorrespondence

/-! ### Geometric self-orthogonality and double-point subtraction -/

section GeometricSelfOrthogonality

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype (Projectivization (ZMod 2) V)]

/-- A binary premultiset `M` is *geometrically self-orthogonal* (`IsGeomSO`) if
`M(H) ≡ M.card [ZMOD 2]` for every hyperplane `H` and codimension-2 subspace `K`. -/
def Premultiset.IsGeomSO (M : Premultiset (ZMod 2) V) : Prop :=
  (∀ H : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V →
        M.evalSubspace H ≡ M.card [ZMOD 2]) ∧
    (∀ K : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) K + 2 = Module.finrank (ZMod 2) V →
        M.evalSubspace K ≡ M.card [ZMOD 2])

theorem Premultiset.isGeomSO_def (M : Premultiset (ZMod 2) V) :
    M.IsGeomSO =
      ((∀ H : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V →
            M.evalSubspace H ≡ M.card [ZMOD 2]) ∧
        (∀ K : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) K + 2 = Module.finrank (ZMod 2) V →
            M.evalSubspace K ≡ M.card [ZMOD 2])) := rfl

@[simp, grind =] theorem Premultiset.isGeomSO_iff {M : Premultiset (ZMod 2) V} :
    M.IsGeomSO ↔
      (∀ H : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) V →
            M.evalSubspace H ≡ M.card [ZMOD 2]) ∧
        (∀ K : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) K + 2 = Module.finrank (ZMod 2) V →
            M.evalSubspace K ≡ M.card [ZMOD 2]) := Iff.rfl

/-- Every even multiple `2 • M` of any binary premultiset is geometrically self-orthogonal. -/
theorem Premultiset.isGeomSO_two_smul (M : Premultiset (ZMod 2) V) :
    Premultiset.IsGeomSO ((2 : ℤ) • M) := by
  rw [Premultiset.isGeomSO_iff]; refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
  · rw [Premultiset.card_def, Premultiset.evalSubspace_zsmul, Premultiset.evalSubspace_zsmul,
      Int.ModEq]; omega

theorem Premultiset.isGeomSO_zero : Premultiset.IsGeomSO (0 : Premultiset (ZMod 2) V) := by
  rw [Premultiset.isGeomSO_iff]; exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Sum of two geometrically self-orthogonal premultisets is geometrically self-orthogonal. -/
theorem Premultiset.IsGeomSO.add {M₁ M₂ : Premultiset (ZMod 2) V}
    (h₁ : M₁.IsGeomSO) (h₂ : M₂.IsGeomSO) : (M₁ + M₂).IsGeomSO := by
  rw [Premultiset.isGeomSO_iff] at h₁ h₂ ⊢
  refine ⟨fun H hH ↦ ?_, fun K hK ↦ ?_⟩
  · simpa only [Premultiset.card_def, Premultiset.evalSubspace_add] using
      (h₁.1 H hH).add (h₂.1 H hH)
  · simpa only [Premultiset.card_def, Premultiset.evalSubspace_add] using
      (h₁.2 K hK).add (h₂.2 K hK)

/-- Difference of two geometrically self-orthogonal premultisets is geometrically SO. -/
theorem Premultiset.IsGeomSO.sub {M₁ M₂ : Premultiset (ZMod 2) V}
    (h₁ : M₁.IsGeomSO) (h₂ : M₂.IsGeomSO) : (M₁ - M₂).IsGeomSO := by
  rw [Premultiset.isGeomSO_iff] at h₁ h₂ ⊢
  refine ⟨fun H hH ↦ ?_, fun K hK ↦ ?_⟩
  · simpa only [Premultiset.card_def, Premultiset.evalSubspace_sub] using
      (h₁.1 H hH).sub (h₂.1 H hH)
  · simpa only [Premultiset.card_def, Premultiset.evalSubspace_sub] using
      (h₁.2 K hK).sub (h₂.2 K hK)

/-- Integer scalar multiple of a geometrically self-orthogonal premultiset is geometrically SO. -/
theorem Premultiset.IsGeomSO.zsmul {M : Premultiset (ZMod 2) V} (h : M.IsGeomSO) (z : ℤ) :
    (z • M).IsGeomSO := by
  rw [Premultiset.isGeomSO_iff] at h ⊢
  refine ⟨fun H hH ↦ ?_, fun K hK ↦ ?_⟩
  · simpa only [Premultiset.card_def, Premultiset.evalSubspace_zsmul] using (h.1 H hH).mul_left z
  · simpa only [Premultiset.card_def, Premultiset.evalSubspace_zsmul] using (h.2 K hK).mul_left z

/-- Shift invariance: if `M₁` is geometrically SO, then `M₁ + M₂` is geometrically SO iff `M₂`. -/
theorem Premultiset.isGeomSO_add_iff_right {M₁ M₂ : Premultiset (ZMod 2) V} (h₁ : M₁.IsGeomSO) :
    (M₁ + M₂).IsGeomSO ↔ M₂.IsGeomSO :=
  ⟨fun h12 ↦ by rw [show M₂ = (M₁ + M₂) - M₁ by abel]; exact h12.sub h₁, fun h₂ ↦ h₁.add h₂⟩

/-- The indicator of any subspace `S` of dimension `0` or `≥ 3` is geometrically SO. -/
theorem isGeomSO_subspaceIndicator [FiniteDimensional (ZMod 2) V] (S : Submodule (ZMod 2) V)
    (hS : Module.finrank (ZMod 2) S = 0 ∨ 3 ≤ Module.finrank (ZMod 2) S) :
    (subspaceIndicator S).toPremultiset.IsGeomSO := by
  have hodd : ∀ m : ℕ, 1 ≤ m → ((2 ^ m - 1 : ℕ) : ℤ) ≡ 1 [ZMOD 2] := fun m hm ↦ by
    have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega); rw [Int.ModEq]; omega
  rcases hS with h0 | h3
  · have hbot := Submodule.finrank_eq_zero.mp h0; subst hbot
    rw [show (subspaceIndicator (⊥ : Submodule (ZMod 2) V)).toPremultiset = 0 by ext P; simp]
    exact Premultiset.isGeomSO_zero
  · have hsub : ∀ T : Submodule (ZMod 2) V,
        Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) T + 2 →
        (subspaceIndicator S).toPremultiset.evalSubspace T ≡
          (subspaceIndicator S).toPremultiset.card [ZMOD 2] := fun T hT ↦ by
      rw [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_card,
        evalSubspace_subspaceIndicator_zmod_two, card_subspaceIndicator_zmod_two]
      have := Submodule.finrank_sup_add_finrank_inf_eq T S; have := Submodule.finrank_le (T ⊔ S)
      exact (hodd _ (by omega)).trans (hodd _ (by omega)).symm
    exact ⟨fun H hH ↦ hsub H (by omega), fun K hK ↦ hsub K (by omega)⟩

end GeometricSelfOrthogonality

section GeometricSOEquiv

private lemma card_support_inter_evalLinearMap {k : ℕ}
    [Fintype (Projectivization (ZMod 2) (Fin k → ZMod 2))]
    (M : PointMultiset (ZMod 2) (Fin k → ZMod 2)) (a b : Fin k → ZMod 2) :
    (Finset.univ.filter fun x : M.Coord ↦
        M.evalLinearMap a x ≠ 0 ∧ M.evalLinearMap b x ≠ 0).card +
      M.evalSubspace (orthHyperplane a) + M.evalSubspace (orthHyperplane b) =
    M.card + M.evalSubspace (orthHyperplane a ⊓ orthHyperplane b) := by
  classical
  have h1 : (Finset.univ.filter fun x : M.Coord ↦
        M.evalLinearMap a x ≠ 0 ∧ M.evalLinearMap b x ≠ 0).card =
      ∑ P : Projectivization (ZMod 2) (Fin k → ZMod 2),
        if ¬ P.submodule ≤ orthHyperplane a ∧ ¬ P.submodule ≤ orthHyperplane b then M P else 0 := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have ha := (rep_mem_iff_submodule_le P (orthHyperplane a)).symm
    have hb := (rep_mem_iff_submodule_le P (orthHyperplane b)).symm
    by_cases h1 : a ⬝ᵥ P.rep = 0 <;> by_cases h2 : b ⬝ᵥ P.rep = 0 <;> simp [ha, hb, h1, h2]
  rw [h1, PointMultiset.evalSubspace_def, PointMultiset.evalSubspace_def,
    PointMultiset.card_eq_sum, PointMultiset.evalSubspace_def,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases ha : P.submodule ≤ orthHyperplane a <;> by_cases hb : P.submodule ≤ orthHyperplane b <;>
    simp [ha, hb]

/-- **Geometric characterization of binary self-orthogonality**:
for any `k: ℕ` and `M: PointMultiset (ZMod 2) (Fin k → ZMod 2)` (not necessarily spanning),
`M.toLinearCode` is self-orthogonal iff `M.toPremultiset.IsGeomSO`. -/
theorem PointMultiset.isSelfOrthogonal_toLinearCode_iff_isGeomSO {k : ℕ}
    [Fintype (Projectivization (ZMod 2) (Fin k → ZMod 2))]
    (M : PointMultiset (ZMod 2) (Fin k → ZMod 2)) :
    M.toLinearCode.IsSelfOrthogonal ↔ M.toPremultiset.IsGeomSO := by
  rw [Submodule.isSelfOrthogonal_iff, Premultiset.isGeomSO_iff]
  constructor
  · intro hso
    have hH : ∀ H : Submodule (ZMod 2) (Fin k → ZMod 2),
        Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) (Fin k → ZMod 2) →
          M.toPremultiset.evalSubspace H ≡ M.toPremultiset.card [ZMOD 2] := fun H hdimH ↦ by
      rw [Module.finrank_fin_fun] at hdimH; obtain ⟨a, _, rfl⟩ := exists_orthHyperplane_eq hdimH
      have hdot := hso _ ⟨a, rfl⟩ _ ⟨a, rfl⟩
      rw [dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff] at hdot
      have := M.hammingNorm_evalLinearMap_add a
      rw [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_card, Int.ModEq]
      omega
    refine ⟨hH, fun K hdimK ↦ ?_⟩
    rw [Module.finrank_fin_fun] at hdimK
    obtain ⟨a, b, ha0, hb0, -, rfl⟩ := exists_orthHyperplane_inf_eq hdimK
    have hdot := hso _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [dotProduct_eq_card_support_inter, ZMod.natCast_eq_zero_iff] at hdot
    have := card_support_inter_evalLinearMap M a b
    have hHa := hH (orthHyperplane a)
      (by rw [Module.finrank_fin_fun]; exact finrank_orthHyperplane_add_one ha0)
    have hHb := hH (orthHyperplane b)
      (by rw [Module.finrank_fin_fun]; exact finrank_orthHyperplane_add_one hb0)
    rw [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_card,
      Int.ModEq] at hHa hHb ⊢; omega
  · rintro ⟨hH, hK⟩ _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    by_cases ha0 : a = 0; · simp [ha0]
    by_cases hb0 : b = 0; · simp [hb0]
    by_cases hab : a = b
    · subst hab; rw [dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff]
      have hHa := hH (orthHyperplane a)
        (by rw [Module.finrank_fin_fun]; exact finrank_orthHyperplane_add_one ha0)
      have := M.hammingNorm_evalLinearMap_add a
      rw [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_card,
        Int.ModEq] at hHa; omega
    · have hda := finrank_orthHyperplane_add_one ha0; have hdb := finrank_orthHyperplane_add_one hb0
      have hneq : orthHyperplane a ≠ orthHyperplane b := fun heq ↦ by
        have hda_dim : Module.finrank (ZMod 2) (Submodule.euclideanDual (orthHyperplane a)) = 1 :=
          by have := Submodule.finrank_add_finrank_euclideanDual (orthHyperplane a)
             rw [Fintype.card_fin] at this; omega
        have hspan : Submodule.span (ZMod 2) {a} = Submodule.euclideanDual (orthHyperplane a) :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
              (Submodule.mem_euclideanDual.mpr fun v hv ↦ by rw [dotProduct_comm]; exact hv)))
            (by rw [finrank_span_singleton ha0, hda_dim])
        have hb_mem : b ∈ Submodule.span (ZMod 2) {a} := by
          rw [hspan, heq]; exact Submodule.mem_euclideanDual.mpr fun v hv ↦ by
            rw [dotProduct_comm]; exact hv
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb_mem
        rcases eq_or_ne c 0 with rfl | hc0
        · exact hb0 (by simpa using hc.symm)
        · have hc1 : c = 1 := by fin_cases c <;> [exact absurd rfl hc0; rfl]
          exact hab (by simpa [hc1] using hc)
      have hsup := sup_eq_top_of_hyperplane_ne
        (by rw [Module.finrank_fin_fun]; exact hda) (by rw [Module.finrank_fin_fun]; exact hdb) hneq
      have hdimK : Module.finrank (ZMod 2) ↥(orthHyperplane a ⊓ orthHyperplane b) + 2 =
          Module.finrank (ZMod 2) (Fin k → ZMod 2) := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
          (orthHyperplane a) (orthHyperplane b)
        rw [hsup, finrank_top, Module.finrank_fin_fun] at hgrass
        rw [Module.finrank_fin_fun]; omega
      have hHa := hH (orthHyperplane a) (by rw [Module.finrank_fin_fun]; exact hda)
      have hHb := hH (orthHyperplane b) (by rw [Module.finrank_fin_fun]; exact hdb)
      have hKab := hK (orthHyperplane a ⊓ orthHyperplane b) hdimK
      have := card_support_inter_evalLinearMap M a b
      rw [dotProduct_eq_card_support_inter, ZMod.natCast_eq_zero_iff]
      rw [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_card,
        Int.ModEq] at hHa hHb hKab; omega

/-- **Double-point subtraction**: removing multiplicity
`2` from a point `P` with `3 ≤ M P` in a spanning binary SO multiset preserves spanning and
`IsGeomSO`, decreases cardinality by `2`, and lowers the minimum-distance bound by at most `2`. -/
theorem PointMultiset.minus_double_point {k d : ℕ}
    [Fintype (Projectivization (ZMod 2) (Fin k → ZMod 2))]
    [DecidableEq (Projectivization (ZMod 2) (Fin k → ZMod 2))]
    {M : PointMultiset (ZMod 2) (Fin k → ZMod 2)}
    (hspan : M.IsSpanning) (hso : M.toPremultiset.IsGeomSO)
    (hd : ∀ H : Submodule (ZMod 2) (Fin k → ZMod 2),
      Module.finrank (ZMod 2) H + 1 = k → M.evalSubspace H + d ≤ M.card)
    {P : Projectivization (ZMod 2) (Fin k → ZMod 2)} (hMP : 3 ≤ M P) :
    let M' : PointMultiset (ZMod 2) (Fin k → ZMod 2) := Function.update M P (M P - 2)
    M'.IsSpanning ∧ M'.toPremultiset.IsGeomSO ∧ M'.card + 2 = M.card ∧
      (∀ H : Submodule (ZMod 2) (Fin k → ZMod 2),
        Module.finrank (ZMod 2) H + 1 = k → M'.evalSubspace H + (d - 2) ≤ M'.card) := by
  classical
  intro M'
  have hpre : M'.toPremultiset =
      M.toPremultiset - (2 : ℤ) • (subspaceIndicator P.submodule).toPremultiset := by
    ext Q
    simp only [M', PointMultiset.toPremultiset_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      subspaceIndicator_apply, Function.update_apply]
    by_cases hQP : Q = P
    · subst hQP; simp only [↓reduceIte, le_refl, Nat.cast_one, mul_one]; omega
    · have hnotle : ¬ Q.submodule ≤ P.submodule := fun hle ↦
        hQP (Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq hle
          (by rw [Q.finrank_submodule, P.finrank_submodule])))
      simp [hQP, hnotle]
  have heval' : ∀ S : Submodule (ZMod 2) (Fin k → ZMod 2),
      M'.evalSubspace S + (if P.submodule ≤ S then 2 else 0) = M.evalSubspace S := fun S ↦ by
    have h1 : M'.toPremultiset.evalSubspace S =
        M.toPremultiset.evalSubspace S - if P.submodule ≤ S then 2 else 0 := by
      rw [hpre, Premultiset.evalSubspace_sub, Premultiset.evalSubspace_zsmul,
        PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_evalSubspace,
        evalSubspace_subspaceIndicator_zmod_two]
      by_cases hPS : P.submodule ≤ S
      · rw [inf_eq_right.mpr hPS, P.finrank_submodule]; simp [hPS]
      · rw [inf_point_eq_bot_of_not_le hPS, finrank_bot]; simp [hPS]
    rw [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_evalSubspace] at h1
    split_ifs at h1 ⊢ <;> omega
  have hcard' : M'.card + 2 = M.card := by
    have h := heval' ⊤; simp only [le_top, ↓reduceIte] at h; exact h
  have hspan' : M'.IsSpanning := by
    rw [M'.isSpanning_iff_span_support_eq_top]
    have hsupp : {v : Fin k → ZMod 2 | ∃ Q : Projectivization (ZMod 2) (Fin k → ZMod 2),
          0 < M' Q ∧ Q.rep = v} =
        {v : Fin k → ZMod 2 | ∃ Q : Projectivization (ZMod 2) (Fin k → ZMod 2),
          0 < M Q ∧ Q.rep = v} := by
      ext v; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun Q ↦ and_congr_left fun _ ↦ ?_
      simp only [M', Function.update_apply]
      by_cases hQP : Q = P
      · subst hQP; simp only [↓reduceIte]; omega
      · simp [hQP]
    rw [hsupp]; exact M.isSpanning_iff_span_support_eq_top.mp hspan
  refine ⟨hspan', by rw [hpre]; exact hso.sub (Premultiset.isGeomSO_two_smul _), hcard',
    fun H hdimH ↦ ?_⟩
  have := hd H hdimH; have h2 := heval' H; have := M'.evalSubspace_le_card H
  split_ifs at h2 <;> omega

end GeometricSOEquiv

/-! ### Solomon–Stiffler construction, hyperplane insertion, and Beutelspacher–Bu partition -/

section SolomonStiffler

variable {F : Type*} [Field F]

/-- The Solomon–Stiffler multiset of points `σ χ_V - ∑ j, χ_{S j}` in `PG(k - 1, F)`. -/
noncomputable def solomonStifflerMultiset {k l : ℕ} (σ : ℕ)
    (S : Fin l → Submodule F (Fin k → F)) : PointMultiset F (Fin k → F) := by
  classical exact fun P ↦ σ - (Finset.univ.filter fun j : Fin l ↦ P.submodule ≤ S j).card

theorem solomonStifflerMultiset_def {k l : ℕ} (σ : ℕ) (S : Fin l → Submodule F (Fin k → F))
    (P : Projectivization F (Fin k → F)) :
    solomonStifflerMultiset σ S P = by
      classical exact σ - (Finset.univ.filter fun j : Fin l ↦ P.submodule ≤ S j).card := rfl

/-- Additive evaluation formula for `solomonStifflerMultiset σ S` on any subspace `H`. -/
theorem evalSubspace_solomonStifflerMultiset_add {k l : ℕ}
    [Fintype (Projectivization F (Fin k → F))] {σ : ℕ} {S : Fin l → Submodule F (Fin k → F)}
    (hcover : ∀ P : Projectivization F (Fin k → F),
      (by classical exact (Finset.univ.filter fun j : Fin l ↦ P.submodule ≤ S j).card) ≤ σ)
    (H : Submodule F (Fin k → F)) :
    (solomonStifflerMultiset σ S).evalSubspace H +
        ∑ j : Fin l, (subspaceIndicator (S j)).evalSubspace H =
      σ * (subspaceIndicator (⊤ : Submodule F (Fin k → F))).evalSubspace H := by
  classical
  simp_rw [PointMultiset.evalSubspace_def]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases hPH : P.submodule ≤ H
  · simp only [hPH, ↓reduceIte, subspaceIndicator_top, mul_one, solomonStifflerMultiset_def]
    have hsumj : (∑ j : Fin l, subspaceIndicator (S j) P) =
        (Finset.univ.filter fun j : Fin l ↦ P.submodule ≤ S j).card := by
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j _ ↦ subspaceIndicator_apply (S j) P
    rw [hsumj]; exact Nat.sub_add_cancel (hcover P)
  · simp [hPH]

/-- Exact cardinality of `solomonStifflerMultiset σ S` in additive form. -/
theorem card_solomonStifflerMultiset [Fintype F] {k l : ℕ}
    [Fintype (Projectivization F (Fin k → F))] {σ : ℕ} {S : Fin l → Submodule F (Fin k → F)}
    (hcover : ∀ P : Projectivization F (Fin k → F),
      (by classical exact (Finset.univ.filter fun j : Fin l ↦ P.submodule ≤ S j).card) ≤ σ) :
    (solomonStifflerMultiset σ S).card +
        ∑ j : Fin l, ∑ i ∈ Finset.range (Module.finrank F (S j)), Fintype.card F ^ i =
      σ * ∑ i ∈ Finset.range k, Fintype.card F ^ i := by
  have h := evalSubspace_solomonStifflerMultiset_add hcover ⊤
  rw [← PointMultiset.card_def, ← PointMultiset.card_def, card_subspaceIndicator, finrank_top,
    Module.finrank_fin_fun] at h
  simp_rw [← PointMultiset.card_def, card_subspaceIndicator] at h; exact h

/-- **Solomon–Stiffler hyperplane weight bound**:
for `1 ≤ k`, if `1 ≤ finrank F (S j)` for all `j`, then
`σ * q ^ (k - 1) ≤ (M.card - M.evalSubspace H) + ∑ j, q ^ (finrank F (S j) - 1)`. -/
theorem le_card_sub_evalSubspace_solomonStifflerMultiset [Fintype F] {k l : ℕ} (hk : 1 ≤ k)
    [Fintype (Projectivization F (Fin k → F))] {σ : ℕ} {S : Fin l → Submodule F (Fin k → F)}
    (hcover : ∀ P : Projectivization F (Fin k → F),
      (by classical exact (Finset.univ.filter fun j : Fin l ↦ P.submodule ≤ S j).card) ≤ σ)
    (hS : ∀ j : Fin l, 1 ≤ Module.finrank F (S j))
    {H : Submodule F (Fin k → F)} (hH : Module.finrank F H + 1 = k) :
    σ * Fintype.card F ^ (k - 1) ≤
      ((solomonStifflerMultiset σ S).card - (solomonStifflerMultiset σ S).evalSubspace H) +
        ∑ j : Fin l, Fintype.card F ^ (Module.finrank F (S j) - 1) := by
  have htop := evalSubspace_solomonStifflerMultiset_add hcover ⊤
  have hsub := evalSubspace_solomonStifflerMultiset_add hcover H
  have hHtop : (subspaceIndicator (⊤ : Submodule F (Fin k → F))).evalSubspace ⊤ =
      (subspaceIndicator (⊤ : Submodule F (Fin k → F))).evalSubspace H +
        Fintype.card F ^ (k - 1) := by
    rw [evalSubspace_subspaceIndicator, evalSubspace_subspaceIndicator, top_inf_eq, inf_top_eq,
      finrank_top, Module.finrank_fin_fun, show Module.finrank F H = k - 1 by omega,
      show k = (k - 1) + 1 by omega, Finset.sum_range_succ]; simp
  have hSdiff : ∀ j : Fin l, (subspaceIndicator (S j)).evalSubspace ⊤ ≤
      (subspaceIndicator (S j)).evalSubspace H + Fintype.card F ^ (Module.finrank F (S j) - 1) := by
    intro j; rw [evalSubspace_subspaceIndicator, evalSubspace_subspaceIndicator, top_inf_eq]
    have := Submodule.finrank_sup_add_finrank_inf_eq H (S j)
    have hsup : Module.finrank F ↥(H ⊔ S j) ≤ k := by
      have := Submodule.finrank_le (H ⊔ S j); rwa [Module.finrank_fin_fun] at this
    have : ∑ i ∈ Finset.range (Module.finrank F (S j) - 1), Fintype.card F ^ i ≤
        ∑ i ∈ Finset.range (Module.finrank F ↥(H ⊓ S j)), Fintype.card F ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have : ∑ i ∈ Finset.range (Module.finrank F (S j)), Fintype.card F ^ i =
        (∑ i ∈ Finset.range (Module.finrank F (S j) - 1), Fintype.card F ^ i) +
          Fintype.card F ^ (Module.finrank F (S j) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (hS j), Finset.sum_range_succ]
    omega
  have : ∑ j : Fin l, (subspaceIndicator (S j)).evalSubspace ⊤ ≤
      (∑ j : Fin l, (subspaceIndicator (S j)).evalSubspace H) +
        ∑ j : Fin l, Fintype.card F ^ (Module.finrank F (S j) - 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ hSdiff j
  have := (solomonStifflerMultiset σ S).evalSubspace_le_card H
  rw [← PointMultiset.card_def] at htop; rw [hHtop, mul_add] at htop; omega

/-- Spanning criterion for `solomonStifflerMultiset σ S`. -/
theorem isSpanning_solomonStifflerMultiset [Fintype F] {k l : ℕ} (hk : 1 ≤ k)
    [Fintype (Projectivization F (Fin k → F))] {σ : ℕ} {S : Fin l → Submodule F (Fin k → F)}
    (hcover : ∀ P : Projectivization F (Fin k → F),
      (by classical exact (Finset.univ.filter fun j : Fin l ↦ P.submodule ≤ S j).card) ≤ σ)
    (hS : ∀ j : Fin l, 1 ≤ Module.finrank F (S j))
    (hpos : ∑ j : Fin l, Fintype.card F ^ (Module.finrank F (S j) - 1) <
      σ * Fintype.card F ^ (k - 1)) :
    (solomonStifflerMultiset σ S).IsSpanning := by
  rw [PointMultiset.isSpanning_iff]; intro H hH; rw [Module.finrank_fin_fun] at hH
  have := le_card_sub_evalSubspace_solomonStifflerMultiset hk hcover hS hH
  have := (solomonStifflerMultiset σ S).evalSubspace_le_card H; omega

/-- Over `ZMod 2`, `solomonStifflerMultiset σ S` is `IsGeomSO` whenever `3 ≤ k` and every
deleted subspace `S j` has dimension `0` or `≥ 3`. -/
theorem isGeomSO_solomonStifflerMultiset {k l : ℕ} (hk : 3 ≤ k)
    [Fintype (Projectivization (ZMod 2) (Fin k → ZMod 2))]
    {σ : ℕ} {S : Fin l → Submodule (ZMod 2) (Fin k → ZMod 2)}
    (hcover : ∀ P : Projectivization (ZMod 2) (Fin k → ZMod 2),
      (by classical exact (Finset.univ.filter fun j : Fin l ↦ P.submodule ≤ S j).card) ≤ σ)
    (hS : ∀ j : Fin l, Module.finrank (ZMod 2) (S j) = 0 ∨ 3 ≤ Module.finrank (ZMod 2) (S j)) :
    (solomonStifflerMultiset σ S).toPremultiset.IsGeomSO := by
  classical
  have hpre : (solomonStifflerMultiset σ S).toPremultiset =
      (σ : ℤ) • (subspaceIndicator (⊤ : Submodule (ZMod 2) (Fin k → ZMod 2))).toPremultiset -
        ∑ j : Fin l, (subspaceIndicator (S j)).toPremultiset := by
    ext P
    simp only [PointMultiset.toPremultiset_apply, solomonStifflerMultiset_def, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, subspaceIndicator_top, Nat.cast_one, mul_one]
    have hsumj : (∑ j : Fin l, (subspaceIndicator (S j) P : ℤ)) =
        ((Finset.univ.filter fun j : Fin l ↦ P.submodule ≤ S j).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [subspaceIndicator_apply]
    rw [hsumj]; have := hcover P; omega
  rw [hpre]
  have htop_so := isGeomSO_subspaceIndicator (⊤ : Submodule (ZMod 2) (Fin k → ZMod 2))
    (Or.inr (by rw [finrank_top, Module.finrank_fin_fun]; exact hk))
  have hsum_so : ∀ s : Finset (Fin l),
      (∑ j ∈ s, (subspaceIndicator (S j)).toPremultiset).IsGeomSO := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact (isGeomSO_subspaceIndicator (S a) (hS a)).add ih
  exact (htop_so.zsmul σ).sub (hsum_so Finset.univ)

end SolomonStiffler

/-! ### Hyperplane embedding and binary self-orthogonal insertion -/

section HyperplaneInsertion

/-- Push forward a point multiset `M` along an injective linear map `f : U →ₗ[F] V`. -/
noncomputable def PointMultiset.embedHyperplane {F U V : Type*} [DivisionRing F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (f : U →ₗ[F] V) (hf : Function.Injective f) (M : PointMultiset F U) : PointMultiset F V := by
  classical exact fun P ↦
    if h : ∃ Q : Projectivization F U, Projectivization.map f hf Q = P then M h.choose else 0

theorem PointMultiset.embedHyperplane_def {F U V : Type*} [DivisionRing F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (f : U →ₗ[F] V) (hf : Function.Injective f) (M : PointMultiset F U)
    (P : Projectivization F V) :
    M.embedHyperplane f hf P = by
      classical exact
        if h : ∃ Q : Projectivization F U, Projectivization.map f hf Q = P then M h.choose else 0 :=
  rfl

@[simp, grind =] theorem PointMultiset.embedHyperplane_apply_map {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (f : U →ₗ[F] V) (hf : Function.Injective f) (M : PointMultiset F U)
    (Q : Projectivization F U) :
    M.embedHyperplane f hf (Projectivization.map f hf Q) = M Q := by
  classical
  rw [PointMultiset.embedHyperplane_def]
  have hex : ∃ Q' : Projectivization F U,
      Projectivization.map f hf Q' = Projectivization.map f hf Q := ⟨Q, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg M (Projectivization.map_injective f hf hex.choose_spec)

/-- Evaluating `M.embedHyperplane f hf` on `S` equals evaluating `M` on `S.comap f`. -/
theorem PointMultiset.evalSubspace_embedHyperplane {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [Fintype (Projectivization F U)] [Fintype (Projectivization F V)]
    (f : U →ₗ[F] V) (hf : Function.Injective f) (M : PointMultiset F U) (S : Submodule F V) :
    (M.embedHyperplane f hf).evalSubspace S = M.evalSubspace (S.comap f) := by
  classical
  rw [PointMultiset.evalSubspace_def, PointMultiset.evalSubspace_def]
  have hmap_le : ∀ Q : Projectivization F U,
      (Projectivization.map f hf Q).submodule ≤ S ↔ Q.submodule ≤ S.comap f := fun Q ↦ by
    induction Q using Projectivization.ind with | h u hu =>
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
  have hsub : (∑ P : Projectivization F V,
        if P.submodule ≤ S then M.embedHyperplane f hf P else 0) =
      ∑ P ∈ Finset.univ.image (Projectivization.map f hf),
        if P.submodule ≤ S then M.embedHyperplane f hf P else 0 := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun P _ hP ↦ ?_
    have hnot : ¬ ∃ Q : Projectivization F U, Projectivization.map f hf Q = P := by
      simpa [Finset.mem_image] using hP
    rw [PointMultiset.embedHyperplane_def]; simp [hnot]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Projectivization.map_injective f hf h)]
  exact Finset.sum_congr rfl fun Q _ ↦ by rw [M.embedHyperplane_apply_map f hf Q, hmap_le Q]

theorem PointMultiset.card_embedHyperplane {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [Fintype (Projectivization F U)] [Fintype (Projectivization F V)]
    (f : U →ₗ[F] V) (hf : Function.Injective f) (M : PointMultiset F U) :
    (M.embedHyperplane f hf).card = M.card := by
  rw [PointMultiset.card_def, PointMultiset.card_def, M.evalSubspace_embedHyperplane f hf,
    Submodule.comap_top]

/-- Pushing forward a binary geometrically self-orthogonal multiset `M'` along a linear injection
`f : U →ₗ[ZMod 2] V` preserves `IsGeomSO` (requiring `Even M'.card` when `finrank U = 1`). -/
theorem isGeomSO_embedHyperplane {U V : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) V]
    [Fintype (Projectivization (ZMod 2) U)] [Fintype (Projectivization (ZMod 2) V)]
    (f : U →ₗ[ZMod 2] V) (hf : Function.Injective f) {M' : PointMultiset (ZMod 2) U}
    (hso : M'.toPremultiset.IsGeomSO) (heven : Module.finrank (ZMod 2) U = 1 → Even M'.card) :
    (M'.embedHyperplane f hf).toPremultiset.IsGeomSO := by
  rw [Premultiset.isGeomSO_iff] at hso ⊢
  have hstep : ∀ S : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) S ≤ 2 →
      ((M'.embedHyperplane f hf).toPremultiset.evalSubspace S) ≡
        (M'.embedHyperplane f hf).toPremultiset.card [ZMOD 2] := fun S hS ↦ by
    rw [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_card,
      M'.evalSubspace_embedHyperplane f hf, M'.card_embedHyperplane f hf]
    have := Submodule.finrank_le (S.comap f)
    have hcodim : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) (S.comap f) +
        (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) S) := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) S
      have := Submodule.finrank_le (LinearMap.range f ⊔ S)
      have := LinearMap.finrank_range_of_inj hf; have := Submodule.finrank_le S
      have : Module.finrank (ZMod 2) (S.comap f) =
          Module.finrank (ZMod 2) ↥(LinearMap.range f ⊓ S) := by
        rw [← Submodule.map_comap_eq f S, (Submodule.equivMapOfInjective f hf _).finrank_eq]
      omega
    by_cases hU1 : Module.finrank (ZMod 2) U = 1
    · by_cases h0 : Module.finrank (ZMod 2) (S.comap f) = 0
      · rw [Submodule.finrank_eq_zero.mp h0, PointMultiset.evalSubspace_bot, Nat.cast_zero]
        obtain ⟨m, hm⟩ := heven hU1; rw [hm, Int.ModEq]; omega
      · rw [Submodule.eq_top_of_finrank_eq (by omega : Module.finrank (ZMod 2) (S.comap f) = _),
          ← PointMultiset.card_def]
    · by_cases h0 : Module.finrank (ZMod 2) (S.comap f) = Module.finrank (ZMod 2) U
      · rw [Submodule.eq_top_of_finrank_eq h0, ← PointMultiset.card_def]
      · by_cases h1 : Module.finrank (ZMod 2) (S.comap f) + 1 = Module.finrank (ZMod 2) U
        · simpa [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_card] using
            hso.1 (S.comap f) h1
        · simpa [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_card] using
            hso.2 (S.comap f) (by omega)
  exact ⟨fun H hH ↦ hstep H (by omega), fun K hK ↦ hstep K (by omega)⟩

/-- **Hyperplane insertion for binary self-orthogonal codes**:
embedding a binary SO multiset `M'` in `PG(k - 2, 2)` into a hyperplane `H₀` of weight `w` of a
spanning binary SO multiset `M` in `PG(k - 1, 2)` (`2 ≤ k`) yields a spanning binary SO multiset
and `[M.card + M'.card, k, min (d + d') w]_2` self-orthogonal linear code. -/
theorem exists_binary_so_insert {k d w d' : ℕ} (hk : 2 ≤ k)
    [Fintype (Projectivization (ZMod 2) (Fin k → ZMod 2))]
    [Fintype (Projectivization (ZMod 2) (Fin (k - 1) → ZMod 2))]
    {M : PointMultiset (ZMod 2) (Fin k → ZMod 2)}
    (hM_span : M.IsSpanning) (hM_so : M.toPremultiset.IsGeomSO)
    (hM_d : ∀ H : Submodule (ZMod 2) (Fin k → ZMod 2),
      Module.finrank (ZMod 2) H + 1 = k → M.evalSubspace H + d ≤ M.card)
    {H₀ : Submodule (ZMod 2) (Fin k → ZMod 2)} (hH₀ : Module.finrank (ZMod 2) H₀ + 1 = k)
    (hw : M.evalSubspace H₀ + w = M.card)
    {M' : PointMultiset (ZMod 2) (Fin (k - 1) → ZMod 2)}
    (hM'_so : M'.toPremultiset.IsGeomSO) (hM'_even : k = 2 → Even M'.card)
    (hM'_d : ∀ H' : Submodule (ZMod 2) (Fin (k - 1) → ZMod 2),
      Module.finrank (ZMod 2) H' + 1 = k - 1 → M'.evalSubspace H' + d' ≤ M'.card) :
    ∃ Mtilde : PointMultiset (ZMod 2) (Fin k → ZMod 2),
      Mtilde.IsSpanning ∧ Mtilde.toPremultiset.IsGeomSO ∧ Mtilde.card = M.card + M'.card ∧
      (∀ H : Submodule (ZMod 2) (Fin k → ZMod 2),
        Module.finrank (ZMod 2) H + 1 = k →
          Mtilde.evalSubspace H + min (d + d') w ≤ Mtilde.card) ∧
      ∃ C : LinearCode (ZMod 2) (Fin (M.card + M'.card)),
        Module.finrank (ZMod 2) C = k ∧ C.IsSelfOrthogonal ∧
        ∀ c ∈ C, c ≠ 0 → min (d + d') w ≤ hammingNorm c := by
  let e := (Module.finBasisOfFinrankEq (ZMod 2) H₀ (by omega : Module.finrank (ZMod 2) H₀ = k - 1))
    |>.equivFun.symm
  let f : (Fin (k - 1) → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := H₀.subtype.comp e.toLinearMap
  have hf_inj : Function.Injective f := H₀.subtype_injective.comp e.injective
  have hf_range : LinearMap.range f = H₀ := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  let M_emb := M'.embedHyperplane f hf_inj
  let Mtilde : PointMultiset (ZMod 2) (Fin k → ZMod 2) := M + M_emb
  have hcard : Mtilde.card = M.card + M'.card := by
    rw [PointMultiset.card_def, PointMultiset.evalSubspace_add, ← PointMultiset.card_def,
      ← PointMultiset.card_def, M'.card_embedHyperplane f hf_inj]
  have hso_tilde : Mtilde.toPremultiset.IsGeomSO := by
    rw [show Mtilde.toPremultiset = M.toPremultiset + M_emb.toPremultiset by ext P; simp [Mtilde]]
    exact hM_so.add (isGeomSO_embedHyperplane f hf_inj hM'_so fun h1 ↦
      hM'_even (by rw [Module.finrank_fin_fun] at h1; omega))
  have hspan_tilde : Mtilde.IsSpanning := fun H hH ↦ by
    have := hM_span H hH; have := M_emb.evalSubspace_le_card H
    rw [PointMultiset.card_def, PointMultiset.evalSubspace_add, PointMultiset.evalSubspace_add,
      ← PointMultiset.card_def, ← PointMultiset.card_def]; omega
  have hd_tilde : ∀ H : Submodule (ZMod 2) (Fin k → ZMod 2),
      Module.finrank (ZMod 2) H + 1 = k →
        Mtilde.evalSubspace H + min (d + d') w ≤ Mtilde.card := fun H hH ↦ by
    rw [hcard, PointMultiset.evalSubspace_add, M'.evalSubspace_embedHyperplane f hf_inj]
    by_cases hHH₀ : H = H₀
    · subst hHH₀
      have := M'.evalSubspace_le_card (H.comap f); have := min_le_right (d + d') w; omega
    · have hsup := sup_eq_top_of_hyperplane_ne
        (by rw [Module.finrank_fin_fun]; exact hH) (by rw [Module.finrank_fin_fun]; exact hH₀) hHH₀
      have hcomap_dim : Module.finrank (ZMod 2) (H.comap f) + 1 = k - 1 := by
        have : Module.finrank (ZMod 2) (H.comap f) = Module.finrank (ZMod 2) ↥(H ⊓ H₀) := by
          rw [← show (H.comap f).map f = H ⊓ H₀ by rw [Submodule.map_comap_eq, hf_range, inf_comm],
            (Submodule.equivMapOfInjective f hf_inj (H.comap f)).finrank_eq]
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H H₀
        rw [hsup, finrank_top, Module.finrank_fin_fun] at hgrass; omega
      have := hM_d H hH; have := hM'_d (H.comap f) hcomap_dim; have := min_le_left (d + d') w; omega
  refine ⟨Mtilde, hspan_tilde, hso_tilde, hcard, hd_tilde, ?_⟩
  let ecoord : Fin (M.card + M'.card) ≃ Mtilde.Coord :=
    (finCongr hcard.symm).trans (Fintype.equivFinOfCardEq Mtilde.card_coord).symm
  let C := reindex Mtilde.toLinearCode ecoord
  have hperm := isPermutationEquivalent_reindex Mtilde.toLinearCode ecoord
  refine ⟨C, by rw [finrank_reindex, Mtilde.finrank_toLinearCode hspan_tilde],
    hperm.isSelfOrthogonal_iff.mpr
      (Mtilde.isSelfOrthogonal_toLinearCode_iff_isGeomSO.mpr hso_tilde), fun c hc hc0 ↦ ?_⟩
  obtain ⟨x, hx, hxe⟩ := mem_reindex.mp hc
  have hceq : c = x ∘ ecoord := funext fun j ↦ (hxe j).symm
  rw [hceq, Equiv.hammingNorm_comp]
  exact (Mtilde.forall_le_hammingNorm_toLinearCode_iff hspan_tilde _).mpr hd_tilde x hx
    fun h0 ↦ hc0 (by rw [hceq, h0]; rfl)

end HyperplaneInsertion

/-! ### Beutelspacher–Bu subspace partition theorem -/

section BeutelspacherBu

/-- **Beutelspacher (1975) / Bu (1980) subspace partition theorem**
: for any finite field `F` of size `q` and `F`-vector space
`V` of dimension `k` with `r < k ≤ 2 * r`, `V \ {0}` is partitioned into one `r`-dimensional
subspace `K` and `q ^ r` `(k - r)`-dimensional subspaces `T i`. -/
theorem exists_beutelspacherBu_partition {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {r : ℕ} (hr_lt : r < Module.finrank F V) (hk_le : Module.finrank F V ≤ 2 * r) :
    ∃ (K : Submodule F V) (T : Fin (Fintype.card F ^ r) → Submodule F V),
      Module.finrank F K = r ∧ (∀ i, Module.finrank F (T i) = Module.finrank F V - r) ∧
      (∀ i, K ⊓ T i = ⊥) ∧ (∀ i j, i ≠ j → T i ⊓ T j = ⊥) ∧
      (∀ v : V, v ≠ 0 → v ∈ K ∨ ∃ i, v ∈ T i) := by
  classical
  set k := Module.finrank F V; set s := k - r
  obtain ⟨p, hp_char⟩ := CharP.exists F
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩; have : NeZero r := ⟨by omega⟩
  let E := FiniteField.Extension F p r
  have hE_finrank : Module.finrank F E = r := FiniteField.finrank_extension F p r
  have : Fintype E := Fintype.ofFinite E
  have hE_card : Fintype.card E = Fintype.card F ^ r := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  let bE := Module.finBasisOfFinrankEq F E hE_finrank
  let W : Submodule F E :=
    Submodule.span F (Set.range fun j : Fin s ↦ bE ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩)
  have hW_dim : Module.finrank F W = s := by
    have hli : LinearIndependent F (fun j : Fin s ↦ bE ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩) :=
      bE.linearIndependent.comp _ (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  let φ : (E × W) ≃ₗ[F] V :=
    LinearEquiv.ofFinrankEq (E × W) V (by rw [Module.finrank_prod, hE_finrank, hW_dim]; omega)
  let K₀ : Submodule F (E × W) := LinearMap.range (LinearMap.inl F E W)
  let graphMap : E → (W →ₗ[F] E × W) := fun a ↦
    { toFun := fun w ↦ (a * w.val, w), map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext <;> [(simp [Algebra.smul_def]; ring); simp] }
  let T₀ : E → Submodule F (E × W) := fun a ↦ LinearMap.range (graphMap a)
  have hK₀T₀ : ∀ a : E, K₀ ⊓ T₀ a = ⊥ := fun a ↦ by
    rw [eq_bot_iff]; rintro ⟨x, w⟩ ⟨⟨u, hu⟩, ⟨w', hw'⟩⟩
    have hw0 : w = 0 := (congrArg Prod.snd hu).symm
    have hw'0 : w' = 0 := (congrArg Prod.snd hw').trans hw0
    exact (Submodule.mem_bot F).mpr (Prod.ext (by
      have h1 := congrArg Prod.fst hw'; dsimp [graphMap] at h1
      rw [hw'0] at h1; simpa using h1.symm) hw0)
  have hT₀T₀ : ∀ a b : E, a ≠ b → T₀ a ⊓ T₀ b = ⊥ := fun a b hab ↦ by
    rw [eq_bot_iff]; rintro ⟨x, w⟩ ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    have h12 : w₁ = w₂ := (congrArg Prod.snd hw₁).trans (congrArg Prod.snd hw₂).symm; subst h12
    have hmul : a * w₁.val = b * w₁.val :=
      (congrArg Prod.fst hw₁).trans (congrArg Prod.fst hw₂).symm
    have hw₁0 : w₁.val = 0 :=
      (mul_eq_zero.mp (by rw [sub_mul, hmul, sub_self])).resolve_left (sub_ne_zero.mpr hab)
    exact (Submodule.mem_bot F).mpr (Prod.ext
      (by have h1 := congrArg Prod.fst hw₁; dsimp [graphMap] at h1; rw [hw₁0] at h1
          simpa using h1.symm)
      (by rw [← congrArg Prod.snd hw₁]; exact Subtype.ext hw₁0))
  let eE : Fin (Fintype.card F ^ r) ≃ E := (Fintype.equivFinOfCardEq hE_card).symm
  refine ⟨K₀.map φ.toLinearMap, fun i ↦ (T₀ (eE i)).map φ.toLinearMap,
    by rw [LinearEquiv.finrank_map_eq, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
      hE_finrank],
    fun i ↦ by rw [LinearEquiv.finrank_map_eq,
      LinearMap.finrank_range_of_inj (fun _ _ h ↦ congrArg Prod.snd h), hW_dim],
    fun i ↦ by rw [← Submodule.map_inf φ.toLinearMap φ.injective, hK₀T₀, Submodule.map_bot],
    fun i j hij ↦ by rw [← Submodule.map_inf φ.toLinearMap φ.injective,
      hT₀T₀ (eE i) (eE j) (eE.injective.ne hij), Submodule.map_bot], fun v _ ↦ ?_⟩
  rcases eq_or_ne (φ.symm v).2 0 with hw | hw
  · left; simpa using Submodule.mem_map_of_mem (f := φ.toLinearMap)
      (show φ.symm v ∈ K₀ from ⟨(φ.symm v).1, Prod.ext rfl hw.symm⟩)
  · right
    have hwne : ((φ.symm v).2 : E) ≠ 0 := fun h ↦ hw (Subtype.ext h)
    let a : E := (φ.symm v).1 * ((φ.symm v).2 : E)⁻¹
    have hmem : φ.symm v ∈ T₀ (eE (eE.symm a)) := by
      rw [Equiv.apply_symm_apply]
      exact ⟨(φ.symm v).2, Prod.ext (by simp [graphMap, a, mul_assoc, inv_mul_cancel₀ hwne]) rfl⟩
    exact ⟨eE.symm a, by simpa using Submodule.mem_map_of_mem (f := φ.toLinearMap) hmem⟩

end BeutelspacherBu

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `Fin 3 → ZMod 2`: `subspaceIndicator ⊤` is spanning and `IsGeomSO`,
with cardinality `7`. -/
theorem isSpanning_and_isGeomSO_top_fin_three_zmod_two :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)),
      (subspaceIndicator (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).IsSpanning ∧
      (subspaceIndicator (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).toPremultiset.IsGeomSO ∧
      (subspaceIndicator (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).card = 7 := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  refine ⟨inferInstance, fun H hH ↦ ?_,
    isGeomSO_subspaceIndicator ⊤ (Or.inr (by rw [finrank_top, Module.finrank_fin_fun])),
    by rw [card_subspaceIndicator_zmod_two, finrank_top, Module.finrank_fin_fun]; decide⟩
  rw [Module.finrank_fin_fun] at hH
  rw [evalSubspace_subspaceIndicator_zmod_two, card_subspaceIndicator_zmod_two, inf_top_eq,
    finrank_top, Module.finrank_fin_fun, show Module.finrank (ZMod 2) H = 2 by omega]; decide

/-- Negative witness on `Fin 3 → ZMod 2`: a single-point indicator is neither spanning nor
`IsGeomSO`. -/
theorem exists_not_isSpanning_and_not_isGeomSO_fin_three_zmod_two :
    ∃ (_ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)))
      (M : PointMultiset (ZMod 2) (Fin 3 → ZMod 2)),
      ¬ M.IsSpanning ∧ ¬ M.toPremultiset.IsGeomSO := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  let v₀ : Fin 3 → ZMod 2 := Pi.single 0 1
  have hv₀ : v₀ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [v₀] at this
  let P := Projectivization.mk (ZMod 2) v₀ hv₀
  refine ⟨inferInstance, subspaceIndicator P.submodule, fun hspan ↦ ?_, fun hso ↦ ?_⟩
  · let a : Fin 3 → ZMod 2 := Pi.single 1 1
    have ha : a ≠ 0 := fun h ↦ by have := congrFun h 1; simp [a] at this
    have hlt := hspan (orthHyperplane a)
      (by rw [Module.finrank_fin_fun]; exact finrank_orthHyperplane_add_one ha)
    have hPle : P.submodule ≤ orthHyperplane a := by
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, mem_orthHyperplane]
      simp [a, v₀, dotProduct_single]
    rw [evalSubspace_subspaceIndicator_zmod_two, card_subspaceIndicator_zmod_two,
      inf_eq_right.mpr hPle] at hlt; omega
  · have hcong := hso.1 (orthHyperplane v₀)
      (by rw [Module.finrank_fin_fun]; exact finrank_orthHyperplane_add_one hv₀)
    have hnot : ¬ P.submodule ≤ orthHyperplane v₀ := by
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, mem_orthHyperplane]
      simp [v₀, dotProduct_single]
    rw [PointMultiset.toPremultiset_evalSubspace, PointMultiset.toPremultiset_card,
      evalSubspace_subspaceIndicator_zmod_two, card_subspaceIndicator_zmod_two,
      inf_point_eq_bot_of_not_le hnot, finrank_bot, P.finrank_submodule] at hcong
    norm_num [Int.ModEq] at hcong

end Witnesses

end TauCeti
