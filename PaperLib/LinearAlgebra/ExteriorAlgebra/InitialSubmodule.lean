module

public import PaperLib.Data.Finset.Colex
public import PaperLib.LinearAlgebra.ExteriorAlgebra.MonomialIdeal
public import TauCeti.Algebra.Module.GradedModule.Quotient

import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

/-!
# Graded Free Exterior Modules, Ideal-Direct-Sum Submodules, and Initial Submodules

This module develops `ℤ`-graded free exterior modules `ι → ExteriorAlgebra R V` with shift
tuple `d : ι → ℤ`, ideal-direct-sum submodules (`ids-modules`) and exterior monomial submodules,
well-founded exterior free-module monomial orders (`pot`, `top`, and slot restriction), initial
submodules `initialSubmodule`, Hilbert-function invariance, and componentwise splitting on
`ids-modules`.

## Main declarations

- `ExteriorAlgebra.freeGrading`, `ExteriorAlgebra.freeBasis`,
  `ExteriorAlgebra.finrank_freeGrading_piece`,
  `ExteriorAlgebra.finrank_quotient_piece_add_finrank_submodule_piece`
- `ExteriorAlgebra.directSumSubmodule`, `ExteriorAlgebra.slotIdeal`,
  `ExteriorAlgebra.IsIdealDirectSum`, `ExteriorAlgebra.IsMonomialSubmodule`,
  `ExteriorAlgebra.isIdealDirectSum_iff_forall_single_mem`,
  `ExteriorAlgebra.isMonomialSubmodule_iff_exists_span`,
  `ExteriorAlgebra.finrank_quotientPiece_directSumSubmodule`
- `ExteriorAlgebra.ExteriorFreeMonomialOrder`, `ExteriorAlgebra.ExteriorFreeMonomialOrder.pot`,
  `ExteriorAlgebra.ExteriorFreeMonomialOrder.top`, `ExteriorAlgebra.leadingMonomial`,
  `ExteriorAlgebra.initialSubmodule`, `ExteriorAlgebra.initialIdeal`,
  `ExteriorAlgebra.finrank_submodule_piece_initialSubmodule_eq`,
  `ExteriorAlgebra.finrank_quotientPiece_initialSubmodule_eq`,
  `ExteriorAlgebra.initialSubmodule_eq_directSumSubmodule_of_isIdealDirectSum`,
  `ExteriorAlgebra.finrank_quotientPiece_initialIdeal_eq`
- `ExteriorAlgebra.exists_isHomogeneous_not_isIdealDirectSum_initialSubmodule`,
  `ExteriorAlgebra.exists_isIdealDirectSum_not_isMonomialSubmodule_initialSubmodule`

## References

* Jan Snellman, *Hilbert functions over the exterior algebra and f-vectors in higher rank I:
  Amata-Crupi monomial modules, Kozlov polytopes, and r-vectors of simplicial complexes*,
  arXiv:2609.23605 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum

namespace ExteriorAlgebra
/-! ### 1. Graded Free Exterior Modules -/
section GradedFreeModule
variable (R V : Type*) {ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Canonical `ℤ`-grading on `ι → ExteriorAlgebra R V` with basis shifts `d : ι → ℤ`: `x` lies in
degree `j` iff `x i ∈ TauCeti.ExteriorAlgebra.integerGrading R V (j - d i)` for all `i : ι`. -/
noncomputable def freeGrading [Finite ι] (d : ι → ℤ) :
    TauCeti.InternalGrading R (ι → ExteriorAlgebra R V) ℤ where
  piece j := Submodule.pi Set.univ fun i ↦ TauCeti.ExteriorAlgebra.integerGrading R V (j - d i)
  isInternal := by
    classical
    let _ := Fintype.ofFinite ι; let ℬ := TauCeti.ExteriorAlgebra.integerGrading R V
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · intro j; rw [Submodule.disjoint_def]; intro x hx hy; ext i
      have hxi : x i ∈ ℬ (j - d i) := (Submodule.mem_pi.mp hx) i (Set.mem_univ i)
      have hyi' : x i ∈ ⨆ (m : ℤ) (_ : m ≠ j - d i), ℬ m := by
        have hmap := Submodule.mem_map_of_mem (f := LinearMap.proj i) hy
        rw [Submodule.map_iSup] at hmap
        have hle : (⨆ k : ℤ,
            (⨆ (_ : k ≠ j), Submodule.pi Set.univ fun i ↦ ℬ (k - d i)).map
              (LinearMap.proj (R := R) i)) ≤ ⨆ (m : ℤ) (_ : m ≠ j - d i), ℬ m := by
          refine iSup_le fun k ↦ ?_; rw [Submodule.map_iSup]
          refine iSup_le fun hk ↦ Submodule.map_le_iff_le_comap.mpr fun z hz ↦
            Submodule.mem_iSup_of_mem (k - d i) (Submodule.mem_iSup_of_mem
              (fun h ↦ hk (sub_left_injective h)) ((Submodule.mem_pi.mp hz) i (Set.mem_univ i)))
        exact hle hmap
      have hdisj := (DirectSum.Decomposition.isInternal ℬ).submodule_iSupIndep (j - d i)
      rw [Submodule.disjoint_def] at hdisj; exact hdisj (x i) hxi hyi'
    · rw [eq_top_iff]; intro x _; rw [show x = ∑ i : ι, Pi.single i (x i) by ext; simp]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← DirectSum.sum_support_decompose ℬ (x i),
        ← LinearMap.single_apply R (fun _ : ι ↦ ExteriorAlgebra R V) (i := i), map_sum]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem (k + d i) ?_
      rw [LinearMap.single_apply]; intro i' _
      by_cases hi : i' = i
      · subst hi; simp [add_sub_cancel_right]
      · simp [Pi.single_eq_of_ne hi]

variable {R V}

theorem freeGrading_piece [Finite ι] (d : ι → ℤ) (j : ℤ) :
    (freeGrading R V d).piece j =
      Submodule.pi Set.univ fun i ↦ TauCeti.ExteriorAlgebra.integerGrading R V (j - d i) := rfl
@[simp, grind =] theorem mem_freeGrading_piece_iff [Finite ι] (d : ι → ℤ) (j : ℤ)
    (x : ι → ExteriorAlgebra R V) : x ∈ (freeGrading R V d).piece j ↔
      ∀ i, x i ∈ TauCeti.ExteriorAlgebra.integerGrading R V (j - d i) := by
  simp [freeGrading_piece]

/-- `freeGrading R V d` is a `ℤ`-graded `ExteriorAlgebra R V`-module under
`TauCeti.ExteriorAlgebra.integerGrading R V`. -/
instance gradedSMul_freeGrading [Finite ι] (d : ι → ℤ) :
    SetLike.GradedSMul (TauCeti.ExteriorAlgebra.integerGrading R V) (freeGrading R V d).piece where
  smul_mem {p q a x} ha hx := by
    rw [mem_freeGrading_piece_iff] at hx ⊢
    intro i; rw [Pi.smul_apply, smul_eq_mul, vadd_eq_add, add_sub_assoc]
    exact SetLike.mul_mem_graded ha (hx i)

/-- Any `ExteriorAlgebra R V`-submodule of `ι → ExteriorAlgebra R V` generated by homogeneous
elements for `freeGrading R V d` is `ℤ`-homogeneous. -/
theorem isHomogeneous_span_freeGrading [Finite ι] (d : ι → ℤ) (s : Set (ι → ExteriorAlgebra R V))
    (hs : ∀ x ∈ s, ∃ j, x ∈ (freeGrading R V d).piece j) :
    DirectSum.SetLike.IsHomogeneous (freeGrading R V d).piece
      (Submodule.span (ExteriorAlgebra R V) s) := by
  classical
  let G := freeGrading R V d; let ℬ := TauCeti.ExteriorAlgebra.integerGrading R V
  intro j y hy
  induction hy using Submodule.span_induction generalizing j with
  | mem x hx =>
    obtain ⟨p, hp⟩ := hs x hx
    by_cases h : p = j
    · subst h; rw [DirectSum.decompose_of_mem_same G.piece hp]; exact Submodule.subset_span hx
    · rw [DirectSum.decompose_of_mem_ne G.piece hp h]; exact Submodule.zero_mem _
  | zero => simp only [DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero,
      Submodule.zero_mem]
  | add _ _ _ _ ih1 ih2 =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem _ (ih1 j) (ih2 j)
  | smul a y _ ih =>
    rw [← DirectSum.sum_support_decompose ℬ a, Finset.sum_smul, DirectSum.decompose_sum,
      DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    have hsmul : DirectSum.decompose G.piece ((DirectSum.decompose ℬ a q : ExteriorAlgebra R V) •
          y) j = DirectSum.decompose G.piece ((DirectSum.decompose ℬ a q : ExteriorAlgebra R V) •
          (∑ p ∈ (DirectSum.decompose G.piece y).support,
            (DirectSum.decompose G.piece y p : ι → ExteriorAlgebra R V))) j := by
      rw [DirectSum.sum_support_decompose G.piece y]
    rw [hsmul, Finset.smul_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
      AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    have hmem : (DirectSum.decompose ℬ a q : ExteriorAlgebra R V) •
        (DirectSum.decompose G.piece y p : ι → ExteriorAlgebra R V) ∈ G.piece (q + p) :=
      SetLike.GradedSMul.smul_mem
        (DirectSum.decompose ℬ a q).property (DirectSum.decompose G.piece y p).property
    by_cases hqp : q + p = j
    · subst hqp; rw [DirectSum.decompose_of_mem_same G.piece hmem]
      exact Submodule.smul_mem _ _ (ih p)
    · rw [DirectSum.decompose_of_mem_ne G.piece hmem hqp]; exact Submodule.zero_mem _

/-- Coordinatewise `DirectSum.decompose` formula for `freeGrading R V d`. -/
theorem coe_decompose_freeGrading_apply [Finite ι] (d : ι → ℤ) (x : ι → ExteriorAlgebra R V)
    (j : ℤ) (i : ι) :
    ((DirectSum.decompose (freeGrading R V d).piece x j : ι → ExteriorAlgebra R V) i) =
      (DirectSum.decompose (TauCeti.ExteriorAlgebra.integerGrading R V) (x i) (j - d i) :
        ExteriorAlgebra R V) := by
  classical
  let G := freeGrading R V d; let ℬ := TauCeti.ExteriorAlgebra.integerGrading R V
  symm; conv_lhs => rw [← DirectSum.sum_support_decompose G.piece x]
  rw [Finset.sum_apply, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
    AddSubmonoidClass.coe_finsetSum]
  by_cases hj : j ∈ (DirectSum.decompose G.piece x).support
  · rw [Finset.sum_eq_single j _ fun hnot ↦ (hnot hj).elim]
    · exact DirectSum.decompose_of_mem_same ℬ
        ((mem_freeGrading_piece_iff d j _).mp (DirectSum.decompose G.piece x j).property i)
    · intro k _ hkj; exact DirectSum.decompose_of_mem_ne ℬ
        ((mem_freeGrading_piece_iff d k _).mp (DirectSum.decompose G.piece x k).property i)
        fun h ↦ hkj (sub_left_injective h)
  · rw [DFinsupp.notMem_support_iff.mp hj, ZeroMemClass.coe_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ DirectSum.decompose_of_mem_ne ℬ
      ((mem_freeGrading_piece_iff d k _).mp (DirectSum.decompose G.piece x k).property i)
      fun h ↦ hj ((sub_left_injective h) ▸ hk)

section FreeBasis
variable {κ : Type*} [LinearOrder κ]

/-- Standard `R`-basis of `ι → ExteriorAlgebra R V` sending `(i, σ) ↦ Pi.single i
(b.ExteriorAlgebra σ)`. -/
noncomputable def freeBasis [Finite ι] (b : Module.Basis κ R V) :
    Module.Basis (ι × Finset κ) R (ι → ExteriorAlgebra R V) :=
  let _ := Fintype.ofFinite ι; let _ := Classical.decEq ι
  (Pi.basis (fun _ : ι ↦ b.ExteriorAlgebra)).reindex (Equiv.sigmaEquivProd ι (Finset κ))

@[simp] theorem freeBasis_apply [Finite ι] [DecidableEq ι] (b : Module.Basis κ R V)
    (i : ι) (σ : Finset κ) : freeBasis b (i, σ) = Pi.single i (b.ExteriorAlgebra σ) := by
  classical
  ext i'; by_cases h : i' = i <;> simp [freeBasis, Pi.basis_apply, h]
@[simp] theorem freeBasis_repr_apply [Finite ι] (b : Module.Basis κ R V)
    (x : ι → ExteriorAlgebra R V) (i : ι) (σ : Finset κ) :
    (freeBasis b).repr x (i, σ) = b.ExteriorAlgebra.repr (x i) σ := by
  classical
  simp [freeBasis, Pi.basis_repr]

/-- Every basis element `freeBasis b (i, σ)` is homogeneous of degree `d i + σ.card` for
`freeGrading R V d`. -/
theorem freeBasis_mem_freeGrading [Finite ι] (b : Module.Basis κ R V) (d : ι → ℤ)
    (i : ι) (σ : Finset κ) :
    freeBasis b (i, σ) ∈ (freeGrading R V d).piece (d i + σ.card) := by
  classical
  rw [freeBasis_apply, mem_freeGrading_piece_iff]; intro j; by_cases hj : j = i
  · subst hj; rw [Pi.single_eq_same, add_sub_cancel_left,
      TauCeti.ExteriorAlgebra.integerGrading_natCast, ExteriorAlgebra.basis_apply]
    exact ExteriorAlgebra.ιMulti_range R σ.card ⟨_, rfl⟩
  · rw [Pi.single_eq_of_ne hj]; exact Submodule.zero_mem _

end FreeBasis
end GradedFreeModule

section FinrankFreeGrading
variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

private noncomputable def freeGradingPieceEquiv [Finite ι] (d : ι → ℤ) (j : ℤ) :
    (freeGrading k V d).piece j ≃ₗ[k]
      ∀ i : ι, (TauCeti.ExteriorAlgebra.integerGrading k V (j - d i)) where
  toFun x i := ⟨x.val i, (mem_freeGrading_piece_iff d j x.val).mp x.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun i ↦ (f i).val, (mem_freeGrading_piece_iff d j _).mpr fun i ↦ (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a field `k` and finite-dimensional `V`, every `(freeGrading k V d).piece j` is
finite-dimensional over `k`. -/
instance instFinite_freeGrading_piece [Finite ι] [Module.Finite k V] (d : ι → ℤ) (j : ℤ) :
    Module.Finite k ((freeGrading k V d).piece j) := by
  let _ := Fintype.ofFinite ι; have _ : Module.Finite k (ExteriorAlgebra k V) :=
    TauCeti.ExteriorAlgebra.instFinite
  have _ : ∀ i : ι, Module.Finite k (TauCeti.ExteriorAlgebra.integerGrading k V (j - d i)) :=
    fun _ ↦ inferInstance
  exact Module.Finite.equiv (freeGradingPieceEquiv d j).symm

/-- Exact `k`-dimension of `(freeGrading k V d).piece j`. -/
theorem finrank_freeGrading_piece [Fintype ι] [Module.Finite k V] (d : ι → ℤ) (j : ℤ) :
    Module.finrank k ((freeGrading k V d).piece j) =
      ∑ i : ι, Module.finrank k (TauCeti.ExteriorAlgebra.integerGrading k V (j - d i)) := by
  have _ : Module.Finite k (ExteriorAlgebra k V) := TauCeti.ExteriorAlgebra.instFinite
  rw [(freeGradingPieceEquiv d j).finrank_eq, Module.finrank_pi_fintype]

/-- Binomial formula for `Module.finrank k ((freeGrading k V d).piece j)`. -/
theorem finrank_freeGrading_piece_eq_sum_choose {κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis κ k V) (d : ι → ℤ) (j : ℤ) :
    Module.finrank k ((freeGrading k V d).piece j) =
      ∑ i : ι, if 0 ≤ j - d i then (Fintype.card κ).choose (j - d i).toNat else 0 := by
  have _ : Module.Finite k V := Module.Finite.of_basis b
  have _ : Module.Free k V := Module.Free.of_basis b
  rw [finrank_freeGrading_piece]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn, Int.toNat_natCast, TauCeti.ExteriorAlgebra.integerGrading_natCast,
      exteriorPower.finrank_eq, Module.finrank_eq_card_basis b]
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg (not_le.mp h), finrank_bot]

/-- Rank-nullity identity for any `ℤ`-homogeneous submodule `M` of `ι → ExteriorAlgebra k V`:
`finrank ((G.quotient M hM).piece j) + finrank ((G.submodule M hM).piece j) =
finrank (G.piece j)`. -/
theorem finrank_quotient_piece_add_finrank_submodule_piece [Finite ι] [Module.Finite k V]
    (d : ι → ℤ) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    Module.finrank k (((freeGrading k V d).quotient M hM).piece j) +
        Module.finrank k (((freeGrading k V d).submodule M hM).piece j) =
      Module.finrank k ((freeGrading k V d).piece j) := by
  let G := freeGrading k V d
  let q : G.piece j →ₗ[k] (G.quotient M hM).piece j :=
    { toFun := fun x ↦ ⟨M.mkQ x.val, G.mk_mem_quotient_piece M hM x.property⟩
      map_add' := fun x y ↦ Subtype.ext (M.mkQ.map_add x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext ((M.mkQ.restrictScalars k).map_smul r x.val) }
  have hsurj : Function.Surjective q := by
    rintro ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := (G.mem_quotient_piece_iff M hM).mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let eKer : LinearMap.ker q ≃ₗ[k] (G.submodule M hM).piece j :=
    { toFun := fun ⟨⟨x, hxG⟩, hxker⟩ ↦ ⟨⟨x, by
          simpa [LinearMap.mem_ker, Subtype.ext_iff, q] using hxker⟩,
        by simpa [G.submodule_piece] using hxG⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨⟨x, hxM⟩, hxG⟩ ↦ ⟨⟨x, by simpa [G.submodule_piece] using hxG⟩,
        by simpa [LinearMap.mem_ker, Subtype.ext_iff, q] using hxM⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, eKer.finrank_eq] at hrank; exact hrank

end FinrankFreeGrading

/-! ### 2. Ideal-Direct-Sum Submodules and Monomial Submodules -/
section IdealDirectSum
variable {R V ι κ : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Submodule `⨁ i, I i` inside `ι → ExteriorAlgebra R V` for
`I : ι → Ideal (ExteriorAlgebra R V)`. -/
def directSumSubmodule (I : ι → Ideal (ExteriorAlgebra R V)) :
    Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V) := Submodule.pi Set.univ fun i ↦ I i
lemma directSumSubmodule_def (I : ι → Ideal (ExteriorAlgebra R V)) :
    directSumSubmodule I = Submodule.pi Set.univ fun i ↦ I i := rfl
@[simp, grind =] theorem mem_directSumSubmodule_iff (I : ι → Ideal (ExteriorAlgebra R V))
    (x : ι → ExteriorAlgebra R V) : x ∈ directSumSubmodule I ↔ ∀ i, x i ∈ I i := by
  simp [directSumSubmodule]

/-- The `i`-th slot ideal `{a | Pi.single i a ∈ M}` of `M ≤ (ι → ExteriorAlgebra R V)`. -/
def slotIdeal [DecidableEq ι] (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V))
    (i : ι) : Ideal (ExteriorAlgebra R V) :=
  M.comap (LinearMap.single (ExteriorAlgebra R V) (fun _ : ι ↦ ExteriorAlgebra R V) i)
lemma slotIdeal_def [DecidableEq ι]
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) (i : ι) : slotIdeal M i =
      M.comap (LinearMap.single (ExteriorAlgebra R V) (fun _ : ι ↦ ExteriorAlgebra R V) i) := rfl
@[simp, grind =] theorem mem_slotIdeal_iff [DecidableEq ι]
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) (i : ι)
    (a : ExteriorAlgebra R V) : a ∈ slotIdeal M i ↔ Pi.single i a ∈ M := Iff.rfl

@[simp] theorem slotIdeal_directSumSubmodule [DecidableEq ι]
    (I : ι → Ideal (ExteriorAlgebra R V)) (i : ι) : slotIdeal (directSumSubmodule I) i = I i := by
  ext a; rw [mem_slotIdeal_iff, mem_directSumSubmodule_iff]
  refine ⟨fun h ↦ by simpa using h i, fun h j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simpa using h
  · simp [Pi.single_eq_of_ne hj]

/-- A submodule `M ≤ (ι → ExteriorAlgebra R V)` is an **ideal-direct-sum submodule** (`ids-module`)
if `M = directSumSubmodule (slotIdeal M)`. -/
def IsIdealDirectSum [DecidableEq ι]
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) : Prop :=
  M = directSumSubmodule (slotIdeal M)
lemma isIdealDirectSum_def [DecidableEq ι]
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) :
    IsIdealDirectSum M = (M = directSumSubmodule (slotIdeal M)) := rfl

/-- For any `M ≤ (ι → ExteriorAlgebra R V)`, `directSumSubmodule (slotIdeal M) ≤ M`. -/
theorem directSumSubmodule_slotIdeal_le [Finite ι] [DecidableEq ι]
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) :
    directSumSubmodule (slotIdeal M) ≤ M := by
  let _ := Fintype.ofFinite ι; intro x hx
  rw [show x = ∑ i : ι, Pi.single i (x i) by ext; simp]
  exact M.sum_mem fun i _ ↦ (mem_directSumSubmodule_iff _ _).mp hx i

/-- A submodule `M` is an `ids`-module iff `M = directSumSubmodule I` for some `I`. -/
theorem isIdealDirectSum_iff_exists_directSumSubmodule [DecidableEq ι]
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) :
    IsIdealDirectSum M ↔ ∃ I : ι → Ideal (ExteriorAlgebra R V), M = directSumSubmodule I :=
  ⟨fun h ↦ ⟨slotIdeal M, h⟩, fun ⟨I, hI⟩ ↦ by rw [isIdealDirectSum_def, hI]; ext; simp⟩

/-- A submodule `M` is an `ids`-module iff it is closed under `Pi.single i (x i)`. -/
theorem isIdealDirectSum_iff_forall_single_mem [Finite ι] [DecidableEq ι]
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) :
    IsIdealDirectSum M ↔ ∀ ⦃x⦄, x ∈ M → ∀ i, Pi.single i (x i) ∈ M := by
  refine ⟨fun h x hx i ↦ ?_, fun h ↦ le_antisymm ?_ (directSumSubmodule_slotIdeal_le M)⟩
  · rw [h, mem_directSumSubmodule_iff] at hx; exact hx i
  · intro x hx; rw [mem_directSumSubmodule_iff]; exact fun i ↦ h hx i

/-- Every `directSumSubmodule I` of `ℕ`-homogeneous ideals is `ℤ`-homogeneous for
`freeGrading R V d`. -/
theorem isHomogeneous_directSumSubmodule [Finite ι] (d : ι → ℤ)
    (I : ι → Ideal (ExteriorAlgebra R V))
    (hI : ∀ i, (I i).IsHomogeneous (fun n : ℕ ↦ ⋀[R]^n V)) :
    DirectSum.SetLike.IsHomogeneous (freeGrading R V d).piece (directSumSubmodule I) := by
  intro j x hx; rw [mem_directSumSubmodule_iff] at hx ⊢; intro i
  rw [coe_decompose_freeGrading_apply]
  exact (isHomogeneous_iff_integerGrading.mp (hI i)) (j - d i) (hx i)

section MonomialSubmodules
variable [LinearOrder κ]

/-- A submodule `M ≤ (ι → ExteriorAlgebra R V)` is a **monomial submodule** relative to `b` if for
every `x ∈ M`, coordinate `i`, and `σ ∈ (b.ExteriorAlgebra.repr (x i)).support`,
`freeBasis b (i, σ) ∈ M`. -/
def IsMonomialSubmodule [Finite ι] (b : Module.Basis κ R V)
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) : Prop :=
  ∀ ⦃x : ι → ExteriorAlgebra R V⦄, x ∈ M →
    ∀ (i : ι) (σ : Finset κ), σ ∈ (b.ExteriorAlgebra.repr (x i)).support → freeBasis b (i, σ) ∈ M
lemma isMonomialSubmodule_def [Finite ι] (b : Module.Basis κ R V)
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) :
    IsMonomialSubmodule b M = (∀ ⦃x : ι → ExteriorAlgebra R V⦄, x ∈ M → ∀ (i : ι) (σ : Finset κ),
      σ ∈ (b.ExteriorAlgebra.repr (x i)).support → freeBasis b (i, σ) ∈ M) := rfl
@[grind =] lemma isMonomialSubmodule_iff [Finite ι] (b : Module.Basis κ R V)
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) :
    IsMonomialSubmodule b M ↔ ∀ ⦃x : ι → ExteriorAlgebra R V⦄, x ∈ M → ∀ (i : ι) (σ : Finset κ),
      σ ∈ (b.ExteriorAlgebra.repr (x i)).support → freeBasis b (i, σ) ∈ M := Iff.rfl

/-- Every submodule generated by a subset of `freeBasis b` is an `ids`-module. -/
theorem isIdealDirectSum_span_freeBasis_image [Finite ι] [DecidableEq ι]
    (b : Module.Basis κ R V) (S : Set (ι × Finset κ)) :
    IsIdealDirectSum (Submodule.span (ExteriorAlgebra R V) (freeBasis b '' S)) := by
  rw [isIdealDirectSum_iff_forall_single_mem]; intro x hx i
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨j, σ⟩, hS, rfl⟩ := hy
    by_cases hj : j = i
    · subst hj; rw [freeBasis_apply, Pi.single_eq_same, ← freeBasis_apply b j σ]
      exact Submodule.subset_span ⟨(j, σ), hS, rfl⟩
    · rw [freeBasis_apply, Pi.single_eq_of_ne (Ne.symm hj), Pi.single_zero]
      exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simpa [Pi.single_add] using Submodule.add_mem _ ih1 ih2
  | smul a y _ ih => rw [Pi.smul_apply, Pi.single_smul]; exact Submodule.smul_mem _ a ih

private lemma slotIdeal_span_freeBasis_image [Finite ι] [DecidableEq ι] (b : Module.Basis κ R V)
    (S : Set (ι × Finset κ)) (i : ι) :
    slotIdeal (Submodule.span (ExteriorAlgebra R V) (freeBasis b '' S)) i =
      Ideal.span (b.ExteriorAlgebra '' {σ : Finset κ | (i, σ) ∈ S}) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro a ha; rw [mem_slotIdeal_iff] at ha
    suffices H : ∀ y ∈ Submodule.span (ExteriorAlgebra R V) (freeBasis b '' S),
        y i ∈ Ideal.span (b.ExteriorAlgebra '' {σ : Finset κ | (i, σ) ∈ S}) from by
      simpa [Pi.single_eq_same] using H (Pi.single i a) ha
    intro y hy; induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨j, σ⟩, hS, rfl⟩ := hz
      by_cases hj : j = i
      · subst hj; rw [freeBasis_apply, Pi.single_eq_same]; exact Ideal.subset_span ⟨σ, hS, rfl⟩
      · rw [freeBasis_apply, Pi.single_eq_of_ne (Ne.symm hj)]; exact Ideal.zero_mem _
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simpa using Ideal.add_mem _ ih1 ih2
    | smul c z _ ih => simpa using Ideal.mul_mem_left _ c ih
  · rintro _ ⟨σ, hσ, rfl⟩; change b.ExteriorAlgebra σ ∈ slotIdeal _ i
    rw [mem_slotIdeal_iff, ← freeBasis_apply b i σ]; exact Submodule.subset_span ⟨(i, σ), hσ, rfl⟩

/-- Every submodule generated by a subset of `freeBasis b` is a monomial submodule. -/
theorem isMonomialSubmodule_span_freeBasis_image [Finite ι] (b : Module.Basis κ R V)
    (S : Set (ι × Finset κ)) :
    IsMonomialSubmodule b (Submodule.span (ExteriorAlgebra R V) (freeBasis b '' S)) := by
  classical
  intro x hx i σ hσ
  have hsingle := (isIdealDirectSum_iff_forall_single_mem _).mp
    (isIdealDirectSum_span_freeBasis_image b S) hx i
  have hmem : x i ∈ Ideal.span (b.ExteriorAlgebra '' {τ : Finset κ | (i, τ) ∈ S}) := by
    rw [← slotIdeal_span_freeBasis_image b S i, mem_slotIdeal_iff]; exact hsingle
  have hmono := isMonomialIdeal_span_basis_image b {τ : Finset κ | (i, τ) ∈ S} hmem σ hσ
  rwa [← slotIdeal_span_freeBasis_image b S i, mem_slotIdeal_iff, ← freeBasis_apply b i σ] at hmono

/-- Every monomial submodule is an `ids`-module whose slot ideals are monomial ideals. -/
theorem IsMonomialSubmodule.isIdealDirectSum [Finite ι] [DecidableEq ι]
    {b : Module.Basis κ R V} {M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)}
    (hM : IsMonomialSubmodule b M) :
    IsIdealDirectSum M ∧ ∀ i, IsMonomialIdeal b (slotIdeal M i) := by
  refine ⟨(isIdealDirectSum_iff_forall_single_mem M).mpr fun x hx i ↦ ?_, fun i a ha σ hσ ↦ ?_⟩
  · rw [← b.ExteriorAlgebra.linearCombination_repr (x i), Finsupp.linearCombination_apply,
      Finsupp.sum, ← LinearMap.single_apply R (fun _ : ι ↦ ExteriorAlgebra R V) (i := i),
      map_sum]
    refine M.sum_mem fun σ hσ ↦ ?_
    rw [LinearMap.single_apply, Pi.single_smul, ← freeBasis_apply b i σ,
      ← algebraMap_smul (ExteriorAlgebra R V)]
    exact M.smul_mem (algebraMap R _ (b.ExteriorAlgebra.repr (x i) σ)) (hM hx i σ hσ)
  · rw [mem_slotIdeal_iff, ← freeBasis_apply b i σ]; exact hM ha i σ (by simpa using hσ)

/-- Characterization of monomial submodules: `M` is monomial relative to `b` iff it is spanned over
`ExteriorAlgebra R V` by a subset of `freeBasis b`. -/
theorem isMonomialSubmodule_iff_exists_span [Finite ι] (b : Module.Basis κ R V)
    (M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)) :
    IsMonomialSubmodule b M ↔
      ∃ S : Set (ι × Finset κ), M = Submodule.span (ExteriorAlgebra R V) (freeBasis b '' S) := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨fun hM ↦ ⟨{p : ι × Finset κ | freeBasis b p ∈ M}, le_antisymm ?_ ?_⟩,
    fun ⟨S, hS⟩ ↦ hS ▸ isMonomialSubmodule_span_freeBasis_image b S⟩
  · intro x hx; rw [show x = ∑ i : ι, Pi.single i (x i) by ext; simp]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← b.ExteriorAlgebra.linearCombination_repr (x i), Finsupp.linearCombination_apply,
      Finsupp.sum, ← LinearMap.single_apply R (fun _ : ι ↦ ExteriorAlgebra R V) (i := i),
      map_sum]
    refine Submodule.sum_mem _ fun σ hσ ↦ ?_
    rw [LinearMap.single_apply, Pi.single_smul, ← freeBasis_apply b i σ,
      ← algebraMap_smul (ExteriorAlgebra R V)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, σ), hM hx i σ hσ, rfl⟩)
  · exact Submodule.span_le.mpr fun _ ⟨p, hp, hfl⟩ ↦ hfl ▸ hp

/-- Every monomial submodule is `ℤ`-homogeneous for `freeGrading R V d`. -/
theorem IsMonomialSubmodule.isHomogeneous [Finite ι] {b : Module.Basis κ R V} (d : ι → ℤ)
    {M : Submodule (ExteriorAlgebra R V) (ι → ExteriorAlgebra R V)}
    (hM : IsMonomialSubmodule b M) :
    DirectSum.SetLike.IsHomogeneous (freeGrading R V d).piece M := by
  classical
  obtain ⟨hids, hslot⟩ := hM.isIdealDirectSum; rw [hids]
  exact isHomogeneous_directSumSubmodule d (slotIdeal M) fun i ↦ (hslot i).isHomogeneous

end MonomialSubmodules
end IdealDirectSum

section HilbertSplitting
variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]

private noncomputable def directSumQuotientPieceEquiv (d : ι → ℤ)
    (I : ι → Ideal (ExteriorAlgebra k V)) [∀ i, (I i).IsTwoSided]
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece (directSumSubmodule I))
    (j : ℤ) :
    ((freeGrading k V d).quotient (directSumSubmodule I) hM).piece j ≃ₗ[k]
      ∀ i : ι, ↥(if 0 ≤ j - d i then
          TauCeti.GradedAlgebra.quotientPiece (fun n : ℕ ↦ ⋀[k]^n V) (I i) (j - d i).toNat
        else (⊥ : Submodule k (ExteriorAlgebra k V ⧸ I i))) := by
  let G := freeGrading k V d; let M := directSumSubmodule I
  let S (i : ι) : Submodule k (ExteriorAlgebra k V ⧸ I i) :=
    if 0 ≤ j - d i then
      TauCeti.GradedAlgebra.quotientPiece (fun n : ℕ ↦ ⋀[k]^n V) (I i) (j - d i).toNat else ⊥
  have memS : ∀ i a, a ∈ TauCeti.ExteriorAlgebra.integerGrading k V (j - d i) →
      Ideal.Quotient.mk (I i) a ∈ S i := fun i a ha ↦ by
    by_cases hpos : 0 ≤ j - d i
    · simp only [S, hpos, ↓reduceIte]; obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos
      rw [hn, TauCeti.ExteriorAlgebra.integerGrading_natCast] at ha; rw [hn, Int.toNat_natCast]
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ha
    · simp only [S, hpos, ↓reduceIte, Submodule.mem_bot]
      rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg (not_le.mp hpos), Submodule.mem_bot] at ha
      simp [ha]
  have exPre : ∀ i (y : S i), ∃ a ∈ TauCeti.ExteriorAlgebra.integerGrading k V (j - d i),
      Ideal.Quotient.mk (I i) a = y.val := fun i ⟨y, hy⟩ ↦ by
    by_cases hpos : 0 ≤ j - d i
    · simp only [S, hpos, ↓reduceIte] at hy
      obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos; rw [hn, Int.toNat_natCast] at ha
      exact ⟨a, by rw [hn, TauCeti.ExteriorAlgebra.integerGrading_natCast]; exact ha, rfl⟩
    · simp only [S, hpos, ↓reduceIte, Submodule.mem_bot] at hy
      exact ⟨0, Submodule.zero_mem _, by simp [hy]⟩
  let φ : G.piece j →ₗ[k] (∀ i : ι, S i) :=
    { toFun := fun x i ↦ ⟨Ideal.Quotient.mk (I i) (x.val i),
        memS i (x.val i) ((mem_freeGrading_piece_iff d j _).mp x.property i)⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r x ↦ funext fun i ↦ Subtype.ext <| by
        change Ideal.Quotient.mk (I i) (r • x.val i) = r • Ideal.Quotient.mk (I i) (x.val i)
        rw [← Ideal.Quotient.mkₐ_eq_mk k (I i), ← map_smul] }
  have hker : LinearMap.ker φ = ((M.restrictScalars k).comap (G.piece j).subtype) := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.restrictScalars_mem, mem_directSumSubmodule_iff, funext_iff]
    refine forall_congr' fun _ ↦ ?_
    simp only [Pi.zero_apply, Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact Ideal.Quotient.eq_zero_iff_mem
  let toF : (G.quotient M hM).piece j →ₗ[k] (∀ i : ι, S i) :=
    { toFun := fun y ↦
        φ ⟨_, (Classical.choose_spec ((G.mem_quotient_piece_iff M hM).mp y.property)).1⟩
      map_add' := fun y₁ y₂ ↦ by
        have h1 := Classical.choose_spec ((G.mem_quotient_piece_iff M hM).mp y₁.property)
        have h2 := Classical.choose_spec ((G.mem_quotient_piece_iff M hM).mp y₂.property)
        have h3 := Classical.choose_spec ((G.mem_quotient_piece_iff M hM).mp (y₁ + y₂).property)
        change φ ⟨_, h3.1⟩ = φ ⟨_, h1.1⟩ + φ ⟨_, h2.1⟩
        rw [← map_add, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker]
        change Classical.choose _ - (Classical.choose _ + Classical.choose _) ∈ M
        rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_add, h3.2, h1.2, h2.2]; rfl
      map_smul' := fun r y ↦ by
        have h1 := Classical.choose_spec ((G.mem_quotient_piece_iff M hM).mp y.property)
        have hr := Classical.choose_spec ((G.mem_quotient_piece_iff M hM).mp (r • y).property)
        change φ ⟨_, hr.1⟩ = r • φ ⟨_, h1.1⟩
        rw [← map_smul, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker]
        change Classical.choose _ - r • Classical.choose _ ∈ M; rw [← Submodule.Quotient.eq, hr.2]
        have hmk : (Submodule.Quotient.mk (r • Classical.choose
            ((G.mem_quotient_piece_iff M hM).mp y.property)) : (ι → ExteriorAlgebra k V) ⧸ M) =
            r • Submodule.Quotient.mk
              (Classical.choose ((G.mem_quotient_piece_iff M hM).mp y.property)) :=
          (Submodule.Quotient.mk_smul M r _).symm
        change (r • y).val = _; rw [hmk, h1.2]; rfl }
  have htoF_mk : ∀ (x : ι → ExteriorAlgebra k V) (hx : x ∈ G.piece j),
      toF ⟨Submodule.Quotient.mk x, G.mk_mem_quotient_piece M hM hx⟩ = φ ⟨x, hx⟩ := fun x hx ↦ by
    have hy' := Classical.choose_spec
      ((G.mem_quotient_piece_iff M hM).mp (G.mk_mem_quotient_piece M hM hx))
    change φ ⟨_, hy'.1⟩ = φ ⟨x, hx⟩; rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker]
    change Classical.choose _ - x ∈ M; rw [← Submodule.Quotient.eq, hy'.2]
  refine LinearEquiv.ofBijective toF ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨y, hy⟩ h0
    obtain ⟨x, hx, rfl⟩ := (G.mem_quotient_piece_iff M hM).mp hy
    rw [LinearMap.mem_ker, htoF_mk x hx] at h0
    have hmem : x ∈ M := by
      change (⟨x, hx⟩ : G.piece j) ∈ (M.restrictScalars k).comap (G.piece j).subtype
      rw [← hker, LinearMap.mem_ker]; exact h0
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero M).mpr hmem)
  · intro g; let a : ι → ExteriorAlgebra k V := fun i ↦ Classical.choose (exPre i (g i))
    have ha : a ∈ G.piece j := (mem_freeGrading_piece_iff d j a).mpr fun i ↦
      (Classical.choose_spec (exPre i (g i))).1
    refine ⟨⟨Submodule.Quotient.mk a, G.mk_mem_quotient_piece M hM ha⟩, ?_⟩
    rw [htoF_mk a ha]; ext i; exact (Classical.choose_spec (exPre i (g i))).2

private lemma finrank_ite_submodule {M : Type*} [AddCommGroup M] [Module k M]
    (P : Prop) [Decidable P] (A B : Submodule k M) :
    Module.finrank k (if P then A else B : Submodule k M) =
      if P then Module.finrank k A else Module.finrank k B := by
  by_cases h : P
  · have hS : (if P then A else B) = A := by split_ifs; rfl
    rw [hS]; split_ifs; rfl
  · have hS : (if P then A else B) = B := by split_ifs; rfl
    rw [hS]; split_ifs; rfl

/-- Exact Hilbert-function splitting for `directSumSubmodule I`. -/
theorem finrank_quotientPiece_directSumSubmodule [Module.Finite k V] (d : ι → ℤ)
    (I : ι → Ideal (ExteriorAlgebra k V)) [∀ i, (I i).IsTwoSided]
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece (directSumSubmodule I))
    (j : ℤ) :
    Module.finrank k (((freeGrading k V d).quotient (directSumSubmodule I) hM).piece j) =
      ∑ i : ι, if 0 ≤ j - d i then
        Module.finrank k
          (TauCeti.GradedAlgebra.quotientPiece (fun n : ℕ ↦ ⋀[k]^n V) (I i) (j - d i).toNat)
      else 0 := by
  rw [(directSumQuotientPieceEquiv d I hM j).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finrank_ite_submodule]; split_ifs <;> simp [finrank_bot]

/-- Face-count specialization of `finrank_quotientPiece_directSumSubmodule` for Stanley--Reisner
ideals `fun i ↦ stanleyReisnerIdeal b (Δ i)`. -/
theorem finrank_quotientPiece_directSumSubmodule_stanleyReisnerIdeal {κ : Type*} [Fintype κ]
    [LinearOrder κ] (b : Module.Basis κ k V) (d : ι → ℤ) (Δ : ι → LowerSet (Finset κ))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece
      (directSumSubmodule fun i ↦ stanleyReisnerIdeal b (Δ i))) (j : ℤ) :
    Module.finrank k
        (((freeGrading k V d).quotient
          (directSumSubmodule fun i ↦ stanleyReisnerIdeal b (Δ i)) hM).piece j) =
      ∑ i : ι, if 0 ≤ j - d i then (Δ i).faceCount (j - d i).toNat else 0 := by
  have _ : Module.Finite k V := Module.Finite.of_basis b
  rw [finrank_quotientPiece_directSumSubmodule d]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [finrank_quotientPiece_stanleyReisnerIdeal b (Δ i) (j - d i).toNat]
  · rfl

end HilbertSplitting

/-! ### 3. Exterior Free-Module Monomial Orders and Initial Submodules -/
section MonomialOrders
/-- A well-founded monomial order on the basis indices `ι × Finset κ` of `ι → ExteriorAlgebra R V`,
compatible with disjoint union (`τ ∪ σ₁ < τ ∪ σ₂`). -/
structure ExteriorFreeMonomialOrder (κ ι : Type*) [DecidableEq κ] where
  /-- Total order on free-module basis monomials `(i, σ)`. -/
  ord : LinearOrder (ι × Finset κ)
  /-- Well-foundedness of `ord.lt` (needed for leading-monomial reduction). -/
  wf : WellFounded ord.lt
  /-- Monotonicity under disjoint exterior multiplication by `b.ExteriorAlgebra τ`. -/
  disjoint_union_lt : ∀ ⦃τ σ₁ σ₂ : Finset κ⦄ ⦃i₁ i₂ : ι⦄,
    Disjoint τ σ₁ → Disjoint τ σ₂ → ord.lt (i₁, σ₁) (i₂, σ₂) → ord.lt (i₁, τ ∪ σ₁) (i₂, τ ∪ σ₂)

/-- Monomial order on exterior basis monomials `Finset κ`, modeled as `Unit × Finset κ`. -/
abbrev ExteriorMonomialOrder (κ : Type*) [DecidableEq κ] := ExteriorFreeMonomialOrder κ Unit

namespace ExteriorFreeMonomialOrder
/-- Restrict a free-module monomial order `m` to slot `i : ι`, yielding an
`ExteriorMonomialOrder κ`. -/
def restrict {κ ι : Type*} [DecidableEq κ] (m : ExteriorFreeMonomialOrder κ ι) (i : ι) :
    ExteriorMonomialOrder κ where
  ord :=
    let _ := m.ord
    LinearOrder.lift' (fun p : Unit × Finset κ ↦ (i, p.2))
      fun p q h ↦ Prod.ext (Subsingleton.elim p.1 q.1) (Prod.ext_iff.mp h).2
  wf := InvImage.wf (fun p : Unit × Finset κ ↦ (i, p.2)) m.wf
  disjoint_union_lt _ _ _ _ _ h1 h2 hlt := m.disjoint_union_lt h1 h2 hlt
@[simp] theorem restrict_ord_lt_iff {κ ι : Type*} [DecidableEq κ]
    (m : ExteriorFreeMonomialOrder κ ι) (i : ι) (σ₁ σ₂ : Finset κ) :
    (m.restrict i).ord.lt ((), σ₁) ((), σ₂) ↔ m.ord.lt (i, σ₁) (i, σ₂) := Iff.rfl

private lemma toColex_union_lt_union {κ : Type*} [LinearOrder κ] {τ σ₁ σ₂ : Finset κ}
    (h₁ : Disjoint τ σ₁) (h₂ : Disjoint τ σ₂) (h : toColex σ₁ < toColex σ₂) :
    toColex (τ ∪ σ₁) < toColex (τ ∪ σ₂) := by
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_mem_sdiff_forall_lt] at h ⊢
  have hs1 : (τ ∪ σ₂) \ (τ ∪ σ₁) = σ₂ \ σ₁ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx.resolve_left fun hτ ↦ hn (Or.inl hτ), fun hσ ↦ hn (Or.inr hσ)⟩,
      fun ⟨hx2, hx1⟩ ↦ ⟨Or.inr hx2, not_or.mpr ⟨Finset.disjoint_right.mp h₂ hx2, hx1⟩⟩⟩
  have hs2 : (τ ∪ σ₁) \ (τ ∪ σ₂) = σ₁ \ σ₂ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx.resolve_left fun hτ ↦ hn (Or.inl hτ), fun hσ ↦ hn (Or.inr hσ)⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨Or.inr hx1, not_or.mpr ⟨Finset.disjoint_right.mp h₁ hx1, hx2⟩⟩⟩
  rwa [hs1, hs2]

/-- Position-over-term (`POT`) exterior free-module monomial order using `Colex` on `Finset κ`. -/
def pot {κ ι : Type*} [LinearOrder κ] [WellFoundedLT κ] [LinearOrder ι] [WellFoundedLT ι] :
    ExteriorFreeMonomialOrder κ ι where
  ord := LinearOrder.lift'
    (fun p : ι × Finset κ ↦ (toLex (p.1, toColex p.2) : ι ×ₗ Colex (Finset κ)))
    fun _ _ h ↦ Prod.ext (congrArg (fun z ↦ (ofLex z).1) h)
      (toColex.injective (congrArg (fun z ↦ (ofLex z).2) h))
  wf := InvImage.wf (fun p : ι × Finset κ ↦ (toLex (p.1, toColex p.2) : ι ×ₗ Colex (Finset κ)))
    (wellFounded_lt (α := ι ×ₗ Colex (Finset κ)))
  disjoint_union_lt _ _ _ _ _ h₁ h₂ hlt := by
    change (toLex _ : ι ×ₗ Colex (Finset κ)) < toLex _ at hlt ⊢
    rcases Prod.Lex.toLex_lt_toLex.mp hlt with hi | ⟨rfl, hσ⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hi)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, toColex_union_lt_union h₁ h₂ hσ⟩)
@[simp] theorem pot_ord_lt_iff {κ ι : Type*} [LinearOrder κ] [WellFoundedLT κ]
    [LinearOrder ι] [WellFoundedLT ι] (i₁ i₂ : ι) (σ₁ σ₂ : Finset κ) :
    (pot (κ := κ) (ι := ι)).ord.lt (i₁, σ₁) (i₂, σ₂) ↔
      i₁ < i₂ ∨ (i₁ = i₂ ∧ toColex σ₁ < toColex σ₂) := by
  change (toLex (i₁, toColex σ₁) : ι ×ₗ Colex (Finset κ)) < toLex (i₂, toColex σ₂) ↔ _
  exact Prod.Lex.toLex_lt_toLex

/-- Term-over-position (`TOP`) exterior free-module monomial order using `Colex` on `Finset κ`. -/
def top {κ ι : Type*} [LinearOrder κ] [WellFoundedLT κ] [LinearOrder ι] [WellFoundedLT ι] :
    ExteriorFreeMonomialOrder κ ι where
  ord := LinearOrder.lift'
    (fun p : ι × Finset κ ↦ (toLex (toColex p.2, p.1) : Colex (Finset κ) ×ₗ ι))
    fun _ _ h ↦ Prod.ext (congrArg (fun z ↦ (ofLex z).2) h)
      (toColex.injective (congrArg (fun z ↦ (ofLex z).1) h))
  wf := InvImage.wf (fun p : ι × Finset κ ↦ (toLex (toColex p.2, p.1) : Colex (Finset κ) ×ₗ ι))
    (wellFounded_lt (α := Colex (Finset κ) ×ₗ ι))
  disjoint_union_lt _ _ _ _ _ h₁ h₂ hlt := by
    change (toLex _ : Colex (Finset κ) ×ₗ ι) < toLex _ at hlt ⊢
    rcases Prod.Lex.toLex_lt_toLex.mp hlt with hσ | ⟨heq, hi⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (toColex_union_lt_union h₁ h₂ hσ))
    · obtain rfl := toColex.injective heq
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hi⟩)
@[simp] theorem top_ord_lt_iff {κ ι : Type*} [LinearOrder κ] [WellFoundedLT κ]
    [LinearOrder ι] [WellFoundedLT ι] (i₁ i₂ : ι) (σ₁ σ₂ : Finset κ) :
    (top (κ := κ) (ι := ι)).ord.lt (i₁, σ₁) (i₂, σ₂) ↔
      toColex σ₁ < toColex σ₂ ∨ (σ₁ = σ₂ ∧ i₁ < i₂) := by
  change (toLex (toColex σ₁, i₁) : Colex (Finset κ) ×ₗ ι) < toLex (toColex σ₂, i₂) ↔ _
  rw [Prod.Lex.toLex_lt_toLex, Equiv.apply_eq_iff_eq]

end ExteriorFreeMonomialOrder
end MonomialOrders

section InitialSubmodule
variable {k V ι κ : Type*} [Field k] [AddCommGroup V] [Module k V] [Finite ι] [LinearOrder κ]

/-- Leading monomial `(i, σ) : ι × Finset κ` of a nonzero element `x : ι → ExteriorAlgebra k V`
with respect to a free-module monomial order `m` and basis `b`. -/
noncomputable def leadingMonomial (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    (x : ι → ExteriorAlgebra k V) (hx : x ≠ 0) : ι × Finset κ :=
  let _ := m.ord; ((freeBasis b).repr x).support.max'
    (Finsupp.support_nonempty_iff.mpr ((freeBasis b).repr.map_ne_zero_iff.mpr hx))
theorem leadingMonomial_mem_support (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    {x : ι → ExteriorAlgebra k V} (hx : x ≠ 0) :
    leadingMonomial m b x hx ∈ ((freeBasis b).repr x).support :=
  let _ := m.ord; Finset.max'_mem _ _
theorem repr_leadingMonomial_ne_zero (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    {x : ι → ExteriorAlgebra k V} (hx : x ≠ 0) :
    (freeBasis b).repr x (leadingMonomial m b x hx) ≠ 0 :=
  Finsupp.mem_support_iff.mp (leadingMonomial_mem_support m b hx)
theorem le_leadingMonomial_of_mem_support (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) {x : ι → ExteriorAlgebra k V} (hx : x ≠ 0) {p : ι × Finset κ}
    (hp : p ∈ ((freeBasis b).repr x).support) : m.ord.le p (leadingMonomial m b x hx) :=
  let _ := m.ord; Finset.le_max' _ p hp
theorem lt_leadingMonomial_of_mem_support_of_ne (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) {x : ι → ExteriorAlgebra k V} (hx : x ≠ 0) {p : ι × Finset κ}
    (hp : p ∈ ((freeBasis b).repr x).support) (hne : p ≠ leadingMonomial m b x hx) :
    m.ord.lt p (leadingMonomial m b x hx) :=
  let _ := m.ord; lt_of_le_of_ne (le_leadingMonomial_of_mem_support m b hx hp) hne
theorem repr_eq_zero_of_leadingMonomial_lt (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) {x : ι → ExteriorAlgebra k V} (hx : x ≠ 0) {p : ι × Finset κ}
    (hlt : m.ord.lt (leadingMonomial m b x hx) p) : (freeBasis b).repr x p = 0 := by
  let _ := m.ord; by_contra hne
  exact hlt.not_ge (le_leadingMonomial_of_mem_support m b hx (Finsupp.mem_support_iff.mpr hne))

private lemma ord_le_of_not_lt {α : Type*} (ord : LinearOrder α) {x y : α}
    (h : ¬ ord.lt y x) : ord.le x y := by
  rcases ord.le_total x y with hxy | hyx
  · exact hxy
  · rcases eq_or_ne y x with rfl | hne
    · exact ord.le_refl y
    · exact (h ((ord.lt_iff_le_not_ge y x).mpr
        ⟨hyx, fun hle ↦ hne (ord.le_antisymm y x hyx hle)⟩)).elim
private lemma ord_lt_not_gt {α : Type*} (ord : LinearOrder α) {x y : α}
    (h₁ : ord.le x y) (h₂ : ord.lt y x) : False := (@LE.le.not_gt _ ord.toPreorder _ _ h₁) h₂
private lemma ord_le_refl {α : Type*} (ord : LinearOrder α) (x : α) : ord.le x x :=
  @le_refl _ ord.toPreorder x
private lemma ord_lt_le {α : Type*} (ord : LinearOrder α) {x y : α}
    (h : ord.lt x y) : ord.le x y := @LT.lt.le _ ord.toPreorder _ _ h
private lemma leadingMonomial_eq_of_le (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) {x : ι → ExteriorAlgebra k V} (hx : x ≠ 0) {p : ι × Finset κ}
    (hp_supp : p ∈ ((freeBasis b).repr x).support)
    (hp_max : ∀ q ∈ ((freeBasis b).repr x).support, m.ord.le q p) :
    leadingMonomial m b x hx = p := by
  let _ := m.ord
  exact @le_antisymm _ m.ord.toPartialOrder _ _
    (Finset.max'_le _ _ _ hp_max) (Finset.le_max' _ p hp_supp)

private lemma basis_smul_freeBasis_of_disjoint (b : Module.Basis κ k V) {τ ρ : Finset κ}
    {j : ι} (hdisj : Disjoint τ ρ) :
    ∃ u : ℤˣ, b.ExteriorAlgebra τ • freeBasis b (j, ρ) = (u : k) • freeBasis b (j, τ ∪ ρ) := by
  classical
  obtain ⟨u, hu⟩ := exists_unit_basis_mul_of_disjoint b hdisj; refine ⟨u, ?_⟩
  rw [freeBasis_apply, freeBasis_apply]; ext i'; by_cases hi : i' = j
  · subst hi; simp [Pi.smul_apply, smul_eq_mul, hu, Units.smul_def, ← Int.cast_smul_eq_zsmul k]
  · simp [Pi.smul_apply, Pi.single_eq_of_ne hi]

private lemma basis_smul_freeBasis_of_not_disjoint (b : Module.Basis κ k V) {τ ρ : Finset κ}
    {j : ι} (hdisj : ¬ Disjoint τ ρ) : b.ExteriorAlgebra τ • freeBasis b (j, ρ) = 0 := by
  classical
  have h0 := ExteriorAlgebra.basis_mul_of_not_disjoint b ⟨τ, rfl⟩ ⟨ρ, rfl⟩ hdisj
  rw [freeBasis_apply]; ext i'; by_cases hi : i' = j
  · subst hi; simp [Pi.smul_apply, smul_eq_mul, h0]
  · simp [Pi.smul_apply, Pi.single_eq_of_ne hi]

private lemma repr_basis_smul_freeBasis_eq_zero_of_lt (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) {τ σ ρ : Finset κ} {i j : ι} (hdisj : Disjoint τ σ)
    (hlt : m.ord.lt (j, ρ) (i, σ)) :
    (freeBasis b).repr (b.ExteriorAlgebra τ • freeBasis b (j, ρ)) (i, τ ∪ σ) = 0 := by
  classical
  let _ := m.ord
  by_cases hτ : Disjoint τ ρ
  · obtain ⟨u, hu⟩ := basis_smul_freeBasis_of_disjoint b (j := j) hτ
    have hlt' := m.disjoint_union_lt hτ hdisj hlt
    rw [hu, map_smul, Module.Basis.repr_self, smul_apply,
      Finsupp.single_eq_of_ne hlt'.ne.symm, smul_zero]
  · rw [basis_smul_freeBasis_of_not_disjoint b hτ, map_zero, zero_apply]

/-- Multiplying a nonzero element `x` on the left by `b.ExteriorAlgebra τ` when `τ` is disjoint
from the leading monomial's set `σ` preserves nonvanishing and shifts the leading monomial to
`(i, τ ∪ σ)`. -/
theorem leadingMonomial_smul_basis_of_disjoint (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) {x : ι → ExteriorAlgebra k V} (hx : x ≠ 0) {i : ι} {σ τ : Finset κ}
    (hlm : leadingMonomial m b x hx = (i, σ)) (hdisj : Disjoint τ σ) :
    ∃ hne : b.ExteriorAlgebra τ • x ≠ 0,
      leadingMonomial m b (b.ExteriorAlgebra τ • x) hne = (i, τ ∪ σ) := by
  classical
  let _ := m.ord
  have hsum : b.ExteriorAlgebra τ • x = ∑ q ∈ ((freeBasis b).repr x).support,
      (freeBasis b).repr x q • (b.ExteriorAlgebra τ • freeBasis b q) := by
    conv_lhs => rw [← (freeBasis b).linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦
      smul_comm (b.ExteriorAlgebra τ) ((freeBasis b).repr x q) (freeBasis b q)
  have hcoeff : (freeBasis b).repr (b.ExteriorAlgebra τ • x) (i, τ ∪ σ) ≠ 0 := by
    rw [hsum, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
    have hmem : (i, σ) ∈ ((freeBasis b).repr x).support := hlm ▸ leadingMonomial_mem_support m b hx
    rw [Finset.sum_eq_single (i, σ)]
    · obtain ⟨u, hu⟩ := basis_smul_freeBasis_of_disjoint b (j := i) hdisj
      rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, hu, map_smul,
        Module.Basis.repr_self, smul_apply, Finsupp.single_eq_same, smul_eq_mul,
        smul_eq_mul, mul_one]
      have hu_ne : (u : k) ≠ 0 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      exact mul_ne_zero (hlm ▸ repr_leadingMonomial_ne_zero m b hx) hu_ne
    · intro ⟨j, ρ⟩ hq hne
      have hlt : m.ord.lt (j, ρ) (i, σ) :=
        hlm ▸ lt_leadingMonomial_of_mem_support_of_ne m b hx hq (hlm ▸ hne)
      rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply,
        repr_basis_smul_freeBasis_eq_zero_of_lt m b hdisj hlt, smul_zero]
    · intro hnot; exact (hnot hmem).elim
  have hne : b.ExteriorAlgebra τ • x ≠ 0 := fun h0 ↦
    hcoeff (by rw [h0, map_zero, zero_apply])
  refine ⟨hne, leadingMonomial_eq_of_le m b hne (Finsupp.mem_support_iff.mpr hcoeff) fun p hp ↦ ?_⟩
  by_contra hnot; have hgt : m.ord.lt (i, τ ∪ σ) p := not_le.mp hnot
  have hzero : (freeBasis b).repr (b.ExteriorAlgebra τ • x) p = 0 := by
    rw [hsum, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
    refine Finset.sum_eq_zero fun ⟨j, ρ⟩ hq ↦ ?_
    rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply]
    by_cases hτ : Disjoint τ ρ
    · obtain ⟨u, hu⟩ := basis_smul_freeBasis_of_disjoint b (j := j) hτ
      have hle : m.ord.le (j, τ ∪ ρ) (i, τ ∪ σ) := by
        by_cases heq : (j, ρ) = (i, σ)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact le_rfl
        · exact (m.disjoint_union_lt hτ hdisj
            (hlm ▸ lt_leadingMonomial_of_mem_support_of_ne m b hx hq (hlm ▸ heq))).le
      have hne_p : (j, τ ∪ ρ) ≠ p := (lt_of_le_of_lt hle hgt).ne
      rw [hu, map_smul, Module.Basis.repr_self, smul_apply,
        Finsupp.single_eq_of_ne hne_p.symm, smul_zero, smul_zero]
    · rw [basis_smul_freeBasis_of_not_disjoint b hτ, map_zero, zero_apply, smul_zero]
  exact Finsupp.mem_support_iff.mp hp hzero

/-- Set of leading monomials `(i, σ) : ι × Finset κ` of nonzero elements in `M`. -/
def leadingMonomialSet (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) : Set (ι × Finset κ) :=
  {p | ∃ (x : ι → ExteriorAlgebra k V) (_ : x ∈ M) (hx : x ≠ 0), leadingMonomial m b x hx = p}

/-- The **initial submodule** `initialSubmodule m b M` of `M` with respect to `m` and `b`. -/
noncomputable def initialSubmodule (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V) where
  carrier := Submodule.span k (freeBasis b '' leadingMonomialSet m b M)
  zero_mem' := Submodule.zero_mem _
  add_mem' hx hy := Submodule.add_mem _ hx hy
  smul_mem' a y hy := by
    rw [← b.ExteriorAlgebra.linearCombination_repr a, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun τ _ ↦ ?_
    rw [← algebraMap_smul (ExteriorAlgebra k V), smul_assoc]; refine Submodule.smul_mem _ _ ?_
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨i, σ⟩, ⟨x, hxM, hne, hlm⟩, rfl⟩ := hz
      by_cases hdisj : Disjoint τ σ
      · obtain ⟨u, hu⟩ := basis_smul_freeBasis_of_disjoint b (j := i) hdisj
        obtain ⟨hne', hlm'⟩ := leadingMonomial_smul_basis_of_disjoint m b hne hlm hdisj
        rw [hu]; exact Submodule.smul_mem _ (u : k)
          (Submodule.subset_span ⟨(i, τ ∪ σ), ⟨_, M.smul_mem _ hxM, hne', hlm'⟩, rfl⟩)
      · rw [basis_smul_freeBasis_of_not_disjoint b hdisj]; exact Submodule.zero_mem _
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [smul_add]; exact Submodule.add_mem _ ih1 ih2
    | smul r _ _ ih => rw [smul_comm]; exact Submodule.smul_mem _ r ih

@[simp] theorem restrictScalars_initialSubmodule (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    (initialSubmodule m b M).restrictScalars k =
      Submodule.span k (freeBasis b '' leadingMonomialSet m b M) := rfl

theorem mem_initialSubmodule_iff (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (y : ι → ExteriorAlgebra k V) :
    y ∈ initialSubmodule m b M ↔
      y ∈ Submodule.span k (freeBasis b '' leadingMonomialSet m b M) := Iff.rfl

theorem initialSubmodule_eq_span_exteriorAlgebra (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    initialSubmodule m b M =
      Submodule.span (ExteriorAlgebra k V) (freeBasis b '' leadingMonomialSet m b M) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨p, hp, hfl⟩ ↦ ?_)
  · intro y hy; rw [mem_initialSubmodule_iff] at hy
    exact Submodule.span_le_restrictScalars k (ExteriorAlgebra k V) _ hy
  · rw [← hfl]; exact Submodule.subset_span ⟨p, hp, rfl⟩

/-- `initialSubmodule m b M` is a monomial submodule relative to `b`. -/
theorem isMonomialSubmodule_initialSubmodule (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    IsMonomialSubmodule b (initialSubmodule m b M) := by
  rw [initialSubmodule_eq_span_exteriorAlgebra]
  exact isMonomialSubmodule_span_freeBasis_image b _

/-- `initialSubmodule m b M` is `ℤ`-homogeneous with respect to `freeGrading k V d`. -/
theorem isHomogeneous_initialSubmodule (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)) :
    DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece (initialSubmodule m b M) :=
  (isMonomialSubmodule_initialSubmodule m b M).isHomogeneous d

private lemma degree_eq_of_mem_freeGrading_piece_support (b : Module.Basis κ k V) (d : ι → ℤ)
    {j : ℤ} {x : ι → ExteriorAlgebra k V} (hx : x ∈ (freeGrading k V d).piece j)
    {i : ι} {σ : Finset κ} (hσ : (freeBasis b).repr x (i, σ) ≠ 0) : d i + (σ.card : ℤ) = j := by
  have hxi : x i ∈ TauCeti.ExteriorAlgebra.integerGrading k V (j - d i) :=
    (mem_freeGrading_piece_iff d j x).mp hx i
  rcases lt_or_ge (j - d i) 0 with hlt | hge
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hlt, Submodule.mem_bot] at hxi
    simp [hxi] at hσ
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hge
    rw [hn, TauCeti.ExteriorAlgebra.integerGrading_natCast] at hxi
    have hsupp : σ ∈ (b.ExteriorAlgebra.repr (x i)).support :=
      Finsupp.mem_support_iff.mpr (by simpa using hσ)
    have hsum : x i = ((b.exteriorPower n).repr ⟨x i, hxi⟩).sum
        fun s r ↦ r • b.ExteriorAlgebra s.val := by
      have hs := congrArg (⋀[k]^n V).subtype
        ((b.exteriorPower n).linearCombination_repr ⟨x i, hxi⟩).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hs
      refine hs.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
      rw [Submodule.coe_subtype, SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis]
    have hmem_span : x i ∈ Submodule.span k (b.ExteriorAlgebra '' Set.powersetCard κ n) := by
      rw [hsum, Finsupp.sum]; exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨s.val, s.property, rfl⟩)
    have hcard : σ.card = n := (b.ExteriorAlgebra.mem_span_image.mp hmem_span) hsupp
    omega

private lemma repr_decompose_freeGrading_eq (b : Module.Basis κ k V) (d : ι → ℤ)
    (x : ι → ExteriorAlgebra k V) (j : ℤ) {q : ι × Finset κ} (hq : d q.1 + (q.2.card : ℤ) = j) :
    (freeBasis b).repr (DirectSum.decompose (freeGrading k V d).piece x j :
      ι → ExteriorAlgebra k V) q = (freeBasis b).repr x q := by
  classical
  let G := freeGrading k V d
  have hsum : (freeBasis b).repr x q = ∑ j' ∈ (DirectSum.decompose G.piece x).support,
      (freeBasis b).repr (DirectSum.decompose G.piece x j' : ι → ExteriorAlgebra k V) q := by
    conv_lhs => rw [← DirectSum.sum_support_decompose G.piece x]
    rw [map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]; rfl
  rw [hsum]; by_cases hj : j ∈ (DirectSum.decompose G.piece x).support
  · rw [Finset.sum_eq_single j _ fun hnot ↦ (hnot hj).elim]; intro j' _ hj'; by_contra hne0
    exact hj' ((degree_eq_of_mem_freeGrading_piece_support b d
      (DirectSum.decompose G.piece x j').property hne0).symm.trans hq)
  · rw [DFinsupp.notMem_support_iff.mp hj, ZeroMemClass.coe_zero, map_zero,
      zero_apply, eq_comm]
    refine Finset.sum_eq_zero fun j' hj' ↦ ?_; by_contra hne0
    exact hj ((degree_eq_of_mem_freeGrading_piece_support b d
      (DirectSum.decompose G.piece x j').property hne0).symm.trans hq ▸ hj')

private lemma linearIndependent_echelon (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) {S : Set (ι × Finset κ)} (y : S → (ι → ExteriorAlgebra k V))
    (hy_ne : ∀ p, y p ≠ 0) (hy_lm : ∀ p, leadingMonomial m b (y p) (hy_ne p) = p.val) :
    LinearIndependent k y := by
  let _ := m.ord; refine linearIndependent_iff.mpr fun l hl ↦ ?_; ext p; by_contra hne0
  have hsupp : l.support.Nonempty := ⟨p, Finsupp.mem_support_iff.mpr hne0⟩
  let p₀ := l.support.max' hsupp
  have hp₀_ne : l p₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
  have h0' : (∑ q ∈ l.support, l q • y q) = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hcoeff0 := congrArg (fun z ↦ (freeBasis b).repr z p₀.val) h0'
  rw [map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum, map_zero, zero_apply,
    Finset.sum_eq_single p₀] at hcoeff0
  · rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply, smul_eq_mul, ← hy_lm p₀] at hcoeff0
    exact (mul_ne_zero hp₀_ne (repr_leadingMonomial_ne_zero m b (hy_ne p₀))) hcoeff0
  · intro q hq hqp₀
    have hlt : m.ord.lt q.val p₀.val :=
      lt_of_le_of_ne (Finset.le_max' _ q hq) (fun h ↦ hqp₀ (Subtype.ext h))
    rw [map_smul, FunLike.evalAddMonoidHom_apply, smul_apply,
      repr_eq_zero_of_leadingMonomial_lt m b (hy_ne q) (hy_lm q ▸ hlt), smul_zero]
  · intro hnot; exact (hnot (Finset.max'_mem _ hsupp)).elim

private lemma span_echelon_eq (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    (d : ι → ℤ) (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ)
    (Sj : Set (ι × Finset κ))
    (hSj : ∀ z : ((freeGrading k V d).submodule M hM).piece j,
      ∀ hne : (z : ι → ExteriorAlgebra k V) ≠ 0,
        leadingMonomial m b (z : ι → ExteriorAlgebra k V) hne ∈ Sj)
    (y : Sj → ((freeGrading k V d).submodule M hM).piece j)
    (hy_ne : ∀ p, (y p : ι → ExteriorAlgebra k V) ≠ 0)
    (hy_lm : ∀ p, leadingMonomial m b (y p : ι → ExteriorAlgebra k V) (hy_ne p) = p.val) :
    Submodule.span k (Set.range y) = ⊤ := by
  let G := freeGrading k V d; let _ := m.ord; rw [eq_top_iff]; intro z _
  let P (p : ι × Finset κ) : Prop := ∀ z : (G.submodule M hM).piece j,
    (∀ hne : (z : ι → ExteriorAlgebra k V) ≠ 0,
      m.ord.le (leadingMonomial m b (z : ι → ExteriorAlgebra k V) hne) p) →
    z ∈ Submodule.span k (Set.range y)
  have hred : ∀ p, P p := fun p ↦ m.wf.induction p fun p ih z hz ↦ by
    by_cases h0 : (z : ι → ExteriorAlgebra k V) = 0
    · have hz0 : z = 0 := Subtype.ext (Subtype.ext h0); rw [hz0]; exact Submodule.zero_mem _
    · let q := leadingMonomial m b (z : ι → ExteriorAlgebra k V) h0
      have hq_mem : q ∈ Sj := hSj z h0
      let r : k := ((freeBasis b).repr (z : ι → ExteriorAlgebra k V) q) /
        ((freeBasis b).repr (y ⟨q, hq_mem⟩ : ι → ExteriorAlgebra k V) q)
      let z' : (G.submodule M hM).piece j := z - r • y ⟨q, hq_mem⟩
      have hz'_lt : ∀ hne' : (z' : ι → ExteriorAlgebra k V) ≠ 0,
          m.ord.lt (leadingMonomial m b (z' : ι → ExteriorAlgebra k V) hne') p := by
        intro hne'; refine lt_of_lt_of_le ?_ (hz h0)
        dsimp only [leadingMonomial]; rw [Finset.max'_lt_iff]; intro s hs
        have hne_sq : s ≠ q := by
          rintro rfl; refine Finsupp.mem_support_iff.mp hs ?_
          change (freeBasis b).repr ((z : ι → ExteriorAlgebra k V) -
            r • (y ⟨q, hq_mem⟩ : ι → ExteriorAlgebra k V)) q = 0
          rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]; dsimp only [r]
          have hdenom : (freeBasis b).repr (y ⟨q, hq_mem⟩ : ι → ExteriorAlgebra k V) q ≠ 0 := by
            have hne_lm := repr_leadingMonomial_ne_zero m b (hy_ne ⟨q, hq_mem⟩)
            rw [hy_lm ⟨q, hq_mem⟩] at hne_lm; exact hne_lm
          rw [div_mul_cancel₀ _ hdenom, sub_self]
        have hle_sq : m.ord.le s q := by
          by_contra hgt; have hlt_qs : m.ord.lt q s := not_le.mp hgt
          refine Finsupp.mem_support_iff.mp hs ?_
          change (freeBasis b).repr ((z : ι → ExteriorAlgebra k V) -
            r • (y ⟨q, hq_mem⟩ : ι → ExteriorAlgebra k V)) s = 0
          rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
            repr_eq_zero_of_leadingMonomial_lt m b h0 hlt_qs,
            repr_eq_zero_of_leadingMonomial_lt m b (hy_ne ⟨q, hq_mem⟩)
              ((hy_lm ⟨q, hq_mem⟩).symm ▸ hlt_qs), mul_zero, sub_zero]
        exact lt_of_le_of_ne hle_sq hne_sq
      by_cases h0' : (z' : ι → ExteriorAlgebra k V) = 0
      · have hz'0 : z' = 0 := Subtype.ext (Subtype.ext h0')
        have hz'0' : z - r • y ⟨q, hq_mem⟩ = 0 := hz'0
        rw [show z = r • y ⟨q, hq_mem⟩ from by
          rw [← sub_add_cancel z (r • y ⟨q, hq_mem⟩), hz'0', zero_add]]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨q, hq_mem⟩, rfl⟩)
      · have hmem' := ih (leadingMonomial m b (z' : ι → ExteriorAlgebra k V) h0')
          (hz'_lt h0') z' fun _ ↦ le_rfl
        rw [(sub_add_cancel z _).symm]
        exact Submodule.add_mem _ hmem'
          (Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨q, hq_mem⟩, rfl⟩))
  by_cases h0 : (z : ι → ExteriorAlgebra k V) = 0
  · rw [(Subtype.ext (Subtype.ext h0) : z = 0)]; exact Submodule.zero_mem _
  · exact hred (leadingMonomial m b (z : ι → ExteriorAlgebra k V) h0) z fun _ ↦ le_rfl

/-- In every degree `j : ℤ`, `finrank ((inM)_j) = finrank (M_j)`. -/
theorem finrank_submodule_piece_initialSubmodule_eq [Finite κ] (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    Module.finrank k (((freeGrading k V d).submodule (initialSubmodule m b M)
          (isHomogeneous_initialSubmodule m b d M)).piece j) =
      Module.finrank k (((freeGrading k V d).submodule M hM).piece j) := by
  classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ; let G := freeGrading k V d
  let Sj : Set (ι × Finset κ) := {p | ∃ (x : ι → ExteriorAlgebra k V) (_ : x ∈ G.piece j)
    (_ : x ∈ M) (hx : x ≠ 0), leadingMonomial m b x hx = p}
  let _ : Fintype Sj := Fintype.ofFinite Sj
  have hSj_deg : ∀ p ∈ Sj, d p.1 + (p.2.card : ℤ) = j := by
    rintro p ⟨x, hxG, _, hx, rfl⟩
    exact degree_eq_of_mem_freeGrading_piece_support b d hxG (repr_leadingMonomial_ne_zero m b hx)
  let eIn : (G.submodule (initialSubmodule m b M)
      (isHomogeneous_initialSubmodule m b d M)).piece j ≃ₗ[k]
      Submodule.span k (freeBasis b '' Sj) :=
    { toFun := fun ⟨⟨y, hyM⟩, hyG⟩ ↦ ⟨y, by
        rw [G.submodule_piece] at hyG; change y ∈ G.piece j at hyG
        rw [(freeBasis b).mem_span_image]; intro p hp
        obtain ⟨x, hxM, hxne, rfl⟩ := ((freeBasis b).mem_span_image.mp
          ((mem_initialSubmodule_iff m b M y).mp hyM)) hp
        let xj := (DirectSum.decompose G.piece x j : ι → ExteriorAlgebra k V)
        have hxjG : xj ∈ G.piece j := (DirectSum.decompose G.piece x j).property
        have hdeg : d (leadingMonomial m b x hxne).1 +
            ((leadingMonomial m b x hxne).2.card : ℤ) = j :=
          degree_eq_of_mem_freeGrading_piece_support b d hyG (Finsupp.mem_support_iff.mp hp)
        have hrepr_xj := repr_decompose_freeGrading_eq b d x j hdeg
        have hxj_ne : xj ≠ 0 := by
          intro h0; change (DirectSum.decompose G.piece x j : ι → ExteriorAlgebra k V) = 0 at h0
          rw [h0, map_zero, zero_apply] at hrepr_xj
          exact repr_leadingMonomial_ne_zero m b hxne hrepr_xj.symm
        have hxj_lm : leadingMonomial m b xj hxj_ne = leadingMonomial m b x hxne := by
          refine leadingMonomial_eq_of_le m b hxj_ne (Finsupp.mem_support_iff.mpr ?_) fun q hq ↦ ?_
          · rw [hrepr_xj]; exact repr_leadingMonomial_ne_zero m b hxne
          · let _ := m.ord; by_contra hlt
            have hq_deg := degree_eq_of_mem_freeGrading_piece_support b d hxjG
              (Finsupp.mem_support_iff.mp hq)
            exact Finsupp.mem_support_iff.mp hq
              ((repr_decompose_freeGrading_eq b d x j hq_deg).trans
                (repr_eq_zero_of_leadingMonomial_lt m b hxne (not_le.mp hlt)))
        exact ⟨xj, hxjG, hM j hxM, hxj_ne, hxj_lm⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, (mem_initialSubmodule_iff m b M y).mpr
        (Submodule.span_mono (Set.image_mono fun p hp ↦ by
          obtain ⟨x, _, hxM, hne, hlm⟩ := hp; exact ⟨x, hxM, hne, hlm⟩) hy)⟩, by
        rw [G.submodule_piece]; change y ∈ G.piece j
        refine (Submodule.span_le.mpr ?_) hy; rintro _ ⟨p, hp, rfl⟩
        rw [← hSj_deg p hp]; exact freeBasis_mem_freeGrading b d p.1 p.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hex : ∀ p : Sj, ∃ y : (G.submodule M hM).piece j, ∃ hne : (y : ι → ExteriorAlgebra k V) ≠ 0,
      leadingMonomial m b (y : ι → ExteriorAlgebra k V) hne = p.val := by
    rintro ⟨p, x, hxG, hxM, hxne, hlm⟩
    exact ⟨⟨⟨x, hxM⟩, by simpa [G.submodule_piece] using hxG⟩, hxne, hlm⟩
  let y (p : Sj) := Classical.choose (hex p)
  have hy_ne (p : Sj) := (Classical.choose_spec (hex p)).1
  have hy_lm (p : Sj) := (Classical.choose_spec (hex p)).2
  let incl : (G.submodule M hM).piece j →ₗ[k] (ι → ExteriorAlgebra k V) :=
    (M.subtype.restrictScalars k).comp ((G.submodule M hM).piece j).subtype
  have hli : LinearIndependent k y := LinearIndependent.of_comp incl
    (linearIndependent_echelon m b (fun p ↦ (y p : ι → ExteriorAlgebra k V)) hy_ne hy_lm)
  let B := Module.Basis.mk hli (ge_of_eq (span_echelon_eq m b d M hM j Sj
    (fun ⟨⟨z', hzM⟩, hzG⟩ hne ↦ ⟨z', by rw [G.submodule_piece] at hzG; exact hzG, hzM, hne, rfl⟩)
    y hy_ne hy_lm))
  have hmap : (Submodule.span k (freeBasis b '' Sj)).map (freeBasis b).repr.toLinearMap =
      Finsupp.supported k k Sj := by
    rw [Submodule.map_span, Finsupp.supported_eq_span_single]; congr 1; ext v
    simp only [Set.mem_image, LinearEquiv.coe_toLinearMap, exists_exists_and_eq_and,
      Module.Basis.repr_self]
  let eFin : Submodule.span k (freeBasis b '' Sj) ≃ₗ[k] (Sj →₀ k) :=
    ((Submodule.equivMapOfInjective (freeBasis b).repr.toLinearMap
        (freeBasis b).repr.injective _).trans
      (LinearEquiv.ofEq _ _ hmap)).trans (Finsupp.supportedEquivFinsupp Sj)
  rw [eIn.finrank_eq, eFin.finrank_eq,
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis Sj k _),
    Module.finrank_eq_card_basis B]

/-- **Hilbert-function invariance under exterior initial submodules**: for every `ℤ`-homogeneous
submodule `M` and every free-module monomial order `m`, `(ι → ExteriorAlgebra k V) ⧸
initialSubmodule m b M` has the exact same `k`-dimension as `(ι → ExteriorAlgebra k V) ⧸ M` in
every degree `j : ℤ`. -/
theorem finrank_quotientPiece_initialSubmodule_eq [Finite κ] (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) (d : ι → ℤ)
    (M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V))
    (hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V d).piece M) (j : ℤ) :
    Module.finrank k (((freeGrading k V d).quotient (initialSubmodule m b M)
          (isHomogeneous_initialSubmodule m b d M)).piece j) =
      Module.finrank k (((freeGrading k V d).quotient M hM).piece j) := by
  let _ := Fintype.ofFinite κ; have _ : Module.Finite k V := Module.Finite.of_basis b
  have h1 := finrank_quotient_piece_add_finrank_submodule_piece d (initialSubmodule m b M)
    (isHomogeneous_initialSubmodule m b d M) j
  have h2 := finrank_quotient_piece_add_finrank_submodule_piece d M hM j
  rw [finrank_submodule_piece_initialSubmodule_eq m b d M hM j] at h1; omega

/-- The **initial ideal** of a left ideal `I : Ideal (ExteriorAlgebra k V)` with respect to an
exterior monomial order `m₀ : ExteriorMonomialOrder κ` and basis `b`. -/
noncomputable def initialIdeal (m₀ : ExteriorMonomialOrder κ) (b : Module.Basis κ k V)
    (I : Ideal (ExteriorAlgebra k V)) : Ideal (ExteriorAlgebra k V) :=
  slotIdeal (initialSubmodule m₀ b (directSumSubmodule fun _ : Unit ↦ I)) ()

/-- `initialIdeal m₀ b I` is an exterior monomial ideal. -/
theorem isMonomialIdeal_initialIdeal (m₀ : ExteriorMonomialOrder κ) (b : Module.Basis κ k V)
    (I : Ideal (ExteriorAlgebra k V)) : IsMonomialIdeal b (initialIdeal m₀ b I) :=
  (isMonomialSubmodule_initialSubmodule m₀ b _).isIdealDirectSum.2 ()

/-- `initialIdeal m₀ b I` is `ℕ`-homogeneous. -/
theorem isHomogeneous_initialIdeal (m₀ : ExteriorMonomialOrder κ) (b : Module.Basis κ k V)
    (I : Ideal (ExteriorAlgebra k V)) :
    (initialIdeal m₀ b I).IsHomogeneous (fun n : ℕ ↦ ⋀[k]^n V) :=
  (isMonomialIdeal_initialIdeal m₀ b I).isHomogeneous

/-- Every initial ideal is two-sided. -/
instance isTwoSided_initialIdeal (m₀ : ExteriorMonomialOrder κ) (b : Module.Basis κ k V)
    (I : Ideal (ExteriorAlgebra k V)) : (initialIdeal m₀ b I).IsTwoSided :=
  (isMonomialIdeal_initialIdeal m₀ b I).isTwoSided

theorem basis_mem_initialIdeal_iff (m₀ : ExteriorMonomialOrder κ) (b : Module.Basis κ k V)
    (I : Ideal (ExteriorAlgebra k V)) (σ : Finset κ) :
    b.ExteriorAlgebra σ ∈ initialIdeal m₀ b I ↔
      ∃ (a : ExteriorAlgebra k V) (_ : a ∈ I) (ha : (fun _ : Unit ↦ a) ≠ 0),
        leadingMonomial m₀ b (fun _ : Unit ↦ a) ha = ((), σ) := by
  rw [initialIdeal, mem_slotIdeal_iff, ← freeBasis_apply b () σ, mem_initialSubmodule_iff,
    (freeBasis b).mem_span_image]
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, hne, hlm⟩ p hp ↦ ?_⟩
  · have hsupp : ((), σ) ∈ ((freeBasis b).repr (freeBasis b ((), σ))).support := by
      rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨x, hxM, hxne, hlm⟩ := h hsupp
    refine ⟨x (), (mem_directSumSubmodule_iff _ _).mp hxM (), fun h0 ↦ hxne ?_, ?_⟩
    · ext ⟨⟩; exact congrFun h0 ()
    · convert hlm
  · rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero, Finset.mem_coe,
      Finset.mem_singleton] at hp; rw [hp]
    exact ⟨fun _ ↦ a, (mem_directSumSubmodule_iff _ _).mpr fun _ ↦ ha, hne, hlm⟩

/-- For any `directSumSubmodule I`, `initialSubmodule m b (directSumSubmodule I)` splits
componentwise as `directSumSubmodule fun i ↦ initialIdeal (m.restrict i) b (I i)`. -/
theorem initialSubmodule_directSumSubmodule (m : ExteriorFreeMonomialOrder κ ι)
    (b : Module.Basis κ k V) (I : ι → Ideal (ExteriorAlgebra k V)) :
    initialSubmodule m b (directSumSubmodule I) =
      directSumSubmodule fun i ↦ initialIdeal (m.restrict i) b (I i) := by
  classical
  have hids := (isMonomialSubmodule_initialSubmodule m b (directSumSubmodule I)).isIdealDirectSum
  rw [hids.1]; congr 1; ext i a
  rw [(hids.2 i).mem_iff, (isMonomialIdeal_initialIdeal (m.restrict i) b (I i)).mem_iff]
  refine forall₂_congr fun σ _ ↦ ?_
  rw [mem_slotIdeal_iff, ← freeBasis_apply b i σ, mem_initialSubmodule_iff,
    (freeBasis b).mem_span_image, basis_mem_initialIdeal_iff]
  refine ⟨fun h ↦ ?_, fun ⟨a', ha', hne', hlm'⟩ p hp ↦ ?_⟩
  · have hsupp : (i, σ) ∈ ((freeBasis b).repr (freeBasis b (i, σ))).support := by
      rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨x, hxM, hxne, hlm⟩ := h hsupp
    have hxi_ne : (fun _ : Unit ↦ x i) ≠ 0 := fun h0 ↦ by
      have hc := repr_leadingMonomial_ne_zero m b hxne
      rw [hlm, freeBasis_repr_apply, show x i = 0 from congrFun h0 (),
        map_zero, zero_apply] at hc; exact hc rfl
    refine ⟨x i, (mem_directSumSubmodule_iff _ _).mp hxM i, hxi_ne,
      leadingMonomial_eq_of_le (m.restrict i) b hxi_ne ?_ fun ⟨⟨⟩, τ⟩ hτ ↦ ?_⟩
    · have hsupp' := leadingMonomial_mem_support m b hxne; rw [hlm] at hsupp'
      simpa [Finsupp.mem_support_iff] using hsupp'
    · have hτ' : (i, τ) ∈ ((freeBasis b).repr x).support := by
        simpa [Finsupp.mem_support_iff] using hτ
      have hle := hlm ▸ le_leadingMonomial_of_mem_support m b hxne hτ'
      exact ord_le_of_not_lt (m.restrict i).ord fun hlt ↦
        ord_lt_not_gt m.ord hle ((m.restrict_ord_lt_iff i σ τ).mpr hlt)
  · rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero, Finset.mem_coe,
      Finset.mem_singleton] at hp; rw [hp]
    let x : ι → ExteriorAlgebra k V := Pi.single i a'
    have hxM : x ∈ directSumSubmodule I := by
      rw [mem_directSumSubmodule_iff]; intro j; by_cases hj : j = i
      · subst hj; simpa [x] using ha'
      · simp [x, Pi.single_eq_of_ne hj]
    have hxne : x ≠ 0 := fun h0 ↦ hne' (by ext ⟨⟩; simpa [x] using congrFun h0 i)
    refine ⟨x, hxM, hxne, leadingMonomial_eq_of_le m b hxne ?_ fun ⟨j, τ⟩ hτ ↦ ?_⟩
    · have hsupp' := leadingMonomial_mem_support (m.restrict i) b hne'; rw [hlm'] at hsupp'
      simpa [x, Finsupp.mem_support_iff] using hsupp'
    · have hji : j = i := by
        by_contra hne; simp [x, Finsupp.mem_support_iff, Pi.single_eq_of_ne hne] at hτ
      subst hji
      have hτ' : ((), τ) ∈ ((freeBasis b).repr (fun _ : Unit ↦ a')).support := by
        simpa [x, Finsupp.mem_support_iff] using hτ
      have hle := hlm' ▸ le_leadingMonomial_of_mem_support (m.restrict j) b hne' hτ'
      exact ord_le_of_not_lt m.ord fun hlt ↦
        ord_lt_not_gt (m.restrict j).ord hle ((m.restrict_ord_lt_iff j σ τ).mpr hlt)

/-- Componentwise splitting of `initialSubmodule m b M` for any `ids`-submodule `M`. -/
theorem initialSubmodule_eq_directSumSubmodule_of_isIdealDirectSum [DecidableEq ι]
    (m : ExteriorFreeMonomialOrder κ ι) (b : Module.Basis κ k V)
    {M : Submodule (ExteriorAlgebra k V) (ι → ExteriorAlgebra k V)} (hM : IsIdealDirectSum M) :
    initialSubmodule m b M =
      directSumSubmodule fun i ↦ initialIdeal (m.restrict i) b (slotIdeal M i) := by
  nth_rw 1 [hM]; exact initialSubmodule_directSumSubmodule m b (slotIdeal M)

/-- Hilbert-function invariance for exterior initial ideals: for every `ℕ`-homogeneous left ideal
`I` of `ExteriorAlgebra k V`, the degree-`n` quotient piece of `ExteriorAlgebra k V ⧸
initialIdeal m₀ b I` has the exact same `k`-dimension as that of `ExteriorAlgebra k V ⧸ I`. -/
theorem finrank_quotientPiece_initialIdeal_eq [Finite κ] (m₀ : ExteriorMonomialOrder κ)
    (b : Module.Basis κ k V) {I : Ideal (ExteriorAlgebra k V)} [I.IsTwoSided]
    (hI : I.IsHomogeneous (fun n : ℕ ↦ ⋀[k]^n V)) (n : ℕ) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (fun j : ℕ ↦ ⋀[k]^j V)
        (initialIdeal m₀ b I) n) =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (fun j : ℕ ↦ ⋀[k]^j V) I n) := by
  let _ := Fintype.ofFinite κ; have _ : Module.Finite k V := Module.Finite.of_basis b
  let M : Submodule (ExteriorAlgebra k V) (Unit → ExteriorAlgebra k V) :=
    directSumSubmodule fun _ ↦ I
  have hM : DirectSum.SetLike.IsHomogeneous (freeGrading k V (0 : Unit → ℤ)).piece M :=
    isHomogeneous_directSumSubmodule 0 _ fun _ ↦ hI
  have hq := finrank_quotientPiece_initialSubmodule_eq m₀ b (0 : Unit → ℤ) M hM (n : ℤ)
  have hR := finrank_quotientPiece_directSumSubmodule (0 : Unit → ℤ) (fun _ : Unit ↦ I) hM (n : ℤ)
  have hEq_ideal : ∀ u : Unit, initialIdeal (m₀.restrict u) b I = initialIdeal m₀ b I := by
    rintro ⟨⟩; ext a; rw [(isMonomialIdeal_initialIdeal (m₀.restrict ()) b I).mem_iff,
      (isMonomialIdeal_initialIdeal m₀ b I).mem_iff]
    refine forall₂_congr fun σ _ ↦ ?_; rw [basis_mem_initialIdeal_iff, basis_mem_initialIdeal_iff]
    refine exists₂_congr fun c _ ↦ exists_congr fun hc ↦ ⟨fun h ↦ leadingMonomial_eq_of_le m₀ b hc
        (h ▸ leadingMonomial_mem_support (m₀.restrict ()) b hc) fun ⟨⟨⟩, τ⟩ hτ ↦ ?_,
      fun h ↦ leadingMonomial_eq_of_le (m₀.restrict ()) b hc
        (h ▸ leadingMonomial_mem_support m₀ b hc) fun ⟨⟨⟩, τ⟩ hτ ↦ ?_⟩
    · exact ord_le_of_not_lt m₀.ord fun hlt ↦ ord_lt_not_gt (m₀.restrict ()).ord
        (h ▸ le_leadingMonomial_of_mem_support (m₀.restrict ()) b hc hτ)
        ((m₀.restrict_ord_lt_iff () σ τ).mp hlt)
    · exact ord_le_of_not_lt (m₀.restrict ()).ord fun hlt ↦ ord_lt_not_gt m₀.ord
        (h ▸ le_leadingMonomial_of_mem_support m₀ b hc hτ) ((m₀.restrict_ord_lt_iff () σ τ).mpr hlt)
  let J : Unit → Ideal (ExteriorAlgebra k V) := fun _ ↦ initialIdeal m₀ b I
  have hSub : initialSubmodule m₀ b M = directSumSubmodule J := by
    rw [initialSubmodule_directSumSubmodule]; congr 1; ext ⟨⟩ a; simp [J, hEq_ideal ()]
  have hJ : DirectSum.SetLike.IsHomogeneous (freeGrading k V (0 : Unit → ℤ)).piece
      (directSumSubmodule J) :=
    isHomogeneous_directSumSubmodule 0 J fun _ ↦ isHomogeneous_initialIdeal m₀ b I
  have hL := finrank_quotientPiece_directSumSubmodule (0 : Unit → ℤ) J hJ (n : ℤ)
  have hcongr : ∀ {N₁ N₂ : Submodule (ExteriorAlgebra k V) (Unit → ExteriorAlgebra k V)}
      (_ : N₁ = N₂) {h₁ : DirectSum.SetLike.IsHomogeneous (freeGrading k V (0 : Unit → ℤ)).piece N₁}
      {h₂ : DirectSum.SetLike.IsHomogeneous (freeGrading k V (0 : Unit → ℤ)).piece N₂},
      Module.finrank k (((freeGrading k V (0 : Unit → ℤ)).quotient N₁ h₁).piece (n : ℤ)) =
        Module.finrank k (((freeGrading k V (0 : Unit → ℤ)).quotient N₂ h₂).piece (n : ℤ)) := by
    intro _ _ hEq _ _; subst hEq; rfl
  rw [hcongr hSub (h₂ := hJ)] at hq; rw [hq, hR] at hL
  simp only [Pi.zero_apply, sub_zero, Int.natCast_nonneg, ↓reduceIte,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, J] at hL
  exact hL.symm

end InitialSubmodule

/-! ### 4. Nontriviality and Sharpness Witnesses -/
section Witnesses
/-- Over any field `k`, `M = ExteriorAlgebra k (Fin 2 → k) • (1, 1)` inside
`Fin 2 → ExteriorAlgebra k (Fin 2 → k)` is `ℤ`-homogeneous for `freeGrading k _ 0` and NOT an
`ids`-submodule, yet `initialSubmodule pot b M` is an `ids`-submodule (`≠ M`, `≠ ⊥`, `≠ ⊤`)
whose quotient shares the exact same Hilbert function `(1, 2, 1)` in degrees `0, 1, 2`. -/
theorem exists_isHomogeneous_not_isIdealDirectSum_initialSubmodule (k : Type*) [Field k] :
    ∃ (M : Submodule (ExteriorAlgebra k (Fin 2 → k)) (Fin 2 → ExteriorAlgebra k (Fin 2 → k)))
      (hM : DirectSum.SetLike.IsHomogeneous
        (freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).piece M),
      ¬ IsIdealDirectSum M ∧
        IsIdealDirectSum (initialSubmodule ExteriorFreeMonomialOrder.pot
          (Pi.basisFun k (Fin 2)) M) ∧
        initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2)) M ≠ M ∧
        initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2)) M ≠ ⊥ ∧
        initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2)) M ≠ ⊤ ∧
        (∀ j : ℤ,
          Module.finrank k (((freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).quotient
            (initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2)) M)
            (isHomogeneous_initialSubmodule ExteriorFreeMonomialOrder.pot
              (Pi.basisFun k (Fin 2)) 0 M)).piece j) =
          Module.finrank k
            (((freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).quotient M hM).piece j)) ∧
        Module.finrank k
          (((freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).quotient M hM).piece 0) = 1 ∧
        Module.finrank k
          (((freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).quotient M hM).piece 1) = 2 ∧
        Module.finrank k
          (((freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).quotient M hM).piece 2) = 1 := by
  let E := ExteriorAlgebra k (Fin 2 → k); let b := Pi.basisFun k (Fin 2)
  let G := freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ); let g : Fin 2 → E := fun _ ↦ 1
  let M : Submodule E (Fin 2 → E) := Submodule.span E ({g} : Set (Fin 2 → E))
  have hg_mem : g ∈ G.piece 0 := by
    rw [mem_freeGrading_piece_iff]; intro i; simp only [Pi.zero_apply, sub_zero]
    exact SetLike.one_mem_graded _
  have hM : DirectSum.SetLike.IsHomogeneous G.piece M :=
    isHomogeneous_span_freeGrading (0 : Fin 2 → ℤ) ({g} : Set (Fin 2 → E))
      fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ⟨0, hg_mem⟩
  have hMeq : ∀ x ∈ M, x 0 = x 1 := fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx; rfl
  have hnot_ids : ¬ IsIdealDirectSum M := fun hids ↦ by
    have heq := hMeq _ ((isIdealDirectSum_iff_forall_single_mem M).mp hids
      (Submodule.subset_span (Set.mem_singleton g)) 0)
    simp [g] at heq
  let pot := ExteriorFreeMonomialOrder.pot (κ := Fin 2) (ι := Fin 2)
  let inM := initialSubmodule pot b M
  have hg_ne : g ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hg_lm : leadingMonomial pot b g hg_ne = (1, ∅) := by
    refine leadingMonomial_eq_of_le pot b hg_ne ?_ fun ⟨i, σ⟩ hσ ↦ ?_
    · rw [Finsupp.mem_support_iff, freeBasis_repr_apply]; change (b.ExteriorAlgebra.repr 1) ∅ ≠ 0
      rw [show (1 : E) = b.ExteriorAlgebra ∅ by simp [ExteriorAlgebra.basis_apply],
        Module.Basis.repr_self, Finsupp.single_eq_same]; exact one_ne_zero
    · have hσ0 : σ = ∅ := by
        rw [Finsupp.mem_support_iff, freeBasis_repr_apply] at hσ
        change (b.ExteriorAlgebra.repr 1) σ ≠ 0 at hσ
        rw [show (1 : E) = b.ExteriorAlgebra ∅ by simp [ExteriorAlgebra.basis_apply],
          Module.Basis.repr_self, Finsupp.single_apply] at hσ
        by_contra hne; exact hσ (ite_eq_right hne)
      subst hσ0; fin_cases i
      · exact ord_lt_le pot.ord
          ((ExteriorFreeMonomialOrder.pot_ord_lt_iff (0 : Fin 2) (1 : Fin 2) ∅ ∅).mpr
            (Or.inl zero_lt_one))
      · exact ord_le_refl pot.ord ((1 : Fin 2), ∅)
  have h10_in : freeBasis b ((1 : Fin 2), ∅) ∈ inM := by
    rw [mem_initialSubmodule_iff]
    exact Submodule.subset_span ⟨(1, ∅), ⟨g, Submodule.subset_span (Set.mem_singleton _),
      hg_ne, hg_lm⟩, rfl⟩
  have h00_not : freeBasis b ((0 : Fin 2), ∅) ∉ inM := by
    intro hmem; rw [mem_initialSubmodule_iff, (freeBasis b).mem_span_image] at hmem
    have hsupp : ((0 : Fin 2), ∅) ∈
        ((freeBasis b).repr (freeBasis b ((0 : Fin 2), ∅))).support := by
      rw [Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨x, hxM, hxne, hlm⟩ := hmem hsupp; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxM
    have ha_ne : a ≠ 0 := fun h0 ↦ hxne (by ext i; simp [h0])
    obtain ⟨σ₀, hσ₀⟩ := Finsupp.support_nonempty_iff.mpr
      ((b.ExteriorAlgebra.repr.map_ne_zero_iff).mpr ha_ne)
    have hle := le_leadingMonomial_of_mem_support pot b hxne
      (show ((1 : Fin 2), σ₀) ∈ ((freeBasis b).repr (a • g)).support by
        simpa [g, freeBasis_repr_apply] using hσ₀)
    rw [hlm] at hle
    exact ord_lt_not_gt pot.ord hle
      ((ExteriorFreeMonomialOrder.pot_ord_lt_iff (0 : Fin 2) (1 : Fin 2) ∅ σ₀).mpr
        (Or.inl zero_lt_one))
  have hinM_ids : IsIdealDirectSum inM :=
    (isMonomialSubmodule_initialSubmodule pot b M).isIdealDirectSum.1
  have hinM_ne_M : inM ≠ M := fun h ↦ hnot_ids (h ▸ hinM_ids)
  have hinM_ne_bot : inM ≠ ⊥ := fun h ↦ by
    have hbot : freeBasis b ((1 : Fin 2), ∅) ∈ (⊥ : Submodule E (Fin 2 → E)) := h ▸ h10_in
    rw [Submodule.mem_bot] at hbot; exact (freeBasis b).ne_zero ((1 : Fin 2), ∅) hbot
  have hinM_ne_top : inM ≠ ⊤ := fun h ↦ h00_not (h ▸ Submodule.mem_top)
  let eSub (n : ℕ) : ⋀[k]^n (Fin 2 → k) ≃ₗ[k] (G.submodule M hM).piece (n : ℤ) :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨⟨a • g, Submodule.smul_mem M a (Submodule.subset_span
          (Set.mem_singleton _))⟩, by
        rw [G.submodule_piece]; change a • g ∈ G.piece (n : ℤ); rw [mem_freeGrading_piece_iff]
        intro i; simpa [g, TauCeti.ExteriorAlgebra.integerGrading_natCast] using ha⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by ext i; simp [g]))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (by ext i; simp [g]))
      invFun := fun ⟨⟨x, _⟩, hxG⟩ ↦ ⟨x 0, by
        rw [G.submodule_piece] at hxG; simpa [TauCeti.ExteriorAlgebra.integerGrading_natCast] using
          (mem_freeGrading_piece_iff 0 (n : ℤ) x).mp hxG 0⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [g])
      right_inv := fun ⟨⟨x, hxM⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by
        ext i; fin_cases i <;> simp [g, hMeq x hxM])) }
  have hfin_choose (n : ℕ) :
      Module.finrank k ((G.quotient M hM).piece (n : ℤ)) = (2 : ℕ).choose n := by
    have _ : Module.Finite k (Fin 2 → k) := inferInstance
    have _ : Module.Finite k E := TauCeti.ExteriorAlgebra.instFinite
    have hadd := finrank_quotient_piece_add_finrank_submodule_piece (k := k) (V := Fin 2 → k)
      (0 : Fin 2 → ℤ) M hM n
    change Module.finrank k ((G.quotient M hM).piece (n : ℤ)) +
        Module.finrank k ((G.submodule M hM).piece (n : ℤ)) =
      Module.finrank k ((freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).piece (n : ℤ)) at hadd
    have htot := finrank_freeGrading_piece_eq_sum_choose b (0 : Fin 2 → ℤ) (n : ℤ)
    simp only [Pi.zero_apply, sub_zero, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      Finset.sum_const, Finset.card_fin, Fintype.card_fin, smul_eq_mul, two_mul] at htot
    have hsub : Module.finrank k ((G.submodule M hM).piece (n : ℤ)) = (2 : ℕ).choose n := by
      rw [← (eSub n).finrank_eq, exteriorPower.finrank_eq, Module.finrank_fin_fun]
    rw [hsub, htot] at hadd; omega
  have h0 : Module.finrank k ((G.quotient M hM).piece 0) = 1 := by simpa using hfin_choose 0
  have h1 : Module.finrank k ((G.quotient M hM).piece 1) = 2 := by simpa using hfin_choose 1
  have h2 : Module.finrank k ((G.quotient M hM).piece 2) = 1 := by simpa using hfin_choose 2
  exact ⟨M, hM, hnot_ids, hinM_ids, hinM_ne_M, hinM_ne_bot, hinM_ne_top,
    fun j ↦ finrank_quotientPiece_initialSubmodule_eq pot b 0 M hM j, h0, h1, h2⟩

/-- Over any field `k`, `directSumSubmodule I` (`I 0 = stanleyReisnerIdeal b (Iic {0})`,
`I 1 = (e_0 + e_1)`) is a non-monomial `ids`-module whose `pot` initial submodule splits
componentwise, is proper and monomial, and preserves the Hilbert function in all degrees. -/
theorem exists_isIdealDirectSum_not_isMonomialSubmodule_initialSubmodule (k : Type*) [Field k] :
    ∃ (I : Fin 2 → Ideal (ExteriorAlgebra k (Fin 2 → k)))
      (hM : DirectSum.SetLike.IsHomogeneous
        (freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).piece (directSumSubmodule I)),
      IsIdealDirectSum (directSumSubmodule I) ∧
        ¬ IsMonomialSubmodule (Pi.basisFun k (Fin 2)) (directSumSubmodule I) ∧
        initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2))
            (directSumSubmodule I) =
          directSumSubmodule (fun i ↦ initialIdeal
            (ExteriorFreeMonomialOrder.pot.restrict i) (Pi.basisFun k (Fin 2)) (I i)) ∧
        IsMonomialSubmodule (Pi.basisFun k (Fin 2))
          (initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2))
            (directSumSubmodule I)) ∧
        initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2))
          (directSumSubmodule I) ≠ directSumSubmodule I ∧
        initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2))
          (directSumSubmodule I) ≠ ⊥ ∧
        initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2))
          (directSumSubmodule I) ≠ ⊤ ∧
        (∀ j : ℤ,
          Module.finrank k (((freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).quotient
            (initialSubmodule ExteriorFreeMonomialOrder.pot (Pi.basisFun k (Fin 2))
              (directSumSubmodule I))
            (isHomogeneous_initialSubmodule ExteriorFreeMonomialOrder.pot
              (Pi.basisFun k (Fin 2)) 0 (directSumSubmodule I))).piece j) =
          Module.finrank k (((freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).quotient
            (directSumSubmodule I) hM).piece j)) := by
  let E := ExteriorAlgebra k (Fin 2 → k); let b := Pi.basisFun k (Fin 2)
  let I : Fin 2 → Ideal E := ![stanleyReisnerIdeal b (LowerSet.Iic ({0} : Finset (Fin 2))),
    Ideal.span ({ι k (b 0) + ι k (b 1)} : Set E)]
  have hI_hom : ∀ i : Fin 2, (I i).IsHomogeneous (fun n : ℕ ↦ ⋀[k]^n (Fin 2 → k)) := fun i ↦ by
    fin_cases i
    · exact isHomogeneous_stanleyReisnerIdeal b (LowerSet.Iic ({0} : Finset (Fin 2)))
    · refine Ideal.homogeneous_span _ _ fun _ hx ↦ ⟨1, ?_⟩
      rw [Set.mem_singleton_iff.mp hx]; change ι k (b 0) + ι k (b 1) ∈ LinearMap.range (ι k) ^ 1
      rw [pow_one]
      exact Submodule.add_mem _ (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  let M := directSumSubmodule I
  have hM : DirectSum.SetLike.IsHomogeneous (freeGrading k (Fin 2 → k) (0 : Fin 2 → ℤ)).piece M :=
    isHomogeneous_directSumSubmodule 0 I hI_hom
  have hnot_mono : ¬ IsMonomialSubmodule b M := fun hmono ↦ by
    have hslot := hmono.isIdealDirectSum.2 1; rw [slotIdeal_directSumSubmodule] at hslot
    exact not_isMonomialIdeal_span_add k hslot
  let pot := ExteriorFreeMonomialOrder.pot (κ := Fin 2) (ι := Fin 2)
  let inM := initialSubmodule pot b M
  have hinM_split : inM = directSumSubmodule (fun i ↦ initialIdeal (pot.restrict i) b (I i)) :=
    initialSubmodule_directSumSubmodule pot b I
  have hinM_mono : IsMonomialSubmodule b inM := isMonomialSubmodule_initialSubmodule pot b M
  have h01_mem : freeBasis b ((0 : Fin 2), ({1} : Finset (Fin 2))) ∈ inM := by
    rw [mem_initialSubmodule_iff]; let x : Fin 2 → E := Pi.single 0 (b.ExteriorAlgebra {1})
    have hxM : x ∈ M := by
      rw [mem_directSumSubmodule_iff]; intro i; fin_cases i
      · change b.ExteriorAlgebra {1} ∈ stanleyReisnerIdeal b (LowerSet.Iic ({0} : Finset (Fin 2)))
        exact basis_mem_stanleyReisnerIdeal b (by simp)
      · simp [x]
    have hxne : x ≠ 0 := fun h0 ↦ b.ExteriorAlgebra.ne_zero ({1} : Finset (Fin 2))
      (by simpa only [x, Pi.single_eq_same, Pi.zero_apply] using congrFun h0 0)
    have hlm : leadingMonomial pot b x hxne = (0, {1}) :=
      leadingMonomial_eq_of_le pot b hxne (by
        rw [Finsupp.mem_support_iff, freeBasis_repr_apply]
        simpa only [x, Pi.single_eq_same, Module.Basis.repr_self, Finsupp.single_eq_same]
          using (one_ne_zero : (1 : k) ≠ 0)) fun ⟨i, σ⟩ hσ ↦ by
        fin_cases i
        · have hσ' : σ = {1} := by
            rw [Finsupp.mem_support_iff, freeBasis_repr_apply] at hσ
            change (b.ExteriorAlgebra.repr (b.ExteriorAlgebra {1})) σ ≠ 0 at hσ
            rw [Module.Basis.repr_self, Finsupp.single_apply] at hσ
            simpa using hσ
          exact hσ' ▸ ord_le_refl pot.ord ((0 : Fin 2), ({1} : Finset (Fin 2)))
        · rw [Finsupp.mem_support_iff, freeBasis_repr_apply] at hσ; simp [x] at hσ
    exact Submodule.subset_span ⟨(0, {1}), ⟨x, hxM, hxne, hlm⟩, rfl⟩
  have h00_not : freeBasis b ((0 : Fin 2), ∅) ∉ inM := by
    intro hmem; rw [hinM_split, mem_directSumSubmodule_iff] at hmem
    obtain ⟨a, haI, hne, hlm⟩ := (basis_mem_initialIdeal_iff (pot.restrict 0) b (I 0) ∅).mp
      (by simpa [freeBasis_apply] using hmem 0)
    have ha_supp : ∅ ∈ (b.ExteriorAlgebra.repr a).support := by
      have hmem' := leadingMonomial_mem_support (pot.restrict 0) b hne; rw [hlm] at hmem'
      simpa [Finsupp.mem_support_iff] using hmem'
    exact (mem_stanleyReisnerIdeal_iff b).mp (haI : a ∈ stanleyReisnerIdeal b _) ∅ ha_supp (by simp)
  exact ⟨I, hM, (isIdealDirectSum_iff_exists_directSumSubmodule M).mpr ⟨I, rfl⟩, hnot_mono,
    hinM_split, hinM_mono,
    fun h ↦ hnot_mono (by dsimp only [M]; rw [← h]; exact hinM_mono),
    fun h ↦ (freeBasis b).ne_zero ((0 : Fin 2), ({1} : Finset (Fin 2)))
      (by
        have hm : freeBasis b ((0 : Fin 2), ({1} : Finset (Fin 2))) ∈
            (⊥ : Submodule E (Fin 2 → E)) := by
          simpa only [inM, M, pot, b, h] using h01_mem
        exact (Submodule.mem_bot E).mp hm),
    fun h ↦ h00_not (by
      change _ ∈ initialSubmodule pot b M; dsimp only [M, pot, b]; rw [h]; trivial),
    fun j ↦ finrank_quotientPiece_initialSubmodule_eq pot b 0 M hM j⟩
end Witnesses
end ExteriorAlgebra
