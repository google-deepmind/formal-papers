module

public import PaperLib.Algebra.GraphAlgebra.OrderIdeal
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.PNat.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Weighted Leavitt Path Algebras and Row-Finite Graph Algebras

Foundational theory of weighted quivers, universal weighted Leavitt path algebras
`Quiver.WeightedLeavittPathAlgebra k V w`, and row-finite unweighted Leavitt path algebras
`Quiver.RowFiniteLeavittPathAlgebra k V` over arbitrary quivers `V` and commutative rings `k`.

## Main declarations
* Weighted quivers: `Quiver.unitWeight`, `Quiver.vertexWeight`, `Quiver.IsUnweightedArrow`,
  `Quiver.IsWeightedArrow`.
* Weighted algebras: `Quiver.WeightedGen`, `Quiver.WeightedFreeAlg`, `Quiver.weightedRawRelatorSet`,
  `Quiver.weightedRelatorSet`, `Quiver.weightedRelatorIdeal`, `Quiver.WeightedLeavittPathAlgebra`
  (`mk`, `vertex`, `arrow`, `ghost`, `arrowOrZero`, `ghostOrZero`, `lift`, `finsetVertexSum`,
  `invol`, `opNonUnitalAlgEquiv`, `weightedGenDeg`, `weightedGrading`).
* Unweighted algebras & models: `Quiver.UnweightedGen`, `Quiver.RowFiniteLeavittPathAlgebra`
  (`lift`, `finsetVertexSum`, `invol`, `unweightedGrading`), `Quiver.weightedUnitWeightEquiv`,
  `Quiver.WeightedLeavittPathAlgebra.edgelessPUnitEquiv`, `Quiver.WeightedRoseQuiver`,
  `Quiver.MixedTwoLoopVertex`, `Quiver.mixedTwoLoopWeight`.
-/

public section

universe u v w w'
open scoped NonUnitalAlgEquiv

namespace Quiver

/-! ### 0. Internal quotient and grading infrastructure -/

private abbrev FreeNUAlg (k : Type w) [CommRing k] (α : Type u) : Type (max u w) :=
  MonoidAlgebra k (FreeSemigroup α)
section FreeQuotientInfra
variable {k : Type w} [CommRing k] {α : Type u}
private theorem freeNUAlg_addHom_ext {M : Type*} [AddCommMonoid M] {f g : FreeNUAlg k α →+ M}
    (h : ∀ m c, f (MonoidAlgebra.single m c) = g (MonoidAlgebra.single m c)) : f = g := by
  apply AddMonoidHom.ext; rintro ⟨a⟩
  induction a using Finsupp.induction_linear with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add a₁ a₂ ih₁ ih₂ =>
    change f (MonoidAlgebra.ofCoeff a₁ + MonoidAlgebra.ofCoeff a₂) =
      g (MonoidAlgebra.ofCoeff a₁ + MonoidAlgebra.ofCoeff a₂); rw [map_add, map_add, ih₁, ih₂]
  | single m c => rw [MonoidAlgebra.ofCoeff_single]; exact h m c
private theorem freeNUAlg_hom_ext {A : Type w'} [NonUnitalRing A] [Module k A]
    {φ₁ φ₂ : FreeNUAlg k α →ₙₐ[k] A}
    (h : ∀ x : α, φ₁ (MonoidAlgebra.single (FreeSemigroup.of x) 1) =
      φ₂ (MonoidAlgebra.single (FreeSemigroup.of x) 1)) : φ₁ = φ₂ := by
  apply MonoidAlgebra.nonUnitalAlgHom_ext k; intro m
  induction m using FreeSemigroup.recOnMul with
  | ih1 x => exact h x
  | ih2 x y ihx ihy =>
    have hmul : MonoidAlgebra.single (FreeSemigroup.of x * y) (1 : k) =
        MonoidAlgebra.single (FreeSemigroup.of x) 1 * MonoidAlgebra.single y 1 := by
      simp [MonoidAlgebra.single_mul_single]
    rw [hmul, map_mul, map_mul, ihx, ihy]
private theorem sum_op {M ι : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → M) :
    ∑ i ∈ s, MulOpposite.op (f i) = MulOpposite.op (∑ i ∈ s, f i) :=
  (map_sum (MulOpposite.opAddEquiv (α := M)) f s).symm
private def smulClosedSet (S : Set (FreeNUAlg k α)) : Set (FreeNUAlg k α) :=
  {r | ∃ c : k, ∃ s ∈ S, r = c • s}
private noncomputable def smulClosedIdeal (S : Set (FreeNUAlg k α)) :
    TwoSidedIdeal (FreeNUAlg k α) := TwoSidedIdeal.span (smulClosedSet S)
private theorem subset_smulClosedIdeal {S : Set (FreeNUAlg k α)} {s : FreeNUAlg k α} (hs : s ∈ S) :
    s ∈ smulClosedIdeal S := TwoSidedIdeal.subset_span ⟨1, s, hs, (one_smul k s).symm⟩
private theorem smul_mem_smulClosedIdeal {S : Set (FreeNUAlg k α)} (c : k) {x : FreeNUAlg k α}
    (hx : x ∈ smulClosedIdeal S) : c • x ∈ smulClosedIdeal S := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem _ hy =>
    rcases hy with ⟨c', s, hs, rfl⟩
    exact TwoSidedIdeal.subset_span ⟨c * c', s, hs, (mul_smul c c' s).symm⟩
  | zero => rw [smul_zero]; exact TwoSidedIdeal.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [smul_add]; exact TwoSidedIdeal.add_mem _ ih1 ih2
  | neg _ _ ih => rw [smul_neg]; exact TwoSidedIdeal.neg_mem _ ih
  | left_absorb a _ _ ih => rw [← mul_smul_comm]; exact TwoSidedIdeal.mul_mem_left _ a _ ih
  | right_absorb b _ _ ih => rw [← smul_mul_assoc]; exact TwoSidedIdeal.mul_mem_right _ _ b ih
private theorem quotLift_vanishes {A : Type w'} [NonUnitalRing A] [Module k A]
    {S : Set (FreeNUAlg k α)}
    (φ : FreeNUAlg k α →ₙₐ[k] A) (hS : ∀ s ∈ S, φ s = 0) :
    ∀ a ∈ smulClosedIdeal S, φ a = 0 := fun a ha ↦ by
  induction ha using TwoSidedIdeal.span_induction with
  | mem _ hy => rcases hy with ⟨c, s, hs, rfl⟩; rw [map_smul, hS s hs, smul_zero]
  | zero => exact map_zero φ
  | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
  | neg _ _ ih => rw [map_neg, ih, neg_zero]
  | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
  | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]
section QuotAlgLift
variable {A : Type w'} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  (I : TwoSidedIdeal (MonoidAlgebra k (FreeSemigroup α)))
  [Module k (MonoidAlgebra k (FreeSemigroup α) ⧸ I)]
  (mkA : MonoidAlgebra k (FreeSemigroup α) →ₙₐ[k] MonoidAlgebra k (FreeSemigroup α) ⧸ I)
  (hmk : ∀ a, mkA a = TwoSidedIdeal.Quotient.mk I a) (hsurj : Function.Surjective mkA)
  (φ : MonoidAlgebra k (FreeSemigroup α) →ₙₐ[k] A) (hvan : ∀ a ∈ I, φ a = 0)
private noncomputable def quotAlgLift : (MonoidAlgebra k (FreeSemigroup α) ⧸ I) →ₙₐ[k] A :=
  let φR : FreeNUAlg k α →ₙ+* A :=
    { toFun := φ, map_zero' := map_zero φ, map_add' := map_add φ, map_mul' := map_mul φ }
  { TwoSidedIdeal.Quotient.lift I φR hvan with
    map_smul' := fun c x ↦ by
      obtain ⟨a, rfl⟩ := hsurj x
      change TwoSidedIdeal.Quotient.lift I φR hvan (c • mkA a) =
        c • TwoSidedIdeal.Quotient.lift I φR hvan (mkA a)
      rw [← map_smul mkA, hmk, hmk, TwoSidedIdeal.Quotient.lift_mk,
        TwoSidedIdeal.Quotient.lift_mk]; exact map_smul φ c a }
omit [IsScalarTower k A A] [SMulCommClass k A A] in
private theorem quotAlgLift_mk (a : FreeNUAlg k α) :
    quotAlgLift I mkA hmk hsurj φ hvan (mkA a) = φ a := by
  rw [hmk]; exact TwoSidedIdeal.Quotient.lift_mk I _ hvan a
end QuotAlgLift
private theorem twoSidedIdeal_sum_mem {R ι : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R)
    (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ I) : (∑ i ∈ s, f i) ∈ I := sum_mem h
private def wordDeg {ι : Type*} [AddCommMonoid ι] (deg : α → ι) (m : FreeSemigroup α) : ι :=
  Multiplicative.toAdd (FreeSemigroup.lift (fun a ↦ Multiplicative.ofAdd (deg a)) m)
variable (k) in
private def freeGrade {ι : Type*} [AddCommMonoid ι] (deg : α → ι) (d : ι) :
    Submodule k (FreeNUAlg k α) where
  carrier := {x | ∀ m ∈ x.coeff.support, wordDeg deg m = d}
  zero_mem' _ hm := by simp at hm
  add_mem' {x y} hx hy m hm := by
    classical
    rw [MonoidAlgebra.coeff_add] at hm
    exact (Finset.mem_union.mp (Finsupp.support_add hm)).elim (hx m) (hy m)
  smul_mem' _ _ hx m hm := by
    rw [MonoidAlgebra.coeff_smul] at hm; exact hx m (Finsupp.support_smul hm)
private theorem single_mem_freeGrade {ι : Type*} [AddCommMonoid ι] (deg : α → ι)
    (m : FreeSemigroup α) (c : k) :
    MonoidAlgebra.single m c ∈ freeGrade k deg (wordDeg deg m) := fun _ hm' ↦ by
  rw [MonoidAlgebra.coeff_single] at hm'
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hm')]
private theorem of_mem_freeGrade {ι : Type*} [AddCommMonoid ι] (deg : α → ι) (a : α) :
    MonoidAlgebra.single (FreeSemigroup.of a) (1 : k) ∈ freeGrade k deg (deg a) := by
  simpa [wordDeg] using single_mem_freeGrade (k := k) deg (FreeSemigroup.of a) 1
private theorem mul_mem_freeGrade {ι : Type*} [AddCommMonoid ι] (deg : α → ι) {d₁ d₂ : ι}
    {x y : FreeNUAlg k α} (hx : x ∈ freeGrade k deg d₁) (hy : y ∈ freeGrade k deg d₂) :
    x * y ∈ freeGrade k deg (d₁ + d₂) := by
  rw [MonoidAlgebra.mul_def]
  refine Submodule.sum_mem _ fun m₁ hm₁ ↦ Submodule.sum_mem _ fun m₂ hm₂ ↦ ?_
  have hd : wordDeg deg (m₁ * m₂) = d₁ + d₂ := by rw [← hx m₁ hm₁, ← hy m₂ hm₂]; simp [wordDeg]
  rw [← hd]; exact single_mem_freeGrade deg (m₁ * m₂) (x.coeff m₁ * y.coeff m₂)
variable (k) in
private noncomputable def freeProj {ι : Type*} [AddCommMonoid ι] [DecidableEq ι] (deg : α → ι)
    (d : ι) : FreeNUAlg k α →ₗ[k] FreeNUAlg k α where
  toFun x := MonoidAlgebra.ofCoeff (Finsupp.filter (fun m ↦ wordDeg deg m = d) x.coeff)
  map_add' _ _ := by apply MonoidAlgebra.coeff_injective; simp [Finsupp.filter_add]
  map_smul' c x := by
    apply MonoidAlgebra.coeff_injective; ext m; by_cases h : wordDeg deg m = d <;> simp [h]
private theorem freeProj_mem_freeGrade {ι : Type*} [AddCommMonoid ι] [DecidableEq ι]
    (deg : α → ι) (d : ι) (x : FreeNUAlg k α) : freeProj k deg d x ∈ freeGrade k deg d := by
  intro m hm; rw [Finsupp.mem_support_iff] at hm
  change Finsupp.filter (fun m ↦ wordDeg deg m = d) x.coeff m ≠ 0 at hm
  by_contra hne; exact hm (by simp [hne])
private theorem freeProj_of_mem_freeGrade {ι : Type*} [AddCommMonoid ι] [DecidableEq ι]
    (deg : α → ι) {d d' : ι} {x : FreeNUAlg k α} (hx : x ∈ freeGrade k deg d) :
    freeProj k deg d' x = if d' = d then x else 0 := by
  apply MonoidAlgebra.coeff_injective; ext m
  change Finsupp.filter (fun m ↦ wordDeg deg m = d') x.coeff m = _
  by_cases hm : m ∈ x.coeff.support
  · split_ifs with hd <;> simp [hx m hm, hd, Ne.symm]
  · have h0 := Finsupp.notMem_support_iff.mp hm
    split_ifs <;> simp [Finsupp.filter_apply, h0]
private theorem sum_freeProj_eq_self {ι : Type*} [AddCommMonoid ι] [DecidableEq ι]
    (deg : α → ι) (x : FreeNUAlg k α) :
    ∑ d ∈ x.coeff.support.image (wordDeg deg), freeProj k deg d x = x := by
  apply MonoidAlgebra.coeff_injective; ext m
  rw [show (∑ d ∈ x.coeff.support.image (wordDeg deg), freeProj k deg d x).coeff m =
      ∑ d ∈ x.coeff.support.image (wordDeg deg), (freeProj k deg d x).coeff m from
    map_sum ((FunLike.evalAddMonoidHom _ m).comp
      (MonoidAlgebra.coeffAddEquiv (R := k) (M := FreeSemigroup α)).toAddMonoidHom) _ _]
  by_cases hm : m ∈ x.coeff.support
  · rw [Finset.sum_eq_single (wordDeg deg m)]
    · change Finsupp.filter (fun m' ↦ wordDeg deg m' = wordDeg deg m) x.coeff m = x.coeff m; simp
    · intro d _ hd; change Finsupp.filter (fun m' ↦ wordDeg deg m' = d) x.coeff m = 0
      simp [Ne.symm hd]
    · exact fun hnot ↦ absurd (Finset.mem_image_of_mem _ hm) hnot
  · have h0 : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [h0]; exact Finset.sum_eq_zero fun d _ ↦ by
      change Finsupp.filter (fun m' ↦ wordDeg deg m' = d) x.coeff m = 0
      rw [Finsupp.filter_apply, h0, ite_self]
private theorem freeProj_mul_mem {ι : Type*} [AddCommMonoid ι] [DecidableEq ι] (deg : α → ι)
    {I : TwoSidedIdeal (FreeNUAlg k α)} {a b : FreeNUAlg k α} (d : ι)
    (h : ∀ d₁ d₂, freeProj k deg d₁ a * freeProj k deg d₂ b ∈ I) :
    freeProj k deg d (a * b) ∈ I := by
  have hsplit : a * b = ∑ d₁ ∈ a.coeff.support.image (wordDeg deg),
      ∑ d₂ ∈ b.coeff.support.image (wordDeg deg), freeProj k deg d₁ a * freeProj k deg d₂ b := by
    conv_lhs => rw [← sum_freeProj_eq_self (k := k) deg a, ← sum_freeProj_eq_self (k := k) deg b]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hsplit, map_sum]; refine twoSidedIdeal_sum_mem I _ _ fun d₁ _ ↦ ?_
  rw [map_sum]; refine twoSidedIdeal_sum_mem I _ _ fun d₂ _ ↦ ?_
  rw [freeProj_of_mem_freeGrade deg
    (mul_mem_freeGrade deg (freeProj_mem_freeGrade deg d₁ a) (freeProj_mem_freeGrade deg d₂ b))]
  split_ifs; exacts [h d₁ d₂, TwoSidedIdeal.zero_mem _]
private theorem freeProj_mem_smulClosedIdeal {ι : Type*} [AddCommMonoid ι] [DecidableEq ι]
    (deg : α → ι) {S : Set (FreeNUAlg k α)} (hS : ∀ s ∈ S, ∃ d, s ∈ freeGrade k deg d) :
    ∀ x ∈ smulClosedIdeal S, ∀ d : ι, freeProj k deg d x ∈ smulClosedIdeal S := fun x hx ↦ by
  induction hx using TwoSidedIdeal.span_induction with
  | mem _ hy =>
    rcases hy with ⟨c, s, hs, rfl⟩; rcases hS s hs with ⟨d₀, hd₀⟩; intro d
    rw [map_smul, freeProj_of_mem_freeGrade deg hd₀]; split_ifs
    · exact TwoSidedIdeal.subset_span ⟨c, s, hs, rfl⟩
    · rw [smul_zero]; exact TwoSidedIdeal.zero_mem _
  | zero => intro _; rw [map_zero]; exact TwoSidedIdeal.zero_mem _
  | add _ _ _ _ ih1 ih2 => intro d; rw [map_add]; exact TwoSidedIdeal.add_mem _ (ih1 d) (ih2 d)
  | neg _ _ ih => intro d; rw [map_neg]; exact TwoSidedIdeal.neg_mem _ (ih d)
  | left_absorb _ _ _ ih =>
    exact fun d ↦ freeProj_mul_mem deg d fun _ d₂ ↦ TwoSidedIdeal.mul_mem_left _ _ _ (ih d₂)
  | right_absorb _ _ _ ih =>
    exact fun d ↦ freeProj_mul_mem deg d fun d₁ _ ↦ TwoSidedIdeal.mul_mem_right _ _ _ (ih d₁)
private theorem quotGrade_isInternal {ι : Type*} [AddCommMonoid ι] [DecidableEq ι]
    {I : TwoSidedIdeal (FreeNUAlg k α)} (deg : α → ι)
    (hI : ∀ x ∈ I, ∀ d : ι, freeProj k deg d x ∈ I) [Module k (FreeNUAlg k α ⧸ I)]
    (mkL : FreeNUAlg k α →ₗ[k] FreeNUAlg k α ⧸ I)
    (hmk : ∀ a, mkL a = TwoSidedIdeal.Quotient.mk I a) :
    DirectSum.IsInternal (fun d ↦ (freeGrade k deg d).map mkL) := by
  let G : ι → Submodule k (FreeNUAlg k α ⧸ I) := fun d ↦ (freeGrade k deg d).map mkL
  let mkG (m : FreeSemigroup α) (c : k) : G (wordDeg deg m) :=
    ⟨mkL (MonoidAlgebra.single m c),
      Submodule.mem_map.mpr ⟨MonoidAlgebra.single m c, single_mem_freeGrade deg m c, rfl⟩⟩
  let fDec : FreeNUAlg k α →+ DirectSum ι (fun d ↦ G d) :=
    (Finsupp.liftAddHom fun m ↦
      { toFun := fun c ↦ DirectSum.of (fun d ↦ G d) (wordDeg deg m) (mkG m c)
        map_zero' := by rw [show mkG m 0 = 0 from Subtype.ext (by simp [mkG]), map_zero]
        map_add' := fun _ _ ↦ by
          rw [← map_add]; congr 1
          exact Subtype.ext (by simp [mkG, MonoidAlgebra.single_add]) }).comp
      (MonoidAlgebra.coeffAddEquiv (R := k) (M := FreeSemigroup α)).toAddMonoidHom
  have hfDec_single : ∀ m c, fDec (MonoidAlgebra.single m c) =
      DirectSum.of (fun d ↦ G d) (wordDeg deg m) (mkG m c) :=
    fun m c ↦ Finsupp.liftAddHom_apply_single _ m c
  have hfDec_apply : ∀ (x : FreeNUAlg k α) (d : ι),
      ((fDec x d : G d) : FreeNUAlg k α ⧸ I) = mkL (freeProj k deg d x) := fun ⟨f⟩ d ↦ by
    induction f using Finsupp.induction_linear with
    | zero => change ((fDec 0 d : G d) : _) = mkL (freeProj k deg d 0); simp
    | add f₁ f₂ ih₁ ih₂ =>
      change ((fDec (MonoidAlgebra.ofCoeff f₁ + MonoidAlgebra.ofCoeff f₂) d : G d) : _) =
        mkL (freeProj k deg d (MonoidAlgebra.ofCoeff f₁ + MonoidAlgebra.ofCoeff f₂))
      simp only [map_add, DirectSum.add_apply, Submodule.coe_add, ih₁, ih₂]
    | single m c =>
      rw [MonoidAlgebra.ofCoeff_single, hfDec_single,
        freeProj_of_mem_freeGrade deg (single_mem_freeGrade deg m c)]
      by_cases hd : d = wordDeg deg m
      · subst hd; simp [DirectSum.of_eq_same, mkG]
      · simp [DirectSum.of_eq_of_ne (wordDeg deg m) d _ hd, hd]
  let qDec : (FreeNUAlg k α ⧸ I) →+ DirectSum ι (fun d ↦ G d) :=
    QuotientAddGroup.lift (AddSubgroup.ofClass I) fDec fun a ha ↦ by
      ext d; rw [DirectSum.zero_apply, ZeroMemClass.coe_zero, hfDec_apply, hmk]
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hI a ha d)
  have hcompL : qDec.comp (DirectSum.coeAddMonoidHom G) = AddMonoidHom.id _ := by
    refine DirectSum.addHom_ext fun d ⟨x, hx⟩ ↦ ?_; rcases hx with ⟨a, ha, rfl⟩
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
    change qDec (mkL a) = DirectSum.of (fun d' ↦ G d') d ⟨mkL a, ⟨a, ha, rfl⟩⟩
    conv_lhs => rw [hmk, ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
    change fDec a = _; ext d'; rw [hfDec_apply, freeProj_of_mem_freeGrade deg ha]
    by_cases hd : d' = d
    · subst hd; simp [DirectSum.of_eq_same]
    · simp [DirectSum.of_eq_of_ne d d' _ hd, hd]
  have hRight : Function.RightInverse qDec (DirectSum.coeAddMonoidHom G) := fun x ↦ by
    induction x using TwoSidedIdeal.Quotient.induction_on with
    | h a =>
      rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
      change (DirectSum.coeAddMonoidHom G) (fDec a) = _
      rw [TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk, ← hmk]
      exact DFunLike.congr_fun (freeNUAlg_addHom_ext
        (f := (DirectSum.coeAddMonoidHom G).comp fDec) (g := mkL.toAddMonoidHom) fun m c ↦ by
          change DirectSum.coeAddMonoidHom G (fDec (MonoidAlgebra.single m c)) = _
          rw [hfDec_single, DirectSum.coeAddMonoidHom_of]; rfl) a
  exact ⟨Function.LeftInverse.injective (g := qDec) (fun y ↦ DFunLike.congr_fun hcompL y),
    hRight.surjective⟩

end FreeQuotientInfra

/-! ### 1. Weighted quiver combinatorics -/

section WeightedQuiver
variable {V : Type u} [Quiver.{v} V]
variable (V) in
/-- Constant unit weight assigning `1 : ℕ+` to every arrow of `V`. -/
@[expose] def unitWeight : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+ := fun _ _ _ ↦ 1
variable (V) in
/-- Definitional unfolding of `Quiver.unitWeight`. -/
theorem unitWeight_def : unitWeight V = fun _ _ _ ↦ (1 : ℕ+) := rfl
@[simp, grind =] theorem unitWeight_apply {a b : V} (e : a ⟶ b) : unitWeight V e = 1 := rfl
/-- Vertex weight `w(u)`: maximum of `(w e : ℕ)` over `Quiver.Star u` when finite, else `0`. -/
noncomputable def vertexWeight (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) (u : V) : ℕ :=
  @dite _ (Finite (Star u)) (Classical.propDecidable _)
    (fun hfin ↦ (@Set.finite_univ (Star u) hfin).toFinset.sup fun x ↦ (w x.2 : ℕ)) (fun _ ↦ 0)
/-- Definitional unfolding of `Quiver.vertexWeight`. -/
theorem vertexWeight_def (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) (u : V) :
    vertexWeight w u = @dite _ (Finite (Star u)) (Classical.propDecidable _)
      (fun hfin ↦ (@Set.finite_univ (Star u) hfin).toFinset.sup fun x ↦ (w x.2 : ℕ))
      (fun _ ↦ 0) := by rfl
/-- The vertex weight of any sink is `0`. -/
theorem vertexWeight_eq_zero_of_isSink (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {u : V}
    (hu : TauCeti.Quiver.IsSink u) : vertexWeight w u = 0 := by
  rw [vertexWeight_def]; split_ifs with hfin
  · have hfinset : (@Set.finite_univ (Star u) hfin).toFinset = ∅ := by
      ext x; exact False.elim ((isSink_iff_isEmpty_star.mp hu).false x)
    rw [hfinset, Finset.sup_empty, Nat.bot_eq_zero]
  · rfl
/-- The vertex weight of any vertex with infinite outgoing star is `0`. -/
theorem vertexWeight_eq_zero_of_not_finite_star (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {u : V}
    (hu : ¬ Finite (Star u)) : vertexWeight w u = 0 := by rw [vertexWeight_def]; simp [hu]
/-- At any vertex with finite outgoing star, every outgoing arrow weight is at most `w(u)`. -/
theorem le_vertexWeight_of_finite_star (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {u b : V}
    [hfin : Finite (Star u)] (e : u ⟶ b) : (w e : ℕ) ≤ vertexWeight w u := by
  rw [vertexWeight_def]; simp only [hfin, ↓reduceDIte]
  exact Finset.le_sup (f := fun x : Star u ↦ (w x.2 : ℕ)) (by simp : (⟨b, e⟩ : Star u) ∈ _)
/-- Every regular vertex has strictly positive vertex weight. -/
theorem vertexWeight_pos_of_isRegularVertex (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {u : V}
    (hu : IsRegularVertex u) : 0 < vertexWeight w u := by
  rcases isRegularVertex_iff_nonempty_star.mp hu with ⟨⟨⟨b, e⟩⟩, hfin⟩
  exact lt_of_lt_of_le (w e).pos (@le_vertexWeight_of_finite_star V _ w u b hfin e)
/-- At any regular vertex `u`, `vertexWeight w u` is attained by some arrow in `Quiver.Star u`. -/
theorem exists_star_weight_eq_vertexWeight (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {u : V}
    (hu : IsRegularVertex u) : ∃ x : Star u, (w x.2 : ℕ) = vertexWeight w u := by
  rcases isRegularVertex_iff_nonempty_star.mp hu with ⟨⟨x₀⟩, hfin⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup _
    ⟨x₀, (Set.Finite.mem_toFinset (@Set.finite_univ (Star u) hfin)).mpr trivial⟩
    (fun x : Star u ↦ (w x.2 : ℕ))
  refine ⟨x, ?_⟩; rw [vertexWeight_def]; simp only [hfin, ↓reduceDIte]; exact hx.symm
/-- For `unitWeight V`, every regular vertex has vertex weight `1`. -/
theorem vertexWeight_unitWeight {u : V} (hu : IsRegularVertex u) :
    vertexWeight (unitWeight V) u = 1 := by
  obtain ⟨x, hx⟩ := exists_star_weight_eq_vertexWeight (unitWeight V) hu
  rw [← hx, unitWeight_apply, PNat.val_ofNat]
/-- An arrow `e` is *unweighted* if `w e = 1`. -/
def IsUnweightedArrow (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {a b : V} (e : a ⟶ b) : Prop := w e = 1
/-- Definitional unfolding of `Quiver.IsUnweightedArrow`. -/
theorem isUnweightedArrow_def (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {a b : V} (e : a ⟶ b) :
    IsUnweightedArrow w e = (w e = 1) := by rfl
@[simp, grind =] theorem isUnweightedArrow_iff (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {a b : V}
    (e : a ⟶ b) : IsUnweightedArrow w e ↔ w e = 1 := by rfl
/-- An arrow `e` is *weighted* if `2 ≤ (w e : ℕ)`. -/
def IsWeightedArrow (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {a b : V} (e : a ⟶ b) : Prop := 2 ≤ (w e : ℕ)
/-- Definitional unfolding of `Quiver.IsWeightedArrow`. -/
theorem isWeightedArrow_def (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {a b : V} (e : a ⟶ b) :
    IsWeightedArrow w e = (2 ≤ (w e : ℕ)) := by rfl
@[simp, grind =] theorem isWeightedArrow_iff (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {a b : V}
    (e : a ⟶ b) : IsWeightedArrow w e ↔ 2 ≤ (w e : ℕ) := by rfl
/-- An arrow is not unweighted if and only if it is weighted. -/
theorem not_isUnweightedArrow_iff_isWeightedArrow (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+)
    {a b : V} (e : a ⟶ b) : ¬ IsUnweightedArrow w e ↔ IsWeightedArrow w e := by
  rw [isUnweightedArrow_iff, isWeightedArrow_iff]; have hpos : 1 ≤ (w e : ℕ) := (w e).pos
  exact ⟨fun hne ↦ by have : (w e : ℕ) ≠ 1 := fun h ↦ hne (PNat.eq h); omega,
    fun hge h1 ↦ by rw [h1, PNat.val_ofNat] at hge; omega⟩
/-- Every arrow of a weighted quiver is either unweighted or weighted. -/
theorem isUnweightedArrow_or_isWeightedArrow (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+)
    {a b : V} (e : a ⟶ b) : IsUnweightedArrow w e ∨ IsWeightedArrow w e :=
  (em (IsUnweightedArrow w e)).imp id (not_isUnweightedArrow_iff_isWeightedArrow w e).mp

end WeightedQuiver

/-! ### 2. Weighted Leavitt path algebras -/

/-- Generators of the free non-unital algebra attached to a weighted quiver `(V, w)`. -/
inductive WeightedGen (V : Type u) [Quiver.{v} V] (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) : Type (max u v)
  | vertex (u : V) | arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ))
  | ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ))
/-- The free non-unital `k`-algebra on `WeightedGen V w`. -/
abbrev WeightedFreeAlg (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V]
    (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) : Type (max u v w) :=
  MonoidAlgebra k (FreeSemigroup (WeightedGen V w))

namespace WeightedFreeAlg
variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V] {w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+}
/-- Canonical embedding of `x : WeightedGen V w` into `WeightedFreeAlg k V w`. -/
@[expose] noncomputable def of (x : WeightedGen V w) : WeightedFreeAlg k V w :=
  MonoidAlgebra.single (FreeSemigroup.of x) 1
/-- Definitional unfolding of `WeightedFreeAlg.of`. -/
theorem of_def (x : WeightedGen V w) :
    of (k := k) x = MonoidAlgebra.single (FreeSemigroup.of x) 1 := rfl
/-- Universal lift `WeightedFreeAlg k V w →ₙₐ[k] A` of `f : WeightedGen V w → A`. -/
noncomputable def lift {A : Type w'} [NonUnitalRing A] [Module k A] [IsScalarTower k A A]
    [SMulCommClass k A A] (f : WeightedGen V w → A) : WeightedFreeAlg k V w →ₙₐ[k] A :=
  MonoidAlgebra.liftMagma k (FreeSemigroup.lift f)
@[simp, grind =] theorem lift_of {A : Type w'} [NonUnitalRing A] [Module k A] [IsScalarTower k A A]
    [SMulCommClass k A A] (f : WeightedGen V w → A) (x : WeightedGen V w) :
    lift (k := k) f (of x) = f x := by simp [lift, of]
/-- Extensionality for non-unital `k`-algebra homomorphisms out of `WeightedFreeAlg k V w`. -/
@[ext] theorem hom_ext {A : Type w'} [NonUnitalRing A] [Module k A]
    {φ₁ φ₂ : WeightedFreeAlg k V w →ₙₐ[k] A}
    (h : ∀ x : WeightedGen V w, φ₁ (of x) = φ₂ (of x)) : φ₁ = φ₂ := freeNUAlg_hom_ext h

end WeightedFreeAlg

section WeightedRelators
variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+)
/-- Raw defining relator set for `WeightedLeavittPathAlgebra k V w`, encoding relations (i)–(iv). -/
noncomputable def weightedRawRelatorSet : Set (WeightedFreeAlg k V w) :=
  {r |
    (∃ u v : V, r = WeightedFreeAlg.of (.vertex u) * WeightedFreeAlg.of (.vertex v) -
        @ite _ (u = v) (Classical.propDecidable _) (WeightedFreeAlg.of (.vertex u)) 0) ∨
    (∃ (a b : V) (e : a ⟶ b) (i : Fin (w e : ℕ)),
      r = WeightedFreeAlg.of (.vertex a) * WeightedFreeAlg.of (.arrow e i) -
            WeightedFreeAlg.of (.arrow e i) ∨
      r = WeightedFreeAlg.of (.arrow e i) * WeightedFreeAlg.of (.vertex b) -
            WeightedFreeAlg.of (.arrow e i) ∨
      r = WeightedFreeAlg.of (.vertex b) * WeightedFreeAlg.of (.ghost e i) -
            WeightedFreeAlg.of (.ghost e i) ∨
      r = WeightedFreeAlg.of (.ghost e i) * WeightedFreeAlg.of (.vertex a) -
            WeightedFreeAlg.of (.ghost e i)) ∨
    (∃ (u : V) (x y : Star u),
      r = (∑ i : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
            WeightedFreeAlg.of (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩) *
            WeightedFreeAlg.of (.arrow y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩))
          - @ite _ (x = y) (Classical.propDecidable _) (WeightedFreeAlg.of (.vertex x.1)) 0) ∨
    (∃ (u : V) (hu : IsRegularVertex u) (i j : Fin (vertexWeight w u)),
      r = (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
            (if hi : i.val < (w x.2 : ℕ) then WeightedFreeAlg.of (.arrow x.2 ⟨i.val, hi⟩) else 0) *
            (if hj : j.val < (w x.2 : ℕ) then WeightedFreeAlg.of (.ghost x.2 ⟨j.val, hj⟩) else 0)) -
          if i = j then WeightedFreeAlg.of (.vertex u) else 0)}
/-- `k`-scalar closure of `weightedRawRelatorSet k V w`. -/
noncomputable def weightedRelatorSet : Set (WeightedFreeAlg k V w) :=
  smulClosedSet (weightedRawRelatorSet k V w)
/-- Definitional unfolding of `weightedRelatorSet`. -/
theorem weightedRelatorSet_def :
    weightedRelatorSet k V w = {r | ∃ c : k, ∃ s ∈ weightedRawRelatorSet k V w, r = c • s} := by rfl
/-- Two-sided defining relation ideal of `WeightedLeavittPathAlgebra k V w`. -/
noncomputable def weightedRelatorIdeal : TwoSidedIdeal (WeightedFreeAlg k V w) :=
  smulClosedIdeal (weightedRawRelatorSet k V w)
/-- Definitional unfolding of `weightedRelatorIdeal`. -/
theorem weightedRelatorIdeal_def :
    weightedRelatorIdeal k V w = TwoSidedIdeal.span (weightedRelatorSet k V w) := by rfl
/-- `weightedRelatorIdeal k V w` is closed under scalar multiplication by `k`. -/
theorem smul_mem_weightedRelatorIdeal (c : k) {x : WeightedFreeAlg k V w}
    (hx : x ∈ weightedRelatorIdeal k V w) : c • x ∈ weightedRelatorIdeal k V w :=
  smul_mem_smulClosedIdeal c hx

end WeightedRelators

/-- The **weighted Leavitt path algebra** `L_k(V, w)` of a weighted quiver `(V, w)` over `k`. -/
noncomputable abbrev WeightedLeavittPathAlgebra (k : Type w) [CommRing k] (V : Type u)
    [Quiver.{v} V] (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) : Type (max u v w) :=
  WeightedFreeAlg k V w ⧸ weightedRelatorIdeal k V w

namespace WeightedLeavittPathAlgebra
section StructureAndGenerators
variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+)
/-- `k`-module structure on `WeightedLeavittPathAlgebra k V w`. -/
noncomputable instance instModule : Module k (WeightedLeavittPathAlgebra k V w) where
  smul c := Quotient.map' (c • ·) fun _ _ hab ↦ TwoSidedIdeal.quotientRel_def.mpr <| by
    rw [← smul_sub]
    exact smul_mem_weightedRelatorIdeal k V w c (TwoSidedIdeal.quotientRel_def.mp hab)
  one_smul x := Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (one_smul k a)
  mul_smul c₁ c₂ x := Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (mul_smul c₁ c₂ a)
  smul_zero c := congrArg Quotient.mk'' (smul_zero c)
  smul_add c x y := Quotient.inductionOn₂ x y fun a b ↦ congrArg Quotient.mk'' (smul_add c a b)
  add_smul c₁ c₂ x := Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (add_smul c₁ c₂ a)
  zero_smul x := Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (zero_smul k a)
/-- Left scalar associativity on `WeightedLeavittPathAlgebra k V w`. -/
instance instIsScalarTower :
    IsScalarTower k (WeightedLeavittPathAlgebra k V w) (WeightedLeavittPathAlgebra k V w) :=
  ⟨fun c x y ↦ Quotient.inductionOn₂ x y fun a b ↦ congrArg Quotient.mk'' (smul_mul_assoc c a b)⟩
/-- Right scalar commutativity on `WeightedLeavittPathAlgebra k V w`. -/
instance instSMulCommClass :
    SMulCommClass k (WeightedLeavittPathAlgebra k V w) (WeightedLeavittPathAlgebra k V w) :=
  ⟨fun c x y ↦ Quotient.inductionOn₂ x y fun a b ↦
    congrArg Quotient.mk'' (mul_smul_comm c a b).symm⟩
/-- Canonical quotient homomorphism
`WeightedFreeAlg k V w →ₙₐ[k] WeightedLeavittPathAlgebra k V w`. -/
noncomputable def mk : WeightedFreeAlg k V w →ₙₐ[k] WeightedLeavittPathAlgebra k V w :=
  { TwoSidedIdeal.Quotient.mk (weightedRelatorIdeal k V w) with
    map_smul' := fun _ _ ↦ by
      change TwoSidedIdeal.Quotient.mk _ _ = _ • TwoSidedIdeal.Quotient.mk _ _
      simp only [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]; rfl }
/-- The canonical quotient homomorphism `mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk k V w) :=
  TwoSidedIdeal.Quotient.mk_surjective (weightedRelatorIdeal k V w)
@[simp, grind =] theorem mk_eq_zero_iff {x : WeightedFreeAlg k V w} :
    mk k V w x = 0 ↔ x ∈ weightedRelatorIdeal k V w := TwoSidedIdeal.Quotient.eq_zero_iff_mem
variable {k V w}
/-- Canonical vertex idempotent generator `u`. -/
noncomputable def vertex (u : V) : WeightedLeavittPathAlgebra k V w :=
  mk k V w (WeightedFreeAlg.of (.vertex u))
/-- Definitional unfolding of `WeightedLeavittPathAlgebra.vertex`. -/
theorem vertex_def (u : V) :
    vertex (k := k) (w := w) u = mk k V w (WeightedFreeAlg.of (.vertex u)) := by rfl
/-- Canonical weighted real arrow generator `e_i`. -/
noncomputable def arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    WeightedLeavittPathAlgebra k V w := mk k V w (WeightedFreeAlg.of (.arrow e i))
/-- Definitional unfolding of `WeightedLeavittPathAlgebra.arrow`. -/
theorem arrow_def {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    arrow (k := k) (w := w) e i = mk k V w (WeightedFreeAlg.of (.arrow e i)) := by rfl
/-- Canonical weighted ghost arrow generator `e_i^*`. -/
noncomputable def ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    WeightedLeavittPathAlgebra k V w := mk k V w (WeightedFreeAlg.of (.ghost e i))
/-- Definitional unfolding of `WeightedLeavittPathAlgebra.ghost`. -/
theorem ghost_def {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    ghost (k := k) (w := w) e i = mk k V w (WeightedFreeAlg.of (.ghost e i)) := by rfl
/-- Zero-padded weighted real arrow generator: `arrow e ⟨i, hi⟩` for `i < w e` and `0` else. -/
noncomputable def arrowOrZero {a b : V} (e : a ⟶ b) (i : ℕ) : WeightedLeavittPathAlgebra k V w :=
  if hi : i < (w e : ℕ) then arrow e ⟨i, hi⟩ else 0
/-- Definitional unfolding of `WeightedLeavittPathAlgebra.arrowOrZero`. -/
theorem arrowOrZero_def {a b : V} (e : a ⟶ b) (i : ℕ) :
    arrowOrZero (k := k) (w := w) e i = if hi : i < (w e : ℕ) then arrow e ⟨i, hi⟩ else 0 := by rfl
@[simp, grind =] theorem arrowOrZero_of_lt {a b : V} (e : a ⟶ b) {i : ℕ} (hi : i < (w e : ℕ)) :
    arrowOrZero (k := k) (w := w) e i = arrow e ⟨i, hi⟩ := by rw [arrowOrZero_def]; simp [hi]
@[simp, grind =] theorem arrowOrZero_of_ge {a b : V} (e : a ⟶ b) {i : ℕ} (hi : (w e : ℕ) ≤ i) :
    arrowOrZero (k := k) (w := w) e i = 0 := by rw [arrowOrZero_def]; simp [Nat.not_lt.mpr hi]
/-- Zero-padded weighted ghost arrow generator: `ghost e ⟨i, hi⟩` for `i < w e` and `0` else. -/
noncomputable def ghostOrZero {a b : V} (e : a ⟶ b) (i : ℕ) : WeightedLeavittPathAlgebra k V w :=
  if hi : i < (w e : ℕ) then ghost e ⟨i, hi⟩ else 0
/-- Definitional unfolding of `WeightedLeavittPathAlgebra.ghostOrZero`. -/
theorem ghostOrZero_def {a b : V} (e : a ⟶ b) (i : ℕ) :
    ghostOrZero (k := k) (w := w) e i = if hi : i < (w e : ℕ) then ghost e ⟨i, hi⟩ else 0 := by rfl
@[simp, grind =] theorem ghostOrZero_of_lt {a b : V} (e : a ⟶ b) {i : ℕ} (hi : i < (w e : ℕ)) :
    ghostOrZero (k := k) (w := w) e i = ghost e ⟨i, hi⟩ := by rw [ghostOrZero_def]; simp [hi]
@[simp, grind =] theorem ghostOrZero_of_ge {a b : V} (e : a ⟶ b) {i : ℕ} (hi : (w e : ℕ) ≤ i) :
    ghostOrZero (k := k) (w := w) e i = 0 := by rw [ghostOrZero_def]; simp [Nat.not_lt.mpr hi]

/-! #### Defining relations (i)–(iv) -/

private theorem mk_mul_eq_of_raw_sub {x y z : WeightedFreeAlg k V w}
    (h : x * y - z ∈ weightedRawRelatorSet k V w) : mk k V w x * mk k V w y = mk k V w z := by
  have h0 := (mk_eq_zero_iff k V w).mpr (subset_smulClosedIdeal h)
  rw [map_sub, map_mul, sub_eq_zero] at h0; exact h0
@[simp, grind =] theorem vertex_mul_self (u : V) :
    vertex (k := k) (w := w) u * vertex u = vertex u :=
  mk_mul_eq_of_raw_sub (Or.inl ⟨u, u, by simp⟩)
/-- Relation (i) (orthogonality): `vertex u * vertex v = 0` for `u ≠ v`. -/
theorem vertex_mul_vertex_of_ne {u v : V} (h : u ≠ v) :
    vertex (k := k) (w := w) u * vertex v = 0 := by
  simpa [vertex_def] using mk_mul_eq_of_raw_sub (k := k) (w := w)
    (x := WeightedFreeAlg.of (.vertex u)) (y := WeightedFreeAlg.of (.vertex v)) (z := 0)
    (Or.inl ⟨u, v, by simp [h]⟩)
/-- Relation (i) in Kronecker-delta form. -/
theorem vertex_mul_vertex [DecidableEq V] (u v : V) :
    vertex (k := k) (w := w) u * vertex v = if u = v then vertex u else 0 := by
  split_ifs with h
  · subst h; exact vertex_mul_self u
  · exact vertex_mul_vertex_of_ne h
@[simp, grind =] theorem vertex_mul_arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    vertex (k := k) (w := w) a * arrow e i = arrow e i :=
  mk_mul_eq_of_raw_sub (Or.inr (Or.inl ⟨a, b, e, i, Or.inl rfl⟩))
@[simp, grind =] theorem arrow_mul_vertex {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    arrow (k := k) (w := w) e i * vertex b = arrow e i :=
  mk_mul_eq_of_raw_sub (Or.inr (Or.inl ⟨a, b, e, i, Or.inr (Or.inl rfl)⟩))
@[simp, grind =] theorem vertex_mul_ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    vertex (k := k) (w := w) b * ghost e i = ghost e i :=
  mk_mul_eq_of_raw_sub (Or.inr (Or.inl ⟨a, b, e, i, Or.inr (Or.inr (Or.inl rfl))⟩))
@[simp, grind =] theorem ghost_mul_vertex {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    ghost (k := k) (w := w) e i * vertex a = ghost e i :=
  mk_mul_eq_of_raw_sub (Or.inr (Or.inl ⟨a, b, e, i, Or.inr (Or.inr (Or.inr rfl))⟩))
/-- Relation (iii) (diagonal): `∑ i, ghost e i * arrow e i = vertex b`. -/
theorem sum_ghost_mul_arrow_self {a b : V} (e : a ⟶ b) :
    (∑ i : Fin (w e : ℕ), ghost (k := k) (w := w) e i * arrow e i) = vertex b := by
  have h0 := (mk_eq_zero_iff k V w).mpr <|
    subset_smulClosedIdeal (Or.inr (Or.inr (Or.inl ⟨a, ⟨b, e⟩, ⟨b, e⟩, rfl⟩)))
  simp only [↓reduceIte, map_sub, map_sum, map_mul, sub_eq_zero] at h0
  rw [vertex_def]; refine Eq.trans ?_ h0
  exact (Fin.sum_congr' (fun i : Fin (w e : ℕ) ↦
    mk k V w (WeightedFreeAlg.of (.ghost e i)) * mk k V w (WeightedFreeAlg.of (.arrow e i)))
    (min_self (w e : ℕ))).symm
/-- Relation (iii) (off-diagonal): for `x ≠ y` in `Star u`, `∑ i, ghost x.2 i * arrow y.2 i = 0`. -/
theorem sum_ghost_mul_arrow_of_ne {u : V} {x y : Star u} (h : x ≠ y) :
    (∑ i : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
      ghost (k := k) (w := w) x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩ *
      arrow y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) = 0 := by
  have h0 := (mk_eq_zero_iff k V w).mpr <|
    subset_smulClosedIdeal (Or.inr (Or.inr (Or.inl ⟨u, x, y, rfl⟩)))
  simp only [h, ↓reduceIte, sub_zero, map_sum, map_mul] at h0
  simpa only [ghost_def, arrow_def] using h0
/-- Relation (iii) in Kronecker-delta form over `Fin (min (w x.2) (w y.2))`. -/
theorem sum_ghost_mul_arrow {u : V} [DecidableEq (Star u)] (x y : Star u) :
    (∑ i : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
      ghost (k := k) (w := w) x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩ *
      arrow y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) =
      if x = y then vertex x.1 else 0 := by
  split_ifs with h
  · subst h; rw [← sum_ghost_mul_arrow_self (k := k) (w := w) x.2]
    exact Fin.sum_congr' (fun i : Fin (w x.2 : ℕ) ↦ ghost (k := k) (w := w) x.2 i * arrow x.2 i)
      (min_self (w x.2 : ℕ))
  · exact sum_ghost_mul_arrow_of_ne h
/-- Relation (iii) in zero-padded form over `Fin n` for any `n ≥ min (w x.2) (w y.2)`. -/
theorem sum_ghostOrZero_mul_arrowOrZero {u : V} [DecidableEq (Star u)] (x y : Star u)
    {n : ℕ} (hn : min (w x.2 : ℕ) (w y.2 : ℕ) ≤ n) :
    (∑ i : Fin n, ghostOrZero (k := k) (w := w) x.2 i.val * arrowOrZero y.2 i.val) =
      if x = y then vertex x.1 else 0 := by
  rw [← sum_ghost_mul_arrow (k := k) (w := w) x y]
  rw [(Finset.sum_subset (Finset.filter_subset
      (fun i : Fin n ↦ i.val < min (w x.2 : ℕ) (w y.2 : ℕ)) Finset.univ) fun i _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rcases min_le_iff.mp hi with hx | hy
    · rw [ghostOrZero_of_ge _ hx, zero_mul]
    · rw [arrowOrZero_of_ge _ hy, mul_zero]).symm]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        j.isLt⟩, rfl⟩)
    fun i hi ↦ by
      have hlt := (Finset.mem_filter.mp hi).2
      rw [ghostOrZero_of_lt _ (lt_of_lt_of_le hlt (min_le_left _ _)),
        arrowOrZero_of_lt _ (lt_of_lt_of_le hlt (min_le_right _ _))]
/-- Relation (iv) at a regular vertex `u`: weighted second Cuntz–Krieger relation. -/
theorem sum_arrow_mul_ghost {u : V} (hu : IsRegularVertex u) (i j : Fin (vertexWeight w u)) :
    (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
      (if hi : i.val < (w x.2 : ℕ) then arrow (k := k) (w := w) x.2 ⟨i.val, hi⟩ else 0) *
      (if hj : j.val < (w x.2 : ℕ) then ghost x.2 ⟨j.val, hj⟩ else 0)) =
      if i = j then vertex u else 0 := by
  have h0 := (mk_eq_zero_iff k V w).mpr <|
    subset_smulClosedIdeal (Or.inr (Or.inr (Or.inr ⟨u, hu, i, j, rfl⟩)))
  rw [map_sub, map_sum, sub_eq_zero] at h0; convert h0 using 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_mul]; congr 1 <;> split_ifs <;> simp [arrow_def, ghost_def]
  · split_ifs <;> simp [vertex_def]
/-- Relation (iv) in zero-padded form using `arrowOrZero` and `ghostOrZero`. -/
theorem sum_arrowOrZero_mul_ghostOrZero {u : V} (hu : IsRegularVertex u)
    (i j : Fin (vertexWeight w u)) :
    (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
      arrowOrZero (k := k) (w := w) x.2 i.val * ghostOrZero x.2 j.val) =
      if i = j then vertex u else 0 := by
  simpa only [arrowOrZero_def, ghostOrZero_def] using sum_arrow_mul_ghost (k := k) (w := w) hu i j

/-! #### Universal property -/

section Lift
variable {A : Type w'} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  (vp : V → A) (ep gp : ∀ ⦃a b : V⦄ (e : a ⟶ b), Fin (w e : ℕ) → A)
  (h_idem : ∀ u : V, vp u * vp u = vp u) (h_orth : ∀ ⦃u v : V⦄, u ≠ v → vp u * vp v = 0)
  (h_ve : ∀ ⦃a b : V⦄ (e : a ⟶ b) (i : Fin (w e : ℕ)), vp a * ep e i = ep e i)
  (h_ev : ∀ ⦃a b : V⦄ (e : a ⟶ b) (i : Fin (w e : ℕ)), ep e i * vp b = ep e i)
  (h_vg : ∀ ⦃a b : V⦄ (e : a ⟶ b) (i : Fin (w e : ℕ)), vp b * gp e i = gp e i)
  (h_gv : ∀ ⦃a b : V⦄ (e : a ⟶ b) (i : Fin (w e : ℕ)), gp e i * vp a = gp e i)
  (h_ck1_diag : ∀ ⦃a b : V⦄ (e : a ⟶ b), (∑ i : Fin (w e : ℕ), gp e i * ep e i) = vp b)
  (h_ck1_off : ∀ ⦃u : V⦄ (x y : Star u), x ≠ y →
    (∑ i : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
      gp x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩ *
      ep y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) = 0)
  (h_ck2 : ∀ ⦃u : V⦄ (hu : IsRegularVertex u) (i j : Fin (vertexWeight w u)),
    (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
      (if hi : i.val < (w x.2 : ℕ) then ep x.2 ⟨i.val, hi⟩ else 0) *
      (if hj : j.val < (w x.2 : ℕ) then gp x.2 ⟨j.val, hj⟩ else 0)) =
      if i = j then vp u else 0)
/-- Universal property of `WeightedLeavittPathAlgebra k V w`: any `(V, w)`-family `(vp, ep, gp)` in
a non-unital `k`-algebra `A` induces a unique homomorphism
`WeightedLeavittPathAlgebra k V w →ₙₐ[k] A`. -/
noncomputable def lift : WeightedLeavittPathAlgebra k V w →ₙₐ[k] A :=
  let φ : WeightedFreeAlg k V w →ₙₐ[k] A := WeightedFreeAlg.lift fun g ↦ match g with
    | .vertex u => vp u | .arrow e i => ep e i | .ghost e i => gp e i
  have hvan : ∀ s ∈ weightedRawRelatorSet k V w, φ s = 0 := fun s hs ↦ by
    rcases hs with ⟨u, v, rfl⟩ | ⟨a, b, e, i, h⟩ | ⟨u, x, y, rfl⟩ | ⟨u, hu, i, j, rfl⟩
    · rw [map_sub, map_mul, WeightedFreeAlg.lift_of, WeightedFreeAlg.lift_of, sub_eq_zero]
      split_ifs with h
      · subst h; rw [WeightedFreeAlg.lift_of]; exact h_idem u
      · rw [map_zero]; exact h_orth h
    · rcases h with rfl | rfl | rfl | rfl <;> simp [φ, h_ve, h_ev, h_vg, h_gv]
    · rw [map_sub, map_sum, sub_eq_zero]
      split_ifs with h
      · subst h; rw [WeightedFreeAlg.lift_of]
        calc _ = ∑ i : Fin (min (w x.2 : ℕ) (w x.2 : ℕ)),
              gp x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩ *
              ep x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ :=
            Finset.sum_congr rfl fun _ _ ↦ by simp [φ]
          _ = ∑ i : Fin (w x.2 : ℕ), gp x.2 i * ep x.2 i :=
            Fin.sum_congr' (fun i : Fin (w x.2 : ℕ) ↦ gp x.2 i * ep x.2 i) (min_self (w x.2 : ℕ))
          _ = vp x.1 := h_ck1_diag x.2
      · rw [map_zero]; simpa [φ] using h_ck1_off x y h
    · rw [map_sub, map_sum, sub_eq_zero]
      have hlhs :
          (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
            φ ((if hi : i.val < (w x.2 : ℕ) then WeightedFreeAlg.of
                (.arrow x.2 ⟨i.val, hi⟩) else 0) *
              (if hj : j.val < (w x.2 : ℕ) then WeightedFreeAlg.of
                  (.ghost x.2 ⟨j.val, hj⟩) else 0))) =
          ∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
            (if hi : i.val < (w x.2 : ℕ) then ep x.2 ⟨i.val, hi⟩ else 0) *
            (if hj : j.val < (w x.2 : ℕ) then gp x.2 ⟨j.val, hj⟩ else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; congr 1 <;> split_ifs <;> simp [φ]
      rw [hlhs, h_ck2 hu i j]; split_ifs <;> simp [φ]
  quotAlgLift (weightedRelatorIdeal k V w) (mk k V w) (fun _ ↦ rfl) (mk_surjective k V w) φ
    (quotLift_vanishes φ hvan)
@[simp, grind =] theorem lift_vertex (u : V) :
    lift (k := k) (w := w) vp ep gp h_idem h_orth h_ve h_ev h_vg h_gv h_ck1_diag h_ck1_off h_ck2
      (vertex u) = vp u := by
  unfold lift vertex; exact (quotAlgLift_mk ..).trans (WeightedFreeAlg.lift_of _ _)
@[simp, grind =] theorem lift_arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    lift (k := k) (w := w) vp ep gp h_idem h_orth h_ve h_ev h_vg h_gv h_ck1_diag h_ck1_off h_ck2
      (arrow e i) = ep e i := by
  unfold lift arrow; exact (quotAlgLift_mk ..).trans (WeightedFreeAlg.lift_of _ _)
@[simp, grind =] theorem lift_ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    lift (k := k) (w := w) vp ep gp h_idem h_orth h_ve h_ev h_vg h_gv h_ck1_diag h_ck1_off h_ck2
      (ghost e i) = gp e i := by
  unfold lift ghost; exact (quotAlgLift_mk ..).trans (WeightedFreeAlg.lift_of _ _)

end Lift

/-- Uniqueness in the universal property of `WeightedLeavittPathAlgebra k V w`. -/
@[ext] theorem hom_ext {A : Type w'} [NonUnitalRing A] [Module k A]
    {φ₁ φ₂ : WeightedLeavittPathAlgebra k V w →ₙₐ[k] A}
    (hv : ∀ u : V, φ₁ (vertex u) = φ₂ (vertex u))
    (he : ∀ ⦃a b : V⦄ (e : a ⟶ b) (i : Fin (w e : ℕ)), φ₁ (arrow e i) = φ₂ (arrow e i))
    (hg : ∀ ⦃a b : V⦄ (e : a ⟶ b) (i : Fin (w e : ℕ)), φ₁ (ghost e i) = φ₂ (ghost e i)) :
    φ₁ = φ₂ := by
  have hcomp : φ₁.comp (mk k V w) = φ₂.comp (mk k V w) :=
    WeightedFreeAlg.hom_ext fun | .vertex u => hv u | .arrow e i => he e i | .ghost e i => hg e i
  ext x; obtain ⟨a, rfl⟩ := mk_surjective k V w x; exact DFunLike.congr_fun hcomp a

/-! #### Local units and unitality -/

/-- Finite sum of distinct vertex idempotents `∑ u ∈ F, vertex u`. -/
noncomputable def finsetVertexSum (F : Finset V) : WeightedLeavittPathAlgebra k V w :=
  ∑ u ∈ F, vertex u
/-- Definitional unfolding of `finsetVertexSum`. -/
theorem finsetVertexSum_def (F : Finset V) :
    finsetVertexSum (k := k) (w := w) F = ∑ u ∈ F, vertex u := by rfl
/-- Left multiplication of `vertex u` by `finsetVertexSum F` fixes `vertex u` when `u ∈ F`. -/
theorem finsetVertexSum_mul_vertex {F : Finset V} {u : V} (hu : u ∈ F) :
    finsetVertexSum (k := k) (w := w) F * vertex u = vertex u := by
  rw [finsetVertexSum_def, Finset.sum_mul, Finset.sum_eq_single_of_mem u hu
    (fun _ _ hne ↦ vertex_mul_vertex_of_ne hne), vertex_mul_self]
/-- Right multiplication of `vertex u` by `finsetVertexSum F` fixes `vertex u` when `u ∈ F`. -/
theorem vertex_mul_finsetVertexSum {F : Finset V} {u : V} (hu : u ∈ F) :
    vertex (k := k) (w := w) u * finsetVertexSum F = vertex u := by
  rw [finsetVertexSum_def, Finset.mul_sum, Finset.sum_eq_single_of_mem u hu
    (fun _ _ hne ↦ vertex_mul_vertex_of_ne hne.symm), vertex_mul_self]
private theorem finsetVertexSum_absorb_left {F₁ F₂ : Finset V} (h : F₁ ⊆ F₂)
    {x : WeightedLeavittPathAlgebra k V w} (hx : finsetVertexSum F₁ * x = x) :
    finsetVertexSum F₂ * x = x := by
  rw [← hx, ← mul_assoc, finsetVertexSum_def F₁, Finset.mul_sum]
  exact congrArg (· * x) (Finset.sum_congr rfl fun _ hu ↦ finsetVertexSum_mul_vertex (h hu))
private theorem finsetVertexSum_absorb_right {F₁ F₂ : Finset V} (h : F₁ ⊆ F₂)
    {x : WeightedLeavittPathAlgebra k V w} (hx : x * finsetVertexSum F₁ = x) :
    x * finsetVertexSum F₂ = x := by
  rw [← hx, mul_assoc, finsetVertexSum_def F₁, Finset.sum_mul]
  exact congrArg (x * ·) (Finset.sum_congr rfl fun _ hu ↦ vertex_mul_finsetVertexSum (h hu))
/-- Every finite vertex sum `finsetVertexSum F` is an idempotent element. -/
theorem isIdempotentElem_finsetVertexSum (F : Finset V) :
    IsIdempotentElem (finsetVertexSum (k := k) (w := w) F) := by
  change finsetVertexSum F * finsetVertexSum F = finsetVertexSum F
  rw [finsetVertexSum_def F, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hu ↦ finsetVertexSum_mul_vertex hu
/-- Every element of `WeightedLeavittPathAlgebra k V w` admits a two-sided local unit. -/
theorem exists_finsetVertexSum_mul_eq (x : WeightedLeavittPathAlgebra k V w) :
    ∃ F : Finset V, finsetVertexSum F * x = x ∧ x * finsetVertexSum F = x := by
  classical
  obtain ⟨⟨f⟩, rfl⟩ := mk_surjective k V w x
  have hLR : ∀ {u v : V} {y : WeightedLeavittPathAlgebra k V w},
      vertex u * y = y → y * vertex v = y →
      ∃ F : Finset V, finsetVertexSum F * y = y ∧ y * finsetVertexSum F = y := fun {u v _} hL hR ↦
    ⟨{u, v}, by rw [← hL, ← mul_assoc, finsetVertexSum_mul_vertex (by simp)],
      by rw [← hR, mul_assoc, vertex_mul_finsetVertexSum (by simp)]⟩
  have hgen : ∀ g : WeightedGen V w, ∃ F : Finset V,
      finsetVertexSum F * mk k V w (WeightedFreeAlg.of g) = mk k V w (WeightedFreeAlg.of g) ∧
      mk k V w (WeightedFreeAlg.of g) * finsetVertexSum F = mk k V w (WeightedFreeAlg.of g) := by
    rintro (u | ⟨e, i⟩ | ⟨e, i⟩)
    · exact ⟨{u}, finsetVertexSum_mul_vertex (by simp), vertex_mul_finsetVertexSum (by simp)⟩
    · exact hLR (vertex_mul_arrow e i) (arrow_mul_vertex e i)
    · exact hLR (vertex_mul_ghost e i) (ghost_mul_vertex e i)
  have hword : ∀ m : FreeSemigroup (WeightedGen V w), ∃ F : Finset V,
      finsetVertexSum F * mk k V w (MonoidAlgebra.single m 1) =
        mk k V w (MonoidAlgebra.single m 1) ∧
      mk k V w (MonoidAlgebra.single m 1) * finsetVertexSum F =
        mk k V w (MonoidAlgebra.single m 1) := fun m ↦ by
    induction m using FreeSemigroup.recOnMul with
    | ih1 g => exact hgen g
    | ih2 g m₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨F₁, hL₁, _⟩; rcases ih₂ with ⟨F₂, _, hR₂⟩
      have hmul : MonoidAlgebra.single (FreeSemigroup.of g * m₂) (1 : k) =
          MonoidAlgebra.single (FreeSemigroup.of g) 1 * MonoidAlgebra.single m₂ 1 := by
        simp [MonoidAlgebra.single_mul_single]
      exact ⟨F₁ ∪ F₂,
        by rw [hmul, map_mul, ← mul_assoc,
             finsetVertexSum_absorb_left Finset.subset_union_left hL₁],
        by rw [hmul, map_mul, mul_assoc,
             finsetVertexSum_absorb_right Finset.subset_union_right hR₂]⟩
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨∅, by change _ * mk k V w 0 = mk k V w 0; simp,
      by change mk k V w 0 * _ = mk k V w 0; simp⟩
  | add f₁ f₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hL₁, hR₁⟩; rcases ih₂ with ⟨F₂, hL₂, hR₂⟩
    have hadd : MonoidAlgebra.ofCoeff (f₁ + f₂) =
        MonoidAlgebra.ofCoeff f₁ + MonoidAlgebra.ofCoeff f₂ := rfl
    exact ⟨F₁ ∪ F₂,
      by rw [hadd, map_add, mul_add, finsetVertexSum_absorb_left Finset.subset_union_left hL₁,
        finsetVertexSum_absorb_left Finset.subset_union_right hL₂],
      by rw [hadd, map_add, add_mul, finsetVertexSum_absorb_right Finset.subset_union_left hR₁,
        finsetVertexSum_absorb_right Finset.subset_union_right hR₂]⟩
  | single m c =>
    rcases hword m with ⟨F, hL, hR⟩
    have hsmul : MonoidAlgebra.ofCoeff (Finsupp.single m c) =
        c • MonoidAlgebra.single m (1 : k) := by rw [MonoidAlgebra.ofCoeff_single]; simp
    exact ⟨F, by rw [hsmul, map_smul, mul_smul_comm, hL],
      by rw [hsmul, map_smul, smul_mul_assoc, hR]⟩
/-- When `V` is finite, `∑ u : V, vertex u` is a left multiplicative identity. -/
theorem univVertexSum_mul [Fintype V] (x : WeightedLeavittPathAlgebra k V w) :
    (∑ u : V, vertex u) * x = x :=
  let ⟨F, hL, _⟩ := exists_finsetVertexSum_mul_eq x
  finsetVertexSum_absorb_left (Finset.subset_univ F) hL
/-- When `V` is finite, `∑ u : V, vertex u` is a right multiplicative identity. -/
theorem mul_univVertexSum [Fintype V] (x : WeightedLeavittPathAlgebra k V w) :
    x * (∑ u : V, vertex u) = x :=
  let ⟨F, _, hR⟩ := exists_finsetVertexSum_mul_eq x
  finsetVertexSum_absorb_right (Finset.subset_univ F) hR

/-! #### Canonical `k`-linear involution -/

variable (k V w)
/-- Canonical homomorphism from `WeightedLeavittPathAlgebra k V w` to its opposite algebra. -/
noncomputable def opNonUnitalAlgHom :
    WeightedLeavittPathAlgebra k V w →ₙₐ[k] (WeightedLeavittPathAlgebra k V w)ᵐᵒᵖ :=
  lift (vp := fun u ↦ MulOpposite.op (vertex u))
    (ep := fun _ _ e i ↦ MulOpposite.op (ghost e i))
    (gp := fun _ _ e i ↦ MulOpposite.op (arrow e i))
    (h_idem := fun u ↦ by rw [← MulOpposite.op_mul, vertex_mul_self])
    (h_orth := fun _ _ h ↦ by rw [← MulOpposite.op_mul, vertex_mul_vertex_of_ne h.symm]; rfl)
    (h_ve := fun _ _ e i ↦ by rw [← MulOpposite.op_mul, ghost_mul_vertex])
    (h_ev := fun _ _ e i ↦ by rw [← MulOpposite.op_mul, vertex_mul_ghost])
    (h_vg := fun _ _ e i ↦ by rw [← MulOpposite.op_mul, arrow_mul_vertex])
    (h_gv := fun _ _ e i ↦ by rw [← MulOpposite.op_mul, vertex_mul_arrow])
    (h_ck1_diag := fun _ _ e ↦ by
      simp_rw [← MulOpposite.op_mul]; rw [sum_op, sum_ghost_mul_arrow_self])
    (h_ck1_off := fun _ x y h ↦ by
      simp_rw [← MulOpposite.op_mul]; rw [sum_op]; apply congrArg MulOpposite.op
      exact (Fin.sum_congr' (fun i : Fin (min (w y.2 : ℕ) (w x.2 : ℕ)) ↦
          ghost (k := k) (w := w) y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩ *
          arrow x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)
        (min_comm (w x.2 : ℕ) (w y.2 : ℕ))).trans (sum_ghost_mul_arrow_of_ne h.symm))
    (h_ck2 := fun u hu i j ↦ by
      let S := (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset
      have hsum :
          (∑ x ∈ S, (if hi : i.val < (w x.2 : ℕ) then MulOpposite.op (ghost (k := k) (w := w) x.2
              ⟨i.val, hi⟩) else 0) *
            (if hj : j.val < (w x.2 : ℕ) then MulOpposite.op (arrow x.2 ⟨j.val, hj⟩) else 0)) =
          ∑ x ∈ S, MulOpposite.op
              ((if hj : j.val < (w x.2 : ℕ) then arrow (k := k) (w := w) x.2 ⟨j.val, hj⟩ else 0) *
                (if hi : i.val < (w x.2 : ℕ) then ghost x.2 ⟨i.val, hi⟩ else 0)) :=
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [← MulOpposite.op_mul]
      rw [hsum, sum_op, sum_arrow_mul_ghost hu j i]; by_cases h : i = j <;> simp [h, eq_comm])
/-- The canonical `k`-linear involution `*` on `WeightedLeavittPathAlgebra k V w`. -/
noncomputable def invol :
    WeightedLeavittPathAlgebra k V w →ₗ[k] WeightedLeavittPathAlgebra k V w where
  toFun x := MulOpposite.unop (opNonUnitalAlgHom k V w x)
  map_add' x y := by rw [map_add, MulOpposite.unop_add]
  map_smul' c x := by rw [map_smul, MulOpposite.unop_smul]; rfl
variable {k V w}
@[simp, grind =] theorem invol_vertex (u : V) : invol k V w (vertex u) = vertex u := by
  change MulOpposite.unop (opNonUnitalAlgHom k V w (vertex u)) = _; simp [opNonUnitalAlgHom]
@[simp, grind =] theorem invol_arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    invol k V w (arrow e i) = ghost e i := by
  change MulOpposite.unop (opNonUnitalAlgHom k V w (arrow e i)) = _; simp [opNonUnitalAlgHom]
@[simp, grind =] theorem invol_ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    invol k V w (ghost e i) = arrow e i := by
  change MulOpposite.unop (opNonUnitalAlgHom k V w (ghost e i)) = _; simp [opNonUnitalAlgHom]
@[simp, grind =] theorem invol_mul (x y : WeightedLeavittPathAlgebra k V w) :
    invol k V w (x * y) = invol k V w y * invol k V w x := by
  change MulOpposite.unop (opNonUnitalAlgHom k V w (x * y)) = _
  rw [map_mul, MulOpposite.unop_mul]; rfl
@[simp, grind =] theorem invol_invol (x : WeightedLeavittPathAlgebra k V w) :
    invol k V w (invol k V w x) = x := by
  let compHom : WeightedLeavittPathAlgebra k V w →ₙₐ[k] WeightedLeavittPathAlgebra k V w :=
    { toFun := fun y ↦ invol k V w (invol k V w y), map_smul' := fun _ _ ↦ by simp,
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp, map_mul' := fun _ _ ↦ by simp }
  exact DFunLike.congr_fun
    (by apply hom_ext <;> intro <;> simp [compHom] : compHom = NonUnitalAlgHom.id k _) x
variable (k V w)
/-- Canonical opposite-algebra equivalence on `WeightedLeavittPathAlgebra k V w`. -/
noncomputable def opNonUnitalAlgEquiv :
    WeightedLeavittPathAlgebra k V w ≃ₙₐ[k] (WeightedLeavittPathAlgebra k V w)ᵐᵒᵖ where
  toFun := opNonUnitalAlgHom k V w; invFun x := invol k V w (MulOpposite.unop x)
  left_inv x := invol_invol x; right_inv := fun ⟨y⟩ ↦ congrArg MulOpposite.op (invol_invol y)
  map_mul' := map_mul (opNonUnitalAlgHom k V w); map_add' := map_add (opNonUnitalAlgHom k V w)
  map_smul' := map_smul (opNonUnitalAlgHom k V w)
@[simp, grind =] theorem opNonUnitalAlgEquiv_apply (x : WeightedLeavittPathAlgebra k V w) :
    opNonUnitalAlgEquiv k V w x = MulOpposite.op (invol k V w x) := by rfl

/-! #### Standard `(ℕ →₀ ℤ)`-grading -/

variable {k V w}
/-- Standard `(ℕ →₀ ℤ)`-degree on weighted quiver generators. -/
noncomputable def weightedGenDeg : WeightedGen V w → (ℕ →₀ ℤ)
  | .vertex _ => 0 | .arrow _ i => Finsupp.single i.val 1 | .ghost _ i => Finsupp.single i.val (-1)
@[simp, grind =] theorem weightedGenDeg_vertex (u : V) :
    weightedGenDeg (w := w) (.vertex u) = 0 := by rfl
@[simp, grind =] theorem weightedGenDeg_arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    weightedGenDeg (w := w) (.arrow e i) = Finsupp.single i.val 1 := by rfl
@[simp, grind =] theorem weightedGenDeg_ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    weightedGenDeg (w := w) (.ghost e i) = Finsupp.single i.val (-1) := by rfl
private theorem weightedRawRelatorSet_homogeneous :
    ∀ s ∈ weightedRawRelatorSet k V w,
      ∃ d : ℕ →₀ ℤ, s ∈ freeGrade k (weightedGenDeg (V := V) (w := w)) d := fun s hs ↦ by
  let deg := weightedGenDeg (V := V) (w := w)
  have hof : ∀ g, WeightedFreeAlg.of (k := k) g ∈ freeGrade k deg (deg g) :=
    fun g ↦ of_mem_freeGrade (k := k) deg g
  rcases hs with ⟨u, v, rfl⟩ | ⟨a, b, e, i, h⟩ | ⟨u, x, y, rfl⟩ | ⟨u, hu, i, j, rfl⟩
  · refine ⟨0, Submodule.sub_mem _ ?_ (by split_ifs <;> [exact hof _; exact Submodule.zero_mem _])⟩
    simpa [deg] using mul_mem_freeGrade deg (hof (.vertex u)) (hof (.vertex v))
  · rcases h with rfl | rfl | rfl | rfl
    · refine ⟨Finsupp.single i.val 1, Submodule.sub_mem _ ?_ (hof (.arrow e i))⟩
      simpa [deg] using mul_mem_freeGrade deg (hof (.vertex a)) (hof (.arrow e i))
    · refine ⟨Finsupp.single i.val 1, Submodule.sub_mem _ ?_ (hof (.arrow e i))⟩
      simpa [deg] using mul_mem_freeGrade deg (hof (.arrow e i)) (hof (.vertex b))
    · refine ⟨Finsupp.single i.val (-1), Submodule.sub_mem _ ?_ (hof (.ghost e i))⟩
      simpa [deg] using mul_mem_freeGrade deg (hof (.vertex b)) (hof (.ghost e i))
    · refine ⟨Finsupp.single i.val (-1), Submodule.sub_mem _ ?_ (hof (.ghost e i))⟩
      simpa [deg] using mul_mem_freeGrade deg (hof (.ghost e i)) (hof (.vertex a))
  · refine ⟨0, Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
      (by split_ifs <;> [exact hof _; exact Submodule.zero_mem _])⟩
    rw [show (0 : ℕ →₀ ℤ) = Finsupp.single i.val (-1) + Finsupp.single i.val 1 by
      rw [← Finsupp.single_add]; simp]
    exact mul_mem_freeGrade deg (hof (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩))
      (hof (.arrow y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩))
  · refine ⟨Finsupp.single i.val 1 + Finsupp.single j.val (-1),
      Submodule.sub_mem _ (Submodule.sum_mem _ fun x _ ↦ ?_) ?_⟩
    · split_ifs with hi hj
      · exact mul_mem_freeGrade deg (hof (.arrow x.2 ⟨i.val, hi⟩)) (hof (.ghost x.2 ⟨j.val, hj⟩))
      all_goals simp
    · split_ifs with h
      · subst h; rw [← Finsupp.single_add]; simpa [deg] using hof (.vertex u)
      · exact Submodule.zero_mem _
variable (k V w)
private noncomputable def mkLinearMap :
    WeightedFreeAlg k V w →ₗ[k] WeightedLeavittPathAlgebra k V w where
  toFun := mk k V w; map_add' := map_add (mk k V w); map_smul' := map_smul (mk k V w)
/-- Standard `(ℕ →₀ ℤ)`-grading on `WeightedLeavittPathAlgebra k V w`. -/
noncomputable def weightedGrading (d : ℕ →₀ ℤ) : Submodule k (WeightedLeavittPathAlgebra k V w) :=
  (freeGrade k (weightedGenDeg (V := V) (w := w)) d).map (mkLinearMap k V w)
/-- Internal direct-sum property of `weightedGrading k V w`. -/
theorem isInternal_weightedGrading : DirectSum.IsInternal (weightedGrading k V w) :=
  quotGrade_isInternal (I := weightedRelatorIdeal k V w) (weightedGenDeg (V := V) (w := w))
    (freeProj_mem_smulClosedIdeal _ weightedRawRelatorSet_homogeneous)
    (mkLinearMap k V w) fun _ ↦ rfl
/-- The standard `(ℕ →₀ ℤ)`-grading on `WeightedLeavittPathAlgebra k V w` is multiplicative. -/
instance instGradedMulWeightedGrading : SetLike.GradedMul (weightedGrading k V w) :=
  ⟨fun {d₁ d₂} {x y} hx hy ↦ by
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem_freeGrade _ ha hb, map_mul (mk k V w) a b⟩⟩
/-- Internal direct-sum decomposition of `WeightedLeavittPathAlgebra k V w`. -/
noncomputable instance instDecompositionWeightedGrading :
    DirectSum.Decomposition (weightedGrading k V w) :=
  (isInternal_weightedGrading k V w).chooseDecomposition
variable {k V w}
/-- Every vertex generator lies in degree `0` of `weightedGrading`. -/
theorem vertex_mem_weightedGrading (u : V) : vertex (k := k) (w := w) u ∈ weightedGrading k V w 0 :=
  Submodule.mem_map.mpr
    ⟨WeightedFreeAlg.of (.vertex u), of_mem_freeGrade weightedGenDeg (.vertex u), rfl⟩
/-- Every real arrow `arrow e i` lies in degree `Finsupp.single i.1 1` of `weightedGrading`. -/
theorem arrow_mem_weightedGrading {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    arrow (k := k) (w := w) e i ∈ weightedGrading k V w (Finsupp.single i.val 1) :=
  Submodule.mem_map.mpr
    ⟨WeightedFreeAlg.of (.arrow e i), of_mem_freeGrade weightedGenDeg (.arrow e i), rfl⟩
/-- Every ghost arrow `ghost e i` lies in degree `Finsupp.single i.1 (-1)` of `weightedGrading`. -/
theorem ghost_mem_weightedGrading {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    ghost (k := k) (w := w) e i ∈ weightedGrading k V w (Finsupp.single i.val (-1)) :=
  Submodule.mem_map.mpr
    ⟨WeightedFreeAlg.of (.ghost e i), of_mem_freeGrade weightedGenDeg (.ghost e i), rfl⟩

end StructureAndGenerators

end WeightedLeavittPathAlgebra

/-! ### 3. Row-finite unweighted Leavitt path algebras and unit-weight equivalence -/

/-- Generators of the free non-unital algebra attached to an unweighted quiver `V`. -/
inductive UnweightedGen (V : Type u) [Quiver.{v} V] : Type (max u v)
  | vertex (u : V) | arrow {a b : V} (e : a ⟶ b) | ghost {a b : V} (e : a ⟶ b)
/-- The free non-unital `k`-algebra on `UnweightedGen V`. -/
abbrev UnweightedFreeAlg (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] : Type (max u v w) :=
  MonoidAlgebra k (FreeSemigroup (UnweightedGen V))
private noncomputable abbrev unweightedOf {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]
    (g : UnweightedGen V) : UnweightedFreeAlg k V := MonoidAlgebra.single (FreeSemigroup.of g) 1
section UnweightedRelators
variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V]
/-- Raw defining relator set for `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def unweightedRawRelatorSet : Set (UnweightedFreeAlg k V) :=
  {r |
    (∃ u v : V, r = unweightedOf (k := k) (.vertex u) * unweightedOf (.vertex v) -
        @ite _ (u = v) (Classical.propDecidable _) (unweightedOf (.vertex u)) 0) ∨
    (∃ (a b : V) (e : a ⟶ b),
      r = unweightedOf (k := k) (.vertex a) * unweightedOf (.arrow e) - unweightedOf (.arrow e) ∨
      r = unweightedOf (.arrow e) * unweightedOf (.vertex b) - unweightedOf (.arrow e) ∨
      r = unweightedOf (.vertex b) * unweightedOf (.ghost e) - unweightedOf (.ghost e) ∨
      r = unweightedOf (.ghost e) * unweightedOf (.vertex a) - unweightedOf (.ghost e)) ∨
    (∃ (u : V) (x y : Star u),
      r = unweightedOf (k := k) (.ghost x.2) * unweightedOf (.arrow y.2) -
        @ite _ (x = y) (Classical.propDecidable _) (unweightedOf (.vertex x.1)) 0) ∨
    (∃ (u : V) (hu : IsRegularVertex u),
      r = (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
            unweightedOf (k := k) (.arrow x.2) * unweightedOf (.ghost x.2)) -
          unweightedOf (.vertex u))}
/-- `k`-scalar closure of `unweightedRawRelatorSet k V`. -/
noncomputable def unweightedRelatorSet : Set (UnweightedFreeAlg k V) :=
  smulClosedSet (unweightedRawRelatorSet k V)
/-- Two-sided defining relation ideal of `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def unweightedRelatorIdeal : TwoSidedIdeal (UnweightedFreeAlg k V) :=
  smulClosedIdeal (unweightedRawRelatorSet k V)
/-- `unweightedRelatorIdeal k V` is closed under scalar multiplication by `k`. -/
theorem smul_mem_unweightedRelatorIdeal (c : k) {x : UnweightedFreeAlg k V}
    (hx : x ∈ unweightedRelatorIdeal k V) : c • x ∈ unweightedRelatorIdeal k V :=
  smul_mem_smulClosedIdeal c hx

end UnweightedRelators

/-- The **unweighted Leavitt path algebra** `L_k(V)` of an arbitrary quiver `V` over `k`. -/
noncomputable abbrev RowFiniteLeavittPathAlgebra (k : Type w) [CommRing k] (V : Type u)
    [Quiver.{v} V] : Type (max u v w) :=
  UnweightedFreeAlg k V ⧸ unweightedRelatorIdeal k V

namespace RowFiniteLeavittPathAlgebra
section StructureAndAPI
variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V]
/-- `k`-module structure on `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable instance instModule : Module k (RowFiniteLeavittPathAlgebra k V) where
  smul c := Quotient.map' (c • ·) fun _ _ hab ↦ TwoSidedIdeal.quotientRel_def.mpr <| by
    rw [← smul_sub]
    exact smul_mem_unweightedRelatorIdeal k V c (TwoSidedIdeal.quotientRel_def.mp hab)
  one_smul x := Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (one_smul k a)
  mul_smul c₁ c₂ x := Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (mul_smul c₁ c₂ a)
  smul_zero c := congrArg Quotient.mk'' (smul_zero c)
  smul_add c x y := Quotient.inductionOn₂ x y fun a b ↦ congrArg Quotient.mk'' (smul_add c a b)
  add_smul c₁ c₂ x := Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (add_smul c₁ c₂ a)
  zero_smul x := Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (zero_smul k a)
/-- Left scalar associativity on `RowFiniteLeavittPathAlgebra k V`. -/
instance instIsScalarTower :
    IsScalarTower k (RowFiniteLeavittPathAlgebra k V) (RowFiniteLeavittPathAlgebra k V) :=
  ⟨fun c x y ↦ Quotient.inductionOn₂ x y fun a b ↦ congrArg Quotient.mk'' (smul_mul_assoc c a b)⟩
/-- Right scalar commutativity on `RowFiniteLeavittPathAlgebra k V`. -/
instance instSMulCommClass :
    SMulCommClass k (RowFiniteLeavittPathAlgebra k V) (RowFiniteLeavittPathAlgebra k V) :=
  ⟨fun c x y ↦ Quotient.inductionOn₂ x y fun a b ↦
    congrArg Quotient.mk'' (mul_smul_comm c a b).symm⟩
/-- Canonical quotient homomorphism
`UnweightedFreeAlg k V →ₙₐ[k] RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def mk : UnweightedFreeAlg k V →ₙₐ[k] RowFiniteLeavittPathAlgebra k V :=
  { TwoSidedIdeal.Quotient.mk (unweightedRelatorIdeal k V) with
    map_smul' := fun _ _ ↦ by
      change TwoSidedIdeal.Quotient.mk _ _ = _ • TwoSidedIdeal.Quotient.mk _ _
      simp only [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]; rfl }
/-- The canonical quotient homomorphism `mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk k V) :=
  TwoSidedIdeal.Quotient.mk_surjective (unweightedRelatorIdeal k V)
@[simp, grind =] theorem mk_eq_zero_iff {x : UnweightedFreeAlg k V} :
    mk k V x = 0 ↔ x ∈ unweightedRelatorIdeal k V := TwoSidedIdeal.Quotient.eq_zero_iff_mem
variable {k V}
/-- Canonical vertex idempotent generator `u`. -/
noncomputable def vertex (u : V) : RowFiniteLeavittPathAlgebra k V :=
  mk k V (unweightedOf (.vertex u))
/-- Canonical real arrow generator `e`. -/
noncomputable def arrow {a b : V} (e : a ⟶ b) : RowFiniteLeavittPathAlgebra k V :=
  mk k V (unweightedOf (.arrow e))
/-- Canonical ghost arrow generator `e^*`. -/
noncomputable def ghost {a b : V} (e : a ⟶ b) : RowFiniteLeavittPathAlgebra k V :=
  mk k V (unweightedOf (.ghost e))
private theorem mk_mul_eq_of_raw_sub {x y z : UnweightedFreeAlg k V}
    (h : x * y - z ∈ unweightedRawRelatorSet k V) : mk k V x * mk k V y = mk k V z := by
  have h0 := (mk_eq_zero_iff k V).mpr (subset_smulClosedIdeal h)
  rw [map_sub, map_mul, sub_eq_zero] at h0; exact h0
@[simp, grind =] theorem vertex_mul_self (u : V) : vertex (k := k) u * vertex u = vertex u :=
  mk_mul_eq_of_raw_sub (Or.inl ⟨u, u, by simp⟩)
theorem vertex_mul_vertex_of_ne {u v : V} (h : u ≠ v) : vertex (k := k) u * vertex v = 0 := by
  simpa [vertex] using mk_mul_eq_of_raw_sub (k := k) (x := unweightedOf (.vertex u))
    (y := unweightedOf (.vertex v)) (z := 0) (Or.inl ⟨u, v, by simp [h]⟩)
@[simp, grind =] theorem vertex_mul_arrow {a b : V} (e : a ⟶ b) :
    vertex (k := k) a * arrow e = arrow e :=
  mk_mul_eq_of_raw_sub (Or.inr (Or.inl ⟨a, b, e, Or.inl rfl⟩))
@[simp, grind =] theorem arrow_mul_vertex {a b : V} (e : a ⟶ b) :
    arrow (k := k) e * vertex b = arrow e :=
  mk_mul_eq_of_raw_sub (Or.inr (Or.inl ⟨a, b, e, Or.inr (Or.inl rfl)⟩))
@[simp, grind =] theorem vertex_mul_ghost {a b : V} (e : a ⟶ b) :
    vertex (k := k) b * ghost e = ghost e :=
  mk_mul_eq_of_raw_sub (Or.inr (Or.inl ⟨a, b, e, Or.inr (Or.inr (Or.inl rfl))⟩))
@[simp, grind =] theorem ghost_mul_vertex {a b : V} (e : a ⟶ b) :
    ghost (k := k) e * vertex a = ghost e :=
  mk_mul_eq_of_raw_sub (Or.inr (Or.inl ⟨a, b, e, Or.inr (Or.inr (Or.inr rfl))⟩))
@[simp, grind =] theorem ghost_mul_arrow_self {a b : V} (e : a ⟶ b) :
    ghost (k := k) e * arrow e = vertex b :=
  mk_mul_eq_of_raw_sub (Or.inr (Or.inr (Or.inl ⟨a, ⟨b, e⟩, ⟨b, e⟩, by simp⟩)))
theorem ghost_mul_arrow_of_ne {u : V} {x y : Star u} (h : x ≠ y) :
    ghost (k := k) x.2 * arrow y.2 = 0 := by
  simpa [ghost, arrow] using mk_mul_eq_of_raw_sub (k := k) (x := unweightedOf (.ghost x.2))
    (y := unweightedOf (.arrow y.2)) (z := 0) (Or.inr (Or.inr (Or.inl ⟨u, x, y, by simp [h]⟩)))
theorem sum_arrow_mul_ghost {u : V} (hu : IsRegularVertex u) :
    (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
      arrow (k := k) x.2 * ghost x.2) = vertex u := by
  have h0 := (mk_eq_zero_iff k V).mpr <|
    subset_smulClosedIdeal (Or.inr (Or.inr (Or.inr ⟨u, hu, rfl⟩)))
  rw [map_sub, map_sum, sub_eq_zero] at h0; simpa only [map_mul, arrow, ghost, vertex] using h0
section UnweightedLift
variable {A : Type w'} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  (vp : V → A) (ep gp : ∀ ⦃a b : V⦄, (a ⟶ b) → A)
  (h_idem : ∀ u : V, vp u * vp u = vp u) (h_orth : ∀ ⦃u v : V⦄, u ≠ v → vp u * vp v = 0)
  (h_ve : ∀ ⦃a b : V⦄ (e : a ⟶ b), vp a * ep e = ep e)
  (h_ev : ∀ ⦃a b : V⦄ (e : a ⟶ b), ep e * vp b = ep e)
  (h_vg : ∀ ⦃a b : V⦄ (e : a ⟶ b), vp b * gp e = gp e)
  (h_gv : ∀ ⦃a b : V⦄ (e : a ⟶ b), gp e * vp a = gp e)
  (h_ck1_diag : ∀ ⦃a b : V⦄ (e : a ⟶ b), gp e * ep e = vp b)
  (h_ck1_off : ∀ ⦃u : V⦄ (x y : Star u), x ≠ y → gp x.2 * ep y.2 = 0)
  (h_ck2 : ∀ ⦃u : V⦄ (hu : IsRegularVertex u),
    (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
      ep x.2 * gp x.2) = vp u)
/-- Universal property of `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def lift : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] A :=
  let φ : UnweightedFreeAlg k V →ₙₐ[k] A := MonoidAlgebra.liftMagma k <| FreeSemigroup.lift fun g ↦
    match g with | .vertex u => vp u | .arrow e => ep e | .ghost e => gp e
  have hof : ∀ g, φ (unweightedOf g) =
      match g with | .vertex u => vp u | .arrow e => ep e | .ghost e => gp e := fun g ↦ by simp [φ]
  have hvan : ∀ s ∈ unweightedRawRelatorSet k V, φ s = 0 := fun s hs ↦ by
    rcases hs with ⟨u, v, rfl⟩ | ⟨a, b, e, h⟩ | ⟨u, x, y, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [map_sub, map_mul, hof, hof, sub_eq_zero]
      split_ifs with h
      · subst h; rw [hof]; exact h_idem u
      · rw [map_zero]; exact h_orth h
    · rcases h with rfl | rfl | rfl | rfl
      · rw [map_sub, map_mul, hof, hof, sub_eq_zero]; exact h_ve e
      · rw [map_sub, map_mul, hof, hof, sub_eq_zero]; exact h_ev e
      · rw [map_sub, map_mul, hof, hof, sub_eq_zero]; exact h_vg e
      · rw [map_sub, map_mul, hof, hof, sub_eq_zero]; exact h_gv e
    · rw [map_sub, map_mul, hof, hof, sub_eq_zero]
      split_ifs with h
      · subst h; rw [hof]; exact h_ck1_diag x.2
      · rw [map_zero]; exact h_ck1_off x y h
    · rw [map_sub, map_sum, hof, sub_eq_zero]; simpa only [map_mul, hof] using h_ck2 hu
  quotAlgLift (unweightedRelatorIdeal k V) (mk k V) (fun _ ↦ rfl) (mk_surjective k V) φ
    (quotLift_vanishes φ hvan)
@[simp, grind =] theorem lift_vertex (u : V) :
    lift (k := k) vp ep gp h_idem h_orth h_ve h_ev h_vg h_gv h_ck1_diag h_ck1_off h_ck2
      (vertex u) = vp u := by unfold lift vertex; exact (quotAlgLift_mk ..).trans (by simp)
@[simp, grind =] theorem lift_arrow {a b : V} (e : a ⟶ b) :
    lift (k := k) vp ep gp h_idem h_orth h_ve h_ev h_vg h_gv h_ck1_diag h_ck1_off h_ck2
      (arrow e) = ep e := by unfold lift arrow; exact (quotAlgLift_mk ..).trans (by simp)
@[simp, grind =] theorem lift_ghost {a b : V} (e : a ⟶ b) :
    lift (k := k) vp ep gp h_idem h_orth h_ve h_ev h_vg h_gv h_ck1_diag h_ck1_off h_ck2
      (ghost e) = gp e := by unfold lift ghost; exact (quotAlgLift_mk ..).trans (by simp)

end UnweightedLift

/-- Uniqueness in the universal property of `RowFiniteLeavittPathAlgebra k V`. -/
@[ext] theorem hom_ext {A : Type w'} [NonUnitalRing A] [Module k A]
    {φ₁ φ₂ : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] A}
    (hv : ∀ u : V, φ₁ (vertex u) = φ₂ (vertex u))
    (he : ∀ ⦃a b : V⦄ (e : a ⟶ b), φ₁ (arrow e) = φ₂ (arrow e))
    (hg : ∀ ⦃a b : V⦄ (e : a ⟶ b), φ₁ (ghost e) = φ₂ (ghost e)) : φ₁ = φ₂ := by
  have hcomp : φ₁.comp (mk k V) = φ₂.comp (mk k V) :=
    freeNUAlg_hom_ext fun | .vertex u => hv u | .arrow e => he e | .ghost e => hg e
  ext x; obtain ⟨a, rfl⟩ := mk_surjective k V x; exact DFunLike.congr_fun hcomp a
/-- Finite sum of distinct vertex idempotents in `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def finsetVertexSum (F : Finset V) : RowFiniteLeavittPathAlgebra k V :=
  ∑ u ∈ F, vertex u
/-- Definitional unfolding of `RowFiniteLeavittPathAlgebra.finsetVertexSum`. -/
theorem finsetVertexSum_def (F : Finset V) :
    finsetVertexSum (k := k) F = ∑ u ∈ F, vertex u := by rfl
/-- Standard `ℤ`-degree on unweighted quiver generators. -/
def unweightedGenDeg : UnweightedGen V → ℤ | .vertex _ => 0 | .arrow _ => 1 | .ghost _ => -1
private theorem unweightedRawRelatorSet_homogeneous :
    ∀ s ∈ unweightedRawRelatorSet k V,
      ∃ d : ℤ, s ∈ freeGrade k (unweightedGenDeg (V := V)) d := fun s hs ↦ by
  let deg := unweightedGenDeg (V := V)
  have hof : ∀ g, unweightedOf (k := k) g ∈ freeGrade k deg (deg g) :=
    fun g ↦ of_mem_freeGrade (k := k) deg g
  rcases hs with ⟨u, v, rfl⟩ | ⟨a, b, e, h⟩ | ⟨u, x, y, rfl⟩ | ⟨u, hu, rfl⟩
  · refine ⟨0, Submodule.sub_mem _ ?_ (by split_ifs <;> [exact hof _; exact Submodule.zero_mem _])⟩
    simpa [deg, unweightedGenDeg] using mul_mem_freeGrade deg (hof (.vertex u)) (hof (.vertex v))
  · rcases h with rfl | rfl | rfl | rfl
    · refine ⟨1, Submodule.sub_mem _ ?_ (hof (.arrow e))⟩
      simpa [deg, unweightedGenDeg] using mul_mem_freeGrade deg (hof (.vertex a)) (hof (.arrow e))
    · refine ⟨1, Submodule.sub_mem _ ?_ (hof (.arrow e))⟩
      simpa [deg, unweightedGenDeg] using mul_mem_freeGrade deg (hof (.arrow e)) (hof (.vertex b))
    · refine ⟨-1, Submodule.sub_mem _ ?_ (hof (.ghost e))⟩
      simpa [deg, unweightedGenDeg] using mul_mem_freeGrade deg (hof (.vertex b)) (hof (.ghost e))
    · refine ⟨-1, Submodule.sub_mem _ ?_ (hof (.ghost e))⟩
      simpa [deg, unweightedGenDeg] using mul_mem_freeGrade deg (hof (.ghost e)) (hof (.vertex a))
  · refine ⟨0, Submodule.sub_mem _ ?_ (by split_ifs <;> [exact hof _; exact Submodule.zero_mem _])⟩
    simpa [deg, unweightedGenDeg] using mul_mem_freeGrade deg (hof (.ghost x.2)) (hof (.arrow y.2))
  · refine ⟨0, Submodule.sub_mem _ (Submodule.sum_mem _ fun x _ ↦ ?_) (hof (.vertex u))⟩
    simpa [deg, unweightedGenDeg] using mul_mem_freeGrade deg (hof (.arrow x.2)) (hof (.ghost x.2))
variable (k V)
private noncomputable def mkLinearMap :
    UnweightedFreeAlg k V →ₗ[k] RowFiniteLeavittPathAlgebra k V where
  toFun := mk k V; map_add' := map_add (mk k V); map_smul' := map_smul (mk k V)
/-- Standard `ℤ`-grading on `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def unweightedGrading (d : ℤ) : Submodule k (RowFiniteLeavittPathAlgebra k V) :=
  (freeGrade k (unweightedGenDeg (V := V)) d).map (mkLinearMap k V)
/-- Internal direct-sum property of `unweightedGrading k V`. -/
theorem isInternal_unweightedGrading : DirectSum.IsInternal (unweightedGrading k V) :=
  quotGrade_isInternal (I := unweightedRelatorIdeal k V) (unweightedGenDeg (V := V))
    (freeProj_mem_smulClosedIdeal _ unweightedRawRelatorSet_homogeneous)
    (mkLinearMap k V) fun _ ↦ rfl
/-- The standard `ℤ`-grading on `RowFiniteLeavittPathAlgebra k V` is multiplicative. -/
instance instGradedMulUnweightedGrading : SetLike.GradedMul (unweightedGrading k V) :=
  ⟨fun {d₁ d₂} {x y} hx hy ↦ by
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem_freeGrade _ ha hb, map_mul (mk k V) a b⟩⟩
/-- Internal direct-sum decomposition of `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable instance instDecompositionUnweightedGrading :
    DirectSum.Decomposition (unweightedGrading k V) :=
  (isInternal_unweightedGrading k V).chooseDecomposition
variable {k V}
/-- Every vertex generator lies in degree `0` of `unweightedGrading`. -/
theorem vertex_mem_unweightedGrading (u : V) : vertex (k := k) u ∈ unweightedGrading k V 0 :=
  Submodule.mem_map.mpr
    ⟨unweightedOf (.vertex u), of_mem_freeGrade unweightedGenDeg (.vertex u), rfl⟩
/-- Every real arrow generator lies in degree `1` of `unweightedGrading`. -/
theorem arrow_mem_unweightedGrading {a b : V} (e : a ⟶ b) :
    arrow (k := k) e ∈ unweightedGrading k V 1 :=
  Submodule.mem_map.mpr ⟨unweightedOf (.arrow e), of_mem_freeGrade unweightedGenDeg (.arrow e), rfl⟩
/-- Every ghost arrow generator lies in degree `-1` of `unweightedGrading`. -/
theorem ghost_mem_unweightedGrading {a b : V} (e : a ⟶ b) :
    ghost (k := k) e ∈ unweightedGrading k V (-1) :=
  Submodule.mem_map.mpr ⟨unweightedOf (.ghost e), of_mem_freeGrade unweightedGenDeg (.ghost e), rfl⟩

end StructureAndAPI

end RowFiniteLeavittPathAlgebra

section UnitWeightEquiv
variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V]
private noncomputable def unitWeightToHom :
    WeightedLeavittPathAlgebra k V (unitWeight V) →ₙₐ[k] RowFiniteLeavittPathAlgebra k V :=
  WeightedLeavittPathAlgebra.lift (vp := RowFiniteLeavittPathAlgebra.vertex)
    (ep := fun _ _ e _ ↦ RowFiniteLeavittPathAlgebra.arrow e)
    (gp := fun _ _ e _ ↦ RowFiniteLeavittPathAlgebra.ghost e)
    (h_idem := RowFiniteLeavittPathAlgebra.vertex_mul_self)
    (h_orth := fun _ _ h ↦ RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne h)
    (h_ve := fun _ _ e _ ↦ RowFiniteLeavittPathAlgebra.vertex_mul_arrow e)
    (h_ev := fun _ _ e _ ↦ RowFiniteLeavittPathAlgebra.arrow_mul_vertex e)
    (h_vg := fun _ _ e _ ↦ RowFiniteLeavittPathAlgebra.vertex_mul_ghost e)
    (h_gv := fun _ _ e _ ↦ RowFiniteLeavittPathAlgebra.ghost_mul_vertex e)
    (h_ck1_diag := fun _ _ e ↦ by
      change ∑ _ : Fin 1, _ = _; rw [Fin.sum_univ_one]
      exact RowFiniteLeavittPathAlgebra.ghost_mul_arrow_self e)
    (h_ck1_off := fun _ _ _ h ↦ by
      change ∑ _ : Fin 1, _ = 0; rw [Fin.sum_univ_one]
      exact RowFiniteLeavittPathAlgebra.ghost_mul_arrow_of_ne h)
    (h_ck2 := fun u hu i j ↦ by
      have hw := vertexWeight_unitWeight hu; have hj0 : j.val = 0 := Nat.lt_one_iff.mp (hw ▸ j.isLt)
      have hij : i = j := Fin.ext ((Nat.lt_one_iff.mp (hw ▸ i.isLt)).trans hj0.symm)
      simp only [hij, ↓reduceIte]; rw [← RowFiniteLeavittPathAlgebra.sum_arrow_mul_ghost hu]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [hj0])
private noncomputable def unitWeightInvHom :
    RowFiniteLeavittPathAlgebra k V →ₙₐ[k] WeightedLeavittPathAlgebra k V (unitWeight V) :=
  RowFiniteLeavittPathAlgebra.lift (vp := WeightedLeavittPathAlgebra.vertex)
    (ep := fun _ _ e ↦ WeightedLeavittPathAlgebra.arrow (w := unitWeight V) e ⟨0, Nat.zero_lt_one⟩)
    (gp := fun _ _ e ↦ WeightedLeavittPathAlgebra.ghost (w := unitWeight V) e ⟨0, Nat.zero_lt_one⟩)
    (h_idem := WeightedLeavittPathAlgebra.vertex_mul_self)
    (h_orth := fun _ _ h ↦ WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne h)
    (h_ve := fun _ _ e ↦ WeightedLeavittPathAlgebra.vertex_mul_arrow e _)
    (h_ev := fun _ _ e ↦ WeightedLeavittPathAlgebra.arrow_mul_vertex e _)
    (h_vg := fun _ _ e ↦ WeightedLeavittPathAlgebra.vertex_mul_ghost e _)
    (h_gv := fun _ _ e ↦ WeightedLeavittPathAlgebra.ghost_mul_vertex e _)
    (h_ck1_diag := fun _ _ e ↦ by
      have h := WeightedLeavittPathAlgebra.sum_ghost_mul_arrow_self (k := k) (w := unitWeight V) e
      change (∑ i : Fin 1, _) = _ at h; rwa [Fin.sum_univ_one] at h)
    (h_ck1_off := fun _ _ _ h ↦ by
      have h0 := WeightedLeavittPathAlgebra.sum_ghost_mul_arrow_of_ne (k := k) (w := unitWeight V) h
      change (∑ i : Fin 1, _) = 0 at h0; rwa [Fin.sum_univ_one] at h0)
    (h_ck2 := fun u hu ↦ by
      have hw := vertexWeight_unitWeight hu
      simpa using WeightedLeavittPathAlgebra.sum_arrow_mul_ghost (k := k) (w := unitWeight V) hu
        ⟨0, hw.symm ▸ Nat.zero_lt_one⟩ ⟨0, hw.symm ▸ Nat.zero_lt_one⟩)
/-- Canonical unit-weight equivalence with `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def weightedUnitWeightEquiv :
    WeightedLeavittPathAlgebra k V (unitWeight V) ≃ₙₐ[k] RowFiniteLeavittPathAlgebra k V where
  toFun := unitWeightToHom k V; invFun := unitWeightInvHom k V
  map_mul' := map_mul (unitWeightToHom k V); map_add' := map_add (unitWeightToHom k V)
  map_smul' := map_smul (unitWeightToHom k V)
  left_inv x := DFunLike.congr_fun (by
    apply WeightedLeavittPathAlgebra.hom_ext
    · intro u; simp only [NonUnitalAlgHom.comp_apply, unitWeightToHom, unitWeightInvHom]
      rw [WeightedLeavittPathAlgebra.lift_vertex, RowFiniteLeavittPathAlgebra.lift_vertex]; rfl
    · intro _ _ e i; obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      simp only [NonUnitalAlgHom.comp_apply, unitWeightToHom, unitWeightInvHom]
      rw [WeightedLeavittPathAlgebra.lift_arrow, RowFiniteLeavittPathAlgebra.lift_arrow]; rfl
    · intro _ _ e i; obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      simp only [NonUnitalAlgHom.comp_apply, unitWeightToHom, unitWeightInvHom]
      rw [WeightedLeavittPathAlgebra.lift_ghost, RowFiniteLeavittPathAlgebra.lift_ghost]; rfl :
    (unitWeightInvHom k V).comp (unitWeightToHom k V) = NonUnitalAlgHom.id k _) x
  right_inv y := DFunLike.congr_fun (by
    apply RowFiniteLeavittPathAlgebra.hom_ext
    · intro u; simp only [NonUnitalAlgHom.comp_apply, unitWeightToHom, unitWeightInvHom]
      rw [RowFiniteLeavittPathAlgebra.lift_vertex, WeightedLeavittPathAlgebra.lift_vertex]; rfl
    · intro _ _ e; simp only [NonUnitalAlgHom.comp_apply, unitWeightToHom, unitWeightInvHom]
      rw [RowFiniteLeavittPathAlgebra.lift_arrow, WeightedLeavittPathAlgebra.lift_arrow]; rfl
    · intro _ _ e; simp only [NonUnitalAlgHom.comp_apply, unitWeightToHom, unitWeightInvHom]
      rw [RowFiniteLeavittPathAlgebra.lift_ghost, WeightedLeavittPathAlgebra.lift_ghost]; rfl :
    (unitWeightToHom k V).comp (unitWeightInvHom k V) = NonUnitalAlgHom.id k _) y
@[simp, grind =] theorem weightedUnitWeightEquiv_vertex (u : V) :
    weightedUnitWeightEquiv k V (WeightedLeavittPathAlgebra.vertex u) =
      RowFiniteLeavittPathAlgebra.vertex u := by
  change unitWeightToHom k V _ = _; rw [unitWeightToHom, WeightedLeavittPathAlgebra.lift_vertex]
@[simp, grind =] theorem weightedUnitWeightEquiv_arrow {a b : V} (e : a ⟶ b)
    (i : Fin (unitWeight V e : ℕ)) :
    weightedUnitWeightEquiv k V (WeightedLeavittPathAlgebra.arrow e i) =
      RowFiniteLeavittPathAlgebra.arrow e := by
  change unitWeightToHom k V _ = _; rw [unitWeightToHom, WeightedLeavittPathAlgebra.lift_arrow]
@[simp, grind =] theorem weightedUnitWeightEquiv_ghost {a b : V} (e : a ⟶ b)
    (i : Fin (unitWeight V e : ℕ)) :
    weightedUnitWeightEquiv k V (WeightedLeavittPathAlgebra.ghost e i) =
      RowFiniteLeavittPathAlgebra.ghost e := by
  change unitWeightToHom k V _ = _; rw [unitWeightToHom, WeightedLeavittPathAlgebra.lift_ghost]
@[simp, grind =] theorem weightedUnitWeightEquiv_symm_vertex (u : V) :
    (weightedUnitWeightEquiv k V).symm (RowFiniteLeavittPathAlgebra.vertex u) =
      WeightedLeavittPathAlgebra.vertex u := by
  change unitWeightInvHom k V _ = _; rw [unitWeightInvHom, RowFiniteLeavittPathAlgebra.lift_vertex]
@[simp, grind =] theorem weightedUnitWeightEquiv_symm_arrow {a b : V} (e : a ⟶ b) :
    (weightedUnitWeightEquiv k V).symm (RowFiniteLeavittPathAlgebra.arrow e) =
      WeightedLeavittPathAlgebra.arrow (w := unitWeight V) e ⟨0, Nat.zero_lt_one⟩ := by
  change unitWeightInvHom k V _ = _; rw [unitWeightInvHom, RowFiniteLeavittPathAlgebra.lift_arrow]
@[simp, grind =] theorem weightedUnitWeightEquiv_symm_ghost {a b : V} (e : a ⟶ b) :
    (weightedUnitWeightEquiv k V).symm (RowFiniteLeavittPathAlgebra.ghost e) =
      WeightedLeavittPathAlgebra.ghost (w := unitWeight V) e ⟨0, Nat.zero_lt_one⟩ := by
  change unitWeightInvHom k V _ = _; rw [unitWeightInvHom, RowFiniteLeavittPathAlgebra.lift_ghost]

namespace RowFiniteLeavittPathAlgebra
/-- Canonical `k`-linear involution on `RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def invol :
    RowFiniteLeavittPathAlgebra k V →ₗ[k] RowFiniteLeavittPathAlgebra k V where
  toFun x := weightedUnitWeightEquiv k V
    (WeightedLeavittPathAlgebra.invol k V (unitWeight V) ((weightedUnitWeightEquiv k V).symm x))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
@[simp, grind =] theorem invol_vertex (u : V) : invol k V (vertex u) = vertex u := by
  change weightedUnitWeightEquiv k V _ = _; simp
@[simp, grind =] theorem invol_arrow {a b : V} (e : a ⟶ b) : invol k V (arrow e) = ghost e := by
  change weightedUnitWeightEquiv k V _ = _
  rw [weightedUnitWeightEquiv_symm_arrow, WeightedLeavittPathAlgebra.invol_arrow,
    weightedUnitWeightEquiv_ghost]
@[simp, grind =] theorem invol_ghost {a b : V} (e : a ⟶ b) : invol k V (ghost e) = arrow e := by
  change weightedUnitWeightEquiv k V _ = _
  rw [weightedUnitWeightEquiv_symm_ghost, WeightedLeavittPathAlgebra.invol_ghost,
    weightedUnitWeightEquiv_arrow]
@[simp, grind =] theorem invol_mul (x y : RowFiniteLeavittPathAlgebra k V) :
    invol k V (x * y) = invol k V y * invol k V x := by
  change weightedUnitWeightEquiv k V _ =
    weightedUnitWeightEquiv k V _ * weightedUnitWeightEquiv k V _; simp
@[simp, grind =] theorem invol_invol (x : RowFiniteLeavittPathAlgebra k V) :
    invol k V (invol k V x) = x := by
  change weightedUnitWeightEquiv k V (WeightedLeavittPathAlgebra.invol k V (unitWeight V)
    ((weightedUnitWeightEquiv k V).symm (weightedUnitWeightEquiv k V _))) = x; simp
/-- Every element of `RowFiniteLeavittPathAlgebra k V` admits a two-sided local unit. -/
theorem exists_finsetVertexSum_mul_eq (x : RowFiniteLeavittPathAlgebra k V) :
    ∃ F : Finset V, finsetVertexSum F * x = x ∧ x * finsetVertexSum F = x := by
  let e := weightedUnitWeightEquiv k V
  obtain ⟨F, hL, hR⟩ := WeightedLeavittPathAlgebra.exists_finsetVertexSum_mul_eq (e.symm x)
  have hF : e (WeightedLeavittPathAlgebra.finsetVertexSum F) = finsetVertexSum F := by
    simp [WeightedLeavittPathAlgebra.finsetVertexSum_def, finsetVertexSum_def, e]
  exact ⟨F, by have h := congrArg e hL; rwa [map_mul, hF, e.apply_symm_apply] at h,
    by have h := congrArg e hR; rwa [map_mul, hF, e.apply_symm_apply] at h⟩

end RowFiniteLeavittPathAlgebra

end UnitWeightEquiv

/-! ### 4. Concrete models and nontriviality witnesses -/

section ConcreteWitnesses
/-- The edgeless single-vertex quiver. -/
inductive EdgelessPUnit : Type | /-- Unique vertex. -/ base
instance : Quiver.{0} EdgelessPUnit where Hom _ _ := PEmpty
/-- The weighted rose quiver with one vertex and `m` loops (each of constant weight `n`). -/
inductive WeightedRoseQuiver (m : ℕ) : Type | /-- Unique base vertex. -/ base
instance (m : ℕ) : Quiver.{0} (WeightedRoseQuiver m) where Hom _ _ := Fin m
/-- Constant weight `n` on all `m` loops of `WeightedRoseQuiver m`. -/
@[expose] def roseWeight (m : ℕ) (n : ℕ+) : ∀ ⦃a b : WeightedRoseQuiver m⦄, (a ⟶ b) → ℕ+ :=
  fun _ _ _ ↦ n
/-- The unique vertex of `WeightedRoseQuiver m` is regular whenever `0 < m`. -/
theorem isRegularVertex_weightedRoseQuiver {m : ℕ} (hm : 0 < m) (v : WeightedRoseQuiver m) :
    IsRegularVertex v := by
  rw [isRegularVertex_iff_nonempty_star]; refine ⟨⟨⟨v, ⟨0, hm⟩⟩⟩, ?_⟩
  have : Finite (WeightedRoseQuiver m) := Finite.of_equiv PUnit
    ⟨fun _ ↦ .base, fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun v ↦ by cases v; rfl⟩
  have : ∀ b : WeightedRoseQuiver m, Finite (v ⟶ b) := fun _ ↦ inferInstanceAs (Finite (Fin m))
  exact instFiniteStar v
/-- For `0 < m`, the vertex weight of the unique vertex of `WeightedRoseQuiver m` equals `n`. -/
theorem vertexWeight_roseWeight {m : ℕ} (hm : 0 < m) (n : ℕ+) (v : WeightedRoseQuiver m) :
    vertexWeight (roseWeight m n) v = n := by
  obtain ⟨_, hx⟩ := exists_star_weight_eq_vertexWeight (roseWeight m n)
    (isRegularVertex_weightedRoseQuiver hm v)
  simpa [roseWeight] using hx.symm

namespace WeightedLeavittPathAlgebra
/-- Equivalence `WeightedLeavittPathAlgebra k EdgelessPUnit w ≃ₙₐ[k] k`. -/
noncomputable def edgelessPUnitEquiv (k : Type w) [CommRing k]
    (w : ∀ ⦃a b : EdgelessPUnit⦄, (a ⟶ b) → ℕ+) :
    WeightedLeavittPathAlgebra k EdgelessPUnit w ≃ₙₐ[k] k :=
  let toHom : WeightedLeavittPathAlgebra k EdgelessPUnit w →ₙₐ[k] k :=
    lift (vp := fun _ ↦ (1 : k)) (ep := fun _ _ e _ ↦ PEmpty.elim e)
      (gp := fun _ _ e _ ↦ PEmpty.elim e) (h_idem := fun _ ↦ one_mul 1)
      (h_orth := fun u v h ↦ by cases u; cases v; exact False.elim (h rfl))
      (h_ve := fun _ _ e ↦ PEmpty.elim e) (h_ev := fun _ _ e ↦ PEmpty.elim e)
      (h_vg := fun _ _ e ↦ PEmpty.elim e) (h_gv := fun _ _ e ↦ PEmpty.elim e)
      (h_ck1_diag := fun _ _ e ↦ PEmpty.elim e) (h_ck1_off := fun _ x ↦ PEmpty.elim x.2)
      (h_ck2 := fun _ hu ↦ False.elim (by
        rcases (isRegularVertex_iff_nonempty_star.mp hu).1 with ⟨⟨_, e⟩⟩; exact PEmpty.elim e))
  let invHom : k →ₙₐ[k] WeightedLeavittPathAlgebra k EdgelessPUnit w :=
    { toFun := fun c ↦ c • vertex .base, map_smul' := fun _ _ ↦ by simp [mul_smul],
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp [add_smul],
      map_mul' := fun _ _ ↦ by rw [smul_mul_smul_comm, vertex_mul_self] }
  { toFun := toHom, invFun := invHom, map_mul' := map_mul toHom, map_add' := map_add toHom,
    map_smul' := map_smul toHom
    left_inv := fun x ↦ DFunLike.congr_fun (by
      apply hom_ext
      · intro u; cases u; simp [toHom, invHom]
      · exact fun _ _ e ↦ PEmpty.elim e
      · exact fun _ _ e ↦ PEmpty.elim e : invHom.comp toHom = NonUnitalAlgHom.id k _) x
    right_inv := fun c ↦ by
      change toHom (c • vertex .base) = c
      rw [map_smul, show toHom (vertex .base) = 1 from lift_vertex ..,
        smul_eq_mul, mul_one] }
/-- Whenever `k` is nontrivial, `WeightedLeavittPathAlgebra k EdgelessPUnit w` is nontrivial. -/
instance instNontrivialEdgelessPUnit (k : Type w) [CommRing k] [Nontrivial k]
    (w : ∀ ⦃a b : EdgelessPUnit⦄, (a ⟶ b) → ℕ+) :
    Nontrivial (WeightedLeavittPathAlgebra k EdgelessPUnit w) :=
  (edgelessPUnitEquiv k w).toEquiv.nontrivial
/-- First classical Leavitt matrix relation in `WeightedRoseQuiver m`. -/
theorem rose_sum_ghost_mul_arrow {k : Type w} [CommRing k] {m : ℕ} {n : ℕ+} (e f : Fin m) :
    (∑ i : Fin (n : ℕ),
      ghost (k := k) (w := roseWeight m n) (a := .base) (b := .base) e i *
      arrow (a := .base) (b := .base) f i) =
      if e = f then vertex .base else 0 := by
  split_ifs with h
  · subst h; exact sum_ghost_mul_arrow_self (k := k) (w := roseWeight m n) (a := .base) e
  · have hne : (⟨.base, e⟩ : Star (.base : WeightedRoseQuiver m)) ≠
        ⟨.base, f⟩ := fun heq ↦ h (by cases heq; rfl)
    refine Eq.trans ?_ (sum_ghost_mul_arrow_of_ne (k := k) (w := roseWeight m n) hne)
    exact (Fin.sum_congr' (fun i : Fin (n : ℕ) ↦
      ghost (k := k) (w := roseWeight m n) (a := .base) (b := .base) e i *
      arrow (a := .base) (b := .base) f i) (min_self (n : ℕ))).symm
/-- Second classical Leavitt matrix relation in `WeightedRoseQuiver m` for `0 < m`. -/
theorem rose_sum_arrow_mul_ghost {k : Type w} [CommRing k] {m : ℕ} (hm : 0 < m) {n : ℕ+}
    (i j : Fin (n : ℕ)) : (∑ e : Fin m,
      arrow (k := k) (w := roseWeight m n) (a := .base) (b := .base) e i *
      ghost (a := .base) (b := .base) e j) = if i = j then vertex .base else 0 := by
  let r : WeightedRoseQuiver m := .base
  have hu := isRegularVertex_weightedRoseQuiver hm r; have hw := vertexWeight_roseWeight hm n r
  let i' : Fin (vertexWeight (roseWeight m n) r) := ⟨i.val, hw.symm ▸ i.isLt⟩
  let j' : Fin (vertexWeight (roseWeight m n) r) := ⟨j.val, hw.symm ▸ j.isLt⟩
  have hrel := sum_arrow_mul_ghost (k := k) (w := roseWeight m n) hu i' j'
  have hbij :
      (∑ x ∈ (@Set.finite_univ (Star r) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
        (if hi : i'.val < (roseWeight m n x.2 : ℕ) then
          arrow (k := k) (w := roseWeight m n) x.2 ⟨i'.val, hi⟩ else 0) *
        (if hj : j'.val < (roseWeight m n x.2 : ℕ) then ghost x.2 ⟨j'.val, hj⟩ else 0)) =
      ∑ e : Fin m, arrow (k := k) (w := roseWeight m n) (a := r) (b := r) e i *
        ghost (a := r) (b := r) e j := by
    refine Finset.sum_nbij' (fun x ↦ x.2) (fun e ↦ ⟨r, e⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ by simp) (fun x _ ↦ by rcases x with ⟨u, _⟩; cases u; rfl) (fun _ _ ↦ rfl)
      fun x _ ↦ ?_
    rcases x with ⟨u, e⟩; cases u
    change (if hi : i.val < (n : ℕ) then arrow (k := k) (w := roseWeight m n) (a := r) (b := r) e
        ⟨i.val, hi⟩ else 0) *
      (if hj : j.val < (n : ℕ) then ghost (a := r) (b := r) e ⟨j.val, hj⟩ else 0) = _
    simp only [i.isLt, j.isLt, ↓reduceDIte]; rfl
  rw [hbij] at hrel
  have hij : (i' = j') ↔ (i = j) := by simp [Fin.ext_iff, i', j']
  simpa [hij] using hrel

end WeightedLeavittPathAlgebra

/-- Two-vertex disjoint-loops quiver separating unweighted and weighted arrows. -/
inductive MixedTwoLoopVertex : Type | unweighted | weighted deriving DecidableEq
instance : Nontrivial MixedTwoLoopVertex := ⟨⟨.unweighted, .weighted, by decide⟩⟩
instance : Quiver.{0} MixedTwoLoopVertex where Hom a b := PLift (a = b)
/-- Weight function on `MixedTwoLoopVertex`: weight `1` at `unweighted` and `2` at `weighted`. -/
@[expose] def mixedTwoLoopWeight : ∀ ⦃a b : MixedTwoLoopVertex⦄, (a ⟶ b) → ℕ+
  | .unweighted, _, _ => 1 | .weighted, _, _ => 2
/-- The loop at `unweighted` is unweighted and not weighted. -/
theorem isUnweightedArrow_mixedTwoLoopWeight :
    IsUnweightedArrow mixedTwoLoopWeight (a := .unweighted) (b := .unweighted) ⟨rfl⟩ ∧
      ¬ IsWeightedArrow mixedTwoLoopWeight (a := .unweighted) (b := .unweighted) ⟨rfl⟩ :=
  ⟨rfl, by rw [isWeightedArrow_iff]; decide⟩
/-- The loop at `weighted` is weighted and not unweighted. -/
theorem isWeightedArrow_mixedTwoLoopWeight :
    IsWeightedArrow mixedTwoLoopWeight (a := .weighted) (b := .weighted) ⟨rfl⟩ ∧
      ¬ IsUnweightedArrow mixedTwoLoopWeight (a := .weighted) (b := .weighted) ⟨rfl⟩ :=
  ⟨by rw [isWeightedArrow_iff]; decide, by rw [isUnweightedArrow_iff]; decide⟩
end ConcreteWitnesses
end Quiver
